import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88271

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
          have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
          obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
          obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
          have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
          have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
              ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                  (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
            by_cases hlt : ia0 < ib0
            · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                by simp only [hlt, ite_true]; exact hea0,
                by simp only [hlt, ite_true]; exact heb0,
                by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
            · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
              have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                  dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
              exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                by simp only [hlt, ite_false]; exact heb0,
                by simp only [hlt, ite_false]; exact hea0,
                by rw [hea0, heb0, hopEq],
                by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x2222000022220000
def s_0 : List Nat := [0x202000002020000, 0x22000000220000, 0x22220000]
def g_0 : Nat := 0x2000002220000
def ep_0 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2222000022220000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2222000022220000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xf0000000f000
def s_1 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_1 : Nat := 0x100000007000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_1 : ep_1 = edgePack 0xf0000000f000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0x4444444400000000
def s_2 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_2 : Nat := 0x4044400000000
def ep_2 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x4444444400000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xf000f000
def s_3 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_3 : Nat := 0x10007000
def ep_3 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_3 : ep_3 = edgePack 0xf000f000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xf0f000000000000
def s_4 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_4 : Nat := 0x107000000000000
def ep_4 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_4 : ep_4 = edgePack 0xf0f000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xff000000000000
def s_5 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_5 : Nat := 0x17000000000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_5 : ep_5 = edgePack 0xff000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0x2222222222222222
def s_6 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_6 : Nat := 0x2000202222222
def ep_6 : Nat := 0x220222000000000000020000002000200200000000200020200000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x2222222222222222 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x4444444444444444
def s_7 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_7 : Nat := 0x4044400044444
def ep_7 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444444444444 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xf000f000f000f000
def s_8 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_8 : Nat := 0x1000100010007000
def ep_8 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_8 : ep_8 = edgePack 0xf000f000f000f000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaaaa0000aaaa0000
def s_9 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_9 : Nat := 0x2000002220000
def ep_9 : Nat := 0x220000000000000000000000002000000200000000200000200000000020000022200000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaaaa0000aaaa0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x3333000033330000
def s_10 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_10 : Nat := 0x1113000013330000
def ep_10 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000001110000010000000
theorem epk_10 : ep_10 = edgePack 0x3333000033330000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf0f00000f0f0
def s_11 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_11 : Nat := 0x105000007070
def ep_11 : Nat := 0x602000000000000000000000004000000000000000000000000000001000000020200000105000004040
theorem epk_11 : ep_11 = edgePack 0xf0f00000f0f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0000
def s_12 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_12 : Nat := 0x107000003070000
def ep_12 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040000
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff00
def s_13 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_13 : Nat := 0x150000007700
def ep_13 : Nat := 0x620000000000000000000000000000000000000004000000000000001000000022000000150000004400
theorem epk_13 : ep_13 = edgePack 0xff000000ff00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000ff0000
def s_14 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_14 : Nat := 0x17000000370000
def ep_14 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_14 : ep_14 = edgePack 0xff000000ff0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x5555555500000000
def s_15 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_15 : Nat := 0x1115155500000000
def ep_15 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x5555555500000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc00000000
def s_16 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_16 : Nat := 0x4044400000000
def ep_16 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_16 : ep_16 = edgePack 0xcccccccc00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f0
def s_17 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_17 : Nat := 0x10307070
def ep_17 : Nat := 0x60400000000000200000000000000000000000000000103020200000000010004040
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f00000000
def s_18 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_18 : Nat := 0x107050700000000
def ep_18 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00
def s_19 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_19 : Nat := 0x13007700
def ep_19 : Nat := 0x64000000000000000000000000000200000000000000130022000000000010004400
theorem epk_19 : ep_19 = edgePack 0xff00ff00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00000000
def s_20 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_20 : Nat := 0x17005700000000
def ep_20 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_20 : ep_20 = edgePack 0xff00ff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff0000
def s_21 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_21 : Nat := 0x13370000
def ep_21 : Nat := 0x240000000000000204000000000000133200000000000010040000
theorem epk_21 : ep_21 = edgePack 0xffff0000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 64 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff00000000
def s_22 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_22 : Nat := 0x155700000000
def ep_22 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_22 : ep_22 = edgePack 0xffff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_22_2 (Nat.sub p 64)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 64 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff000000000000
def s_23 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_23 : Nat := 0x1117000000000000
def ep_23 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_23 : ep_23 = edgePack 0xffff000000000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5555555555555555
def s_24 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_24 : Nat := 0x1115155511155555
def ep_24 : Nat := 0x400000000440000044400004004000040000000404000004000011101000111000000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0x2000202222222
def ep_25 : Nat := 0x220222000000000000020000002000200200000000200020200000000020002022222220000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x3333333333333333
def s_26 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_26 : Nat := 0x1113111313333333
def ep_26 : Nat := 0x220222000000000000020000002000200200000000200020200000000000000000000001110111010000000
theorem epk_26 : ep_26 = edgePack 0x3333333333333333 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xcccccccccccccccc
def s_27 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_27 : Nat := 0x4044400044444
def ep_27 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000004044400044444
theorem epk_27 : ep_27 = edgePack 0xcccccccccccccccc g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_27 : ∀ b ∈ bds_27, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f
def s_28 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_28 : Nat := 0x107050703070707
def ep_28 : Nat := 0x200020000000400000004000006000200040000000000000000000001020002030202020104050400040404
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f0
def s_29 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_29 : Nat := 0x1010105010307070
def ep_29 : Nat := 0x20602000000040000060400000004000200000000000000000000010101000103020201010105010004040
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f0 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_11
  · exact lb_17
  · exact lb_3
  · exact lb_1
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xece730f885bc2d81eb07581a42d20670b3819c0ce06313103880c016002f05780bc05e02d09641b205902c816409a629900d0001 0x2f45e2e4520295e2c1520294d1f14a02946029450393a029360292e1a1222b05e2a05a26056220520284e0284d0083e0383a03836008322102e0182a01826080220281e1f01d160540603402824050340282404034018140d0440303401814018480083c1803402950161401404c130440083c12034029380083c0f034018400d0300b05c0a0540083c090340083c0194e061420513a019360092e029220404a028460283e030320082e0182201a5e1d2521c24a01a4600a3e00a321b15a029560294e1a1420093e009320292d0192a01926019251905e1705a15056110521004e0e04a0c046080420083e0383d0083c0383a038360703502034008320182e0282d0181e0181ddf34fd634bbb3479a3439624f00a4b9124700a438823f00a3b7c23700a330194f7414b019476a1430193f5e13b019374d1330092f0492b01927009230284f4704b028473f0430283f3003b028371e0330082f0382b02827008230281f0181b01817010130001f 13 8191 6 63 11 2047 20 1048575
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83e87b1741e81d0352e81d0190b01600b096010e2003c2780d11a0340680d01a01cc380700e008a10020002 0x28440a51331348c0523048020f3a034e40b018249c0702b5c020f36034020f2001ccc12828460a0fa0032f917bd452f056829560a538294d0a515f142ec17b805adc15b50520a1182845020f8383d020f0383a0e0db4035c80d00832c40b8182a06098e0220a079f01d0a112d1349c0502b50a49700a500657281509c140083c940d2402c06092301c804d00814 11 2047 5 31 11 2047 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xddad82d80d80d42d40d21d20d20d20c85c42c40bc4bc0b82b8085a8408407a57a07a047a46044140238438038034201a 0xd09680e56039380e4d039167a42098e80e36ca57b115ac255b0152035180d45014f8253a094d80532034ba792d030a4e02105076f819050547011a44d2c924014f2d934b2540053cae4d2b12caa0601414014f2812c0353a9142a04e80d36a04d005240397aea52039367a4a039180e45b857ad15ab055aa152035380d4d014f8253d014f0253a094da9935a24d00532034ba792d050767019050544011018e26234964e00d34460e0155e05574155580549e14a055181d3a054d8152e36488145605156504e7012a484654108043e070e81c36010ca402e030a80c262e088141e800753840010f2081c821281446050f96832820d0041405576015a05558155505539614205178145d8c139a84a8a1191042010f81c3d010f01c3a070da2035860d00432840b80c2a0309888220507a001d 12 4095 5 31 10 1023 18 262143
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41e21afaac1aa1a81a61a229a49a063c62060160060060054654050250019c1801421401400a50a00a0005000000000 0x7f35000a4c8745e8645a824568045200b4e00b4d00a5a7e2567d24e00a4d7d23e00a3900a3200a310194d0494901945049410092d019250284d03849028450384103829008210194401a445613801c580093c6d12c0194e6d1426913a019367b4597a45101a5e01a5d01a556c2526824a01a4601956019557914e6214a781465a1420093e0493d0093c0493a049367713576134009320192e6c12d0281d7501902815170110194401c507024c00a40591400284c6f0406d23400924734597245101a5d6c25a01a5601a5501a4e5d24204a3a01a360195e0195d7114e6014a6e146541420093e0493a04936009320192e6c12d018291d0210281d6b0190281511011691345612400a48672445614866048028440093c641345912c6301802814 12 4095 5 31 11 2047 20 1048575
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023c08f02285669198066018c3496924049011834504ada2b00ac02b00a032800a00231488108682000800200080020003140c0000c000 0x2323c039289e1249d0289c024b345db145ab8456b5455b435eb335db234eb134d8a23db023a00a3900a38af236ae235ad23400a317a159721510193daa13aa9139a8138a61360193501934541313d0492e0410283da103aa00399f0389b0360283502834220318525c0285c9805000c5e00c5d8734d99349973458a34100a5a00a599225600a519224600a458923e00a320194d0494901945049410092d019250284d03849028450384103829008217f234941380193400b5c00c5e00c5d9535d8f35982355933519225e00a5d9224e00a4900a4200a4100a3a7e2360195d04959019550495104929009210285d0385902855038510082d028258525c0195c8e1507f2348c138019348b03802834852449035e8f35a8d3568a35200b4e00b4d8925e00a5200a4a00a497d24600a417d23600a350193d04939019350493104929009210283d0383902835038310082d028258525c0195c841500285c830507f2348103802834 14 16383 6 63 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204101f847e03e01f00e847403a01b08d806813401904a0a3c51e00f007803c01428a005002800a285002801400a00014000000 0xbd34eb9342d445eb245dd535eb435dd534ed4349b8342b5341d325ed225dd125c00a5982255d025200a5100a50ce15e0195d0195c6215901955cb152ca151c8150c405e0285d0285c3805902855bf052be051bc050ba35cb9050b735cb615000b5400b447f234ac13804934a50380383400a3cab128a7124a40289e024ac238ab23401934a30389d0345623c04928a7124a20289c024a5238a4234a3138a213402834 13 8191 6 63 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619418867c67c07c07c07824d64824423a53a03a03053002652602601a61a01a01621601601600c50c00c00c00c0006 0xba344b73548525c00a500195c591500285c2705000a387f234561380193423038028340083cd8034de45edd45dd4455b1452dc356d4355db34eb134d8f23d00a39da23500a317b159731510193dd9139019355a1310283dd7039028352a03100b5cbd05000b5cc915000c5ccf15ccd150c705cc30508525c0495ccc1500385cc20505945ccf15c04950c605cc1050c945ccd25ccc2500195cc505cc0050c9349b63412745cc715c03950c605cc5050bd35cc325cc2250c115cc01500285c 12 4095 5 31 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x300c02c2b0016 0x93ce2134db45eb345dde35add359d5356b3351d5346dc3458724d00a49e324500a410194de114901945601410284de004902845350413e0392f031 10 1023 5 31 11 2047 20 1048575
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_7 (Nat.sub p 224)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xe048bc44d380a4f00490169faf17b5e2eebb56d769dae8d75c9cec034d707202d2ef1a75e349bc4bd78976f12e5e252cf2b97857b312e66250bc2a57854725a4de150c52b98a17314285e05ec04b98094300ae60150bc0a578146f5a75e0500168f72d72e4284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b46d368d66d1a55a38ab469364ea6c9ccd938a7249364da891c51234a2271444d26c1d4d8399b0713849270144e0249b06c02d0e5da4cc0509768a0293e49aeca138926a3249380523c4b5e896b51c54225ab459388b07112d4a252f00a3f7d8bcfb16a0d2e41950830a0fb15a041c3ec527f6a0fa959f51f00a37758b2eb145d4a73a9467526aea4d1d40c8094b6b8b2d7145aca737a4c6f080d6519b51a3592d6b0320250da49a2fa5a66488cc1217caf3193463030be5697cab2f9525f032024ed39292715e5b2689c56964a82715655268aa4b1540c271524e26aa4509389a281344e25a9c0640499a5a344b2709013920232402e010968013900232003540068800b9041a2001d0108663178c6291895a310bc720d0e4161885a310ac6c0d0c4291883533094620d0c4170083b1f8bc3f148b49a0f9521f0bc3e1689d2e13950270a03e1588c1a1182c230383e1487c17101341f03a020cc09290124a022b404508082f0c034020b42c500082b0904c12088240d008290104e0f06804128341801046090b812150241a010420206a065080c9d0184a03064040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 228 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 228 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_7
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff
def s_30 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_30 : Nat := 0x17005700370077
def ep_30 : Nat := 0x20002000000040000000400000000000000000000600020004000000120002003200220014005400040044
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100150013007700
def ep_31 : Nat := 0x200620000000400000064000000000000000000000004000200000011001000130022001100150010004400
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_13
  · exact lb_19
  · exact lb_3
  · exact lb_1
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xece730f885bc2d81eb07581a42d20670b3819c0ce06313103880c016002f05780bc05e02d09641b205902c816409a629900d0001 0x2f45e2e4520295e2c1520294d1f14a02946029450393a029360292e1a1222b05e2a05a26056220520284e0284d0083e0383a03836008322102e0182a01826080220281e1f01d160540603402824050340282404034018140d0440303401814018480083c1803402950161401404c130440083c12034029380083c0f034018400d0300b05c0a0540083c090340083c0194e061420513a019360092e029220404a028460283e030320082e0182201a5e1d2521c24a01a4600a3e00a321b15a029560294e1a1420093e009320292d0192a01926019251905e1705a15056110521004e0e04a0c046080420083e0383d0083c0383a038360703502034008320182e0282d0181e0181ddf34fd634bbb3479a3439624f00a4b9124700a438823f00a3b7c23700a330194f7414b019476a1430193f5e13b019374d1330092f0492b01927009230284f4704b028473f0430283f3003b028371e0330082f0382b02827008230281f0181b01817010130001f 13 8191 6 63 11 2047 20 1048575
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83e87b1741e81d0352e81d0190b01600b096010e2003c2780d11a0340680d01a01cc380700e008a10020002 0x28440a51331348c0523048020f3a034e40b018249c0702b5c020f36034020f2001ccc12828460a0fa0032f917bd452f056829560a538294d0a515f142ec17b805adc15b50520a1182845020f8383d020f0383a0e0db4035c80d00832c40b8182a06098e0220a079f01d0a112d1349c0502b50a49700a500657281509c140083c940d2402c06092301c804d00814 11 2047 5 31 11 2047 18 262143
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xddad82d80d80d42d40d21d20d20d20c85c42c40bc4bc0b82b8085a8408407a57a07a047a46044140238438038034201a 0xd09680e56039380e4d039167a42098e80e36ca57b115ac255b0152035180d45014f8253a094d80532034ba792d030a4e02105076f819050547011a44d2c924014f2d934b2540053cae4d2b12caa0601414014f2812c0353a9142a04e80d36a04d005240397aea52039367a4a039180e45b857ad15ab055aa152035380d4d014f8253d014f0253a094da9935a24d00532034ba792d050767019050544011018e26234964e00d34460e0155e05574155580549e14a055181d3a054d8152e36488145605156504e7012a484654108043e070e81c36010ca402e030a80c262e088141e800753840010f2081c821281446050f96832820d0041405576015a05558155505539614205178145d8c139a84a8a1191042010f81c3d010f01c3a070da2035860d00432840b80c2a0309888220507a001d 12 4095 5 31 10 1023 18 262143
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41e21afaac1aa1a81a61a229a49a063c62060160060060054654050250019c1801421401400a50a00a0005000000000 0x7f35000a4c8745e8645a824568045200b4e00b4d00a5a7e2567d24e00a4d7d23e00a3900a3200a310194d0494901945049410092d019250284d03849028450384103829008210194401a445613801c580093c6d12c0194e6d1426913a019367b4597a45101a5e01a5d01a556c2526824a01a4601956019557914e6214a781465a1420093e0493d0093c0493a049367713576134009320192e6c12d0281d7501902815170110194401c507024c00a40591400284c6f0406d23400924734597245101a5d6c25a01a5601a5501a4e5d24204a3a01a360195e0195d7114e6014a6e146541420093e0493a04936009320192e6c12d018291d0210281d6b0190281511011691345612400a48672445614866048028440093c641345912c6301802814 12 4095 5 31 11 2047 20 1048575
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023c08f02285669198066018c3496924049011834504ada2b00ac02b00a032800a00231488108682000800200080020003140c0000c000 0x2323c039289e1249d0289c024b345db145ab8456b5455b435eb335db234eb134d8a23db023a00a3900a38af236ae235ad23400a317a159721510193daa13aa9139a8138a61360193501934541313d0492e0410283da103aa00399f0389b0360283502834220318525c0285c9805000c5e00c5d8734d99349973458a34100a5a00a599225600a519224600a458923e00a320194d0494901945049410092d019250284d03849028450384103829008217f234941380193400b5c00c5e00c5d9535d8f35982355933519225e00a5d9224e00a4900a4200a4100a3a7e2360195d04959019550495104929009210285d0385902855038510082d028258525c0195c8e1507f2348c138019348b03802834852449035e8f35a8d3568a35200b4e00b4d8925e00a5200a4a00a497d24600a417d23600a350193d04939019350493104929009210283d0383902835038310082d028258525c0195c841500285c830507f2348103802834 14 16383 6 63 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204101f847e03e01f00e847403a01b08d806813401904a0a3c51e00f007803c01428a005002800a285002801400a00014000000 0xbd34eb9342d445eb245dd535eb435dd534ed4349b8342b5341d325ed225dd125c00a5982255d025200a5100a50ce15e0195d0195c6215901955cb152ca151c8150c405e0285d0285c3805902855bf052be051bc050ba35cb9050b735cb615000b5400b447f234ac13804934a50380383400a3cab128a7124a40289e024ac238ab23401934a30389d0345623c04928a7124a20289c024a5238a4234a3138a213402834 13 8191 6 63 11 2047 20 1048575
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619418867c67c07c07c07824d64824423a53a03a03053002652602601a61a01a01621601601600c50c00c00c00c0006 0xba344b73548525c00a500195c591500285c2705000a387f234561380193423038028340083cd8034de45edd45dd4455b1452dc356d4355db34eb134d8f23d00a39da23500a317b159731510193dd9139019355a1310283dd7039028352a03100b5cbd05000b5cc915000c5ccf15ccd150c705cc30508525c0495ccc1500385cc20505945ccf15c04950c605cc1050c945ccd25ccc2500195cc505cc0050c9349b63412745cc715c03950c605cc5050bd35cc325cc2250c115cc01500285c 12 4095 5 31 11 2047 20 1048575
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x300c02c2b0016 0x93ce2134db45eb345dde35add359d5356b3351d5346dc3458724d00a49e324500a410194de114901945601410284de004902845350413e0392f031 10 1023 5 31 11 2047 20 1048575
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_7 (Nat.sub p 224)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0xe048bc44d380a4f00490169faf17b5e2eebb56d769dae8d75c9cec034d707202d2ef1a75e349bc4bd78976f12e5e252cf2b97857b312e66250bc2a57854725a4de150c52b98a17314285e05ec04b98094300ae60150bc0a578146f5a75e0500168f72d72e4284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b46d368d66d1a55a38ab469364ea6c9ccd938a7249364da891c51234a2271444d26c1d4d8399b0713849270144e0249b06c02d0e5da4cc0509768a0293e49aeca138926a3249380523c4b5e896b51c54225ab459388b07112d4a252f00a3f7d8bcfb16a0d2e41950830a0fb15a041c3ec527f6a0fa959f51f00a37758b2eb145d4a73a9467526aea4d1d40c8094b6b8b2d7145aca737a4c6f080d6519b51a3592d6b0320250da49a2fa5a66488cc1217caf3193463030be5697cab2f9525f032024ed39292715e5b2689c56964a82715655268aa4b1540c271524e26aa4509389a281344e25a9c0640499a5a344b2709013920232402e010968013900232003540068800b9041a2001d0108663178c6291895a310bc720d0e4161885a310ac6c0d0c4291883533094620d0c4170083b1f8bc3f148b49a0f9521f0bc3e1689d2e13950270a03e1588c1a1182c230383e1487c17101341f03a020cc09290124a022b404508082f0c034020b42c500082b0904c12088240d008290104e0f06804128341801046090b812150241a010420206a065080c9d0184a03064040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 228 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 228 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 228 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_7
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x155700007777
def ep_32 : Nat := 0x622000000000000000000000004200000000000004020000000000001002000022220000155400004444
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22), (m_13, s_13, 5, g_13), (m_11, s_11, 5, g_11), (m_1, s_1, 4, g_1)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_13
  · exact lb_11
  · exact lb_1
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28e063808c0a2c18b022c0861614185021407f19f425b896c05b016c05b016c05615580560140650013c14f013424b08b5e01b0001 0x1b4414244132340195001b4802a381b2340c15c02a381823404134008381703402a4c1424a132460083d008350081d008150c244029281e45a1d4561c35e1a35a193561635201b4e01b4d03a3d03a3a02a3902a381523603a351223402a311115e019520194a01949021460194102136019350192a039260083d0083900835008310082d008250081d008150d25c02a500c15c0b05c0085001b4402a380923404134008380803401b50043500295000a4c029280f45e0e45a0a456074520635a0535601b4e01b4d03a4d02a4903a4502a410195a031560214e0194d0213e0193901932019310292e019220084d0084900845008410082d008250081d008159c34f9334b7a347533434e24f02a4b4824702a433923f02a3b2a23702a332514f0194b1f147019431013f0193b01137019330292f0192b03927019230084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081d0081b0081700815008130001f 14 16383 6 63 11 2047 20 1048575
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701dc07701dc07701c857201c806c19b006b05ac069099c2497924049012404414a1c28009c126048842008020 0x1b1220192803478f0d29d9a30082d0104a02074040ac745a8c8ad14d7a19ad423567e6a40ad3815a6be25e054a40a9281524ab24605482ac8d8151a8393d07274064e40c9c3d1360726ae84d00c988292d0724a020f4041c8083501062020b404128081d0102ad8971a8ae01950680b80214015a22d23403270c84d0041c31034056a0b4d400ca800a4c03250e1179ba2d33456608a4bcd6971ab02b4e0569a0a969612b2b24e0549aac8f8151c82a32054620e5340ca48394503282064a40c908084d010920211404208082d0104a02074040aa825c054a030571382e00850038bc0717479a6a93494c68a58d041d2682a490748a0a9040cad01959402ac0654500a3019452227c064c81497019220109a021240422808410105a02094040e80815082680ad70041e808350103a0205405ae02950038bc0717521ae9a359146aa8cd45112f03a5d424b80a9641d2a83a52054a20a94100af0195d4029c065240ca101941032740c4d80c9503926010ba02164042a808510105a02094040e80815 14 16383 6 63 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x841e1008402100840210083060c083020817a215a4560158056014453570d403404c823104b440d802c20908201080018205041400500005 0x174972e12600a3cc42518449300145f024ac02958052e9a6dc34ab668d68d16c89558126ae0555409ba22ef245af08add9157a9af7435de669dc8d35f91ef123a054720a8e3811b6f235d84680a8c4b09eea13a03272064e3389b66135c6268064c4041e8083a01072020e2f01b00835a8068020c40416808250103a02055b12e5115c032a140170042802c5e058bae0d3691a4cf3457e6820a968152ccb256054a32c9181522be23e054640e5340ca48394503282064a40c908084d010920211404208082d0104a02074040aad234016b8065400e2e0084d0108a02074040a82c5e058bb34d7619acb3355986a32c978152ecb24e054920a908152082a3a5846d285781caec915c032b20e5541ca901951032a00a4b41c928085d010b20215404288082d0104a02074040a82b44782880a941d89a02b4803271104d1b12e2d23403271044d0041c40034 14 16383 6 63 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05e06f016845d62e01508a8050128013049804421d14b8c5c02e0170088c4401828c006001860c006003000060000000000000 0x7e04c8014e7f1427d04e7c0429145e7345d9235e7535d9234e9134978342763419025e8f25d8e25c02a59332558d25202a5102a504623d2e2358a15e8915d8815c019590a1558615201951019501d13d051358105e0085d7b05c00859008550085200851008500084d008450083d008350082d008250081d008157935c6d234641345b0347735c5a03400b545d03400b446e234651345c0342d234039386913400838620346e24c02a3c6b1286812400828610246e34a6d3460082d008250081d0081503a386b2340413400838600346524c01a3c6912868124008285f0246534a643460082d008250081d00815 13 8191 6 63 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d42a1a9e19c19c090690084684084049e4614413a53a03242852802801e51e01641600c50c00c00c00c0025001000 0x9e24c02a409645e7445d9b35a9a359923567435192346983453824d02a499f24502a410f14d019499d145019410085d008550084d0084900845008410082d008250081d0081579344773543625c02a500c15c019509905c0085002a382d234019380413400838970349b45e9a45d914557245298356913559634e7234d4724d2f2454323d02a399523502a311e14d061451a13d0193994135019310084d008450083d0083900835008310082d008250081d0081500b5c00b5c02c5c8c15c871508505c008500084d008450081d008153625c8b15c039508405c0085001c5c8c15c8b1508305c008500084d008450081d008158725c03a500c15c8205c0085000c5c8515c841508305c820507e04c 12 4095 5 31 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xa05300740 4 15 2 3 9 511 18 262143
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_5 (Nat.sub p 160)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x5014c9d48b3c93274a280b4f948bd29176642e4a3569706928d3a511aca13501696f6d39eda4bda5e7b4baf6971ed294595c8b2a0f6579ecaebd95c874b8f654a08ae41150820b904141ec2f3e14e7c284fc131f0273e0427b0b802d1de5ae2a456776b8a915551af2a35d5469ca8d35511d2a2365446adad29b5a32a2346b468a84e9a094341245426ca84d591a53234654268be4a17c922f8285f048a80d955a6aab4a5568caad1554952a92655054ac05154132a034016869ed2540ae2805c4f68a0293d25aea4b514949c9257924ae00a473a8b475158e9af221343a6b474d59009a200343a6a474978e89b1db4a3b68c744d0051f95c5e2b8b468970d0ae1a05c2b8ac624d0c41a15c522b6b456d58b5a815a562b47c028dc99a493a5c270b84cd1404a79035d206a240978812e1014e0128e23168462b08b5e1b46822d6845ab0ba341706822d48451b09a4a1348c228d044af0093f028bc051682d2e0595c0b0b805158211a04034028a404d6809ab02350022ac044f8049b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 161 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 161 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 161 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := nj_32_5
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff0000
def s_33 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_33 : Nat := 0x1117000013370000
def ep_33 : Nat := 0x220000000000000000000000006000000240000000600000204000011120000133200001114000010040000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0), (m_23, s_23, 5, g_23), (m_4, s_4, 4, g_4)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_10
  · exact lb_12
  · exact lb_14
  · exact lb_9
  · exact lb_0
  · exact lb_23
  · exact lb_4
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0441e8800f471e80359e6b00ba717012d825a04b2096012b825604ac015021fe92b522da40360001 0xb8b24c5115af0ad7456aa4b520da506d1854ac2a552d2706928348c5a42151f128f45272c1311c96d04a4724a8121242d02158109c58420416820a4104a082115af12d48569a1b4a0da306d1494bc5a5a2d2b12948349c2a4d0d1f068f45272b1311c96c84a4724a41212c2d02158109c18420416820a4104a08212e2c9314474bc3a5d1d2a9294834941a461d1f288c872ac39552ca706528328c5942809f0a4e8526c81321c97124b490b40856042716108103a0819040a8204474bc4a521d2686928348c1a451d1f248c892bc595a2cab12548329c394d709f0a4e8526c41320c97064b4b0b40856042706108103a0819040a82044746839341d1a064d054682924151a06490d0300814342c021501078683024ae14550d030081461ad0ad58569cb342512d0e958749c92421d1e8a8e8546c2a35151a1257902b4715624a9185383294194620a10a4f8727a292e14969e16810ac084e3c21020e410620829041082074f0340819340c02058102a0814040886d3c96961b4725a18a93c94962a4725218a8fc34761a372d198e53c9296394724a18e4fc327619372c998e4bc525629273c918211c108c08452c1f960f8307618372c19960c8d05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e5a4b15239290c347e1a3b0d1b868cc729e594b1ca39250c327e193b0c9b864cc725e292b14939e48c909e584b2c251611cb08c4843041f820f8107a682f14158a09cd046681f1c0d8e05cd0261b4f2da586d1c96862a4f99258a91c94862a3f0d1d868de2466394f78a58e51c9286393f0c9d864dda266392f14958a49c6246084f042588128108e08460421820fc107c083b041b820cc2064082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_33 : Nat → Nat × Nat := unpackForestF 0x51290c9724a4319c13e0a96e4f8299935a26844968921115a22ac4538aaa11420a461128219001f 5 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 21 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 21 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 21 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 21 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x13377777
def ep_34 : Nat := 0x64400000000000240000000000000204000000000000133222220000000010044444
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_19, s_19, 5, g_19), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_19
  · exact lb_17
  · exact lb_3
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xad029c6a702981a40a19e8602180860218081160408101f057a0979c5e017025c017005c017005715581550544451013c24d08b6001b0001 0x1b5402a381f23404134008381e03401c5000b5c0293801c5e01c5d2035d17359083551d3511c34d1b34503a5d02a5903a5502a511a15e0195d1a14e0194901942019410193a031360292e019220085d0085900855008510082d008250081d008151625c02a500a15c1505c0085002a38132340413400838120340a244029481835e1735a143561135201b4e01b4d03a3d02a3903a3502a311015e019520194a01949021460194102136019350292e019220083d0083900835008310082d008250081d0081502a480e2440b25c02a500a15c0905c008500413402a4c0082d008250081d00815043500293000a4c029400d45e0c45a084560745201b4e01b4d0624e03a4d0524c02a4903a4503a4202a4102a400195a031560214e0194d0213e0193901932019310192a039260084d0084900845008410082d008250081d008159e34f9334b7a347533434a24f02a4b4224702a433823f02a3b2a23702a332114f0194b19147019430f13f0193b01137019330292f0192b03927019230084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081d0081b0081700815008130001f 14 16383 6 63 11 2047 20 1048575
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x88020c583020c07e15f0260718005e097805e017805e016455805600560950253053c42f80b422b08a812904a012800a0022180220000000 0x684b8fc5700ca83e05c010a0bc8d00c9c3c13401070ec0d1a12201948826bd00d69e9ab3a3520569c0ad35c92f02a52054940a925692302a415a46c0a8d41c9e819390726a064c40c94819210107a020e4041a808310105a02094040e8081503290dc511a12e3315c032a0c817004282f2345e6a0064c005260194003698020f4041a8081d0102ad9179aa2d31456608a40ad3815a682a5a5c4acb49381526ad23e054720a8c81518ac14e0729aac5300ca48394507284065040ca00292d0724a0213404248084501082020b404128081d0102a07151212a23244032a006d7050ae02b5c4847a8c8d40426808450103a020540e2f01c5d526baa0d5469a6a73494c68a44d041d2683a4a054920a921292303a45444880a9040cad01959342ac06544d0a3019452027c064c80c95039260109a021240422808410105a02094040e80815 14 16383 6 63 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x841e1008402100840210083060c083020817a215a4540948251054014f053c04f0124627889c027009c02118840200478200780000000000 0x174972e12600a3cc42518449300145f024ac02958052e9a6dc34ab668d68d16c89558126ae0555409ba22ef245af08add9157a9af7435de669dc8d35d11ef123a054720a8e3811b6f235d84680a8c4889eea13a03272064e3389b66135c6268064c4041e8083a01072020e2f01b00835a8068020c40416808250103a02054162a4d154054a13051015ae3425c036993493661228083d0106a02074040a82c5e058bb48d7689aab634da06933cd15d1a082a5a054b30c9581528c32460548ae48f815190394d07294065240ca44e1460728b2c5100ca08292d0724a0213404248084501082020b404128081d0102a0ad51791a0193890268020e2381a02c50016b8064e0162f02c5d926bb00d6589aac63518a69b10d16192f02a5d8649c0a924152102a4105474b88d81cae81959072aa065440c9481921010ba02164042a808510105a02094040e80815 14 16383 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05e06f016845d62e01604b0050228012089004411d14b8c5c02e0170088c4401828c006001860c006003000060000000000000 0x7e04c8014e7f1427d04e7c0429145e7345d9235e7535d9234e9134978342763419025e8f25d8e25c02a59312558d25202a5102a505124d442458a15e8915d8815c01959081558615201951019502814d1b1458105e0085d7b05c00859008550085200851008500084d008450083d008350082d008250081d008157935c5b0347735c6d234641345a03400b546e234651345d03400b445c0342f234039386913400838620346e25c02a3c6b1286812400828610246e34d6d3450082d008250081d0081503a386b2340413400838600346525c01a3c6912868124008285f0246534d643450082d008250081d00815 13 8191 6 63 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1e9e19c19c09069008468408028007c249a4614413a53a03242852802801e51e01641600c50c00c00c00c0025001000 0x9845e7445d9d35a9c3599235674351923469a3455225d452553624d02a49a024502a412915d1c1550d14d019499f145019410085d008550084d0084900845008410082d008250081d0081579344773543425c02a500a15c019509b05c0085002a382f234019380413400838990349713c019309523c02a309d45e9c45d91455724529a356913559834e7234d4023d02a399623502a311713d0193994135019310084d008450083d0083900835008310082d008250081d0081500b5c00b5c02c5c8c15c871508505c008500084d008450081d008153425c8b15c039508405c0085001c5c8c15c8b1508305c008500084d008450081d008158725c03a500a15c8205c0085000c5c8515c841508305c820507e04c 12 4095 5 31 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_5 (Nat.sub p 160)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x4fa459f28a02d3e522f4a45d9b0b928d5a641a4a34e97279288d6551e4a13501696f6d39eda4bda5e7b4baf6971ed294595c8b2a0f6579ecaebd95c874b8f654a08ae41150820b904141ec2f3e14e7c284fc131f0273e0427b0b802d1de5ae2a456776b8a915551af2a35d5469ca8d35511d2a2365446adad35b5a2aa2346b468a84e9a094341245426ca84d591a6b234554268be4a17c922f8285f048a80d955a6aab4a5568caad1554952a92655054ac05154132a0340168696d752daaa5b494b68a965193126a62454b2880293d0daea39344706886d450da6a1b454349c0291ce5af1cb5a3e2b87c170e5ab1d9343b06872d48e52f00a3f3728857178ae2d1925c322b864170ae2b15c522f6a056958ad1f1594e2b298028dc89ae913552269244d14892311a3d2346a4491004a78d35d1e4683c0d069a88d34d1a68a3453804a38835e106b42a970542e0835612468240d041a90815e0127e1c9100a2f0145a094b812570242e01456028a404938092602350022ac044f8049b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 161 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 161 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 161 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := nj_34_5
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1117155700000000
def ep_35 : Nat := 0x440000000000006004200000000000604020000000011121002000000001114155400000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_15, s_15, 5, g_15), (m_2, s_2, 4, g_2), (m_23, s_23, 5, g_23), (m_4, s_4, 4, g_4)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_16
  · exact lb_18
  · exact lb_20
  · exact lb_15
  · exact lb_2
  · exact lb_23
  · exact lb_4
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0449c8900f479e80361c6c00ba797012d825a04b2096012c005608aa095011fe92b522da40360001 0x56ba4b5a15ab0ad54369c1b42152f0a974349c5a4a2d2306908547c4a3d149cb04c4725b41291c929848410bc48522c2502118105a0829041282084b8bc1c5225ad0ad58369c1b4d15a286d08b4bc4a5a252b16948348c2a450d1f068f45272b1311c96c84a4724a5121042f16148309408460416820a4104a08211d2e9296874ac3a550d2706908747ca2321caf0e574329c594a2ca30650a027c293a149b184c8725c492d042f12148b0940846040e82064102a08112e2f0714894b43a560d2706934748a1a421d1f248c8b2bc495a24ab16548328c3945709f0a4e8526c51320c97064b410bc58520c2502118103a0819040a82044746839341d1a064d054682924151a06490109868400ca61c510d0300814340c02050d090084415af30d4966942b461d2f2894924943a461d1e8a8e8546c2a35151a2057892b4495630a906538a29441460ca10a4f8727a292e149682178f0a4784a0423020e410620829041082074f0340819340c02058102a0814040892d3c36964b470da18a93c94962a472521868fcb4762a370d198e53c9296394724a1864fcb27639370c998e4bc525629273c918213c109c084d0c1f960ecb07458372c1b060ccd05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e4a4b15239690c347e1a3b0d1b868cc729e494b1ca39650c327e193b0c9b864cc725e292b14939e48cb09e584e24259211cb0865842041b820d8106a682f14158a09cd046681f1c0d8e05cd0265b4f0da592d1c36862a4f25258a91e64861a3f891d8a8dc3466394f24a58e51de286193f689d8e4dc3266392f14958a49c6246084f04270212c108e08431021020fc1076103a041b820d81066082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_35 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 21 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 21 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 21 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 21 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x6666666666666666
def s_36 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_36 : Nat := 0x6044602266666
def ep_36 : Nat := 0x220622000000440000064400006004200240000000604020204000000000000000000000000000000000000
theorem epk_36 : ep_36 = edgePack 0x6666666666666666 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_36 : ∀ b ∈ bds_36, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x861614185021406f59bc06f01bc06b11a816a01a806905a4068059c14d692c24b012c04b011c44701142450114045010444100a5801a0001 0x1a5c00a54009281f1241102400a3401a5e00a5a00a5601a522224e2124a202461e24201a3e01a3d1d13d1c1350712d009291b125009210183a018390f036018310f0260182500c5801c501714c009401102400a30112400093c01b5e00b5a00b5601b521934e1834a163461534201a3e01a3d1413d0093903135009311312d121250185e018520184a100460f03e0183d0f02e01829018220182101b5c00b5400c5801c500b24c0a24001a5c00a5400b5801b50053480434000a5e00a5a00a5900a5800a5600a5201a5101a500d24e0c24a09246082420723e0623a03236022320192e0092d0082e0082d0081e01819008120081101b4f00b4b00b4701b4301a4f00a4b00a4701a438423f7d23b762374a2330094f0094b00947009434613f0093b41137009333a12f0092b30127009230184f0084b00847018432a03f0183b23037018331a02f0182b0e027018230081f0181b01017008130001f 14 16383 6 63 11 2047 20 1048575
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00e00d65d60ab6aa0aa0aa0a24a01a009e19c19c069a6806806616606603b63a038138038036134101a000000000000 0x34b802951a092018287a04802978052d00a56014a500939f9253e24678484028f8051e8093a01272c84d80498b21260124a740f4981a8702d03052ec0940c1080c58038a0dc1300c203412468480024f005af00b5a016ac02d49c9a73834a6c68cd4d08051f00a3d012b40255804a5331466427c024f59097009290124402485881e818390606a060c4e016920250168806d7805ad00b56036a406d380da69923d5e472b88d4f118ad14d5828a344f4049cab13501262061280c24a404603082900d80c1a9102401680029300e2f00c5a018ac071480da701b4d5249a84924b122a82414e29a0252448a2809414c27a944d40c2f018524809c06135201f0183903064060c40c1510026 12 4095 5 31 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20e90318d8c0c6063031818c0c605d1ad856c0b605a06d01680b20d31a9814c0650b201900c8038b1c00d826813400068000000 0x2f91a60344bc2b9745500496560189c02964d100d2e58254ae251584908812521449e029488d2791a54344a62b9445500c96500189c0299cd3721a574346e468bb4d100d2f6b25d034b802968052b69255014a80694b41276724dcc47d908f5e096e112a01252024a2e0935b125b424802484f016d502a03052060a268134c025960480608405af00b5a016ac02d4805a700b4d7247b248e6411abc231012940252618a3009418626c024d56826a60451a07a060e6381a818316824802930062f00c5a018ac0314805a700b4d8a49afc925b122c4241012b40255a18a70094d8627c024e404990093101254cc49a1026818491208a06105601ea5035 13 8191 6 63 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb608f48a28628227e27e07e04d94c04a14a048148048048048034a321266241186180142140140102100100046002000 0x8334e8234d793456434201a5e00a5a00a5601a5281246792458023e6423d3f12d009297f125009212102d018297e0250182101b5c7124000b5c7024000a4c6523c00a4c6523c01c5e00c5a7c45900c5800c5601c527b45101c507934e6634d7a24e6824d7a23e7923974232722316d2307814d0094936145009417704d0184916045018417524c7324c71349703416c24d6a2456f23e6e23d6312a601265902a540265f1246c34400a54621285e1240182853024520246a34401a5c009285d12458028510246534400a446534400a34633446225c00a543412457028500245f14c4f014 12 4095 5 31 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x801000ca16128238c03800 0x1b5e00b5a00b5601b528034e6734d8324a822497a246672417a236812353913d0093986135009311903d018398503501831752347324400c5801c50652306534401a5c00a5400928341240182811024 11 2047 5 31 11 2047 20 1048575
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_4 (Nat.sub p 128)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x10a4d6141a80a3f7e69cfcd35f9233f23e7e24afc094051dbbc59778a2ee8f9dd1cbb94d7709a028ddd52625b467349896d15b9a4b73416e47cdc8f52da2363444b4bad4d112d2aa5a4e4b49a968f995a225a3d62688c49712c952eb445f468ba57174aa259264b24a9649159a22b25456250ac4912c15273444e2b8a48d138aa270184f4689c0512c13258254b048028cd1d1ca3a354706a024fd0926a12414227c84134049b9da4e3b49476918f4121da423b04a024bcc5a718b4a3709862d18c5a11a2403128c624b8c41e809272b472568d4aca6959452b26a020fc9126922412429a484f4909a9203e0106e369386d250da461f248369086c9e8d9351b24a020bc3da707b4a172981ed183da10793d0f25a1e4944520078460f05c0209c09270124a0a498149000923012420247c048e811a4023400246c048c8040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 135 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 135 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 135 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 135 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 135 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_4
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def g_37 : Nat := 0x1117155713377777
def ep_37 : Nat := 0x220622000000440000064400006004200240000000604020204000011121002133222221114155410044444
theorem epk_37 : ep_37 = edgePack fullMask g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 8, g_29), (m_31, s_31, 8, g_31), (m_35, s_35, 8, g_35), (m_33, s_33, 8, g_33), (m_34, s_34, 8, g_34), (m_32, s_32, 8, g_32), (m_36, s_36, 8, g_36), (m_25, s_25, 6, g_25), (m_27, s_27, 6, g_27), (m_26, s_26, 6, g_26), (m_6, s_6, 5, g_6), (m_28, s_28, 6, g_28), (m_24, s_24, 6, g_24), (m_30, s_30, 6, g_30), (m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_29
  · exact lb_31
  · exact lb_35
  · exact lb_33
  · exact lb_34
  · exact lb_32
  · exact lb_36
  · exact lb_25
  · exact lb_27
  · exact lb_26
  · exact lb_6
  · exact lb_28
  · exact lb_24
  · exact lb_30
  · exact lb_7
  · exact lb_8
theorem sub_37 : ∀ b ∈ bds_37, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x908bf1439e1030be9ed75bf0e7681bee035dc064ae2c22e56cafaae564f5ce970f52d8125a024777a855350942a10053d39a6ed74c1f79555d23bde3bd745bf78895d0a3de07b98005e00001 0x75bc0eb701d6d0f8de231ac563387c630f8be27174462d8ac5a158ae2b1584e2a87c530f6de2adb445b58ab6a156ce2ad986db287b630f6be26d7445ad8ab5a156ae2ad586daa86b540f6a606d3c0da701b4d0f4de029ac553380a630f4be0296c552b80a531149e0292c552380a431147e028ec6d1b80a330b2de0e5ac2cb3839630b2be0e56c2cab839530b29e0e52c2ca3839430b27e0e4ec2c9b839330125e0e4ac2c9380923090de0a1ac243382863090be0a16c242b828530909e0a12c2423828430907e0a0ec241b828330105e0a0ac2413808230703e0a06c240b828131dade235ac76b388d631d8de991b84635a546a1d8ce91198463186c62038be071780e2ea236f016d63ad9c05b188b5f016b684d5c05a988b4f0a69a02d2c05a4a03473e68a02d0c05a081a6f3c4dc069ac0d3381a63034c40696c0d2d01a59034ae4c9580d2981a510348e4c9180d2280a3f03476068dc05198596f072d61659c1cb18595f072b61655c1ca98594f0b29a0e52c1ca4859470b28a0e50c1ca08093f07276164dc04998192f032560649c0c918486f050d61219c14318485f050b61215c14298484f0909a0a12c1424848470908a0a10c14208083f05076120dc04198182f030560609c0c118381f050361205c140987d6f0fadc1f5b40e3787c6b0d8ce1b18c3e2b87c56138aa1edbc05b587b67016c61ed7c3dae80b5b016b21ed5c5daa80b53016a226d3c05a589b4701686069bc0d3581a6a034ce1e9980d3181a570f4ac069540d2789a4e034960691c0d2181a420147e068ec0d1b80a330b2de0e5ac2cb3839630b2be165741cad839590b2ae165541ca9839510b29e0e52c2ca3839430127e0e4ec2c9b809330325e064ac0c9381923090de0a1ac243382863090be12174142d82859090ae121541429828510909e0a12c2423828430107e0a0ec241b808330305e060ac0c13818230703e0a06c240b828130dade1b5b40eb586d670daca1b58c363386c660d8ca1b17c362f01c5b038b40715c0e2b01c53038a42adbc05b58ab67016c62ad7c05ad89b57016a62ad3c5da680b4b016922ad1c55a280b4301682069bc0d3681a6b034ce069940d3181a5f034b60695c0d2981a4f0349a0692c0d2481a470348a0690c0d2080a3f03476068dc05198596f072d60e5a42cb383963072c21657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc1c9d8593701266064bc0c958192703246121bc143584867050c61217c142d84857050a61213c24268284b050921211c24228284305082020fc141d8483701066060bc0c1581827030460e07c140d84817050261f5bc3eb687d6b0face275940eb187c6f0f8dc1f1b43e2f86c5e038b6071680e2b81c56038a6071483db780b6b0f6ce02d8c55af80b5b136ae02d4c3da787b4d0169602d243da38bb450168602d040d3781a6d034d6069a80d3387a66034ca0698c0d2f8aa5e034b60695c0d2981a520349e069340d2581a4a034920691c3d2301a450d4880690c0d2080a3f03476068dc05198596f072d60e5a42cb383963072c21657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc1c9d8593701266064bc0c958192703246121bc143584867050c61217c142d84857050a61213c24268284b0f0940a1241424048470f08c1211424220284305082020fc141d8483701066060bc0c1581827030460e07c140d84817050261f1b8063500c66018c4231780e2d01c56038a42adb805b100b5a136ac02d3405a480b4501682069a855330aa5e034a4069340d2481a4503482165341ca485945072821213414248484505082039f8073e8ad7e13afa275f05ebd0ad7917af01b5d836ba86d741dae42b5c4cab807d6e15ad41b5983eb109c7d118f21b1d4463881c5e038ba2adf805be8ab6e016d202d8805b080b5d016b202d5405a880b4a1368c069f40d3c81a75034e2069a855330aa5e034ba2a9380d2481a4203482165f41cbc85975072e2165741cac85955072a2121f4143c84875050e212174142c84855050a2279f8573d09e7615ce4075b80eb68ac7e158f42b1d8563900c6e018da031b0062f01c5a018ac0314855bf00b72016d402da405b409b66016ca26d9005b080b5a136ac26d1805a281a7a154ec269b80d3689a5e034b2069480d2881a4d0149202914052080a3d0346a165b41cb485965072c2165341ca485945072820e4e404988486d050d21219414308484d050921211414208083d0906a275bc56b589d6715ac62b1bc3e370bc6b178d42f19c66330ac630f8c40317c062f01c5b038b40315c062b00c53018a402dbc55b700b6b016ce02d8c05b100b5f016b602d6805ab89b56016a602d1c4da300b45034de069ac0d3381a63034be0696c052b81a530349e06934052580a490148e02914052180a410147e028f4051d80a370346a028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d072960e5242ca385945072860e504049f8093b07272024dc0499809310325e064ac0c9381923090de0a1ac243382863090be0a16c242b828530909e121341425828490908e121141421828410107e020f4041d808370906a020cc0c178182b0304e0608c1c0f8281b0902e0a04c4f3f0ae7a0dcec2b9c846bd09d7603adc075b4563f08c7a158ec1b1c84e3708c6d1f8d803178062e8ab7e016e402db405b480b65016c202d6805ac88b56016a222d1805a281a7a154ec229b80d3688a5e034b2069480d2881a4d03492029140d208596d072d2165941cb08594d07292165141ca08486d050d21219414308484d0509212114142081d6f03adc075b44e3787c6e158d6231a44e338ac631b8c42b184363009c5f0f8bc2b16c562c89c57158a61f148562889b6f156dc2adac45b489b67156c636d8845b089b5f156b626d5c55a981b4f0369c06d346d3780a6b194ce0298c552f80a5b154ae0294c552780a4b1348e0290c551f80a3b1346e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78394b0b28e0e50c2c9f8393b0b26e0e4cc04978392b0b24e0248c24378286b090ce0a18c242f8285b090ae0a14c24278284b0908e0a10c241f8283b0906e0a0cc04178282b0904e0208c1c0f8281b0902e0a04c4eb789d6e13ad62759c4eb18ad62118de231ac463388c63038be071780e2e88b6f116d622da845b38ab66116c606d7c05af00b5d016b806d3c0da701b4d154de029ac553380a63134be0296c4d2b80a531149e0292c452380a431147e028ec451b80a330b2de0e5ac2cb3839630b2be0e56c2cab839530b29e0e52c2ca3839430b27e0e4ec2c9b839330125e0e4ac2c9380923090de0a1ac243382863090be0a16c242b828530909e0a12c2423828430907e0a0ec241b828330105e0a0ac2413808230703e0a06c240b8281313ade715b856b59b56a13ace1b59856b19a562138de2b1ac4e338ac63038be071780e2e8ab6f016d660d9c05b19735f2c6ba02d6c05ac89b57066aa02d4c05a89534f0169626d1c05a181a6f034d6069a80d3394266034c60697c992f01a5d0349e4c9380d2581a4903486069080d2080a3f03476068dc05198596f072d61659c1cb18595f0b2ba0e56c1cac859570b2aa0e54c1ca88594f072961651c1ca18093f07276164dc04998192f032560649c0c918486f050d61219c14318485f090ba0a16c142c84857090aa0a14c14288484f050961211c14218083f05076120dc04198182f030560609c0c118381f050361205c140986e7e0dcfa415e87abc86d760dae21b59836b287c7e198f4331d83e3907c6e178da1f1b076350fc691d8d03b1985e328bc640f8c43f1843e3008c5e138b427158462900b6d016d202d9405b081b4e0169a069b40d3481a65034c202938052680a3e03472028c8051880a300b2da0e5a42cb2839610b29a0e5242ca283941090da0a1a42432828610909a0a1242422828410dac8028c036ba00a3020cfc3d9f4373a86e720daec1b5d436b706d6d0f8fc331e8663b07c72118dc271a84e3308c62118bc2f174462e0ac5a1f8b22b160562b0bc55158a8231487e2888c50016ba02d6405aa80b510369c02d340d2e81a59034aa06944052700a4d0147c068e4051900a3101460165741cac85955072a2165341ca4859450728212174142c84855050a212134142484845050821b9f85b3e86d7e18afa1b5b836b486d620dac21b1f85e3e8bc7c0d8f41b1e4363c06c760d8ea1b1d036390fc711f8e01f1b866350cc660f8c4231784e2d09c56118a41adf805be8bb7c016f202dd405b900b71016e006d3805a686a7e034fa369f00d3c81a75034e4069c40d3800a4e0149a028f80d1c80a3201462028c034bf0597d0b2f80e5e42cba86972072e20e5c02ca6839490b28a0e504343f0487d090f80a1e4243a86872050e20a1c02426828490908a0a1043e360ec68178c81f180051808c5c158b02b150462800a300dcfa1b9e8373b06e7518afc1b5f45ab706d6d0f8fc331e8663b07c72118dc271a84e3308c620d8bc1b174362e06c5a1f8b23f160362b0bc55178a81b148362886c50016ba02d6805ac80b580d6ac02d545daa00b510369c02d340d2e81a5a034b206960352b01a551b4a806944052700a4d0147c068e4051900a31014601657434ad03959072b01a5582caa85954072a2165341ca4859450728212174342d02859050b01a158242a84854050a212134142484845050821f5bc3eb707d6d0f8de1f1ac3e3387c630f8be1f1743e2d86c590f8ae271543e2986c51016de02dac05b380b63016ae1ed5805aa80b4f0169602d1c05a180a6f034d60699c0d3181a570f4ac069540d2781a4b0348e0690c051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8093b0126e024cc0c978192b0324e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8083b0106e020cc0c178182b0304e0608c1c0f8281b0902e0a04c66b78cd6b19ace3358c063780c6d018d60319c063280c63018be0316c062b80c53176ce2ed985db28cb5f116bc32d6c35ad0cb570d6ac32d4c45a900b4f0169c02d2c05a500b470168c02d0c05a101a6f034da029ac0d3381a65034c60697c0d2d81a57034a60293c052580a4701486028fc051e81a3b03472028dc051a80a3301462165bc1cb585967072c61657c1cad85957072a60253c04a58094701286164fc2c9e8393b192740e4e41c9c059371926c164d42c9a0393307262064bc0c958192703246121bc143584867050c61217c142d84857050a60213c04258084701086120fc241e8283b05072120dc241a8283305062060bc0c1581827030460e07c140d84817050262f5bc5eb70cd6d178de1b1b45e3588c69178ce1b1945e3188c61198be3316c662b8cc53016de2edb805b680b5f016b602d5c05a980b4f0169602d1c05a181a6f174dc069b40d2f81a5b014ae0694c0d2781a4b0348e0690c051f80a3b0146e028cc2cb78596d072d60e5a42cb385965072c60e5842caf8395b0b2ae0e54c2ca78394b0b28e0e50c049f8093b0126e024cc0c978192b0324e0648c24378486d050d60a1a4243384865050c60a184242f8285b090ae0a14c24278284b0908e0a10c041f8083b0106e020cc0c178182b0304e0608c1c0f8281b0902e0a04c3eb787d6b0face1f58c063780c6d018d60319c063280c63018be0316c062b80c530f6de1edb83db687b5f0d6bc1ed6c3dad07b57136ac1ed4c35a900b4f0169c02d2c05a500b470168c02d0c05a101a6f034da069ac0d3381a65014c60697c0d2d81a57034a60293c052580a4701486028fc051e81a3b03472028dc051a80a3301462165bc1cb585967072c61657c1cad85957072a60253c04a58094701286164fc2c9e8393b07272164dc2c9a8393307262064bc0c958192703246121bc143584867050c61217c142d84857050a60213c04258084701086120fc241e8283b0f0740a0e4141c048370f06c120d4241a0283305062060bc0c1581827030460e07c140d8481705026235bc46b588d6711ac6231bc363708c6b118d42319c663308c630d8c42317c462f08c5d016de02dac05b380b63016be02d6c05ab80b530168e22d1805a281a6f034d60699c0d3180a5f034b60695c0d2981a471148c06914051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d072960e5242ca385945072860e504049f8093b0126e024cc0c978192b0324e0648c24378286b090ce0a18c242f8285b090ae0a14c24278484d050960a124242384845050860a104041f8083b0106e020cc0c178182b0304e0608c1c0f8281b0902e0a04c4eb789d6b13ace2758c063780c6b018ce0318c062f80c5d018b60315c062a80c53136de1edb84db586b6a136ce1ad984db187b62136ae26d584daa80b4f0169c02d2c05a500b470168c02d0c05a101a6f034d60699c0d3181a5f034ba0296c0d2b81a55034a60293c052580a4701486028fc051e81a3b03472028dc051a80a3301462165bc1cb585967072c61657c1cad85957072a60253c04a58094701286164fc2c9e8393b07272164dc2c9a8393307262064bc0c958192703246121bc143584867050c61217c142d84857050a60213c04258084701086120fc241e8283b130740a0e4141c048371306c120d4241a0283305062060bc0c1581827030460e07c140d8481705026275bc3eb709d6b0dad42759c36b309d630fac4271bc4e3589c67138c62717c4e2f09c5d016de02dac05b380b63016be26d7805ae80b4f0169602d1c05a181a6f034d60699c0d3181a5f134bc069740d2781a4b0148e0690c051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8093b0126e024cc0c978192b0324e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8083b0106e020cc0c178182b0304e0608c1c0f8281b0902e0a04c46b788d6b11ace2358c063780c6b018ce0318c062f80c5d018b60315c062a80c53116de1adb845b588b6a116ce32d9845b186b62116be22d7845ae80b4f0169c02d2c05a500b470168c02d0c05a101a6f034d60699c0d3181a5f034ba0696c0d2b81a55014a60293c052580a4701486028fc051e81a3b03472028dc051a80a3301462165bc1cb585967072c61657c1cad85957072a60253c04a58094701286164fc2c9e8393b112740e4e41c9c059371126c164d42c9a0393307262064bc0c958192703246121bc143584867050c61217c142d84857050a60213c04258084701086120fc241e8283b05072120dc241a8283305062060bc0c1581827030460e07c140d8481705026455bc72b58d56714ac62f1bc4a370fc6b108d42f19c3a330fc630c8c42f17c2a2f0fc5b088b42f15c1a2b0fc53048a402dbc05b580b67016c602d7c05ad80b57016a602d3c0da700b4d034de069ac0d3381a63034be0696c0d2b81a530149e02938052680a3f0147c028ec0d1c80a3301464028c405180596f072d61659c1cb18595f072b61655c1ca98594f0b29a0e52c1ca4859470b28a0e50c1ca08093f01276024dc04998192f032560649c0c918486f050d61219c14318485f050b61215c14298484f0909a0a12c1424848470908a0a10c14208083f01076020dc04198182f030560609c0c118381f050361205c1409e745fc48b76d15e9229cd35f016b71cd5c05a9c034f01696e0d1c05a1b025f034b69c95c0d299d24f034964891c0d2180a3f03476048dc05198595f072b61655c1ca98594f072961651c1ca18093f07276164dc04998192f072561649c0c918485f050b61215c14298484f050961211c14218083f05076120dc04198182f050561209c0c118381f050361205c14098003f 19 524287 7 127 11 2047 19 524287
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4fdb3afe25e2fc91568e2810e3c602b3bcfeb729ecde0e5ac2031ff161f40bbf015e33a85ed493f08a700f8b89d4b93894069300bceb14667221d63818452bb095200ea80162e41c6000071 0x1b5bc6d6d035ac6d671b5946d631b19c6c661b1946c5f1b1780c5b031680c57031580c53031480b6f02db40b6b02d9c0b6502d8c0b5f02d6c0b5702d4c0b4f02d340b4b02d240b4702d140b4302d04aa6f069acaa670698caa5f0696c9a570694caa4f329341a4b06924aa472a9141a43069040a3f028ec0a37028cc596f0e5ac39691659c39630e584595f0e56c59570e54c594f16534394b0e52459471651439430e504093f024ec0937024cc192f0e4ac59270648c486f0a1ac48670a18c485f0a16c48570a14c484f12134284b0a12448471211428430a104083f020ec0837020cc182f0a0ac48270608c381f0a06c48170a04c7d6f1f5b47d6b1f59c9d650358c7c6f1f1b87c6d1f17c6c5e0316c0c5a0315c0c560314c0c5202dbc0b6d02dac0b6a02d9c7b6602d940b6302d7cab5e02d6c0b5702d4c0b5202d3c0b4d02d2c0b4a02d240b471ed180b451ad100b4302d047a6f069ac7a670698caa5f0696c9a570694c7a4f1e9341a4b069247a47369141a43069040a3f028ec0a37028cc596f0e5ac39691659c39630e584595f0e56c59570e54c594f16534394b0e52459471651439430e504093f024ec0937024cc192f0e4ac59270648c486f0a1ac48670a18c485f0a16c48570a14c484f12134284b1e12828490a12048471e11848451211028430a104083f020ec0837020cc182f0a0ac48270608c381f0a06c48170a04c0d6f035b80d6d271bc7c6e2b1ac8c692719cac632f188ac611b1809c5f1f178ac5b2b1649c572b14c7c522b1449b6f2adb8ab6b22da49b672ad8cbb6222d849b5f2ad6c9b572ad4c0b4f02d380b4d2e9bc1a6b2e99c1a632a97c1a5b2a95c1a532a93c1a4b2691c1a432a8fc1a3b268dc1a33165bc396b1659c39631657c395b1655c39531653c394b1651c3943164fc393b164dc3933064bc392b1649c1923121bc286b1219c28631217c285b1215c28531213c284b1211c2843120fc283b120dc2833060bc282b1209c18230e07c281b1205c2813275bc9d6e275ac9d672758cad62231bc8c6b2319c8c630317c0c5e031748b6f22dac8b6a22d9cab6622d8c0b5f02d780b5d02d700b4f02d380b4d2a9bc1a6b2a99c1a632697c1a5b2695c1a532293c1a4b2291c1a43228fc1a3b228dc1a33165bc396b1659c39631657c395b1655c39531653c394b1651c3943164fc393b164dc3933064bc392b1649c1923121bc286b1219c28631217c285b1215c28531213c284b1211c2843120fc283b120dc2833060bc282b1209c18230e07c281b1205c2813279f8ae7a279d8ae722b5f8ad7a2b5d8ad72075b81d6d075b00c6e031b40c5d071640c55031440b7a2add89b6e02db40b5d02d640b5502d449b4e02d240b4202d04aa7e069c81a6a069a41a68269981a65269901a61269581a55069289a46028e80a36165b439691659439611657439591655439510e4a41921121b42869121942861121742859121542851060b448252b5bc7d6e375accd6a3759ccd662b58c7d62271bcac6b2719cac630317c0c5d0716c1c590315c0c550314c0c5102dbc0b6b02d9c0b6302d7c0b5d02d6c0b5902d5c0b5502d4c0b5102d3c0b4b02d1c0b43069bcaa6e069ac1a670698c1a620695c9a56069540a4f0692c1a4a0691c9a460690c0a3f028ec0a3a028dc0a36028cc596f0e5ac59670e58c595f16574395b0e56459571655439530e544594f0e52c59470e50c093f024ec0937024cc192f064ac39290649c192306484486f0a1ac48670a18c485f12174285b0a16448571215428530a144484f0a12c48470a10c083f020ec0837020cc182f060b4182b0609c48250608c381f0a06c48170a04c9d6ffd5b8ad6bf95a89d671b598ad63f55889c6f2b1ac9c672b18c0c5f031780c5d02dbc0b6b02da80b67f0d980b6302d7fb35e02d740b4fecd380b4b02d240b4302d080b412a9bc1a6ba499c1a63e897f925d0696c1a592695c32550694c1a518493c1a4b2691c1a43028fc0a3b028dc0a33165bc396b1659c39631657c595d0e56c39591655c59550e54c39511653c394b1651c3943024fc093b024dc0933064bc392b1649c1923121bc286b1219c28631217c485d0a16c28591215c48550a14c28511213c284b1211c2843020fc083b020dc0833060bc282b1209c18230e07c281b1205c28131b5bc6d6e075ac6d671b58c6d62071bc1c6e071ac1c6a1b19c6c660718c1c621b17c6c5e1b1747b6f02dacab6702d8c8b5f02d6c8b5702d4c8b4f22d340b4b02d248b472ad140b4302d041a6f069ac1a670698c1a5f069741a5b0695c1a550694c1a4f069341a4b069241a47069141a43069040a3f068ec1a37028cc596f0e5ac59670e58c595f0e56c59570e54c594f16534394b0e52459471651439430e504093f0e4ec5937024cc192f064ac19270648c486f0a1ac48670a18c485f0a16c48570a14c484f12134284b0a12448471211428430a104083f0a0ec4837020cc182f060ac18270608c381f0a06c48170a04c9d6f1b5b41d6b075a41d67075941d63075847c6f1f1b87c6d1f17c7c5e2716c1c571f14c7c5226dbcbb6d02dac0b6926d9c9b6502d8c0b611ed7c0b5b2ad5c0b5326d3c0b4b26d1c0b43069bc9a6e069b46a6c069ac1a690699c1a650698c1a62069841a5f0696c1a5a0695caa560694c1a4f269381a4d0692c1a47069141a43069080a3f068ec1a37028cc596f165b4396b0e5a459671659439630e584595f0e56c59570e54c594f0e52c59470e50c093f0e4ec5937024cc192f064ac19270648c486f261b8486d121b0286b0a1a448671219428632618828610a180485f0a16c48570a14c484f0a12c48470a10c083f0a0ec4837020cc182f060ac18270608c381f0a06c48170a04c0e7e039f4cd7e1f5f4fd7c075b81d6d2b1f4ac791b1d4ac711f1b4ac651f174ac592b1546c511edf80b7d1edb80b6902d880b6102d740b5902d540b5102d28ab46029f41a79069d41a71069a81a691e9981a611e9581a552a9381a42165f43979165d43971165743959165543951121f42879121d42871121742859121542851039f41e79039d40e71035f80d7d035f01d6e075b4ac7d2b1e4ac752b1c47c5d2b164ac551f1447b7e02df47b6e02d887b5e02d747b5c02d640b5202d440b5002d28ab46029f40a79069d40a71069a81a691e9981a611e9581a552a9381a42028f41a35165f43979165d439711657439591655439510e4e40931121f42879121d42871121742859121542851020f44835035bc0d6d075ac1d690359c0d650358c0d612b1bc9c6d2f1ac8c692b19c9c652f18c8c611f17cac5b2b15c7c5302dbc7b6e02db40b5f1ed780b5b02d5c0b5302d480b4f02d2c0b4a02d1cab4602d0c0a6f029b40a6b029a41a67069940a63029840a5f0696c1a570694c1a4f0692c1a470690c0a3f028f40a3b028dc1a35028cc596f165b4396b0e5a459671659439630e584595f0e56c59570e54c594f0e52c59470e50c093f024ec3939024dc0933024c4192f064ac19270648c486f121b4286b0a1a448671219428630a184485f0a16c48570a14c484f0a12c48470a10c083f020f4083b020dc4835020cc182f060ac18270608c381f0a06c48170a04c8d6d075a41d65075847c6d031a40c65031840b6d02da40b6502d847b5e02d480b4a2ad181a6d069a41a65069841a5a2a9588a4e06908596d0e5a459650e584486d0a1a448650a1841e7e079f49d6d235a49d651b5847c7e2b1e8ac761b1c87c6e2b1b47c6c2b1a88c69231a0ac663b19724641b1886c611b1800c5e031747b7e02dc80b6d02da40b6502d840b5a02d64ab5602d44ab4602d141a7a069e4aa76069c4aa66069948a5e069481a4d069241a4506904596d0e5a459650e584594d0e52459450e504486d0a1a448650a184484d0a12448450a1041d6f075b81d6d1f1bcac6b2b19c7c631f17dc45d2b16f74592b15f64551f14c6c511edbc0b6bd4d9c0b631ed7c935d02d6c0b59d0d5f335502d4c0b51c4d3c0b4b2ad1c0b43069ac1a6a069a41a67a09981a63069841a57a09581a550693de24e0692c1a470690c1a42028fc1a3b068dc0a33165bc396b1659c39631657c595d0e56c39591655c59550e54c39511653c394b1651c3943024fc393b164dc0933064bc192b0649c1923121bc286b1219c28631217c485d0a16c28591215c48550a14c28511213c284b1211c2843020fc283b120dc0833060bc182b0609c18230e07c281b1205c28131b5bc6d6e075ac1d6a0759c1d660758c1d62071bc6c6b1b1a86c671b1986c631b15c6c561b154ab6f02dacab6702d8c9b5f26d740b5b02d649b572ed540b5302d449b4f02d2c9b4702d0c1a6f069ac1a670698c1a5f069741a5b069641a57069541a53069441a4f069341a4b0691c1a450690c0a3f068ec1a37028cc596f0e5ac59670e58c595f16574395b0e56459571655439530e544594f0e52c59470e50c093f0e4ec5937024cc192f064ac19270648c486f0a1ac48670a18c485f12174285b0a16448571215428530a144484f0a12c28491211c28430a104083f0a0ec4837020cc182f060ac18270608c381f0a06c48170a04c8d6f235ac8d6a2359ccd660758c8c6f1b1b81c6b071a81c67071981c63071888c5f231788c5d2adbc0b6b32d9c0b6322d7c0b5b22d5c0b5322d3c8b4d02d2c0b4922d1cbb4502d0c0b41069bcaa6e069ac1a670698c1a620697c1a5d0696c1a5a0695c8a56069541a530693c1a4d0692c1a4a069241a47229181a451a9101a43069040a3f068ec1a37028cc596f0e5ac59670e58c595f0e56c59570e54c594f16534394b2252839490e52059472251859451651039430e504093f0e4ec5937024cc192f064ac19270648c486f0a1ac48670a18c485f0a16c28591215c28530a144484f12134284b0a12448471211428430a104083f0a0ec4837020cc182f060ac18270608c381f0a06c48170a04c1e7e079f40d7e035f40d7c035b81d6a035980d623b1f4cc79331d4ec712b174ec592b154ec5102de80b7902de0cb7602dd4bb7402dc40b6a32d98cb5602d54eb4e02d08ca7e069f4ca6e069a41a62069841a5d029640a55029441a4a369180a3d068d4597d0e5e459750e5c4595d0e56459550e544093d164d4487d0a1e448750a1c4485d0a16448550a1442839020c40d6f035b81d6b075a80d67035980d6303588ec6f331accc673b18cbc5f27174bc5b23164bc5727154bc53231440b6f02dac0b6a02d9cbb6602d8c0b572ed580b5502d3cbb4e02d2c0b4702d0c0b42069bc1a6b0299c1a630697c1a5d0296c0a590295c0a550294c0a510693c1a4b0691c1a43028fc0a3d028ec0a37068d40a33165bc396b1659c39631657c595d0e56c39591655c59550e54c39511653c394b1651c3943024fc093d024ec0937164d40933064bc192b0649c1923121bc286b1219c28631217c485d0a16c28591215c48550a14c28511213c284b1211c2843020fc083b0a0e40837020cc0831060bc182b0609c18230e07c281b1205c2813079f81e7d335f87d7d3f5f00d6e035b4ac7d2b1e46c752b1c47c6d2b1947c5d2b164ac551b1440b7d02de40b7502dc40b6a02da47b6602d847b5602d54ab4e02d087a7e069f47a6e069a41a62069841a5d069640a55069441a4a2a918597d0e5e459750e5c4595d0e56459550e544487d0a1e448750a1c4485d0a16448550a1447c6e071a81c66071888c5e031680c56031480b6a2ad98ab5e02d480b4d02d240b4502d04aa6e069881a5a269581a4d069241a4506904594d0e52459450e504484d0a12448450a1041e7e079f4ad7e275f49d7c335e8ad79335e06d761b5d46d743b5c8ad71a95c07d6e2b5a86d661f5889c7d231e46c75231c40c5e031740b7d02de40b7502dc40b6a2ad98ab5e02d74ab4e02d240b4202d04aa7e069f4aa6e069a41a62069841a5d069641a55069441a4a26918597d0e5e459750e5c4595d0e56459550e544487d0a1e448750a1c4485d0a16448550a1441d6f075b81d6d071bc0c6e031b40c6c0717c1c5e07174ab6f2adacab692ad9cab632ad847b5f1ed6c7b571ed4c7b4f1ed347b4b1ed1cab451ed0cca6f029acca670298c7a5f0296c7a570294c7a4f0292c7a470290caa3f028ecaa37028cc596f0e5ac59670e58c595f0e56c59570e54c594f0e52c59470e50c593f0e4ec59370e4cc092f0e4ac59270248c486f0a1ac48670a18c485f0a16c48570a14c484f0a12c48470a10c483f0a0ec48370a0cc082f0a0ac48270208c381f0a06c48170a04c1d6f075b81d6d3b1bef46d331ae54693319c6c653b18ee4613b17ccc5b3315cec53b4dbec36d02dac0b6932d9c736502d8c0b61acd7c0b5b32d5c0b533ad3c0b4ba4d1c0b43069be826e069b41a5fa09781a5b069641a53069481a510693c1a4b069281a47509181a43028fc1a3b068dc0a33165bc596d0e5ac39691659c59650e58c39611657c395b1655c39531653c394b1651c3943024fc393b164dc0933064bc192b0649c1923121bc486d0a1ac28691219c48650a18c28611217c285b1215c28531213c284b1211c2843020fc283b120dc0833060bc182b0609c18230e07c281b1205c28131b5bc6d6e1b5b41c6f1b1ac6c691b19c6c631b1841c5f071741c5b071646c571b1541c53071447b6f02dac7b6702d8c7b5f1ed740b5b02d647b572ed540b5302d448b4f02d2cab4702d0c1a6f069b41a6b0699c1a650698c1a5f069741a5b069641a57069541a53069441a4f0692c1a470690c0a3f068ec1a37028cc596f0e5ac59670e58c595f16574395b0e56459571655439530e544594f0e52c59470e50c093f0e4ec5937024cc192f064ac19270648c486f0a1ac48670a18c485f12174285b0a16448571215428530a144484f0a12c48470a10c083f0a0ec4837020cc182f060ac18270608c381f0a06c48170a04c8d6f075ac6d671b58c8c67331988c652317c8c5e23174ab6f02daccb6702d8c8b5f02d6c8b5702d4c8b4f22d340b4b02d248b472ed140b4302d041a6f2a9b81a6b0699c1a63069881a5f0696c1a5a0695c8a560694c1a47229181a45028fc1a3b068dc0a33165bc396b1659c39631657c395b1655c39531653c594d0e52c39491651c59450e50c3941024fc393b164dc0933064bc192b0649c1923121bc286b1219c28631217c285b1215c28531213c484d0a12c28491211c48450a10c2841020fc283b120dc0833060bc182b0609c18230e07c281b1205c2813235bc8d6e235b4ac6f1b1b41c6b071a41c67071941c6307184ac5f2316c8c590715c8c5323144cb6f2edb40b6b02da4cb672ed940b6302d84ab5f02d6ccb5702d4c8b4f02d2cab4702d0c1a6f329b81a6d1a9b01a6b069a41a67069941a63069881a610697caa5e069741a5b0695c1a550694c1a520693c1a4b069281a472a9181a43028fc1a3b068dc0a33165bcc96e165b4596c0e5ac39691659c59650e58cc9620e58439601657c395b1655c39531653c394b1651c3943024fc393b164dc0933064bc192b0649c1923121bc486d0a1ac28691219c48650a18c28611217c285b1215c28531213c284b1211c2843020fc283b120dc0833060bc182b0609c18230e07c281b1205c2813235b40d69035940d611f1b41c69071941c6102db40b6902d940b6102d68ab5622d380b42069b41a69069941a611e9781a5206928aa46165b43969165943961121b42869121942861039f80e7d275b48d69275946d611f1f8ac7a2b1d86c721f1b8ac6d1f1b0ac6a231a48c682b198ec658d1906c621b1846c60071781c5d02de80b792add80b712ad980b6522d780b5202d340b4902d140b411e9f81a72069b41a69069941a61069681a592a9581a512a9181a45165b43969165943961165343949165143941121b42869121942861121342849121142841279f8ae7a1b9d8ae72235e89d76035b80d6d2b1f88c7a2b1d86c72271b88c6d3f1b01c5e071740b7a2add88b6e02db48b5e02d640b5202d440b4d02d240b4502d04aa7e069c80a6d069a41a65069841a5a069648a56069448a4606914596d0e5a459650e584594d0e52459450e504486d0a1a448650a184484d0a12448450a104ae7e3b9e8ee762b9c80d6d075a40d6503584ec7e231e8ec76231c80c6e031b40c6c071781c5d02de8eb7622db80b6d22d780b5222d380b4d22d300b4902d080b4102d00da7e069c80a6d029a41a65029841a5a069648a56069448a46069140a3d068d4596d0e5a459650e584594d0e52459450e504093d164d4486d0a1a448650a184484d0a12448450a1042839020c4bd6f1f5b8bd6b335a8bd672f598bd631f588ec6f231acec672318c0c5f031741c5b071640c57031540c53031440b6f02dac0b6a02d9cbb6602d8c0b5f22d780b5d02d3c8b4e02d2c0b4702d0c0b42069bc1a6b0699c1a630297c0a5d0296c0a590695c1a550294c0a510293c1a4b0691c1a43028fc0a3d028ec0a37068d40a33165bc396b1659c39631657c595d0e56c39591655c59550e54c39511653c394b1651c3943024fc093d024ec0937164d40933064bc192b0649c1923121bc286b1219c28631217c485d0a16c28591215c48550a14c28511213c284b1211c2843020fc083b0a0e40837020cc0831060bc182b0609c18230e07c281b1205c2813 19 524287 7 127 11 2047 18 262143
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0cf75e862ae1e521f59decb2f3963fbdc73188aa7905fee05cc3edbc766eadf7ada17b322c05d4e2adb9d4036a4478432ac7e500e07898d672afd649d84763b0bcdf13980191c4187380061 0x335bc46b681d6b03ad20759c0eb281d6303ac2271bc3e3681c6b038d20719c0e3281c63038c21b17c362d81c570d8a636dbc5db680b6b016d236d9c5db280b63016c22ad7c05ad8cb57016a63ad3c05a589b47016860699c353301a65034be2a9780d2d81a5a034ae329580d2981a520349e369380d2581a4a0348e269180d2181a420147e028f80d1d81a3a0346e368d8051980a320b2de165b41cb5839690b2ce165941cb1839610b2be0e56c2cab839530b29e0e52c2ca3839430127e0e4ec2c9b809330325e064b40c95839290324e164940c9181921090de121b4143582869090ce12194143182861090be0a16c242b828530909e0a12c2423828430107e0a0ec241b808330305e060b40c15828290304e120940c11818210703e0a06c240b8281301adc035b4663681c69198ca071844db681b69136ca06d846d3700a6d1b4bc02964052900a510b2da0e5a42cb283961090da0a1a4243282861198be0716c662b8ac53136be06d6c4dab8db530d69e1ad2c35a386b431b4be0296ee92b80a531549e0292c652380a431d47e028ec4d1b80a330b2be0e56c2cab839530b29e0e52c2ca3839430b27e0e4ec2c9b839330125e0e4ac2c9380923090be0a16c242b828530909e0a12c2423828430907e0a0ec241b828330105e0a0ac2413808230703e0a06c240b828130dade1b5bacab686c6f0d8dd691b4362f86c5e0d8b61b164362986c520d8a21adbc35b76136dbe6d802dac05b486b670d6ca02d8c35b100b61016c02ad7c05ad8cb57016a63ad3c05a589b47016861a9bc35375e26db84d8069ac0d3486a670d4ca0698c353101a61034c02a97c0d2d8ca57034a63a93c0d2589a4703486028fc0d1d8d23701466165bc34b70596d0b2d80e5ac1cb4859670b2ca0e58c34b103961072c01657c1cad85957072a61653c1ca58594707286024fc1c9d8593701266064bc1c958592703246121bc34370486d090d80a1ac143484867090ca0a18c343102861050c01217c142d84857050a61213c14258484705086020fc141d8483701066060bc141584827030460e07c140d84817050261b5bc36b706d6d0d8d61b1a8363486c670d8cc1b18c363086c570d8ac1b1543db780b6b0f6ce02d8c3daf87b5d016b602d643dab8bb55016a602d4445a780b4b1368e02d0c3d3781a6b0f4ce0698c3d2f87a5d034b6069643d2b8da55034a606944452781a4b1348e0690c051f81a3b1846e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8393b0b26e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8283b0906e020cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6e0dada1b59c36b286d630dac41b19c363306c650d8be1b178362e87b6f016d62ad9c05b188b5f016b622d5c05a988b4f1169a02d2c05a488b471568a02d0c05a087a6f034d62a99c0d3188a5f034b62295c0d2988a4f1149a0692c0d2488a471548a0690c0d2080a3f034762c8dc05198596f072d61659c1cb18595f072b61655c1ca98594f0b29a0e52c1ca4859470b28a0e50c1ca08093f07276164dc04998192f072561649c0c918486f050d61219c14318485f050b61215c14298484f0909a0a12c1424848470908a0a10c14208083f05076120dc04198182f050561209c0c118381f050361205c140986d6f0dad61b59c06b187c6f0f8dc031ac063500c67018cc0318c063108c5f118bc0316c062d00c57018ac0314c062900b6f0f6dc02dac05b500b67176cc02d8c05b100b5f116bc02d6c05ad00b57156ac02d4c05a900b4f0d69c02d343d3781a6b1d4ce0698c452f81a5b154ae0694c5d278da4d03496069245d238ba450348606904051f80a3d01476068e4051b8ba3501466028c42cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d072960e5242ca385945072860e504049f8093d012760e4e4049b8593501266024c40c978392b0b24e0648c24378286b090ce0a18c242f8285b090ae0a14c24278484d050960a124242384845050860a104041f8083d010760a0e4041b8483501066020c40c178282b0904e0608c1c0f8281b0902e0a04c3db700b6a016cc1ed8845af00b5a016ac22d480da701b4d03494069245d2301a411746c068d42c9e839390b26a0e4c4241e828390906a0a0c4362f86c5b0d8ae1b14c3daf80b5b176ae1ed4c45a780b4b1568e22d0c3d2f81a5b1d4ae0694c452781a4b1548e0690eb91f81a3b1746e068cc2caf8395b0b2ae0e54c2ca78394b0b28e0e50c2c9f8393b0b26e0e4cc0c978392b0b24e0648c242f8285b090ae0a14c24278284b0908e0a10c241f8283b0906e0a0cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6b0dace0758c3e3787c6e038d6071a80e3381c66038c607188462f88c5e038b6071680e2b81c56038a6071483db780b6b1d6ce02d8c45af80b5b156ae02d4c6da78bb4d0169602d246da38bb450168602d040d3787a6e034d6069a80d338da66034c6069880d2f88a5e034b6069680d2b8aa56034a6069480d2786a4e0349a028fc051f01a3b03474068dc6d1b00a3301464165bc1cb585967072c61657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc1c9d8593701266064bc0c968192b072520649c2c928192303242121bc143584867050c61217c142d84857050a61213c24268284b050921211c24228284305082020fc141d8483701066060bc0c168182b050520609c241281823030420e07c140d84817050261edb80db501b660f6c422d780dad01b56116a402d3805a680a4a014923691805208da360146a164f41c9c8593507262120f4141c84835050621b17c362d86c570d8a61ed7c0dad8db570f6a622d3c0da58ab47116861e97c052d8ea57014a62293c05258aa4701487508fc051d8da37014661657c1cad85957072a61653c1ca58594707286164fc1c9d8593707266024bc1c9585927012461217c142d84857050a61213c14258484705086120fc141d8483705066020bc141584827010460e07c140d84817050261b5bc36b686d6b0dad41b59c36b306d650d8df691b8363686c5fb28bc1b1743db780b6b1d6ce02d8c45af80b5b156ae02d4c35a786b4d016961ad2805a480b480d68e1ad1ac1a2d63440168602d043d3781a6b1d4ce0698c452f81a5b154ae0694c352786a4d034961a9280d2481a480d48e1a91aa922d32440348606904051f81a3b1446e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d072961a5281ca4839480b28e1a5182ca285944072860e504049f8393b0b26e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8285b090ae0a14c24278484d050961a1281424828480908e1a118242284844050860a104041f8283b0906e020cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6e01ad61b59c36b186d62018de031b8063580c6a0d8ce1b198063180c620d8be1b178362e80b6f016d602d9c05b180b5f016ba02d6c05ab80b55016a602d3c05a680b4b0169202d1c05a280b43016821e9bc0d358aa67034c62297c0d2d88a57034a62293c452681a4b034922291c552281a4303482028fc051d80a3701466165bc1cb585967072c61657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc049d8093701266064bc1c958592703246121bc143584867050c61217c142d84857050a61213c24268284b050921211c24228284305082020fc041d8083701066060bc141584827030460e07c140d8481705026275bc36b680d6b01ad20359c06b280d6301ac21f1bc3e3707c6d0f8be1f1784e2d80c570f8a61f14805b789b6e016da1adb005b580b69016ce02d9405b180b62016c202d7c05ad80b5a016ae2ad5805a980b4f1369c02d3405a580b470168a02d0c05a109a6f1b4da069ac0d3489a67134ca0698c0d3087a5f034b62a95c0d2989a4f034962691c0d2180a3f01476028dc05198596f0b2da0e5ac1cb4859670b2ca0e58c1cb08595f072b61655c1ca98594f072961651c1ca18093f01276024dc04998192f072561649c0c918486f130dc121b424360286b050d21219c243282863130c40a18414300485f050b61215c14298484f050961211c14218083f01076020dc04198182f050561209c0c118381f050361205c140980e7e03cf4039d8073900d7e01afa075b80eb681d6c158da2b1a456328ac610f8ba2b164562a87c51016f402de43dbb00b71016da02da405b280b610f6ac02d5455a700b420f4fc069c83d3701a6d0f4bc069743d2e01a59034a4069440d2801a4a1548c028e8051b0596d072d2165941cb08595d072b2165541ca88392903242121b4143484865050c212174142c84855050a2060b4241280d6f01adc075ac0eb500d6701acc0358c06b107c6f158d62b19c3e318ac5f138ba3716c462c8ac57138aa3714c462880b6f016d602d9c05b180b5f016ba02d6c05ac80b57016aa02d4c05a880b4f0169602d1c05a181a6f0f4dc069ac053381a63034c40697c3d2f01a5d0349e0692c0d2501a471548c0690c051f80a3b01474028dc051b00a330b2de0e5ac2cb3839630b2be165741cad839590b2ae165541ca9839510b29e0e52c2ca3839430127e024ec049b809330325e064ac1c9481927032460648424378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8083b0106e020cc0c178182d030560609c2412818230703e0a06c240b8281301ade035b806b687c6f158d62b19c3e3187c5f7e8ba2b16e8a2c8ac57a08aa1f14c362880b6b016d402da405b3ca366016c602d8405abca356016aa02d3e19a700b4b0168e02d0c05a107a6f034d6ac99c0d3187a5f124ba0696c0d2ccf2579c4aa0694c0d28a224f034962a91c0d2180a3f01476028dc05198596f072d61659c1cb18595f0b2ba0e56c1cac859570b2aa0e54c1ca88594f072961651c1ca18093f01276024dc04998192f072561649c0c918486f050d61219c14318485f090ba0a16c142c84857090aa0a14c14288484f050961211c14218083f01076020dc04198182f050561209c0c118381f050361205c140986d6f0dadc035ac06b500d6701acc0358c06b100c6f0d8d61b1a8363386c660d8c61b15c362b06c55016de02dac05b380b63016be02d7405ad80b59016ae02d5405a980b510169e02d3405a580b470168a02d0c553781a6b154ce0698c4d2f89a5d034b6069644d2b8da55034a6069444d2781a4b1348e0690c051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8093b0126e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b050921211c1421828410107e020ec041b808330305e0a0ac2413818230703e0a06c240b8281311ade235ac46b508d6719acc0358c463786c6e018d6031a8063380c66018c603188462f88c5e118ba02dbc55b700b6b016ce02d8c05b100b5f016ba02d6c05ad00b57116ac02d5405a980b4f0169a02d2c05a500b490168e22d1805a286b440168602d04553781a6b194ce0698c452f81a5b114ae0694c452788a4d034960692445238da450348606904051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d07296225281ca4839480b28e225182ca285944072860e504049f8093b0126e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8285b050b21215c1429828510909e121341425828490908e121141421828410107e020ec041b808330305e0a0ac2413818230703e0a06c240b8281301ade035b806b680c6f018dc031b4063600c5f018bc0317455b78ab6b156d22ad9c55b18ab610f6be1ed6c3dab87b530f69e1ed343da587b471568a1ed0c5d3781a6b174ce0698c3d2f81a5b0f4ae0694c3d2781a4b0f48e0690c551f81a3b1546e068cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78394b0b28e0e50c2c9f8393b0b26e0e4cc0c978392b0b24e0648c24378286b090ce0a18c242f8285b090ae0a14c24278284b0908e0a10c241f8283b0906e0a0cc0c178282b0904e0608c1c0f8281b0902e0a04c0f3f01e7d03cf8035f806be80d6d03ad20359406b08ec7d178f22f1d476388ac6d1d8d22b19476308bb7e016fa02db405b480b65016c22ed7805ac80b52016a202d285da301a7a034f2069e05d3b01a75174e8069c45d3301a65034b432958752701a4201474028d82cbe839790b2ea0e5c42cb6839690b2ca0e5840c9685925090fa0a1e4243a82871090da0a1a4243282861050520608406b780d6d03ad6075a406b380d6501ac6035846e3789c6d1b8d6231a46e3389c651b8c623184762f8cc5b198ae3b14c05b780b6d016d602da405b380b65016c602d8405af80b5b016ae02d4c05a780b4b0168e02d0c0d338ba66034ca0297c0d2d81a5a034ae329580d2981a4f1b49c0692c0d2381a4303484028fc051d80a3a0146e028d805198596f0b2da0e5ac1cb4859670b2ca0e58c1cb08595f072b61655c1ca98594f072961651c1ca18093f01276024dc04998192f0325a064ac0c938592503246121bc24368286b050d21219c243282863050c21217c142d84857050a61213c14258484705086020fc041d8083701066060bc0c15828290304e0608c0c108381f050361205c140980d6f01adc035b47637cc46d178d7151a45e3386c651d8c72d184762f8cc5b198ae3b14c05b7ca36e016da02d7e51af00b5b016b202d4c05a900b510169e02d2c05a500b477868c02d0e4937c826d034d6069a45d3387265034c606985a92f81a5b194ae0694c752781a4b3048e0690c051f80a3b0146e028cc2cb78596d072d60e5a42cb385965072c60e5842caf8395b0b2ae0e54c2ca78394b0b28e0e50c049f8093b0126e024cc0c978392b0b24e0648c24378486d050d60a1a4243384865050c60a184242f8285b090ae0a14c24278284b0908e0a10c041f8083b0106e020cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6e0dada031bc363586c690d8ce1b18c363080c5f018ba0316c062c86c570d8aa0314c062880b6f016da02dac05b380b65016c602d7c05ae80b5b016b202d5c05aa80b53016a202d3c05a580b47016861e9bc0d3587a67034c61e97c3d2e81a5b034b21e95c6d2a81a53034a22293c0d258aa4703486028fc051d80a3701466165bc1cb585967072c61657c2cae8395b072b21655c2caa83953072a21653c1ca58594707286024fc049d8093701266064bc1c958592703246121bc143584867050c61217c242e8285b050b21215c242a82853050a21213c14258484705086020fc041d8083701066060bc141584827030460e07c140d8481705026235bc06b586d670dac62319c663308c65118be23178462e80b6f156dc02dac05b380b63016c402d7c05ad80b5a016ae22d5805a980b471168c02d14553781a6b194ce0698c452f81a5b114ae0694c452788a4d034960692445238da450348606904051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78594d072960e5242ca385945072860e504049f8093b0126e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8285b090ae0a14c24278484d050960a124242384845050860a104041f8083b0106e020cc0c178282b0904e0608c1c0f8281b0902e0a04c46b788d6e11ada2b1bc363680c6b018d20319c063280c63018c22b17c462d88c59018ae2314c462880b6f196dc02db435b600b6b016d202d9c05b280b63016c402d8405af8ab5e016ba02d6c05ab80b55016a602d4805a780b4b0169402d1c55a300b43194de369b40d3581a69194ce329940d3181a61154be0696c652b81a531149e0692c552381a430147e028ec051b80a330b2de325b82cb68596c072d60e5a42cb385965072c6325881cb0839600b2be0e56c2cab839530b29e0e52c2ca3839430127e024ec049b809330325e0e4ac2c9381923090de121b4143582869090ce12194143182861090be0a16c242b828530909e0a12c2423828430107e020ec041b808330305e0a0ac2413818230703e0a06c240b8281301ade035b806b687c6f118d62b19c3e3187c5f138ba2316c562d0ac57158ac271543e2987b6f156da22dac55b50ab67156cc2ed943db187b5f136ba22d6c55ad0ab57156ac2ed5435aa07b530169e02d3805a687a6f034d62a99c0d3187a5f034b62a95c0d2988a4f034962a91c0d2188a3f034762e8dc0d198596f072d61659c1cb18595f072b61655c1ca98594f072961651c1ca18593f07276164dc1c998192f072561649c0c918486f050d61219c14318485f050b61215c14298484f050961211c14218483f05076120dc14198182f050561209c0c118381f050361205c14098ad7e1daf43b5d856b900d6e03ad40359806b10ec7e118f43b1d8463900c6e018da071780e2e81c5c176fc02dc805b500b69116cc02d8405ae80b59016aa02d4445a300b45034f43a9d8453701a62114bc06974452701a4d11498069240d2101a4103480028e8051b0595d072b2165541ca88594d07292165141ca08192d0b24a12174142c84855050a212134142484845050820a0a40c108ed6f11ad63b59c46b18dc6f0f8dc371ac66350dc67198cc3718c3e3100c5f018bc0716c0e2d00c57018ac0314c062900b6f016d602d9c05b180b5f016b602d5c05a980b4f0169a02d2c05a480b470168a02d0c05a081a6f034d6069a80d338da66034c60697c452f01a5b014ae0694c0d2901a4f1149c06934051f80a3b01474028dc051b00a330b2de0e5ac2cb3839630b2be0e56c2cab839530b29e165341ca5839490b28e165141ca1839410127e024ec049b809330325e064b40c95819270b24a0648c24378286b090ce0a18c242f8285b090ae0a14c24278484d050960a124242384845050860a104041f8083b0106e020cc0c178182b050520609c0c11818210703e0a06c240b828131dade235ac76b388d631d8df191b84635c546a1d8cf11198463186c62018be03178062e80b6f866dc02dac05b380b63016c402d6c05ad00b59016aeecd5805a980b510168eecd1805a2b126f034d63a99c0d3188a5f034b65495c0d2988a4f0a49a0692c0d24c22478248a0690c0d2080a3f01476028dc05198596f072d61659c1cb18595f072b61655c1ca98594f0b29a0e52c1ca4859470b28a0e50c1ca08093f01276024dc04998192f072561649c0c918486f050d61219c14318485f050b61215c14298484f0909a0a12c1424848470908a0a10c14208083f01076020dc04198182f050561209c0c118381f050361205c140987d6f0fadc1f5b4063787c6b0d8ce1b18c3e2b87c56138aa02dbc05b580b6a016ce1ed9805b180b570f6ac02d5405a789b4e0169602d1c05a180b420f4de069ac3d3381a630f4be1e9740d2d81a590f4ae369540d2981a511349e0692c4d2381a430147e028ec051b80a330b2de0e5ac2cb3839630b2be165741cad839590b2ae165541ca9839510b29e0e52c2ca3839430127e024ec049b809330325e0e4ac2c9381923090de0a1ac243382863090be12174142d82859090ae121541429828510909e0a12c2423828430107e020ec041b808330305e0a0ac2413818230703e0a06c240b82813 19 524287 7 127 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x6fdaf13d757659729415499fd69a6b33f28a9ec3c30003c 0x6d6f0dadc035ac06b500d6701acc0358c06b100c6f158d61b19c363180c5f018ba0316c062c86c570d8aa0314c062880b6f0f6dc02dac05b380b63016c402d7c3daf00b5d0169e02d2c05a500b471368c02d0c3d3781a6b1d4ce0698c5d2f8da5d034b6069645d2b8ba55034a606944752781a4b1348e0690c051f80a3b0146e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8093b0126e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8083b0106e020cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6e03ad6075a80eb381d6603ac6075880e378ac6b0d8ce1b18c0e2f81c5d038b607164362b86c55038a6071443db780b6b1d6ce02d8c6daf8bb5d016b602d646dab8bb55016a602d4475a780b4b1368e02d0c0d3787a6e034d60699c0d3181a62034be1e9780d2e81a4f03496069280d2389a4603486028fc0d1d81a3701466165bc1cb585967072c61657c2cae8395b072b21655c2caa83953072a21653c1ca58594707286024fc1c9d8593701266064bc0c958192703246121bc143584867050c61217c242e8285b050b21215c242a82853050a21213c14258484705086020fc141d8483701066060bc0c1581827030460e07c140d84817050261b5bc36b706d6d158d7991ab2a3486c670d8cc1b18c363086c570d8ac1b1543db780b6b1d6ce02d8c3dafbf35d016b602d6475abe9355016a602d4475a780b4b1368e02d0c3d3781a6b1d4ce0698c3d2f9c25d034b606964752be8255034a606944752781a4b1348e0690c051f81a3b2246e028cc2cb78396b0b2ce0e58c2caf8595d072b60e5642cab85955072a60e5442ca78394b0b28e0e50c049f8393b0b26e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8485d050b60a164242b84855050a60a14424278284b0908e0a10c041f8283b0906e020cc0c178282b0904e0608c1c0f8281b0902e0a04c36b786d6e0dada1b19c363306c650d8ae1b158362a86c540f6de02dac3db380b630f6be02d6c3dab80b531169e02d2c55a380b430f4de069ac3d3381a630f4be0696c3d2b81a531149e0692c552381a430147e068ec811b80a330b2de0e5ac2cb3839630b2be0e56c2cab839530b29e0e52c2ca3839430127e0e4ec2c9b809330325e0e4ac2c9381923090de0a1ac243382863090be0a16c242b828530909e0a12c2423828430107e0a0ec241b808330305e0a0ac2413818230703e0a06c240b828130dace1b59836b286c670d8cc1b194363206c5f0d8bc1b1743db780b6b136ce02d8c45af80b5b116ae02d4c45a780b4b1168e02d0c3d3781a6b134ce0698c452f81a5b114ae0694c452781a4b1148e0690c051f81a3b1e46e028cc2cb78396b0b2ce0e58c2caf8395b0b2ae0e54c2ca78394b0b28e0e50c049f8393b0b26e024cc0c978392b0b24e0648c24378286b090ce0a18c242f8285b090ae0a14c24278284b0908e0a10c041f8283b0906e020cc0c178282b0904e0608c1c0f8281b0902e0a04c56b780d6b0dace1b58c063780c6e018d6031a8363386c66018c603188362f86c5e018b603168062b80c56018a60314805b780b6b016d402d9c55b300b63016be22d7805ad80b57016a602d4805a788b4e0169a2a9bc0d358aa67034c62297c0d2d8aa57034a62a93c6d2681a4b034922a91c552281a4303482028fc051d80a3701466165bc1cb585967072c61657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc049d8093701266064bc1c958592703246121bc143584867050c61217c142d84857050a61213c24268284b050921211c24228284305082020fc041d8083701066060bc141584827030460e07c140d84817050262b5bc0eb586d670dac6071bc0e3701c6b038d41b19c363301c63038c41b17c362f01c5b038b40715c0e2b01c53038a42adbc05b58ab67016c622d7c05ad8ab57016a62ad3c5da680b4b016922ad1c55a280b4301682069bc0d3581a6a034ce2a9980d3181a5f114bc0696c0d2b81a53034a40693c452701a4d0147e068ec0d1b80a330b2de0e5ac2cb3839630b2be0e56c2cab839530b29e165341ca5839490b28e165141ca1839410127e0e4ec2c9b809330325e064ac0c9381923090de0a1ac243382863090be0a16c242b828530909e121341425828490908e121141421828410107e0a0ec241b808330305e060ac0c13818230703e0a06c240b8281315adf995bb2ab686d670daca1b58c36b106c670d8cc1b194362f86c5e0d8ba2adbc05b58cb67016c622d7c05ad8ab57016a622d3e29a680b4b016922ad1f21a280b43016822a9bc0d358ca67034c62297c0d2d8aa57034a62293d292681a4b034922a91f192281a4303482028fc0d1d8e23701466165bc1cb585967072c61657c1cad85957072a61653c2ca68394b072921651c2ca28394307282024fc1c9d8593701266064bc1c958592703246121bc143584867050c61217c142d84857050a61213c24268284b050921211c24228284305082020fc141d8483701066060bc141584827030460e07c140d84817050262f5bc46b680d6b01ad20359c06b280d6301ac2271bc3e3680c6b018d20319c063280c63018c21b17c362d80c570d8a602d9c35b300b65016be2ad7805ad80b5a016ae2ed5805a980b520169e2ed3805a580b4a0168e26d1805a180b42174de2e9b40d3581a69174ce369940d3181a61154be0696c652b81a531d49e0692c4d2381a430147e028f4051d81a390146e2e8d4051980a310b2de165b41cb5839690b2ce165941cb1839610b2be0e56c2cab839530b29e0e52c2ca3839430127e024f4049d839390126e164d40499809310325e0e4ac2c9381923090de121b4143582869090ce12194143182861090be0a16c242b828530909e0a12c2423828430107e020f4041d828390106e120d40419808310305e0a0ac2413818230703e0a06c240b8281303adc075b4663680c69198ca031844db680b69136ca02d845d3701a6d174bc069640d2901a510b2da0e5a42cb283961090da0a1a4243282861178be0316c662b8ac53136be02d6c4dab8bb530d69e1ad2c35a386b43174be0696f012b81a531549e0692c652381a431d47e068ec4d1b81a330b2be0e56c2cab839530b29e0e52c2ca3839430b27e0e4ec2c9b839330325e0e4ac2c9381923090be0a16c242b828530909e0a12c2423828430907e0a0ec241b828330305e0a0ac2413818230703e0a06c240b82813 17 131071 7 127 11 2047 19 524287
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_37_3 (Nat.sub p 96)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xd0d5742550317f1d6ec75b71b45c69140c5bb8db70257b8db2e26dba95ee26c0315e9c6ea717a9b45ae8fe9b44a6916a23fa69100c539d16674559c95e725502d7e446d91186435e909be426d02d5e0c6e831aa0c6682dba0a47829140b4f735b9cd6a73589cb6672d39ca5f729740b47631658c5562d9d8b5762d55946462d3c0a5f511b5446150dbd436d50d7d557050d1d425e0295cf46e3d1a8f46647190f36f3cd5cf3473cd14f26e0293c9d6e275a89d62335c09b6726d7c9b5d26d3c9a66269380a47055bc7e7e1f9f4156b0559c5d7e175b81563051b8146a05198146205178145a051581452028dc003f 7 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 fullMask g_37 ep_37 106 bds_37 (dagTraceF fullMask rootStock 10 f_37) (cur_37 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 106 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 106 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 106 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 106 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := nj_37_3
theorem lb_37 : LowerBin fullMask rootStock g_37 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def wg : List Gate := [⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [14, 1]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3972565128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241832 * 2 ^ 32 + 3972565128)) (12 - 1) := by
  rw [show canon fullMask (4008241832 * 2 ^ 32 + 3972565128) = g_37 by decide]
  exact lb_37

end PEqualNP.Outside.L_meta_88271

theorem PEqualNP.Outside.L_meta_88271 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 3972565128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3972565128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88271.table2_from_lowerBin (4008241832 * 2 ^ 32 + 3972565128) 12 PEqualNP.Outside.L_meta_88271.root_lb PEqualNP.Outside.L_meta_88271.wg 17 rfl PEqualNP.Outside.L_meta_88271.wfits PEqualNP.Outside.L_meta_88271.weval
