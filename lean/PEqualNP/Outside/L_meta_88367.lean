import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88367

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
    (Bool.rec
      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
      true (knownClosesTopF bounds st))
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
  have hkt : knownClosesTopF bounds st = false := by
    cases h : knownClosesTopF bounds st
    · rfl
    · have hk1 := knownClosesTopF_imp hgoals h
      have hk0 := knownCloses_sound hknown hsub nd hk hlive
      rw [hk0] at hk1; exact Bool.noConfusion hk1
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hkt, hdp]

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

def m_0 : Nat := 0x2020202020202020
def s_0 : List Nat := [0x20002000200020, 0x202000002020, 0x20202020]
def g_0 : Nat := 0x2000202020
def ep_0 : Nat := 0x20200000000020000020000000002000200000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2020202020202020 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2020202020202020 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x4040404040404040
def s_1 : List Nat := [0x40004000400040, 0x404000004040, 0x40404040]
def g_1 : Nat := 0x4000404040
def ep_1 : Nat := 0x40400000000040000040000000004000400000000000000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4040404040404040 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4040404040404040 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0000000f000
def s_2 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_2 : Nat := 0x100000007000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_2 : ep_2 = edgePack 0xf0000000f000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0000000f00000
def s_3 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_3 : Nat := 0x10000000700000
def ep_3 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_3 : ep_3 = edgePack 0xf0000000f00000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000
def s_4 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_4 : Nat := 0x10007000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_4 : ep_4 = edgePack 0xf000f000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f000000000
def s_5 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_5 : Nat := 0x10007000000000
def ep_5 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_5 : ep_5 = edgePack 0xf000f000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf0f00000
def s_6 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_6 : Nat := 0x10700000
def ep_6 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_6 : ep_6 = edgePack 0xf0f00000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf0f000000000
def s_7 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_7 : Nat := 0x107000000000
def ep_7 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_7 : ep_7 = edgePack 0xf0f000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff000000
def s_8 : List Nat := [0x55000000, 0x33000000, 0xf000000]
def g_8 : Nat := 0x17000000
def ep_8 : Nat := 0x600000000000000120000000000000014000000
theorem epk_8 : ep_8 = edgePack 0xff000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff0000000000
def s_9 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_9 : Nat := 0x170000000000
def ep_9 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_9 : ep_9 = edgePack 0xff0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff000000000000
def s_10 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_10 : Nat := 0x17000000000000
def ep_10 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_10 : ep_10 = edgePack 0xff000000000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x2222222222222222
def s_11 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_11 : Nat := 0x202022202222222
def ep_11 : Nat := 0x20200000000020000020000000002000200000020202000200000000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x2222222222222222 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x4444444444444444
def s_12 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_12 : Nat := 0x404044404444444
def ep_12 : Nat := 0x40400000000040000040000000004000400000040404000400000000000000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x4444444444444444 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xa0a0a0a0a0a0a0a0
def s_13 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_13 : Nat := 0x2000202020
def ep_13 : Nat := 0x20200000000020000020000000002000200000000000000000000000000020002020200000000000000000
theorem epk_13 : ep_13 = edgePack 0xa0a0a0a0a0a0a0a0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xc0c0c0c0c0c0c0c0
def s_14 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_14 : Nat := 0x4000404040
def ep_14 : Nat := 0x40400000000040000040000000004000400000000000000000000000000000000000000000004000404040
theorem epk_14 : ep_14 = edgePack 0xc0c0c0c0c0c0c0c0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaa00aa00aa00aa
def s_15 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_15 : Nat := 0x200220022002a
def ep_15 : Nat := 0x20000800000020000000080000000000000000000200000000000800020022002200200000000000000000
theorem epk_15 : ep_15 = edgePack 0xaa00aa00aa00aa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_15_2 (Nat.sub p 64)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 64 bds_15 (dagTraceF m_15 s_15 5 f_15) (cur_15 0) s_15 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcc00cc00cc00cc
def s_16 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_16 : Nat := 0x400440044004c
def ep_16 : Nat := 0x40000800000040000000080000000000000000000400000000000800000000000000000004004400440040
theorem epk_16 : ep_16 = edgePack 0xcc00cc00cc00cc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_16_2 (Nat.sub p 64)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 64 bds_16 (dagTraceF m_16 s_16 5 f_16) (cur_16 0) s_16 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) i = true := nj_16_1
theorem lb_16 : LowerBin m_16 s_16 g_16 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf000f000f000f0
def s_17 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_17 : Nat := 0x10007000700070
def ep_17 : Nat := 0x60000000000060000000000000000000000000000000000000000000100020002000200010004000400040
theorem epk_17 : ep_17 = edgePack 0xf000f000f000f0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaa0000aaaa
def s_18 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_18 : Nat := 0x2220000222a
def ep_18 : Nat := 0x200800000000000000000000002000000008000002000000000800000222000022200000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaa0000aaaa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_18_2 (Nat.sub p 64)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 64 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccc0000cccc
def s_19 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_19 : Nat := 0x4440000444c
def ep_19 : Nat := 0x400800000000000000000000004000000008000004000000000800000000000000000000044400004440
theorem epk_19 : ep_19 = edgePack 0xcccc0000cccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_19_2 (Nat.sub p 64)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 64 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f00000f0f0
def s_20 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_20 : Nat := 0x107000007070
def ep_20 : Nat := 0x600000000000000000000000006000000000000000000000000000001020000020200000104000004040
theorem epk_20 : ep_20 = edgePack 0xf0f00000f0f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_7
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff000000ff00
def s_21 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_21 : Nat := 0x170000007700
def ep_21 : Nat := 0x600000000000000000000000000000000000000006000000000000001200000022000000140000004400
theorem epk_21 : ep_21 = edgePack 0xff000000ff00 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_9, s_9, 4, g_9)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_9
theorem sub_21 : ∀ b ∈ bds_21, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff000000ff0000
def s_22 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_22 : Nat := 0x17000000770000
def ep_22 : Nat := 0x60000000000000000000000000000000000000000600000000000000120000002200000014000000440000
theorem epk_22 : ep_22 = edgePack 0xff000000ff0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_10, s_10, 4, g_10)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_10
theorem sub_22 : ∀ b ∈ bds_22, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xaaaaaaaa
def s_23 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_23 : Nat := 0x222222a
def ep_23 : Nat := 0x20080000000000200008000000000200000800000000022222200000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_23_2 (Nat.sub p 64)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 64 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) i = true := nj_23_1
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccc
def s_24 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_24 : Nat := 0x444444c
def ep_24 : Nat := 0x40080000000000400008000000000400000800000000000000000000000004444440
theorem epk_24 : ep_24 = edgePack 0xcccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_24_2 (Nat.sub p 64)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 64 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0
def s_25 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_25 : Nat := 0x10707070
def ep_25 : Nat := 0x60000000000000600000000000000000000000000000102020200000000010404040
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00
def s_26 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_26 : Nat := 0x17007700
def ep_26 : Nat := 0x60000000000000000000000000000600000000000000120022000000000014004400
theorem epk_26 : ep_26 = edgePack 0xff00ff00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_8
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00000000
def s_27 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_27 : Nat := 0x17007700000000
def ep_27 : Nat := 0x60000000000000000000000000000600000000000000120022000000000014004400000000
theorem epk_27 : ep_27 = edgePack 0xff00ff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_10, s_10, 4, g_10)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_10
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000
def s_28 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_28 : Nat := 0x17770000
def ep_28 : Nat := 0x600000000000000600000000000000122200000000000014440000
theorem epk_28 : ep_28 = edgePack 0xffff0000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_8
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff00000000
def s_29 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_29 : Nat := 0x177700000000
def ep_29 : Nat := 0x6000000000000006000000000000001222000000000000144400000000
theorem epk_29 : ep_29 = edgePack 0xffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_9
theorem sub_29 : ∀ b ∈ bds_29, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xaaaaaaaaaaaaaaaa
def s_30 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_30 : Nat := 0x20202220222222a
def ep_30 : Nat := 0x20200800000020000020080000002000200008020202000200000802020222022222200000000000000000
theorem epk_30 : ep_30 = edgePack 0xaaaaaaaaaaaaaaaa g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_18, s_18, 6, g_18), (m_23, s_23, 6, g_23), (m_13, s_13, 5, g_13), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_18
  · exact lb_23
  · exact lb_13
  · exact lb_11
  · exact lb_0
theorem sub_30 : ∀ b ∈ bds_30, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xce067033819c0b07d802c01543a80d306903441a00cf067813c09e04f027812859404a025011c38e047023811c06c894880a6001 0x2435a08cd082225e01296804a5608494803a4e0809281f24600e9080523d0785481d14a0701481b04a0145301903c0600b00483400e0d00482400e0900481400e0500384c03c1100e03c0340b00c01c0280f00902c02007016352054d281425204c928121520445281005e0121680485602c1480384e01c1280604600e1080503d0100b40301d42917d0445b3f915cf84533c8d6cef3533b0d2ce734338c948db24a3408c8c71522e45289e13226c17c9405e23c16c0485a22415c0485620414c6605218813c0384e17012c4804a11411c2e0460a010c038420940fc1a03e05c0cc02032f44d3fc734bea0d1f8f343e2892f73243d448ef4c233d1c52f27143bf04eef713395c48e4b04b87810de503b7640cd0b02300404c0001f 13 8191 6 63 11 2047 22 4194303
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4290a425494250942238820280200789e0781c23b8e0344d0340c11d4701c0430c4210441004001 0x3f3507c4a0f4541e0283a03c72058e007198983103066470c0081891c30120888bc13168262b42452806b4ecd59b9a72934d40492d8905a91cb423164244bc08968260a03c072b8b0551581e2a02c520389c90130a0050401c468288d071240a240 10 1023 4 15 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83886b35229c5306604a1941282314608c110620440804e8dd03626c0c88889002001943006004408000800 0xe4111c0226115c6e2a97c132f01e5d02c0703812112801e410449e079604c2c1183f044aa078e811281a74f34214079300b2500e3904498068e0112501a5b45eb48a5648cab8995605e090b41215aa029530466e08b480fa881ece03c9a06a1c0ca5816c901d8e491185201c2e3704858080fcd12191c4134c 11 2047 5 31 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a0340623c41616b0d60a8340a80500a0130a604c0981096104207c4f81f03a22a6500a014010c10820002 0x1fd183b0443f088e60f1bc1a01c4c72078dc0d1b0163481c77040ee481e0913b02273098e4111bc26370440e078d60b1a00e360446b068d2111a01a402327e264fa179f02e81c4e7b09a0713150253d0467908aea1100e213a03e7107ae00f1b41a858326a05ace07595a432258632b0c21600e28298442d088c00f180261d044 11 2047 5 31 10 1023 19 524287
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfef0bc2a5a8291a4281a0271769c1701c064d455014050140500c8300b12c0b02c0b02c03804801 0xb7352b534ab3252b124aab230a915ea5152a314aa01469f12d9505e7e0525704a2f0462603d9d2609c160930687c060048549a25096020961209045e7c45d4434d03b499934503b4198249212419712295022880540384c3f0440e03c9316c049649203c9102c9001c8e46c8d4608c3608b2508a1507d06c04858870508805c7c16c871648605c850548404c8303c8202c0481c7f1307804477034 10 1023 4 15 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8790320640c80fcdf03a2740d0da0302600a8d502a0502a014010c200384608c01421883004108010001000 0xc0244a4130bf124c645ec4452c2252c124abe232bd15ebc152bb13ea3132ba12d0485a048560384e6304d46045038421b03e110320381aae230b8034ad23031044b6034ae230b4124ad230a2144b2124af234b024eae242ad23aac236aa14ea8142a413aa11369604e7f0425803a30036aa120a7134a7120a8230a6144a4230a2138a1120 11 2047 5 31 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a06536406026005a35815615225014c24c02ef2e02e02c12c0282261260260051040040021020001000000000 0xe245ee0452df25ede252dd23ed3232cd152c114ab1132dc12a0485a048560384e6404d47045038421d03e130320382aa8130da034a413033044d8034b0120af120d5244ae130ad130c0138ac120d9352d734ad625ed4252d324ad2246cb152be14aab130d112a9705e800525904a320462703dce124a8130cc1240383ccf252cd24acb232bc14aca146c913ea5132c812d9c05d0485a048568a0550384e038421c03e120320481ac5044c3124 12 4095 5 31 11 2047 20 1048575
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e99e09e09e09e098382b8208208207c37c06e76e06835695605033ab3a03a0381380269241240240031020020001000 0x81b6081260809608006c02468024647f86001c4c1d84401f4070948628487eb48702587e248621587d9482d05801c5001c4c7d0487c84401c4001c4c7a8440703c7ba387b1381204c0243c7a0387983402430026306d1305c0306ca406a2305b940529300b0401083c78838780340583001e306c1305b0306ba4069a305a9405193001c5c1a8540a8401003c7703876834038300503c75a387513801c5c1a0541184c01c3c748387403401c3001c3c6f24a7324672a3e6a232679526114a599327212a4e85d0245a024564585501c4e01c420f03e0a0320242a70844 12 4095 5 31 10 1023 20 1048575
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805b06b0b580a61d302981481a20d0068014009e0cf0278100f8004001e866e222511008804401e10f003901420610108080001 0x481600e572402a91f04c8f016474072366809f13002018034490122480d148048a0464d4a306951725a8b121454578092b4049568a0a900e53a262951214601ca10104b6220a51004a0209e4381321a059d845fe922df3115f8c8a7c2352dd1a56d096f624a7ae24bd4921e788c72a2a58714a4f09161017efe0bd7a05b0242d5d015c090ad6c053aa82954413c0709d4b04b9c8254d811e4408d1c04301c214680be1e05d0c02301011378941c4490bc150630a41101700b0b0058542a02816c120070800384c8381e424922102900385c2002a00e1320c0910504401c2000e1307c0880384c1e82200e130780883f044 13 8191 6 63 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05c0351ea0cc51462044074ae81d03626c0d05a0340680d01622c0580b0131a60444881101e205c08000800 0x28069d3f3429e81e0240b276039290449d81252917a928a5482315189151c178090b404856a282951011a5008b4303da10175040b67c0593c025038114e8076706913714801c2e4a012240081303449a09c4c8d32606a12f250970a84b4142560792a02c9480e4908c14404124238508104d5178098b404c5699a294c4d6a586ad2834e8e9a6c4c5264e2832613992898c8c485400252104c 11 2047 5 31 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85b03606c0d8189710620bc4e4dc0380700b19412614c088900946204308508a01401883002204000400000 0xb004caf844ae04cad844ad03c0682cab81cac044ab824b5a3152922b505eb485d01c4eb404d01c4ca284ab3846b3045b204401c42b103db082eaf02dae82cac82505822ab01daa358a9a48a9158a805801c50a204490844a702c95844a704c9504494844a815c94154a784ca683ca602c01c1c02444a002c990449f82c5213098044a302c958449e82495044 11 2047 5 31 10 1023 20 1048575
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0253816008020080200621805c5705c1705c1703e0d2340d028ca015441088200080000000 0x17305401c264c01101a0597e16c024b25f4132f80597b01cbca365e1182ee6a176260ba8a85a81b0090b172050b982e5a45b2e42c97105cb802a5bc132dc0796d02c0240e2a04c2ca08930044b0016570090070996303caf81656c092b0038a7020b2890a9804ac60895a024 10 1023 4 15 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9ff03e07a1f41d8ba0f40e814c690520a0340270ce09c138241c8090120240233440880c29802c2580a080a 0x1a7352d29a569097b444a5a124ad012366454b18294ab130cf89560017ad60a54804a9182346c0f7382687f130cd09200e0f33a6a59b34acc918e2852b3028d9713dcb0971f848b0a0ba0485a0242b5d41540709c03842888170480880903593044c889a638910b02618d124ca22f64914b206a58f34ac6118e2c57b142a58913dc409715c488090b40485601c275481366e08a03842880170440880703586360c28b05f81a2d20c004854c18a82a8082f68bd6945d9a9a680ed270468a03b41c08a4c5050700242a9012 11 2047 5 31 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a09a07537407407406e36e06076005a34894804232cb2c02c02a12a01891801421400e30c10a1062041002000 0x1c145edfa296f8d7b7a6a5bc239d0918e6c54b1e295bb13a5a891012168090ac0384eaa026ce0114070840383a8c01705408807099b7044068166e4933702511703c024166d80a36a04804820d411801248168041a7340d11202cc4c0fc240140308a0166cc0a3640480b020d311800e48164041a5340d09202c44c0ae2400385c9302a04c0c226059b0028d781201c08012059ad24cd609400e1724a0a91603c01c166ac0a354048038203f8986a00d0b026124044d301a2c04815e241a3244570982b44c31c270ac120 12 4095 5 31 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xec77603b01d41ce74589d94ec07603b01c84e406242f09684ac25602a05092840420210108078326592049004800288100080001 0x2e2f00f1480b6b403b4202d2f012968094ac05a5201d1ef804c7be253db12102c2900e1281003005c5e01e2901696807485dd23202caf012568092ac05952ee09f76c4c80725a0585201c2500f17c0b8bc03c5b01e2b80f14c078a405b5b02da980ed2c0768605a5b02d2980e92c07487e123302ca900e528070be0585e01c2d80e168070ae0485601c2980e1480707fde03e01c1980e0c80705fda02e01c1180e0880703bbd350e09a4628543282913505c02c2c0161528a0a14a04801c2000e133aa059d7348eb0a400e172620a80384cea02474c110070800384c9782200e1325c0880384c968224c0113a26c1d0260e78b07381b0090d004864e683000e1325808803b40e012464c1237e6b1cb348e5124648563922914905801c2800e13390091c704401c2000e0f37a695c5346e211ce888c73a2a59014ae189d2dc48b0c0ba0485a0242b5dc1540709c038420241d4640b82c045c0044 13 8191 6 63 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05606b01580aa0d502499201900480220904382041020030008003f05f80fc06663205900c805c20a905002411200024000000 0x4a3400e0a1ff45e7f9149fd3527f0d29fb25e01296804a567e89494323d7e44a5eb1212ec0492b03c50c531f70547d80f1f502c2e84c00392012c0c00492400e061f245e7c5149f02527bc929ee15e012568049567b4549ec13e7ac4c84b12d6200c83902c12c4f1e90547a0131e702c01717e1d45e00f16c05c5700f14e1b452016d6e17353858d2c03b4301696e1225384492c03a438348cc0595a00e509871322e448a0b05f8201780585b0121680585701215a0605380414a0003f7e00f9f40334e40c9f302f7a80b9e60231200880381d02005003a5c790951e3128780131dd03c76c0b00382878809003820 13 8191 6 63 11 2047 22 4194303
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf516a435015d3ac0d506a03347941c9064031c1803bd0dd84ec0701ad2d6029474a02500b1e58020310008004002000334006000 0x1717c04c5b01315c05c53012d6e4a353918d2c05b4301296e4525390492c05a438f88cc0495a0165099513231c4880584f00e13a3c04b80412a3b0478e01180584300e10a3703f8c40fa2c0335540ca2b02f8900ba1f0231980880481d00f17803c5d0125680594a6504c8c61228301740485a01215805855012129ff03e5280c9f202e16c0880381d01717803c5d00ed2803b4600e92803a460125680394a6484c8c41220121680485600e11a1c0457f80f9490327c40b85a02200e074038140120f1910306405021a1387f4131fa03c8640e2180345140c18f1407d44e1fc04c00e0500482c30c080c21308544a1f003c7b40b21402884c090540203044c1e71287bc0f18e1303004818d0302fc0800381000e97210254630500be130044481480401640c1eb02c83c0a20e02401c0800381c8311b00596800e560058688141800485400e07005c5e81517405b5d016d5403b49828925fa241824525ed1410121680584a00e1200383262c088bd0128145b00596400e4b2070540160b00481c012568039426284c8bc12201617a0505d01611a0404580c0f9450328080b8540220160758914000e4c143040 13 8191 6 63 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f31c20b3b6760ec167a93520a0538a704e0768e81c1380700b3133260484889102204403d0700c218030006 0x664500cb1300484816b0402000c22502c9000a23f02402c0800595c8105500492c8f41b00582c00e070049500165000385c8101200584001207003c5a016d7805b52810d3805b4d8d09263a2418a0526391410121680584201210003832660088ca01265c5000493058810003a340120a2363528d4d2803a4e8d092a3324600e9096223d8c84a6251213240496303c5885323006c0161722f0548b80f22d02c3204c0049201a80c0039240120622a2528a49280394e8a052a2714600e50a2613e8944c86a12d6580c86c02c1a84f22306c016172220548841322002c 11 2047 4 15 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9602541940614f8502140820d8225f057c0581d600580130c4c013004c012433d307601a0c64118045c1101c3430c042c10a040c70300003 0x3012008040984d4a6034a97c94a5e24a958569e31429741780485a01215a4005200e13a0f04a9701180384200c074031289681325903cbd917ef045bba915ee4453b80d4ad834ab4494ac624ab0c57ebf15eae856c0495aad055c04956ab054e97152a4c53c0394ea3452e7c14a9e451e6914698c50c0394295016e3e05383412de10436780c4d002198806e5b01996004c020110300525612894c1325003c9340b00482895409004820012d6805b4200e93805a4a01691803a420128f6531319484a64d1210121480584a00e5324e14403006004a5a01690a5023200e5380594a0165180394293c4fa4d1320124b40485201612804c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a5b01294c05a4b01690e542330125480594a01213c0384e01212c0484a01211c0584601210c038420120fe5103e0120cc048320120be4c02e01208c048220120759d1408b44e23604c0120500383c6700c19b1409244e23504c8d00f24803891c0d14503033c4c2201288a80f00481400e0b0ce0203344c2441288a40f22802c90c0a2420241500819a03033008004810 14 16383 6 63 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1c0e78ce09c111620440805001f0be07c0f81f03646c0d81b0303600538a01212404808086500600000000 0x27f03c9f80b00801ca3117a8b452a285780495a01255a88152a1c51a6b145a184f68512d6840c4d3021a1006a83019a000627d01601c0467b3489e89200395c9ac522671409ccd12770389d4d32733509c8942711509c01426e13c9b44b26c0189e117804c5a01315a764529d0d6a6f3569acd3a6434d83c1266a0418400e5e4031680084d20119a05300801800e972672549985326513c9904b19f1403444c003120 11 2047 5 31 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0dc1b8322bf37c0f81f03265c4b0550aa04c4698b1122240480710e01441882084008010001000 0x5381329b0894d03ca6416018072ab2bd5515d00ea755253403a994414aaa0a354e516a628801d42a909ed444b5a20626a021a7c0d53c0669d0314c01602c08d2cd62954b14915800ea850e5129409134144a3c0c4dc5126d2894794c9b0a25249726b4a94894ca409e0074b28e03002544a080c4ea5128103139944a240c4dc5127f029369449f80a4d85128269d40b42 11 2047 5 31 10 1023 21 2097151
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42638561084210842106619060580601806018042100400d33408518860108400882008002 0xacc5500394c9cc5100c018af89b004a64af4532bc13caec4b2b946cae1182b7350ad8942ab16c012562b2150ad4182b315caa89b2b2264ac4572b0154abc532ae13c0124b2ad0189cc512a1018a700500394ca944f2a312ca800629b01468c084d5011a945129a014a8c51299014a84532a0144 10 1023 4 15 11 2047 22 4194303
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619609609609607137007006e16c16c06c04b14a04a048148046146046046046046021320020016516014114000a 0xb78512df45eb7514adc35eb6cd4ad5252b2c92ada23a0125680495600e53a9614d9ec5140394200e4ead90395200c4d702198006415011b588d00393cb5cd4ad534ab2492ad4246b4c8f6c415d01256804956ad85540394e00e5080492a69c0c6d20292000865f019050046cf144b348d2d045eb3914acc352b2cd2aca25eb2494ac823d0125680495600e53a9514d9e85140394200e4a9a5031b1c0a45902197806413011b14d82c4260af85a2aa160012552c2050aed17aaa45d9e0d3403b49b04d1403b41b0012640041690084d6011 12 4095 5 31 11 2047 22 4194303
def cc_30_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0298482920807439d0066391223a28e803a00e803808e003020b822c08b002b04a42202480020008001d0c740122c44111004400044000 0x1244a2ff054bf8131ef03c01717f2645e00f16c05c5700f14f24452016d6f20353c7cd2c03b4301696803a42b188cb1d15fc685780595b0125680595701255b18153c4c54b1213fc284fb061339f04c80392d01616e4105384412c038436b80ccdb021c1406f00019bf404c4801101717803c52016d6803b4201697804a5a01295805a5200e8f40595200e529ad031bec0a5ab02101717803c5201694803a4a016568039426b04c80585e0121680485601614af903e6ac0c80381d00f17c05c5e00f16c03c5700f14c03c52016d6c05b5300ed2c03b4301694803a4a00e57c0595e00e56c0395a00e55c0495600e54c0395200e4fefa13e00e4cc0393200e4b40585b01614c0384b00e10da903300e06ef801900e04c03811b6cd42df348b24942d02489e05700595801655288150a305200394000e532f3018bd4d22f424800e5727415400e532f2148bc45100394000e5327214400e532711449cc5100394c9c0512ef360bb8982ed16c0125a004964bb05800394c9bc512eb06000ed02de248b3c522dd358ba4d22ce258ba09228b15800e5400394cb9c522e614400e502e504800e4f2db34ab8cd1ad7252b3092ae223ab145740495a01255ab715500e538039420124eae10395ac0c4d902198406416011 14 16383 6 63 11 2047 22 4194303
def cc_30_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e321e4048073ee419b330660cc19826d4668c11822144088108a102b8504a014020834c680d01a03400e001 0xe4b31e46c0169a003a580165a3171600125500392c01717b1745d016d7405b5500ed271c249c309040495a0165280394800e4caca122c6c1264304137c0471726c01699003a3cc645500593c0124b004a5a00e90ac923201657b1715d01651b16145c544fa881320164b4de021c5006454011b2090003a30a1850004a3400e4a31145ec4114b0f352c38d2b0d25e01296804a56c3094a8623dc2c0a5b00213740466e13ca1893309154c204f3070183704c04912000e0c30445ec0d14ac7232910549e714ac081780485a01215a43052c040f9b003212407438018 11 2047 4 15 11 2047 22 4194303
def cc_30_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c07c3de437901e017705dc07701b4a6d01b016c01b0066198c363018c0592964058056005218c2220408000d4c3010b04281031c003 0x3c5a016d7805b52c58d3805b4dce09273e2410125680594201250003932b5048a14049cf4104e6011b4c90004a30a9050003a340124a33a352ce4d2803a4ece092b3724600e90aa423dcd80a5b3021394046a513ca909333416c01657333154cc84f3310183904c0671200120c2d223288054a1514a00e13a1404acb811803842cb40f9b303219c0746901819c4a32b06c0161732a054ca41322a03c01717c04c5b01315c05c53012d6f46353d08d2c05b4301296805a42b448c80594f00e53b4014bc4c52b3f147cf05180594300e50b3b13fcd44fb30133a5c4c80492d01216e4505384812c058436c40cce3021cbc06f2c019ca004c6601100f17803c5d01296805a4ab408cb1e15d012568049560165540494ac444fa8c13200e4b4e2021c100645b01101717803c5d00ed2803b4601296803a4ab388c80495a01255803946c945171013ea2c4c80392d00e1280384638008703019168044039240124f2cd130b3090323238c3c5330c13cc884e321134a204c2cb240c208e30e14c 14 16383 6 63 11 2047 22 4194303
def cc_30_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc332c1cb031c4c40f100c403100c402e0cb706dc0b3123e48f0204e8101cce518944045311403930660160c54114044c10c1c3000618006 0xd8917b61452d1494b0824ad805780495a01255b44152a144b5bc031d7c064ee0119b44a285238d745530e14cd70061bb1404e84c003840d6517b58452b648c6491527d452b5705e0121680485692014b5602e3b80893a01d4a40a13a138d50151fc04cd4c0b005c5fdc917803c5b01715c03c53dc114805b5a00ed0b6e25fdac97805a5b01296805a5701295b69253d9094803a3d01656f42153c7c52c03943b604c76312bd784a75b1239f04840585b91814e1604b00e10dba031d680af55029d4808d390213b004c05c5e00f14805b5200ed2805a5a00e9080595e012568049560165480392d3ac087500193a404405c5e00f14805b5200ed280595a00e508ea1220161780485a01215805852d380b8e902200e07403c5f01717803c5b00f15c03c5300f14805b5200ed2803a5f01697803a5b00e96803a5701295803a5300e94803a3d01656c0595300e52c0394300e4af4f12900e48c0392101616c0585300e12c0384300e0af4d02900e08c0382139c04c04b5a016d0803a4e01692805a4600e90804a3d0125480594a6e40c74b0296d808404a520169280495a016509b813200e1380584a01611803842d240f9b603201207404c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a520169280494f00e5380494b012528049470165180494300e5080493fd284f8049330124c80492d01216c0485301612c058436d00cc0481bd2006404813012046d7240cc88e33a14c0124900393cb584c2d5240d148e33914cce04f344138d0c4d288130016973162540128f34116c0164f00392c01294005a4000e573161480165000492c 14 16383 6 63 11 2047 22 4194303
def cc_30_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c06300861a0c383020c07929e407805e00721942240410002d4cb01251c940250058f160040610004001000400033400300000000000000 0x2a3128a888e37f16c0165737e154ce85337d01870c50156130012102e12318b454a1a14a00e13a1904ade811803842de40b8f1022558075580285584e37706c016173760548d81337502c01717c04c5b01315c05c53012d6805b4201693c03a4ee2092f6424ae1c91f8424601690c03a420128f40495bd1854f2014b01650ee0131e0c4af80129df048e9712101216e4a05385c12c058437080c77b02bde00a774023554084ef01300f17803c5d012d6805b4adbc97404a5a01295805a5501292803a3db7c4c762129a30485c1031d640a54a02101717803c5d012d6803b4a01296804a5600e91b7124500e8f40394a00e51add131d844a68b12100e128038466fc0c75802952408403a3cdbd1b005b6800ed6005a68da098004a5400e8f005c5eda117405b5d016d5403b4901296805a4a00e92003a32db452744141b704876c049920105be021da0db005b6400ed336a25401693004a3c012d6803b4201697b6825d01691b672450168f6db131d984a6881216f40c765029514086da240a148c003940 14 16383 6 63 11 2047 22 4194303
def cc_30_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf0348dd203480d203480bb5eec0bb02b8dae02b80ae02b80975d837600150c540120c2880a0022187061c007000d3c2830a002800028000 0x4a5a01694803a4a00e90ae823201654803942e7c4fae713200e4b4fc021e78064fa01100ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301653c0494b01650c0393f00e4ec03933e704bf9b12301212c0584300e0ec0383372808f9a01be6404c0495a0165480394a00e509c91323ec4880585200e10b9703e7200cb9602e3e80880381d00ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301252c0594300e4ec03933b9448c0584f01212c0584300e0fc0383b00e0cf9402fe4c08f9201fe4404c03c5f00f17403c5b00f16803c5701315803c5500ed7c05b5e00ed7403b4f00ed3803b4d01296c05a5300e92f7024900e90c03a4100e8ec03a3ae948e7a023800e8d803a3300e8c40495b01654c0394bc905240394300e5040393b00e4eb9d139e604e00393600e4cc03931b9048c0485b01614c0384b86c1240384300e1040383b00e0eb95039e400e00383600e0cc0383171808cf8013012d4805b4a01296805a4200e5380594a016518039420124b4f7021e38064f4011012d4805b4a012568059423d84880384e0161280584600e10b8c02e3d00880481d01317c04c5b01315c04c53012d4805b4a01293c03a4e01292c04a4a01291c05a4601290c03a420128f40495b01254c0594b01650c0492be344a4049230124840485b01214c0584b01610c0482be2c0a404823012084f2013016d7367354012d338926c01693003a3c012d4005b4000e9736724801690004a3c00f16805b5e016d4b6734e016d3404a5a01690804a4000e8cb22149e18506e312186412785041714086e2240a888c004940cc894b2324a00e53b2214ae0851803942a884b5c4031e04064f1011 14 16383 6 63 11 2047 22 4194303
def cc_30_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60ab59ad02b409e3e7809e027029c027009a0a0598102040723dc807201c027001c006e0955924c490024005cd17005c017005c0005c000 0xe133bf044012d3c04b4e00ed2c04b4700ed0c04b4200e92c04a4701290c05a3b0168dc03a3301252c049430164ec03933f0c4afc112301212c048430160ec03833f000afbe02340c04c04c5e01314804a5a01294805a4a00e90aee23200e5680594aef04faec1320124b502021eec064ff01100e533b814400e133b5044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3300e52c0494701250c0593b0164dc03933ee44bfb712301212c048430160ec0383374008fb601bed004c04c5e0131480495a0125480594a00e509cf1324044880385a01612bb203e7340cbb102e3fc0880481d00e133ae04400e133ab044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3301252c049430164ec03933bac48c0384b01211c048430160ec0583700e0cfaf02feb408fac01fea804c03c5f00f17803c5d012d7c04b5e016d7404b4f012d3803b4b00ed2403b43012d0803b4101297804a5b01296404a5301294bc4251ef494004a4b01290c05a3b00e8cc0495e01256c0495901254c04952ee8547b315001252c049430164ec03933ba848c0485e01216c0485901214c04852ec0147a905001212c048430160ec0383373008cfe013012d6805b5200ed2803b4201694803a4200e8f6e9131e9c4a6e712172c0c7a602972008403b4f00ed2c03b4700ed0c05a4f01292c05a4300e8fc03a3b00e8cc0494b01650c0393b00e4cfa412be8c48c0484b01610c0383b00e0cfa202be8408cfd013 14 16383 6 63 11 2047 22 4194303
def cc_30_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x60bb001800a66d30298118d8c04601c9a468220110011e0800400008000000 0xf17c03c5e00f17403b5b012d6803b59012d5c04b5600ed4c03b51012d1c04b46012d1404a5b01694c05a4b01692405a43d9090405a3bdc88e403a330168c40495b01654c0594b01652405943c4c5040593bc984e4039330164c6f612301216c0585301612c0584901610e010410160ee1d03900e0cc0583176008d0a01301317803c52012d6803b4201296803a4200e8f6f5131f404a6f212175c0c7cf02975008404c5e00f14804a5a00e90af423201256803942f344faf213200e4b509021f300650601101317803c52012568039427584c90812201216803842f280f9d4032f240b90602200e07403c5f01317803c5d00f15c03c5500f14c03c5200ed5c04b5600ed5403b4f00ed3803b4d01296c04a5300e92c03a4300e8efce23900e8cc03a3101256c0495300e52c0394300e4efcb13900e4cc03931bc048c0485b01214c0384b00e10c0383bf200e40383300e0c5d202341004c04c5e01314804b5a012d4805b4a00ed0803a5a01692804a3dbbc4c7c6129bb0485d1031f140a5cd02100e533c2144 13 8191 6 63 11 2047 22 4194303
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_30 (Nat.sub p 960)) (cc_30_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_30_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_30_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_30_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_30_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_30_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_30_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_30_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x169fe7929f3c14f908e7cc27de6019f209cf920fbc905de4039005a5f8a4a7c5053d4a51ef895f84513be247df02befc2277c08fa94a1dd93eeec0cf52547b425fdc144ed091f6806fb5089da013ea4a87620fbb105dd4851ea817f5c113aa047d501feac2275404fa90a000b47e9894f4c0a790473d092be8491f420afa1047c8238e789f73c06790273cc92fe6491f3206f99027c8138e581f72c0bb90073c882fe4411f2207f91027c8038005a1f1c0678b253c602ee2c1480292f894d9ba24bdd123f0a50785083ba246dd095f0251b81033ba129df4b66fa5537d031ba123dd015ef211b7905dba029dd4366ea15375059ba02300521ea517b7148ba9452dbe366a497f6c293b6049d492f6d4953524a7b2a5dd9522eca4a765053a9252d4895ebf17b5f8a5af95ed7c0cea44a75c2a9ae018d4891ea40af568bdab452d582f6ac0bb52053a9854d4c166a408c01477a8019d3494e9c0bb4d05200a33d2c14e904fb4907da4019004a5e50d4f43471a1938d0c9a650d2f412d99414bca0a3e7a9073d08394146ca09fe6cd4b366959b24acd92366c0a72827d9896ccc4aa6624f33103194133ca00de5a11b2d07d94019ca4366521532909994013004a1dfb17b2528b7ec52c851c6424e3212697eb53bf5a5e3d1b2fd2bf8da49c6c24dfa57b192a97e953c50aee285171427d8a019bf4a95fa4ff0b8bd85c52c2da9616d2b0b4bd85a52c2c14dfa4fb072a98393cc1c0c5fa4cefd03780c5ec062960217b0107d7e819bf82a5fc132fd0260093bbec14df04faf907d7c01900499cb117ef169178a48bcc0c5e2522f12892c45bbadb05d6982eb2d975960bac304b115ee569172a48b94a45ca512e50912c453b85a35c28eae10732c352b662f5bc512d98a56cb5eb65a95b28ead90732c34ab49a95ac8d2d269569246b491eda40a6584a563c5eb3ca258f14acd46963b52b1da558e97ac74a563a3db1c14cb092ac46c162260960afd84142c068b60049960af5769b2bb2995d93caec964b056eb58d95ac60ad5a856a942b50c12c157accae55a992ad2b956954ab4a655a4f2ad0312c153a60af5305769829b4c146a60a2d30512a52894c13da8ca25304b6a029950144a600d530066980314c84ca64225320f2990594c016960a9528d62944b14a048960a7d1c9728e2994713ca3ca651c062582973ec5e9f6294fa57a890313e9529f4a34fa4f67d25b3e81a9f40cd02d3a816853e8189f81e4fc0b27d02d2c14a9e9a44f49225828f3545e9dc1c4d514a756993535a9c1a84e0942702a1380509a9ab4d84f26c259360189a9a74d41065828d3414c9912a4c8532642793212c960a1cb006e5c6a52e34a971294b892a5c0bd2e0469600ccb2132590792c01300491caa4a2550492623394898ca44a64c07d26a329349f49c5124d2652602e00425c3ed4e472712383891c1a43ed2e1f4a721128908144840921f4971f8288fc1243e8ce3d0d90f84b87c23c72906392830f84687c1fc64d4a326951924a8c9234644a61f07d1686c8b42a45a0f22d0590f83387c17c4a94a254951294a894a344a4fa252650f82e88036440152200991002c87c1180210de68bd0e04579a294304e2180710c034799a9bccd2e132510982884c123cc94de6497072548381441c091e64670646c7982fc1292609292f305e81c2a3cc14e020bb010458081f4040b9e60a4f303f7e62f3f3149f96a4fcb4a7e52f3f2949f9252f303e7d42a3ea0f1f5058f303379817bd7179eb8a4f5a527ad253d6579eb2a4f593e7ac993cc0b9e70a8f384c79c163cc08c01076f1254788943c4091da466ef93177c94bb40f9db464ed93e76c993b40b8010668645f74da43a6521d5058e984874c2221916dcd6c0e6a60734b039a1b1cd0c08645771da438e921c7290e384871c2221914dc368ce1a3970c9d218d49bb8bce00446ee29376d79bb6a4dda396ec9d218d29b5498da9286dc2236a0a1b50488625b6c8143640910c4a6d78286bc1221892daa498d51286a8143540910c486d403467da934c0d19f694cfa5e68d2233e9499f494cfa4667c952188c5966a4ce134659a533449196462cb1466589eb2c4b90c2a4c445e64c2231114991268c4352621a531a9118d248c4231620af3105498827ac412e430a530ad81852c08605f60ca8300d1580292c01214302f2f65b17b098bd82c5ec0e21816d758d8bac605d5a82ea981752a0860575cc2e2da5916d0b8b68545b4262da0f16d0588605355918aac179560baab04d558232ac11565242ab04458c222ac0f55605caf84c57c222ac0b556058ad04c568222b40f15604aab84455c122ac0750c0a4a9358549242a45610c09ea615c5302629c1314c078a602c43025a751793a8a49d2314e82f28c0b13a0a49d0464e81ea740b93a05a9fb4e4fda12740b13d0789d0254ec122740750c0949bb484dca421811d238bc9a13848e29264d31236b496b504b52825a5412d0a091b564a41e2520b12903891b4e48ca0a464e5232629223848c90a18119210988e9544742623a0b11d0388604346da02180bd106a48834a4412d220909102bc88152440a5220519100a48804a4301721a1310d058860230041180517d054908294841c1e20a121050880145b3fdb01fe980ff2c07f86c3fc3000515cf96907ca483e4a41f2120f9088014533cd1c1e64e0f5088798383cc1a004d6cf007078034009a99da0e0ed0680134b3a11c1d04e0e807074034009a19c8918e447c7212a009291b9178e10886e4523712f1b8948dc47c6e12a009251b40d0d16a46c034345a51a2978d548868a52345251a2918d1254012323212919c490c84946612432119190518c827c6412d008a9175178c50885d45230c92174948ba4945fa442fc921748c8ba2bc5d1522e89f1744b4022945c03427da916c0d09f6945a12427d291644909f4945624e2bd1a158908ac4745623627d181544809f2bc5323029c9014c5109f2a45223027ca51424e0a12404f94627c968044c89c4c04e1600082f9349409568a4aa492549112c480950440105e240b61200f0900584801c0082d9151b08a8c04536022928114540020ae4405c208b2104170820a84104c2081e1040b0020a633a321fd180ce4c8670bc3385d19c268ce1186708a3b1221dc900ec088670883383e1c8260e41106707a3383c1b8260dc1106706a358441ac1a0ce0b4680883403419c0e8041486369031a5818cac00413c5d2b83004c174260ba0f05d0580104b1262f093148494642c230124990921785507824852124230920f84907a27b4e13da10920f04906a26034124168940d04903a0104a1192408c5200208e17c5e10d1c05f1484169817b5a0f1a80789403c2a01e0500bdab0700f0380581c01c0bda705e9042f47217a310cd1c05e48830470181200bc110041182d098149540a41e0520b029038010430992004c5000207e0db5a06da10369781b4a40da4a06d230365481b2940d85206c250040f8180780c02c00819806d480369401a5200d25006548032940185e030220180f00c0580601c00c290100f0080580401c00c250061180307a0182d00c0e8040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 978 bds_30 (dagTraceF m_30 s_30 8 f_30) (cur_30 0) s_30 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 736 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_23 : treeBlockF 736 768 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_24 : treeBlockF 768 800 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_25 : treeBlockF 800 832 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_26 : treeBlockF 832 864 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_27 : treeBlockF 864 896 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_28 : treeBlockF 896 928 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_29 : treeBlockF 928 960 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_30 : treeBlockF 960 978 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nj_30_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_22 (fun _ h1 h2 => treeBlockF_at nb_30_23 h1 h2)
theorem nj_30_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_23 (fun _ h1 h2 => treeBlockF_at nb_30_24 h1 h2)
theorem nj_30_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_24 (fun _ h1 h2 => treeBlockF_at nb_30_25 h1 h2)
theorem nj_30_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_25 (fun _ h1 h2 => treeBlockF_at nb_30_26 h1 h2)
theorem nj_30_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_26 (fun _ h1 h2 => treeBlockF_at nb_30_27 h1 h2)
theorem nj_30_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_27 (fun _ h1 h2 => treeBlockF_at nb_30_28 h1 h2)
theorem nj_30_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_28 (fun _ h1 h2 => treeBlockF_at nb_30_29 h1 h2)
theorem nj_30_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_29 (fun _ h1 h2 => treeBlockF_at nb_30_30 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 978 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := nj_30_30
theorem lb_30 : LowerBin m_30 s_30 g_30 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xcccccccccccccccc
def s_31 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_31 : Nat := 0x40404440444444c
def ep_31 : Nat := 0x40400800000040000040080000004000400008040404000400000800000000000000000404044404444440
theorem epk_31 : ep_31 = edgePack 0xcccccccccccccccc g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16), (m_19, s_19, 6, g_19), (m_24, s_24, 6, g_24), (m_14, s_14, 5, g_14), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_19
  · exact lb_24
  · exact lb_14
  · exact lb_12
  · exact lb_1
theorem sub_31 : ∀ b ∈ bds_31, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xce067033819c0b07d802c01543a80d306903441a00cf067813c09e04f027812859404a025011c38e047023811c06c894880a6001 0x2435a08cd082225e01296804a5608494803a4e0809281f24600e9080523d0785481d14a0701481b04a0145301903c0600b00483400e0d00482400e0900481400e0500384c03c1100e03c0340b00c01c0280f00902c02007016352054d281425204c928121520445281005e0121680485602c1480384e01c1280604600e1080503d0100b40301d42917d0445b3f915cf84533c8d6cef3533b0d2ce734338c948db24a3408c8c71522e45289e13226c17c9405e23c16c0485a22415c0485620414c6605218813c0384e17012c4804a11411c2e0460a010c038420940fc1a03e05c0cc02032f44d3fc734bea0d1f8f343e2892f73243d448ef4c233d1c52f27143bf04eef713395c48e4b04b87810de503b7640cd0b02300404c0001f 13 8191 6 63 11 2047 22 4194303
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4290a425494250942238820280200789e0781c23b8e0344d0340c11d4701c0430c4210441004001 0x3f3507c4a0f4541e0283a03c72058e007198983103066470c0081891c30120888bc13168262b42452806b4ecd59b9a72934d40492d8905a91cb423164244bc08968260a03c072b8b0551581e2a02c520389c90130a0050401c468288d071240a240 10 1023 4 15 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83886b35229c5306604a1941282314608c110620440804e8dd03626c0c88889002001943006004408000800 0xe4111c0226115c6e2a97c132f01e5d02c0703812112801e410449e079604c2c1183f044aa078e811281a74f34214079300b2500e3904498068e0112501a5b45eb48a5648cab8995605e090b41215aa029530466e08b480fa881ece03c9a06a1c0ca5816c901d8e491185201c2e3704858080fcd12191c4134c 11 2047 5 31 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a0340623c41616b0d60a8340a80500a0130a604c0981096104207c4f81f03a22a6500a014010c10820002 0x1fd183b0443f088e60f1bc1a01c4c72078dc0d1b0163481c77040ee481e0913b02273098e4111bc26370440e078d60b1a00e360446b068d2111a01a402327e264fa179f02e81c4e7b09a0713150253d0467908aea1100e213a03e7107ae00f1b41a858326a05ace07595a432258632b0c21600e28298442d088c00f180261d044 11 2047 5 31 10 1023 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfef0bc2a5a8291a4281a0271769c1701c064d455014050140500c8300b12c0b02c0b02c03804801 0xb7352b534ab3252b124aab230a915ea5152a314aa01469f12d9505e7e0525704a2f0462603d9d2609c160930687c060048549a25096020961209045e7c45d4434d03b499934503b4198249212419712295022880540384c3f0440e03c9316c049649203c9102c9001c8e46c8d4608c3608b2508a1507d06c04858870508805c7c16c871648605c850548404c8303c8202c0481c7f1307804477034 10 1023 4 15 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8790320640c80fcdf03a2740d0da0302600a8d502a0502a014010c200384608c01421883004108010001000 0xc0244a4130bf124c645ec4452c2252c124abe232bd15ebc152bb13ea3132ba12d0485a048560384e6304d46045038421b03e110320381aae230b8034ad23031044b6034ae230b4124ad230a2144b2124af234b024eae242ad23aac236aa14ea8142a413aa11369604e7f0425803a30036aa120a7134a7120a8230a6144a4230a2138a1120 11 2047 5 31 11 2047 20 1048575
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a06536406026005a35815615225014c24c02ef2e02e02c12c0282261260260051040040021020001000000000 0xe245ee0452df25ede252dd23ed3232cd152c114ab1132dc12a0485a048560384e6404d47045038421d03e130320382aa8130da034a413033044d8034b0120af120d5244ae130ad130c0138ac120d9352d734ad625ed4252d324ad2246cb152be14aab130d112a9705e800525904a320462703dce124a8130cc1240383ccf252cd24acb232bc14aca146c913ea5132c812d9c05d0485a048568a0550384e038421c03e120320481ac5044c3124 12 4095 5 31 11 2047 20 1048575
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e99e09e09e09e098382b8208208207c37c06e76e06835695605033ab3a03a0381380269241240240031020020001000 0x81b6081260809608006c02468024647f86001c4c1d84401f4070948628487eb48702587e248621587d9482d05801c5001c4c7d0487c84401c4001c4c7a8440703c7ba387b1381204c0243c7a0387983402430026306d1305c0306ca406a2305b940529300b0401083c78838780340583001e306c1305b0306ba4069a305a9405193001c5c1a8540a8401003c7703876834038300503c75a387513801c5c1a0541184c01c3c748387403401c3001c3c6f24a7324672a3e6a232679526114a599327212a4e85d0245a024564585501c4e01c420f03e0a0320242a70844 12 4095 5 31 10 1023 20 1048575
def cc_31_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805b06b0b580a61d302981481a20d0068014009e0cf0278100f8004001e866e222511008804401e10f003901420610108080001 0x481600e572402a91f04c8f016474072366809f13002018034490122480d148048a0464d4a306951725a8b121454578092b4049568a0a900e53a262951214601ca10104b6220a51004a0209e4381321a059d845fe922df3115f8c8a7c2352dd1a56d096f624a7ae24bd4921e788c72a2a58714a4f09161017efe0bd7a05b0242d5d015c090ad6c053aa82954413c0709d4b04b9c8254d811e4408d1c04301c214680be1e05d0c02301011378941c4490bc150630a41101700b0b0058542a02816c120070800384c8381e424922102900385c2002a00e1320c0910504401c2000e1307c0880384c1e82200e130780883f044 13 8191 6 63 11 2047 21 2097151
def cc_31_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05c0351ea0cc51462044074ae81d03626c0d05a0340680d01622c0580b0131a60444881101e205c08000800 0x28069d3f3429e81e0240b276039290449d81252917a928a5482315189151c178090b404856a282951011a5008b4303da10175040b67c0593c025038114e8076706913714801c2e4a012240081303449a09c4c8d32606a12f250970a84b4142560792a02c9480e4908c14404124238508104d5178098b404c5699a294c4d6a586ad2834e8e9a6c4c5264e2832613992898c8c485400252104c 11 2047 5 31 11 2047 21 2097151
def cc_31_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85b03606c0d8189710620bc4e4dc0380700b19412614c088900946204308508a01401883002204000400000 0xb004caf844ae04cad844ad03c0682cab81cac044ab824b5a3152922b505eb485d01c4eb404d01c4ca284ab3846b3045b204401c42b103db082eaf02dae82cac82505822ab01daa358a9a48a9158a805801c50a204490844a702c95844a704c9504494844a815c94154a784ca683ca602c01c1c02444a002c990449f82c5213098044a302c958449e82495044 11 2047 5 31 10 1023 20 1048575
def cc_31_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0253816008020080200621805c5705c1705c1703e0d2340d028ca015441088200080000000 0x17305401c264c01101a0597e16c024b25f4132f80597b01cbca365e1182ee6a176260ba8a85a81b0090b172050b982e5a45b2e42c97105cb802a5bc132dc0796d02c0240e2a04c2ca08930044b0016570090070996303caf81656c092b0038a7020b2890a9804ac60895a024 10 1023 4 15 11 2047 21 2097151
def cc_31_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9ff03e07a1f41d8ba0f40e814c690520a0340270ce09c138241c8090120240233440880c29802c2580a080a 0x1a7352d29a569097b444a5a124ad012366454b18294ab130cf89560017ad60a54804a9182346c0f7382687f130cd09200e0f33a6a59b34acc918e2852b3028d9713dcb0971f848b0a0ba0485a0242b5d41540709c03842888170480880903593044c889a638910b02618d124ca22f64914b206a58f34ac6118e2c57b142a58913dc409715c488090b40485601c275481366e08a03842880170440880703586360c28b05f81a2d20c004854c18a82a8082f68bd6945d9a9a680ed270468a03b41c08a4c5050700242a9012 11 2047 5 31 11 2047 21 2097151
def cc_31_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a09a07537407407406e36e06076005a34894804232cb2c02c02a12a01891801421400e30c10a1062041002000 0x1c145edfa296f8d7b7a6a5bc239d0918e6c54b1e295bb13a5a891012168090ac0384eaa026ce0114070840383a8c01705408807099b7044068166e4933702511703c024166d80a36a04804820d411801248168041a7340d11202cc4c0fc240140308a0166cc0a3640480b020d311800e48164041a5340d09202c44c0ae2400385c9302a04c0c226059b0028d781201c08012059ad24cd609400e1724a0a91603c01c166ac0a354048038203f8986a00d0b026124044d301a2c04815e241a3244570982b44c31c270ac120 12 4095 5 31 11 2047 21 2097151
def cc_31_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xec77603b01d41ce74589d94ec07603b01c84e406242f09684ac25602a05092840420210108078326592049004800288100080001 0x2e2f00f1480b6b403b4202d2f012968094ac05a5201d1ef804c7be253db12102c2900e1281003005c5e01e2901696807485dd23202caf012568092ac05952ee09f76c4c80725a0585201c2500f17c0b8bc03c5b01e2b80f14c078a405b5b02da980ed2c0768605a5b02d2980e92c07487e123302ca900e528070be0585e01c2d80e168070ae0485601c2980e1480707fde03e01c1980e0c80705fda02e01c1180e0880703bbd350e09a4628543282913505c02c2c0161528a0a14a04801c2000e133aa059d7348eb0a400e172620a80384cea02474c110070800384c9782200e1325c0880384c968224c0113a26c1d0260e78b07381b0090d004864e683000e1325808803b40e012464c1237e6b1cb348e5124648563922914905801c2800e13390091c704401c2000e0f37a695c5346e211ce888c73a2a59014ae189d2dc48b0c0ba0485a0242b5dc1540709c038420241d4640b82c045c0044 13 8191 6 63 11 2047 21 2097151
def cc_31_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05606b01580aa0d502499201900480220904382041020030008003f05f80fc06663205900c805c20a905002411200024000000 0x4a3400e0a1ff45e7f9149fd3527f0d29fb25e01296804a567e89494323d7e44a5eb1212ec0492b03c50c531f70547d80f1f502c2e84c00392012c0c00492400e061f245e7c5149f02527bc929ee15e012568049567b4549ec13e7ac4c84b12d6200c83902c12c4f1e90547a0131e702c01717e1d45e00f16c05c5700f14e1b452016d6e17353858d2c03b4301696e1225384492c03a438348cc0595a00e509871322e448a0b05f8201780585b0121680585701215a0605380414a0003f7e00f9f40334e40c9f302f7a80b9e60231200880381d02005003a5c790951e3128780131dd03c76c0b00382878809003820 13 8191 6 63 11 2047 22 4194303
def cc_31_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf516a435015d3ac0d506a03347941c9064031c1803bd0dd84ec0701ad2d6029474a02500b1e58020310008004002000334006000 0x1717c04c5b01315c05c53012d6e4a353918d2c05b4301296e4525390492c05a438f88cc0495a0165099513231c4880584f00e13a3c04b80412a3b0478e01180584300e10a3703f8c40fa2c0335540ca2b02f8900ba1f0231980880481d00f17803c5d0125680594a6504c8c61228301740485a01215805855012129ff03e5280c9f202e16c0880381d01717803c5d00ed2803b4600e92803a460125680394a6484c8c41220121680485600e11a1c0457f80f9490327c40b85a02200e074038140120f1910306405021a1387f4131fa03c8640e2180345140c18f1407d44e1fc04c00e0500482c30c080c21308544a1f003c7b40b21402884c090540203044c1e71287bc0f18e1303004818d0302fc0800381000e97210254630500be130044481480401640c1eb02c83c0a20e02401c0800381c8311b00596800e560058688141800485400e07005c5e81517405b5d016d5403b49828925fa241824525ed1410121680584a00e1200383262c088bd0128145b00596400e4b2070540160b00481c012568039426284c8bc12201617a0505d01611a0404580c0f9450328080b8540220160758914000e4c143040 13 8191 6 63 11 2047 22 4194303
def cc_31_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f31c20b3b6760ec167a93520a0538a704e0768e81c1380700b3133260484889102204403d0700c218030006 0x664500cb1300484816b0402000c22502c9000a23f02402c0800595c8105500492c8f41b00582c00e070049500165000385c8101200584001207003c5a016d7805b52810d3805b4d8d09263a2418a0526391410121680584201210003832660088ca01265c5000493058810003a340120a2363528d4d2803a4e8d092a3324600e9096223d8c84a6251213240496303c5885323006c0161722f0548b80f22d02c3204c0049201a80c0039240120622a2528a49280394e8a052a2714600e50a2613e8944c86a12d6580c86c02c1a84f22306c016172220548841322002c 11 2047 4 15 11 2047 22 4194303
def cc_31_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9602541940614f8502140820d8225f057c0581d600580130c4c013004c012433d307601a0c64118045c1101c3430c042c10a040c70300003 0x3012008040984d4a6034a97c94a5e24a958569e31429741780485a01215a4005200e13a0f04a9701180384200c074031289681325903cbd917ef045bba915ee4453b80d4ad834ab4494ac624ab0c57ebf15eae856c0495aad055c04956ab054e97152a4c53c0394ea3452e7c14a9e451e6914698c50c0394295016e3e05383412de10436780c4d002198806e5b01996004c020110300525612894c1325003c9340b00482895409004820012d6805b4200e93805a4a01691803a420128f6531319484a64d1210121480584a00e5324e14403006004a5a01690a5023200e5380594a0165180394293c4fa4d1320124b40485201612804c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a5b01294c05a4b01690e542330125480594a01213c0384e01212c0484a01211c0584601210c038420120fe5103e0120cc048320120be4c02e01208c048220120759d1408b44e23604c0120500383c6700c19b1409244e23504c8d00f24803891c0d14503033c4c2201288a80f00481400e0b0ce0203344c2441288a40f22802c90c0a2420241500819a03033008004810 14 16383 6 63 11 2047 22 4194303
def cc_31_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1c0e78ce09c111620440805001f0be07c0f81f03646c0d81b0303600538a01212404808086500600000000 0x27f03c9f80b00801ca3117a8b452a285780495a01255a88152a1c51a6b145a184f68512d6840c4d3021a1006a83019a000627d01601c0467b3489e89200395c9ac522671409ccd12770389d4d32733509c8942711509c01426e13c9b44b26c0189e117804c5a01315a764529d0d6a6f3569acd3a6434d83c1266a0418400e5e4031680084d20119a05300801800e972672549985326513c9904b19f1403444c003120 11 2047 5 31 11 2047 22 4194303
def cc_31_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0dc1b8322bf37c0f81f03265c4b0550aa04c4698b1122240480710e01441882084008010001000 0x5381329b0894d03ca6416018072ab2bd5515d00ea755253403a994414aaa0a354e516a628801d42a909ed444b5a20626a021a7c0d53c0669d0314c01602c08d2cd62954b14915800ea850e5129409134144a3c0c4dc5126d2894794c9b0a25249726b4a94894ca409e0074b28e03002544a080c4ea5128103139944a240c4dc5127f029369449f80a4d85128269d40b42 11 2047 5 31 10 1023 21 2097151
def cc_31_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42638561084210842106619060580601806018042100400d33408518860108400882008002 0xacc5500394c9cc5100c018af89b004a64af4532bc13caec4b2b946cae1182b7350ad8942ab16c012562b2150ad4182b315caa89b2b2264ac4572b0154abc532ae13c0124b2ad0189cc512a1018a700500394ca944f2a312ca800629b01468c084d5011a945129a014a8c51299014a84532a0144 10 1023 4 15 11 2047 22 4194303
def cc_31_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619609609609607137007006e16c16c06c04b14a04a048148046146046046046046021320020016516014114000a 0xb78512df45eb7514adc35eb6cd4ad5252b2c92ada23a0125680495600e53a9614d9ec5140394200e4ead90395200c4d702198006415011b588d00393cb5cd4ad534ab2492ad4246b4c8f6c415d01256804956ad85540394e00e5080492a69c0c6d20292000865f019050046cf144b348d2d045eb3914acc352b2cd2aca25eb2494ac823d0125680495600e53a9514d9e85140394200e4a9a5031b1c0a45902197806413011b14d82c4260af85a2aa160012552c2050aed17aaa45d9e0d3403b49b04d1403b41b0012640041690084d6011 12 4095 5 31 11 2047 22 4194303
def cc_31_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0298482920807439d0066391223a28e803a00e803808e003020b822c08b002b04a42202480020008001d0c740122c44111004400044000 0x1244a2ff054bf8131ef03c01717f2645e00f16c05c5700f14f24452016d6f20353c7cd2c03b4301696803a42b188cb1d15fc685780595b0125680595701255b18153c4c54b1213fc284fb061339f04c80392d01616e4105384412c038436b80ccdb021c1406f00019bf404c4801101717803c52016d6803b4201697804a5a01295805a5200e8f40595200e529ad031bec0a5ab02101717803c5201694803a4a016568039426b04c80585e0121680485601614af903e6ac0c80381d00f17c05c5e00f16c03c5700f14c03c52016d6c05b5300ed2c03b4301694803a4a00e57c0595e00e56c0395a00e55c0495600e54c0395200e4fefa13e00e4cc0393200e4b40585b01614c0384b00e10da903300e06ef801900e04c03811b6cd42df348b24942d02489e05700595801655288150a305200394000e532f3018bd4d22f424800e5727415400e532f2148bc45100394000e5327214400e532711449cc5100394c9c0512ef360bb8982ed16c0125a004964bb05800394c9bc512eb06000ed02de248b3c522dd358ba4d22ce258ba09228b15800e5400394cb9c522e614400e502e504800e4f2db34ab8cd1ad7252b3092ae223ab145740495a01255ab715500e538039420124eae10395ac0c4d902198406416011 14 16383 6 63 11 2047 22 4194303
def cc_31_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e321e4048073ee419b330660cc19826d4668c11822144088108a102b8504a014020834c680d01a03400e001 0xe4b31e46c0169a003a580165a3171600125500392c01717b1745d016d7405b5500ed271c249c309040495a0165280394800e4caca122c6c1264304137c0471726c01699003a3cc645500593c0124b004a5a00e90ac923201657b1715d01651b16145c544fa881320164b4de021c5006454011b2090003a30a1850004a3400e4a31145ec4114b0f352c38d2b0d25e01296804a56c3094a8623dc2c0a5b00213740466e13ca1893309154c204f3070183704c04912000e0c30445ec0d14ac7232910549e714ac081780485a01215a43052c040f9b003212407438018 11 2047 4 15 11 2047 22 4194303
def cc_31_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c07c3de437901e017705dc07701b4a6d01b016c01b0066198c363018c0592964058056005218c2220408000d4c3010b04281031c003 0x3c5a016d7805b52c58d3805b4dce09273e2410125680594201250003932b5048a14049cf4104e6011b4c90004a30a9050003a340124a33a352ce4d2803a4ece092b3724600e90aa423dcd80a5b3021394046a513ca909333416c01657333154cc84f3310183904c0671200120c2d223288054a1514a00e13a1404acb811803842cb40f9b303219c0746901819c4a32b06c0161732a054ca41322a03c01717c04c5b01315c05c53012d6f46353d08d2c05b4301296805a42b448c80594f00e53b4014bc4c52b3f147cf05180594300e50b3b13fcd44fb30133a5c4c80492d01216e4505384812c058436c40cce3021cbc06f2c019ca004c6601100f17803c5d01296805a4ab408cb1e15d012568049560165540494ac444fa8c13200e4b4e2021c100645b01101717803c5d00ed2803b4601296803a4ab388c80495a01255803946c945171013ea2c4c80392d00e1280384638008703019168044039240124f2cd130b3090323238c3c5330c13cc884e321134a204c2cb240c208e30e14c 14 16383 6 63 11 2047 22 4194303
def cc_31_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc332c1cb031c4c40f100c403100c402e0cb706dc0b3123e48f0204e8101cce518944045311403930660160c54114044c10c1c3000618006 0xd8917b61452d1494b0824ad805780495a01255b44152a144b5bc031d7c064ee0119b44a285238d745530e14cd70061bb1404e84c003840d6517b58452b648c6491527d452b5705e0121680485692014b5602e3b80893a01d4a40a13a138d50151fc04cd4c0b005c5fdc917803c5b01715c03c53dc114805b5a00ed0b6e25fdac97805a5b01296805a5701295b69253d9094803a3d01656f42153c7c52c03943b604c76312bd784a75b1239f04840585b91814e1604b00e10dba031d680af55029d4808d390213b004c05c5e00f14805b5200ed2805a5a00e9080595e012568049560165480392d3ac087500193a404405c5e00f14805b5200ed280595a00e508ea1220161780485a01215805852d380b8e902200e07403c5f01717803c5b00f15c03c5300f14805b5200ed2803a5f01697803a5b00e96803a5701295803a5300e94803a3d01656c0595300e52c0394300e4af4f12900e48c0392101616c0585300e12c0384300e0af4d02900e08c0382139c04c04b5a016d0803a4e01692805a4600e90804a3d0125480594a6e40c74b0296d808404a520169280495a016509b813200e1380584a01611803842d240f9b603201207404c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a520169280494f00e5380494b012528049470165180494300e5080493fd284f8049330124c80492d01216c0485301612c058436d00cc0481bd2006404813012046d7240cc88e33a14c0124900393cb584c2d5240d148e33914cce04f344138d0c4d288130016973162540128f34116c0164f00392c01294005a4000e573161480165000492c 14 16383 6 63 11 2047 22 4194303
def cc_31_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c06300861a0c383020c07929e407805e00721942240410002d4cb01251c940250058f160040610004001000400033400300000000000000 0x2a3128a888e37f16c0165737e154ce85337d01870c50156130012102e12318b454a1a14a00e13a1904ade811803842de40b8f1022558075580285584e37706c016173760548d81337502c01717c04c5b01315c05c53012d6805b4201693c03a4ee2092f6424ae1c91f8424601690c03a420128f40495bd1854f2014b01650ee0131e0c4af80129df048e9712101216e4a05385c12c058437080c77b02bde00a774023554084ef01300f17803c5d012d6805b4adbc97404a5a01295805a5501292803a3db7c4c762129a30485c1031d640a54a02101717803c5d012d6803b4a01296804a5600e91b7124500e8f40394a00e51add131d844a68b12100e128038466fc0c75802952408403a3cdbd1b005b6800ed6005a68da098004a5400e8f005c5eda117405b5d016d5403b4901296805a4a00e92003a32db452744141b704876c049920105be021da0db005b6400ed336a25401693004a3c012d6803b4201697b6825d01691b672450168f6db131d984a6881216f40c765029514086da240a148c003940 14 16383 6 63 11 2047 22 4194303
def cc_31_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf0348dd203480d203480bb5eec0bb02b8dae02b80ae02b80975d837600150c540120c2880a0022187061c007000d3c2830a002800028000 0x4a5a01694803a4a00e90ae823201654803942e7c4fae713200e4b4fc021e78064fa01100ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301653c0494b01650c0393f00e4ec03933e704bf9b12301212c0584300e0ec0383372808f9a01be6404c0495a0165480394a00e509c91323ec4880585200e10b9703e7200cb9602e3e80880381d00ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301252c0594300e4ec03933b9448c0584f01212c0584300e0fc0383b00e0cf9402fe4c08f9201fe4404c03c5f00f17403c5b00f16803c5701315803c5500ed7c05b5e00ed7403b4f00ed3803b4d01296c05a5300e92f7024900e90c03a4100e8ec03a3ae948e7a023800e8d803a3300e8c40495b01654c0394bc905240394300e5040393b00e4eb9d139e604e00393600e4cc03931b9048c0485b01614c0384b86c1240384300e1040383b00e0eb95039e400e00383600e0cc0383171808cf8013012d4805b4a01296805a4200e5380594a016518039420124b4f7021e38064f4011012d4805b4a012568059423d84880384e0161280584600e10b8c02e3d00880481d01317c04c5b01315c04c53012d4805b4a01293c03a4e01292c04a4a01291c05a4601290c03a420128f40495b01254c0594b01650c0492be344a4049230124840485b01214c0584b01610c0482be2c0a404823012084f2013016d7367354012d338926c01693003a3c012d4005b4000e9736724801690004a3c00f16805b5e016d4b6734e016d3404a5a01690804a4000e8cb22149e18506e312186412785041714086e2240a888c004940cc894b2324a00e53b2214ae0851803942a884b5c4031e04064f1011 14 16383 6 63 11 2047 22 4194303
def cc_31_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60ab59ad02b409e3e7809e027029c027009a0a0598102040723dc807201c027001c006e0955924c490024005cd17005c017005c0005c000 0xe133bf044012d3c04b4e00ed2c04b4700ed0c04b4200e92c04a4701290c05a3b0168dc03a3301252c049430164ec03933f0c4afc112301212c048430160ec03833f000afbe02340c04c04c5e01314804a5a01294805a4a00e90aee23200e5680594aef04faec1320124b502021eec064ff01100e533b814400e133b5044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3300e52c0494701250c0593b0164dc03933ee44bfb712301212c048430160ec0383374008fb601bed004c04c5e0131480495a0125480594a00e509cf1324044880385a01612bb203e7340cbb102e3fc0880481d00e133ae04400e133ab044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3301252c049430164ec03933bac48c0384b01211c048430160ec0583700e0cfaf02feb408fac01fea804c03c5f00f17803c5d012d7c04b5e016d7404b4f012d3803b4b00ed2403b43012d0803b4101297804a5b01296404a5301294bc4251ef494004a4b01290c05a3b00e8cc0495e01256c0495901254c04952ee8547b315001252c049430164ec03933ba848c0485e01216c0485901214c04852ec0147a905001212c048430160ec0383373008cfe013012d6805b5200ed2803b4201694803a4200e8f6e9131e9c4a6e712172c0c7a602972008403b4f00ed2c03b4700ed0c05a4f01292c05a4300e8fc03a3b00e8cc0494b01650c0393b00e4cfa412be8c48c0484b01610c0383b00e0cfa202be8408cfd013 14 16383 6 63 11 2047 22 4194303
def cc_31_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x60bb001800a66d30298118d8c04601c9a468220110011e0800400008000000 0xf17c03c5e00f17403b5b012d6803b59012d5c04b5600ed4c03b51012d1c04b46012d1404a5b01694c05a4b01692405a43d9090405a3bdc88e403a330168c40495b01654c0594b01652405943c4c5040593bc984e4039330164c6f612301216c0585301612c0584901610e010410160ee1d03900e0cc0583176008d0a01301317803c52012d6803b4201296803a4200e8f6f5131f404a6f212175c0c7cf02975008404c5e00f14804a5a00e90af423201256803942f344faf213200e4b509021f300650601101317803c52012568039427584c90812201216803842f280f9d4032f240b90602200e07403c5f01317803c5d00f15c03c5500f14c03c5200ed5c04b5600ed5403b4f00ed3803b4d01296c04a5300e92c03a4300e8efce23900e8cc03a3101256c0495300e52c0394300e4efcb13900e4cc03931bc048c0485b01214c0384b00e10c0383bf200e40383300e0c5d202341004c04c5e01314804b5a012d4805b4a00ed0803a5a01692804a3dbbc4c7c6129bb0485d1031f140a5cd02100e533c2144 13 8191 6 63 11 2047 22 4194303
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_30 (Nat.sub p 960)) (cc_31_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_31_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_31_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_31_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_31_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_31_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_31_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_31_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_31_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_31_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_31_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_31_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_31_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_31_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_31_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_31_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_31_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_31_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_31_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_31_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_31_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_31_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_31_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x169fe7929f3c14f908e7cc27de6019f209cf920fbc905de4039005a5f8a4a7c5053d4a51ef895f84513be247df02befc2277c08fa94a1dd93eeec0cf52547b425fdc144ed091f6806fb5089da013ea4a87620fbb105dd4851ea817f5c113aa047d501feac2275404fa90a000b47e9894f4c0a790473d092be8491f420afa1047c8238e789f73c06790273cc92fe6491f3206f99027c8138e581f72c0bb90073c882fe4411f2207f91027c8038005a1f1c0678b253c602ee2c1480292f894d9ba24bdd123f0a50785083ba246dd095f0251b81033ba129df4b66fa5537d031ba123dd015ef211b7905dba029dd4366ea15375059ba02300521ea517b7148ba9452dbe366a497f6c293b6049d492f6d4953524a7b2a5dd9522eca4a765053a9252d4895ebf17b5f8a5af95ed7c0cea44a75c2a9ae018d4891ea40af568bdab452d582f6ac0bb52053a9854d4c166a408c01477a8019d3494e9c0bb4d05200a33d2c14e904fb4907da4019004a5e50d4f43471a1938d0c9a650d2f412d99414bca0a3e7a9073d08394146ca09fe6cd4b366959b24acd92366c0a72827d9896ccc4aa6624f33103194133ca00de5a11b2d07d94019ca4366521532909994013004a1dfb17b2528b7ec52c851c6424e3212697eb53bf5a5e3d1b2fd2bf8da49c6c24dfa57b192a97e953c50aee285171427d8a019bf4a95fa4ff0b8bd85c52c2da9616d2b0b4bd85a52c2c14dfa4fb072a98393cc1c0c5fa4cefd03780c5ec062960217b0107d7e819bf82a5fc132fd0260093bbec14df04faf907d7c01900499cb117ef169178a48bcc0c5e2522f12892c45bbadb05d6982eb2d975960bac304b115ee569172a48b94a45ca512e50912c453b85a35c28eae10732c352b662f5bc512d98a56cb5eb65a95b28ead90732c34ab49a95ac8d2d269569246b491eda40a6584a563c5eb3ca258f14acd46963b52b1da558e97ac74a563a3db1c14cb092ac46c162260960afd84142c068b60049960af5769b2bb2995d93caec964b056eb58d95ac60ad5a856a942b50c12c157accae55a992ad2b956954ab4a655a4f2ad0312c153a60af5305769829b4c146a60a2d30512a52894c13da8ca25304b6a029950144a600d530066980314c84ca64225320f2990594c016960a9528d62944b14a048960a7d1c9728e2994713ca3ca651c062582973ec5e9f6294fa57a890313e9529f4a34fa4f67d25b3e81a9f40cd02d3a816853e8189f81e4fc0b27d02d2c14a9e9a44f49225828f3545e9dc1c4d514a756993535a9c1a84e0942702a1380509a9ab4d84f26c259360189a9a74d41065828d3414c9912a4c8532642793212c960a1cb006e5c6a52e34a971294b892a5c0bd2e0469600ccb2132590792c01300491caa4a2550492623394898ca44a64c07d26a329349f49c5124d2652602e00425c3ed4e472712383891c1a43ed2e1f4a721128908144840921f4971f8288fc1243e8ce3d0d90f84b87c23c72906392830f84687c1fc64d4a326951924a8c9234644a61f07d1686c8b42a45a0f22d0590f83387c17c4a94a254951294a894a344a4fa252650f82e88036440152200991002c87c1180210de68bd0e04579a294304e2180710c034799a9bccd2e132510982884c123cc94de6497072548381441c091e64670646c7982fc1292609292f305e81c2a3cc14e020bb010458081f4040b9e60a4f303f7e62f3f3149f96a4fcb4a7e52f3f2949f9252f303e7d42a3ea0f1f5058f303379817bd7179eb8a4f5a527ad253d6579eb2a4f593e7ac993cc0b9e70a8f384c79c163cc08c01076f1254788943c4091da466ef93177c94bb40f9db464ed93e76c993b40b8010668645f74da43a6521d5058e984874c2221916dcd6c0e6a60734b039a1b1cd0c08645771da438e921c7290e384871c2221914dc368ce1a3970c9d218d49bb8bce00446ee29376d79bb6a4dda396ec9d218d29b5498da9286dc2236a0a1b50488625b6c8143640910c4a6d78286bc1221892daa498d51286a8143540910c486d403467da934c0d19f694cfa5e68d2233e9499f494cfa4667c952188c5966a4ce134659a533449196462cb1466589eb2c4b90c2a4c445e64c2231114991268c4352621a531a9118d248c4231620af3105498827ac412e430a530ad81852c08605f60ca8300d1580292c01214302f2f65b17b098bd82c5ec0e21816d758d8bac605d5a82ea981752a0860575cc2e2da5916d0b8b68545b4262da0f16d0588605355918aac179560baab04d558232ac11565242ab04458c222ac0f55605caf84c57c222ac0b556058ad04c568222b40f15604aab84455c122ac0750c0a4a9358549242a45610c09ea615c5302629c1314c078a602c43025a751793a8a49d2314e82f28c0b13a0a49d0464e81ea740b93a05a9fb4e4fda12740b13d0789d0254ec122740750c0949bb484dca421811d238bc9a13848e29264d31236b496b504b52825a5412d0a091b564a41e2520b12903891b4e48ca0a464e5232629223848c90a18119210988e9544742623a0b11d0388604346da02180bd106a48834a4412d220909102bc88152440a5220519100a48804a4301721a1310d058860230041180517d054908294841c1e20a121050880145b3fdb01fe980ff2c07f86c3fc3000515cf96907ca483e4a41f2120f9088014533cd1c1e64e0f5088798383cc1a004d6cf007078034009a99da0e0ed0680134b3a11c1d04e0e807074034009a19c8918e447c7212a009291b9178e10886e4523712f1b8948dc47c6e12a009251b40d0d16a46c034345a51a2978d548868a52345251a2918d1254012323212919c490c84946612432119190518c827c6412d008a9175178c50885d45230c92174948ba4945fa442fc921748c8ba2bc5d1522e89f1744b4022945c03427da916c0d09f6945a12427d291644909f4945624e2bd1a158908ac4745623627d181544809f2bc5323029c9014c5109f2a45223027ca51424e0a12404f94627c968044c89c4c04e1600082f9349409568a4aa492549112c480950440105e240b61200f0900584801c0082d9151b08a8c04536022928114540020ae4405c208b2104170820a84104c2081e1040b0020a633a321fd180ce4c8670bc3385d19c268ce1186708a3b1221dc900ec088670883383e1c8260e41106707a3383c1b8260dc1106706a358441ac1a0ce0b4680883403419c0e8041486369031a5818cac00413c5d2b83004c174260ba0f05d0580104b1262f093148494642c230124990921785507824852124230920f84907a27b4e13da10920f04906a26034124168940d04903a0104a1192408c5200208e17c5e10d1c05f1484169817b5a0f1a80789403c2a01e0500bdab0700f0380581c01c0bda705e9042f47217a310cd1c05e48830470181200bc110041182d098149540a41e0520b029038010430992004c5000207e0db5a06da10369781b4a40da4a06d230365481b2940d85206c250040f8180780c02c00819806d480369401a5200d25006548032940185e030220180f00c0580601c00c290100f0080580401c00c250061180307a0182d00c0e8040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 978 bds_31 (dagTraceF m_31 s_31 8 f_31) (cur_31 0) s_31 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 256 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_8 : treeBlockF 256 288 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_9 : treeBlockF 288 320 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_10 : treeBlockF 320 352 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_11 : treeBlockF 352 384 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_12 : treeBlockF 384 416 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_13 : treeBlockF 416 448 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_14 : treeBlockF 448 480 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_15 : treeBlockF 480 512 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_16 : treeBlockF 512 544 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_17 : treeBlockF 544 576 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_18 : treeBlockF 576 608 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_19 : treeBlockF 608 640 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_20 : treeBlockF 640 672 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_21 : treeBlockF 672 704 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_22 : treeBlockF 704 736 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_23 : treeBlockF 736 768 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_24 : treeBlockF 768 800 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_25 : treeBlockF 800 832 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_26 : treeBlockF 832 864 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_27 : treeBlockF 864 896 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_28 : treeBlockF 896 928 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_29 : treeBlockF 928 960 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_30 : treeBlockF 960 978 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nj_31_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_7 (fun _ h1 h2 => treeBlockF_at nb_31_8 h1 h2)
theorem nj_31_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_8 (fun _ h1 h2 => treeBlockF_at nb_31_9 h1 h2)
theorem nj_31_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_9 (fun _ h1 h2 => treeBlockF_at nb_31_10 h1 h2)
theorem nj_31_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_10 (fun _ h1 h2 => treeBlockF_at nb_31_11 h1 h2)
theorem nj_31_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_11 (fun _ h1 h2 => treeBlockF_at nb_31_12 h1 h2)
theorem nj_31_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_12 (fun _ h1 h2 => treeBlockF_at nb_31_13 h1 h2)
theorem nj_31_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_13 (fun _ h1 h2 => treeBlockF_at nb_31_14 h1 h2)
theorem nj_31_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_14 (fun _ h1 h2 => treeBlockF_at nb_31_15 h1 h2)
theorem nj_31_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_15 (fun _ h1 h2 => treeBlockF_at nb_31_16 h1 h2)
theorem nj_31_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_16 (fun _ h1 h2 => treeBlockF_at nb_31_17 h1 h2)
theorem nj_31_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_17 (fun _ h1 h2 => treeBlockF_at nb_31_18 h1 h2)
theorem nj_31_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_18 (fun _ h1 h2 => treeBlockF_at nb_31_19 h1 h2)
theorem nj_31_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_19 (fun _ h1 h2 => treeBlockF_at nb_31_20 h1 h2)
theorem nj_31_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_20 (fun _ h1 h2 => treeBlockF_at nb_31_21 h1 h2)
theorem nj_31_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_21 (fun _ h1 h2 => treeBlockF_at nb_31_22 h1 h2)
theorem nj_31_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_22 (fun _ h1 h2 => treeBlockF_at nb_31_23 h1 h2)
theorem nj_31_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_23 (fun _ h1 h2 => treeBlockF_at nb_31_24 h1 h2)
theorem nj_31_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_24 (fun _ h1 h2 => treeBlockF_at nb_31_25 h1 h2)
theorem nj_31_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_25 (fun _ h1 h2 => treeBlockF_at nb_31_26 h1 h2)
theorem nj_31_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_26 (fun _ h1 h2 => treeBlockF_at nb_31_27 h1 h2)
theorem nj_31_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_27 (fun _ h1 h2 => treeBlockF_at nb_31_28 h1 h2)
theorem nj_31_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_28 (fun _ h1 h2 => treeBlockF_at nb_31_29 h1 h2)
theorem nj_31_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_29 (fun _ h1 h2 => treeBlockF_at nb_31_30 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := nj_31_30
theorem lb_31 : LowerBin m_31 s_31 g_31 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff
def s_32 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_32 : Nat := 0x1700770077007f
def ep_32 : Nat := 0x60000800000060000000080000000000000000000600000000000800120022002200200014004400440040
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_16, s_16, 6, g_16), (m_17, s_17, 5, g_17), (m_22, s_22, 5, g_22), (m_27, s_27, 5, g_27), (m_10, s_10, 4, g_10), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_22
  · exact lb_27
  · exact lb_10
  · exact lb_3
  · exact lb_5
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e031a0a320c11563fac7018a131406184c301705ae00590c9479260a481490091051049d1439827300de21b8137006d04d8098c927a81ad402c8001 0x1f230080d401e24400e9302645a09515824356012d380595a088558039490164e40592a0844980585a0741581c04e00e1240584200e1040384001e0b8058220120780481d18915c06b5b178d5c06b4b168d1c05a5b01696805a5715095805a4b01692805a4712891805a3f0168ec05a3a0168dc412360168cc0395b016568059570e85580394b016528059470c85180593f01e4f80393b0164dc039330164c80492f0124b80492d01216c0585a01615c2705601212c0584a01611c1b0460160fc0683e0120ec058370120cc0583200e0bc0382e00e0b40381f00e0780481b0120640381300e048048110440401315c0641501315c05c1501826c00e9801616c012580121240541b0038680201900386003c1500704404c5700595000e1600505403411004034048d1c06a4b01a91c06a3b01a8dc0594b01651c0593b0164dc0592f0164ac0592a01649c0692601648c0384b00e128038470301180383b00e0e80383700c0d80382f00e0ac0382700e08c0381f0160780381d0380500d01401610003b4e038934052450348d406935016124058390160680681600f1781035d020d540f34501a97406a5501a9140395900e5240392a01a498048590121240482a01a0980381d00e068038160120540c0140180500925c00e540048500140500401401610005840018d280534601091803a3e01a494058390160a40581a01a0580a45a0211580735600ed3806a4d01a91406a3500e5240393900e4a806926012124048390120a80682600e0740381a00e0580481500c0501445701ad6c06b5701ad2c06b4700e96c03a5700e92c03a4700e8fc03a3b00e8e803a3701a8d803a3301256c0495701252c049470124fc0493b0124e80493701a4d80493300e4bc0392d00e4ac0392a00e49c039260124941112400e16c0385a00e15c0b05600e12c0384a00e11c0204600e0fc0383b00e0e80383701a0d80383300e0bc0382e00e0b40381f0120780381dce0d1f3624bc6491f1523bb508ded214babc51eab13b9904de4012f8704ade712773848dcc04b67c11d9b03b5280dd2602f4080acc50272b008c8801f19006c1a01700404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00be1ba2b818f58c18828428408217e27c15355014c24c04a14624414214204013c21351010c2082080061022001000 0x7c488121402c0804c5c078bd00d75c1aabf345092b2165242c9d3d1360b254f0499d82f048590b0a41214424280583a3a06c1a0b82c110381e0703a120c024a8048506c288a4111b122048400b02012d31ca2d384566e6ac0ed382cad3515609292164e42c95341260b0b4a01599827048490b0841210424200682e0b0440e0781c0e838405e268a40d17922038500b0200ed7151a22a230566a0a4910262f3135d4a6aac0d141cac859490b274b84d82c952d126580bc0e1642c2903851070a0160e9401b0782e0b04412078240e83830072a00e14118a21e044464880e1002c081f344 12 4095 5 31 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe65f02e856c29e64f026853409a04d01f9cfc07e03f01f80f037413a01d00e805872c01600ac15602b015029c34818384102002 0x1849b02d34472640b4c10c8d300b6039600f2797c1b024300683c0d0201252024240394807091749702d2c442540b4a1088d2e0ae039500f2796c17024280683c0d020d84d1181a05c5eb26bb3cd56c1a2d725d8e4ab585782cae8593a6a26d541782c2e8583a4406d4897288ae5005c7c288bc1129a2d4f4569c6ac16d3a6926c42450b2b4f455a60a70594d0b0b4b815a58270584d906b9151601ca8048500d0200e500242006810926b51cd5a31a5443460d4b50c9583525422460b47c168f42cad3c1560b294d05183c9f0593d072520e4842c900585a5a0ac1612908230683e0b07a120a42410858200703c120641c09048110d02012101f09a1e034 13 8191 6 63 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0b380bb4eec0ba06e80b906a50a902a01a7069c0a6065909602502853e04481020407a1de807809e00711d42114f04c1043c1000208002 0x79044670248045a7f4567e35604b4e03949039410592a079260485a780567d04e0484d0482d0482a0782604825660240581604815790347924404c5e7b35d753557a34507a5d07a5505955059450592a0792603859048490483a780360481d048155115c73044732447645a754567435604b4e07a4d07a4505945059350592a079260485a7205603849048390481d048157015c039506f3470394b059470393b059370484b048470483b048370381f0481d0481b04817048150381304858680546b0446703404b4e6c24d682456b23506941038490384106940038406934a683466724604a3e0693103839038316d34707a4b07a4707a3b07a370394b059470393b059370592f0392b05927039230484b0484a048476a0460483b0483a04837660360482f0682e0382b0482704823048220381f0381e0481b0481703813038128545706b5b07b5706b4b07b4703a5b05a5703a4b05a4705a3f03a3b05a3a05a3707a3603a330495b0495a04957811560494b0494a049477c1460493f0693e0493b0493704933049320392f0392e0492d049270492503923039220485b0485a04857770560484b0484a04847710460483f0483d6e03c0483b0483a04837078360483565034048330482705826048250381f0381e0381d130106326c05a684f26405a60582544e24403968381643f15437144048682506430054240441201004958048580395803858 14 16383 6 63 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107440d007010c002fc1be06f80bd06b50ad02ac29c3e6049802600911e4408f0a3c0881d9e12bf0a42280468e19045c217001130304003 0x9d1349d24403c5e9f35d993559e34506a5d06a5503959039490393a9c13605855058450582a068260381a038165005c97144972449a45a994569835603b4e06a4d06a450395a96156039490393905845058350582a068260381a038169405c04850933470394b039470393b039370484b058470483b058370381f0381b0381a038170381603813039588c1548f1448b13403b4e9024d8c2458f23506941048490484106940048408d34a8c3468b24603a3e0693104839048319134706a4b06a4706a3b06a370394b0394a039478e1460393b0393a039378a1360392f0692e0392b0392703923039220484b058470483b058370582f0482b05827048230381f0381b04819038170381303811a945706b5b06b5706b4b06b4703a5b03a5a03a57a525603a4b03a4a03a47a024603a3f06a3e03a3b03a3703a3303a320395b0395a039579b1560394b0394a03947951460393f0393d9213c0393b0393a03937069360393589134039330392f0392e0392d0485b058570484b058470583f0483b0583a0583706836048330382b0382a0482903827038260382303821038170381605815510547002c038588726c03a60049687f164831547e1448606c0486875064048607a054740446f03c6d0346c024730346b02404c5e8435d7f3558334503959039510592a079268205e0485d0483a720360482d0482a07826048256a024058160481569024039501705c68024 14 16383 6 63 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xad05416567281930c98248310a797bc05e00e84730b981c44e016652bbd02e7e13d117b8b825822c00ccc6022a31310980026000 0xbe25c07a50b0054b8044af034bd34707a4b07a4707a3b07a370594b059470593b059370592f0592d0592b059270592505923b7046ae0360782e0381eb9024b802407940b924db0245b823507949079390384903841058350581d05815bb35db3355ba3450595d0395905955039510594505925048590484904825b70240481a05816b1024b415c0395004850b0024af024079400384007940b134ab0346af24607939079290383903831058250581d05815b545ab3456b23560594d0394905945039410593505925048490483904825ae0240481a05816bf45705a5b05a5705a4b05a4705a350495b049570494b0494704935bc1340492f0492b0492a049270592604923b6056ad0460382e058260481e03958500549402c03a68a3264a7254a2244ab16c0396899164039609e154981449313c91134aa06c0486090124971348f12403c5ea835da3355a7345a615e0395d0393a961360392d0392a06926039258e12404859048510582a0682603816058158d1241915c8c124048509d1448b124a445aa3456a235603b4e0395a9c156a114e0394d0392d0392a06926039258a12404849048410582a068260381605815 13 8191 5 31 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428101d4c7501cc27301c817201c417101c016e096d35b0168158096005705581560154153094c0404c3340c002820a002020800008 0x128e009070de35c03dac110d500f6a0dd25c01c9c0d04d00b250dc05c024280160800d038d82346989a360911a8688d42306a9a834c910098bcda35d679aab64d140f49207a3a6b91b3585780f2a40793a6909b0124b80925a0385901c2881e0b45a04a0581902c0880e1419a488c914466922328d1194460cb350649223411699e8acce356025a701e969984ac07a3903cad3205598e29c07942024970124b4070920384103c168840940b032058118022b81ed6c0f6b407b577d1ab01ed2c0f69407b47781a301e9680f4aeea25603d2501e91dc648c04a3f0251f0128f40b2b6df15702ca5b6c51c0f27e0793d02c9d80e4e40f26e4113502c9980e4c40b2560592903493816484090b60785a03c2bb44158090960784a03c23b18118090560482902410af00800b03e0681e0240d81605c09026068125f0ae3101517c4b8c2054619b63045b0092c0bd134600362cc191740a8b2044 14 16383 6 63 11 2047 21 2097151
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d20d20d20b30b20b20b20b20aa4a62a60a60a608708418028007e17c15545214c34824804614411d41c018218000c 0xe6234cd03407c5eff35df5355fe345fd25e07a5d07a3ae5236fc15d039594715503951fb05e0785d0783acc036f825cf715c03950f605ced244d8044f945af5456f435607b4e07a5aec256f324e07a4df214d0394944145039410785ad7056f104e0784d04840ed234c9034ed24404c5cef35de8355ee34504a5907a4907a3aec23603959039510792d43125eb05e048590785204851048500783ac80360681e068120483004a500395004850e6244d3044e624404b4ce945ae8456e735607a5ae525604a4907a3903949039410792d421250785ad2056e404e048490784204841048400681e0681204a4804848e236c07b684736407b60e126c039383c13405928e006c04860058200681c 12 4095 5 31 11 2047 20 1048575
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc106f83bc0af00a94ea40a806a00a70659196025419406500930609182020416b599c467019c0611984060058005a190980fcc3810038000 0x20e028039506102e4180522e089050148f22d47515a386ac04b4e01ca480e5040b25a059250242d45815a3609c0484d03c130120940903a0481a02c0b01205608029170348b92201317a326bb133558c1a281e9540f48a0595d01cac816554072a20592d02c92812124090751603602416812095f04b9110448892245116a268ad12356025a701e9140f46a0594d01ca4816514072820592d02c9281216a200ac04839024168120961c4b90d3470352381a8dc072960394701c9d80e4dc0725a0392b01c9380e49409096048470241d8120dc0905a0482b024138120940703e0381b01c0b8121620c0a9090448281a012d3a1449b062458491a80e1240b08205840839a5418d1a0a48c04a3e01c1c8160c61668e07a4703d1b81652c0b28e0593b02c9b8164ac0b24e0484b0242501211e1008c0483b0241d0120de0806c0482b0241381207c0b03c048170240981204a468ae07b5703da381696c0b4ae05a4b02d238168f40b47605a3702d1a81256c092b4049578f8ab01252c09294049478d0a30124f40926e04935024978164b8092560492702491812488090b60485a0242bc54158090960484a02423c3c1180906e078360241a8120bc0705c0482d860160120ac090540482702c13012096060480482301c112f8082026d807b687a9b201ed81fc6a8f4344741323b8951ce48804868678323641519c088bd020 14 16383 6 63 11 2047 21 2097151
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x91748824032008f0c1b20c1041810c082002e8c74039098dec03600300164eb205712b8140e7f125d11888c02cd15089884c0013 0x50916a828ad403569d12b4fc938072920394103492ca0490090920484103c1281a0680d02d3b2349d9224f4d766e6ab3c3459d11b01a574072b20695501ca881e1540f08a0681a0340b3d81726a489352449c22d4dd15a6c6ad34256034a680e5240d28a0394103c2281e0d40d034068169902e0121426268e0394b01ca380e4ec0726e0484b02c238120ec0b06e0381f01c0d80e0680702e0381601c09ca85525a2892913497126ca89165a46a0394902ca08121240908205940024204acd2a5468d2924601c9c8164c40907204831979a381a92c0d48e06a3b0351bcb051a5026c0592e0242581e11c0907607837034178120ac0d04e048230240cd1d15e866ad3e3469c92b4cc9180b2b60695702ca581a51c0b272039299809401a4964e2480485b03c2b81212c0f08e0483903c1281607c090360681a02c0b81a05809026f805487016494db0092d11d164908aa470512480d80486889832012182300a9120448681642c09214029110348480a01317a446bb1d355909a280e564072a20592d02c92c80178090ba0483a8801b01e0980904a0481d0240d0160580902b08014 13 8191 5 31 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0208c8201d4d7501d407405bc56e05b4163298c06205880610584060058005f0548d25b4940230860b170454215001ce06040840008000 0x2c06b806b58221aa01ad42be4b95e15c01ca8016480090702103402c1401e0600969c07a4d03d228165340b28a04855ae027012134090720482a03c130120680b02c04858ad22c564db2b06a8048580241c0128e00969004b4902524d4c4f59a26b5112d6c092d3c0f44606b4d02d17812d4c952a26894f254a69a201317aac6935525eaa1220128faa42bacc155a809eb5c4d69c0ba22055a601e8b80d7348b79745ac9a2be0515af66ac04b4e03d2ddd895eea49f7024d03d25db891de048a07a4302cadda455ed029f6314d02ca580e526c228e4a14502ca180e5040f25e0592bae89381648c090b75b05aab82bd2c158090720782f02415c680a80f04ec60260241181607c090367c01a02c0b86c05809026f61549900c504d928a6a940344a49364dc992784a936244988944bc492900d804860970924d48d25a2494635da09aad14d16884bd3423601cac80e5440d24b2c1240242c8121440f04a0681a0340b4ac491884b803950950920121427648929124 14 16383 6 63 11 2047 21 2097151
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0ce0ca2a72a60a22a019848698037e17e07e07e060f6005845805425214a436a2e42c12c02c02a10ee0e0045040002 0x5f8092fa02804b59c01a4ddc916e847af4235b50a2d9c4f49c26b7f05e0242cdf0148090a358045aa0224700a99c04c7e01a1200b5e115196048ca024bc1a03b48d19a088c9024bd2365cd1a1ea8c979460bb9aa3b0910090d0cc0646401201e961e64a8c7024a88225d115ae66b5723567991b01e8d6c027a03939b889a80e4c40f25b5f12503c2d5401580f05a0782503dae3cc9300f4816f05cb5a2a0800503e0296b3401f09a08c1103c0296d46cb323413d192d88c16a35401ca40f4510090d0220640e80a00ed700b2b04c1540e00a5341100708167456b31ad594d5ac047b642352609b0164d40b2555e12602c2d530158070720581d02c0a80f1700b6b84c14c02ca05881700747003938 12 4095 5 31 11 2047 21 2097151
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8101d0d6734eec3710dc03700acc2b00ac02b009072400900220888022007841e007801b0c6c01b006c017105c0170054215000150000000 0x4c5e03d2e81e9540b2ba05955cf02f01217409092048350241501e09809034058160262f01e9740f4aa0595d01cac816554072a2048490241a8120a80f04c0481a02c0b01ed6c0f6ae05a5b02d2b8168fc0b47605a3702d1981256c092b404957ce8ab0125140927e0493b0249d0124dc0f26c04933024978124ac092540492702c9301248c090b60485a0242be701580908a0483f0241d8120e80906e07836024198120bc0705c0482b0241501209c0b04c0482301c11649593008c804b48ab032648d56e647b99235b309e80e4e73026a03931ad02ac780a9a004c8001a1300b649162b26d99626c03d306545b00b2c19406cc60ae61c541f04b98b15c034a8614170078b98c15cc58a861c9700d4a05115cc202e614543080a19245ec89af64097b1e4bb8e25c7a92ae3494b142bd8915dc40ae00e5649e2ab8615201ca880e543060bd8205d8e81533c098fe03425016 14 16383 6 63 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c4a24388062008801e4f7901d447501d407309c816e11949611180160017c151394404c153004c0128249051443b28ec03908e402d3002d 0x98b3c334ede126bf89176446baf14d2c0a2e944d7840bc04859df829012146b006b5403490815364099060343001603d343f4991ac04953034de1aaed8d377668afd24603d22e8c53407293ba14501ca081e4b74424a0783aa901b01e0b40f04a07c6c7e92e01e943700d9b34546a81235009366680e62446c01a34c0936c8d9b54687aa326d1183646a8e52640242435c111a404803c6c02cb4158590580294f03401c286bcd575269bae345d1926eb4914ac28c0594502c95684498070920583aa701b0160740b02a03d6c02e361585700b2a1ab06cd322a0ac05054029a63401b0a20bc0d052029a946cd423413d1934e8c1a535401cb40d4590090902e0441400a00e92007291a336c035b411cd900d6c1a226cd08b600e5800b240048381681a0160a00f03004c5ee59aff20d77886af81355df1a2ef497f724ba07a5bdb92bbe89540f4a607a3bd891bec057f582ba0595b01cacea855ca82aa0595301ca88164ef4826e0792f02c95e8049c0b246048490241de740eaae06f4b03603c178120ae3e054078276881301208c0b03e0481b4080d01605c4e02c04813 14 16383 6 63 11 2047 21 2097151
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74e981a506940a40668a8b3e2818a021848506140830a0817829a4f525d14d19b0544150054009302400900240021c08002000800200002 0x3be68e06a4b0352381a8ec0d46fd9146e809b01a4b80b0960584702c1d8160dc0b05e0582d02c1581609c0b04a058230240cf6c493b424806940ed926f48917b446a069490349c812124090820583502c0e816057ba6bbd5355ee1a280e5640729203925ec892016174090b205855024288161140b04a0381d02c0af4c490072a1d2124eb02e012143a2248069400242001a503a6695d2346e892301a4e40d25204839024188160940b03a05815eba2d75515ba86ac0394901c9c80e497a02480584d02424816114090820583502c1280e0740b02be145701d2d80e95c0749603a4701d1af788d3b02adcf14601c9701616c0b0ae0584b02c238160d40705e0382d01c1580e09c0b04a038230240c8160540969c07a4d03d22816534072920594501ca0812154090720482a03c130120680b02c07b4b03da381692c0b48e05a3f02d1d8168dc0b46604955024a58125280928f5b1460249f8124ec092740493703c9b0124cc0925e0492b0249501249c0b24c049230242a81212c0909404847e68230120fc090760483a0241b81e0d8090660482f01c170120ac090540482702c1301208c0704404c58c89b270cd52aa06991346db126f289175229a03949e48a280e506b206b2202a6d0132100686202d5a46cc89ae71c9b00f4c1c616c02cb07141b382049c0014 14 16383 6 63 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e05e947a01e027801dc17701d817601d41730981360017c15d097405c056c15b016815809600454c47411003c20f003420d001480500005 0x3b4c80d16a02456804d5806a5a7fc95803a4901a8e40695a7d0559fe14e00e5240694200e504039400121240484101a0b44202501e064068117e88d1f51347e8911f63447d88c1f73507d491003c5e7f0d75f13557ecd1406a4901a8e9f92367e05780695201a4e9f413600e4b80392d0121640485101a0b43c02501606405811012141ef2447ac511ef2447b0d11ec2307b4d41eb2447c9169f14567c0d5803b4e01a969ee25601a8e40695a7a8559e914e01a5080392e00e4b4048490121040682d0d0094058190160461a45701ad6c06b5a01ad5e1435601ad2c06b4a01ad1e0a34601a96806a5781095806a4a01a91dfd24600e8fc03a3e00e8f40395b01a568069577cc5580394b01a528069477a05180392b00e4a4039217784800585b68015c0584b57411c0683f01a0f40583b0120e4068371040d4058330120c40582b0160a4068270160840381f01606c0781901605c0381301a045e025c798551e025c790551e536c78c9b003a6077c8d1e216c754591dc154750511e025c01a941d2154768511d1134 14 16383 6 63 11 2047 22 4194303
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a29857cd5814839200460918046011803640d803600d803600c843008c003000c0020407c11d087401c046c10750181030c0420100001 0x884d2a2034687c91803a3e0120e405831894d1c06a4701a8dc0394b00e528039478885180393b00e4e8039378784d80392b00e49c0584b01611c0583b0160dc0582b01609c0381b0160640381700e04c038118f515c06b5701ad1c03a5b00e96803a578e495803a4b00e92803a478d091803a3d00e8dc03a3500e56c0395a00e55e2f15600e52c0394a00e51e2914600e4dc0693600e4d40585b01615c0584b01611c0583d0160ec058370160d40382f00e0ac0582900e09c0382300e0840381f00e0740381b00e068048198980600381700e058058158740500381300e045e012086cdb006b6883cd9006b60860d520e34480899208254804910039687c4591fb1547c0511df1208008d1ef13401b17a1935d83cd561834585c97806a5d01a8e9ff2368585780695d01a4e9ee1368541740485911c154048518489721115c8401700485081c911fa14484d16a0f456838d5806b4e01a96a0625683493806a4d01a569f91568305380694d82c134048491101140484100e502072347ac4d20724400f1720935d808d560834500e96406a4901a8ea062368145780395901a5480395100e5400693a7a84d8048590121440682d10c0940781901a0440393000e94003950012142002447d451200244 14 16383 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8503c35dc2ea2750314d842bc35c12e01266920480a4011c26d13601a84d0268033091448804210bb03901c00e00130080002000 0x23f36c00e9a2372648ec952362448f85b0039688b4590039608c85522c14489c062250148900522b13488c05003c5e8f0d76373558ecd163a15e00e5740393a8a84d80692600e494048590121440582d0160940381d00e0680381601605622014884051e415c012142200148c45121f0148e116a374568d8d5803b4e00e56a301568d45380394d01a49803925012124048410160b40582500e0740381a00e05805815878052311348c491003c5e8ccd762d3558c8d1406a5501a9140394900e4ea3013600e4b40392501617404859016154048510160b4058258489722b1448ac9122e45a8b515a2c35600ed3806a4501a8d40395a8a85580393900e4b40392501613404849016114048410160b4058258a09722734701a91c06a3700e52c0394700e4ec0393700e4b40392b00e49c0392501212c048470120ec048370120b40482b01209c0482500e07c0381b00e05c039588805522314487c4d003b4e8909362024588c8d40484901610405840 13 8191 5 31 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x91041ba082fc47c13e01b9cdc06d0b681b02c0c6002f85782bc05d0a8b14409e24079e8cf407a03639b00d046802d38e440b4002 0x26035d96cd565f34597897a4e23600e5640395101a49404859012144078259180900681d01e0564502479897003950012142440249549124302497116a5b456968d5a542569649380394900e504069250121240484101e0964202401a074078159548d25524495cd7651355958d165423601a5540694501e1740485901e1540485101a074078158445724f24493c9125245a94515a503569389580694501a4d40784d012124078450121040681d01e0564c15c00e5424b34700e52c0594700e4ec0593701212c048470120ec0483700e07c0481d01206c04817012054038139109524724490c8d24824d910916472350125240594100e1240384101650003840914d2a4434690c918049390164c40383900e0c64934791891a4223601e52c0794701e4ec079370164a40384b01a11c0383b01a0dc0382901a07c0381b01a05c0381398515e5d356960d1a532569349180395b01a55c0394b01a51c0393901a4940585b01e15c0584b01e11c058390120a64a02801e0964102400e07c0681d01606c0581701e0540381384855228018 13 8191 5 31 11 2047 22 4194303
def cc_32_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x86121807935e407901e017315c8171059ca67019816601941650190157354c453014815105440500508e4200f4510b44000e080cb0204002 0x1ad720d24c01a9027f15c00ed3806a4d01a914039559f45380394d00e4e40392a01a4980584d0161140381d016054039589ed1627a36c9e4d500395800e4e003a3800ed2003b4900e9267413d7bc4d67212d7e84967003d0d80d66902d0f8096742549c8d127024400f17a773499d897a7524400e8fa7315d7b85567113d7e44d66f05d0d41566803d0f40d404c5c0161604b0540cc0526914400e502692446a116a6c4569acd58de24d9a89140595a9a05580394912c118058450160a8dc0260160680581601317005b5c9985704b04c016102aa45ba9d16aa3457a4515a8b35600ed3806a5ba1895e8524fa0093406a4b9f891e0a24501a90c0395b9f056a781579b85580393901a4bc0392b8d04a8069277a04980392301616da40579b413e6704d01612c0484999411c4a04501610c0484101a0bc0582b36c09c0582300e07ca001d01606c058170c8054038138445524c01896cd925f354968d126326c944992562549409126216c00e5824b0289240924802493c8d247024 14 16383 6 63 11 2047 22 4194303
def cc_32_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20aa4aa0a62a60a60a60a03a00a00a00a009846f56e06e06e06e06a24724604224013842692031e11e01e01e000f000 0x21225ca705729805c01e1429c150a4c14004c5ca6457298150a5097007a50a4c5705005ca8917aa135ea8097a9f25da789720f255a7494a9b15ea685763712a7c449a9705ea581769505c0121644f055a4814804851012140a301d0e00568e124a3405003b59a40d2687245a108f60e235a3c57803959a30548039519e4516751448d84a9f01266941166b03d1380d4a201d0dc056884547b4491ec124a20d02072347bc511eb124a291b28346883d19289460a1cd520624400e5a1ee1647a849006a58834951e91249c851284456a0cd6a823568348d806a3501a56a7115601a4b4069253780f404839a040d40483101a0b4dd025 12 4095 5 31 11 2047 22 4194303
def cc_32_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902d44b502d40b30ac81ae12949a112840a0067c1913a4408c157ed5f0148d453466c1510540150024c0900240090008702000800008000 0x6c6c85c97006a50af85b2b94547dc491f6124ae4d02002447e84d1f5124af11b2bb46883d192ba460ae0d51ff26400e521f91447d049004d6c0161a0550640ec0527013400e5416d35dad4d56b4345388976b325500e5640593a9bc4d8550560161540582a3800980581a01605804d6c0171b2b116c1541700585000f17ad135fb38d76ca357a44d56c4345b0c97ebf25d01a96ebd25785095406a5301a8eeb723700e5240393bab44ea781379b84d80692f00e4ae3912a01a49df312600e48eb605fac81740585b012166b0057150154058530121440583b5a40dc0682f0160acdf02701608c0381f2940740581b01605c3a01500e04c03c5e01a97406a55ab85780395d00e5240393500e4a8069260161740585500e0740581500f17806a5d01a9540394900e4d40392a01a4980585d012164058550121440381d01605406b5b01ad5c03a5b00e96803a57ab495803a4500e8fc03a3b00e8e803a3701a8d803a3300e56c0395a00e55eac15600e5140393f00e4ec0393a00e4dc0693600e4cc0585b01615c0583f0160ec058370160cc0382f00e0b40382b00e09c0582500e08c0381f00e0740381b012064038170160540381300e046a2564a4119003b489dc592a2355a0c8f6a92359ec5563812a7c8499a803d0120e6a80350120c4a401d0e4056a24589e8db2a626c01a982a516ca901b005860a6417294050 14 16383 6 63 11 2047 22 4194303
def cc_32_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb916d44b502d01b402cc1b30290fa4027c577a1a8d3eb0e843a00e802e30b802e00b80271c9c027009c0270094213484030f043c00f0000f 0xf17006b5cb7c9720c14c01a50004c5c01e160f1054390092da244b68911b545ab7115adb35601e96ad925617453403949b60514039413c41180784501e0a80782601e0685b01601317007b5cb58970f104c01e1031445bc4516b0d457bed15af5356bcc96aef257b9c9580695badc55ee614fb805340694b00e526de1478285140694300e5065812d01a4ac069277f44940785b6c415edd04fb5c1340784b012126d50473c0114078430121053e02d01e0ac0782738c0940681f01e06c5a01701a04c03b4e01a93406a4500e5540393900e4a806926016134048490161140484100e0740581501ad2c06b4700e95403a4b00e92803a479f091803a3f00e8ec03a3a00e8dc06a3600e8cc0395500e52c0394a00e51ed314600e4fc0393b00e4e80393701a4d80393301612c058470160fc0583b0160dc0583300e0bc0382d00e0ac038270160940382300e07c0381d00e06c0481900e05c0581500e04c0381100f162a1364b24d5276134a84d1abc24db409167a1358f04a9fc1265b413404849b3c114048412a0074400159ed1b2a135cb349b006a60b305b2cb06c016182c7124b1805003c59b24d3ac224d860916b8235b2057803959b14548039519e44d6751348ec4a9fb126ad0134580455a80d4a701d0fc05406a6885c991f81249d04d2c2355af0d36c134585c91806a4501a4ea7313601a4b40692538813404849b001140484101a0b4e1025 14 16383 6 63 11 2047 22 4194303
def cc_32_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20ba48b88a08a08a08a086268f6805a75a05a05a05435405404484404214204012ab2242202012001e11e000f000 0x2fe25cbf4570059503d81730c45ec2cd7b0a25ec249770815ec1c5770615c00e5660f155c105480395100e5425b12d8084970105ec00176ff05c012164f5055bf0148048510121414102d3a0096f8124bdc092fa349be497af6252bc0916ec244ae0516e413d8384d65a12d804495b2045b6c0f4f40355000b4e7025bd09380694d01a5140692501e1340784501e096f2458bc4db2f0354bac4f600135b8c4b607125ba40f4e6035b680b4ed025bac912e9244bb8d26ed25ebb0912ea15d7fc556e213d8184d6e805d394156d903d3b00d403c5c01a5620c1547f8492e3244b8c912bb45ab9515ae435601a96ae22568305180694501a4a80692617413404849b841140484101a0745c015 12 4095 5 31 11 2047 22 4194303
def cc_32_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8106040723dc806d151684500f873428910210c84021004ce13004c013003070c003000a08280070c1c007001c003100c003000030000000 0xba48d17a35dc7cd571e34501e8eae823618457403959c74554039513ec1580785501e0a80782601e0685f0160135b007c6cc6c9b0fb05c01e1433535fcc8d772e357becd5728345c5c8eaef237b9c8db2715fc8c5740695b00e567211578505540695300e5440693ba184de5d12d01a4ac069278104972005fc701740785b0121671a0573e8154078530121440783b5d80dd4302d01e0ac078273a80940681f01e06c5e01701a04f1825e01a5740695501a4940785d01e1540782501a5740395901a5540395101a4940785d0121640785501214407825c5cd5b1625601a56c0695701a4d40392901a4940785b01e15c078350120a40782501a07c0681b01a05c06813c31592fa464bb89930c355bc8956bb13d00e4e71313500e4c65c12d80c495b503d0120e7120350120c54202d3a40970c458bc4db31026cc3c5b006960c381b007860c14542fe05000f1730305cbf41430525c8445730205c01614004c5cc0c17302050 14 16383 6 63 11 2047 22 4194303
def cc_32_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b0a5c49702542911220960a158a46410c343010c03538d403500d402e1cb802e00b802e00b021d3c6441900601180024f09001050010000 0x794001610004858cf8151c10445f80d00794001610004858cec151c00445f40d004968d00591bf1545f05118206ccfc0f33d034cf00b33a024e2497f8425ddfc96f78257bec9576f253ca0916f5235db857f6915dd9056c03959d7455e91155d5054c03951b105168b1359844be3d12b86849de1123d4c17f4e05dd2416c04859d0815d81055ce414c048516f81157b03551c0bd2302b40009cbf0232a407c8501b18805c1401301a5340394901a5140394101a4940784d0121240784501210407825bccd1b3724601a52c0694701a4d40392901a4940784b01e11c078350120a40782501a07c0681b01a05c06813c2cd932d354bb48d30b346bc48d68a14d00e5273414500e5066012d8244957a04d012127330450121054602d3bc096f246cc2cd733126ccc05b006960cbc1b007860cac4932a024cb4d3b2c25eca494af0235bb08d32514d8605168713597c4b608125c78134fe0455dc0d54502d3b809403d6c01a5a216164814492eb234a28d7726355c94d1406a3aba88da1615601a5540692a01a4986105d012167240550121440681d18005403d6c01b1b32226c858570069500135b0078683ec190eb024 14 16383 6 63 11 2047 22 4194303
def cc_32_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa852e6584658c110a024007c4e918cac5580a4d48272378684b99702e049490120240408800e20b214002800 0xa4c5700595000f5b36346cd88db36126cd809829b15cd6c5435f06cd7818006a50d70573591240161435601401a5000584000e56359154b1c5128e13401a5000584000e56356154b185128d13400e9a35b264b149528c244a685b35a13cd604d357018d5405004d6cd341a1830647081117f034d48570039503d81735025c1401710125dd449546315d00e5674f15500e54583056d301554802e304088aa01e05804b410543e09705115c00e5434d16c0125834c064d2c1534a04461417007850610170058500135b34846cd1cdb34626cd149834416cd0c5818305cd0014007a500165434105ccf80933b014 11 2047 4 15 11 2047 22 4194303
def cc_32_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x88110220422841009c438066acc1892e35c0b0949a1838a700c99902e42f0508730e01c01282004008001000 0xc1497006a50bf897007a50df91b37d36cc2897376250df05b37b160de81b379060ddc97006950dd049007850dc40900694001e10374254cac912f823401e50006840dc49532a244bdc8d376364ca4d52f6344c249b375128dcc49372028dc009003d6cda05a29b164b205128f1348445736d05c0121436b25c1445721b25ddb09569b156d9c5566212e78c4886305d0121676a055012144870190600475c1548489705005c0121436826c00e98367164d9855365144a7057006950 11 2047 4 15 11 2047 22 4194303
def cc_32_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x753a1a3d05cd3c81221008004 0x1c1a68c2932658912f94690925ce202e009140f84b9c315c00ea861495b824ab0d95d00eacf0e55403aa31f92979490a02174048b3c285501228a4a0a4c3043bba54844ae007540f60b802450e0db6704993814a9c0244 9 511 4 15 10 1023 21 2097151
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_28 (Nat.sub p 896)) (cc_32_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_32_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_32_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_32_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_32_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_32_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_32_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_32_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_32_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_32_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x3394bfc405ce14aaf0c573850ab9ca5de01b6700993804a9c0244ce52def31b3796d9bc96cde4b06f21b3790c19ca57ddd2e6e0d9370251ba254dc0926e00a3714a9b8024ce529e7257f6d0b9b5255dad2e6d4157392bbb2a6cd94b26ca553652899c95bd7a366bcdb35e4d9af260d78366bc183392afae15cd55326aa4f3592a9aa934d540c6ac553550299c953ce42fea45734f4aba825cd3caae721774a2d9a5064d282a694113390b7a1c6cd0db66869b3434c1a196cd0cb067215f410b99d164ce81e67c1533a0699d02ccec2a674093390a600b47cdd2300292f1a6bf99945ccc22e34d772f4d99796ccbc36634d5f2969d94a5eca892654093294a58d345c68afe48d572468b92055c68aee449b31a2af8d05fc75aae3ad171d2ab8d05dc6d3663415c0148f8c25ec59ab62c958014776ac5bc489ae240d6d58b58726cc38b661c1b2d58af7e45ebf1af5f897afc4bb7e15ebf0aedf8573054b97e152c082e604142fc0bd7e05dbf02e5fa972fd2b97e052b562b5ecd26f64bd7b924bdc125ec94ad56ad7a24eb552d5e1162f06d978354b552bdd0d26e84bd74244bad225d0576e94897405db552b5aa53ee18ad70b56b8d225c295ae108b6a94db7d2e5aa51ed509f6c456b61ab5b4912d84ad6c145b5426dac972d508e00a37b4ca300252eb06bf67a45b3c22d60d76cb4d96596cb2c36560d5ec569d6295eb189258c052c52a558345ac12fd80d56c068b60045ac12ed7c5b2b04af5c46cae234571182b96815c354ac11bd6017eb36ab59b45acd2ad60176b12d958057004a3d5c57aac4ad561560049dccb16ea846b540359962d5489b2a42d95206c9962bd2517a926bd4925ea492ed24972924a54e150a48af524576982b94c150a482f524176920b949a5ca4cae52414a658ad46349a30af51a4928d02946152995ab50f1b2878c144340a1daa4ca95e6549f40c56a05ad502d5a8106b32a4d9fcae4ca91e7d29d3295a9e62c4f2db2796a9329579bda4cde97a6f4893a2549bcaece4d126f27b382449bc2ecca55a6509f344569a1ab4d0916694893415699426ccc5726508e00937989364c45b2418af2f35d979a2cbc97a416ad2cc5a9662b4b2d5a5949d20b46951aeca8d16554892a2369052b49d16a4e8ad2735693d2249c95a4148d2615c92da3c820a24268f23a4d91d1ac8491a4369521b4690d234848da410480092f8f9b647c5b21d8af1d35d8e9a2c7457a1d4ad1ac5a8d62b46ad5a3529d0ea468c1aec60d163148918136874ab45516a2a8ad153568ad2245455a1d28d1425c89da3c3a0621e68f11a4d88d1ac3c51a1f6950fb4687d2343c4da1d0280092b86db63d115e156bb0ab458552f42a57a150baf435682e2d420972102b90805c82e2b416d5a0b49d0594e82c26bd0d1a056bb02b4581d2240a8da052bcf42567fa2d3fd159fe6ad002447f92b3fc539e848cfa35d7d1a2bf4911f446cfa15e7d5a83ec8c1f5488fa1367a0ab3d3169e98acf4b567bd223d2959eb6a0f62307ad223d2559e929cf414600493bcc551e26d8f2154789363c45b1cf8aef025c77da3b9e8d1d96baecb4576926bb48d5d9248e79567422d3ac171d08ace8356745a53a2d19d148ce812473ca300248dcd08c0084b681afb92915c928ad035d7153638a5b1c50d8d03576fda737e179c0048e00146fc29340d15a04bedd3556e9a2b74515a04badc06c6812bb651b1b28d0d94606cda0364d51a046ed015f6b5aab5ad15ad48ad015d6ac3634055da58d8d2c686963034cd01a56a8d0137685b63429b1a12d8d012700423b3c1799c2acce0560041da9716d9846acc13552e2d3289b1942d8ca06c52e2bb05179826bcc125e6092eb04971824a4c595c62ca8304579822bac115c61d2e304549842a0c20506082f3041754b8acbe3495f02f2fa0917d028be05252dab2ef1b1778c0bc3405ddaa29695d4b49eb8c565c5ad2e2d597126aa5a4d5bc2e29691d6a8d8b54605ada02d4d514b2aea594f5922b2c8d69646acb223552ca6ac41714b28eaf35c5792e2bc5714b24eae04e52c2d2b1161586d8ac35452c2ba98d254c4bca624454d2a29857551688a613d53d2a2981754d688a603d52c2b0020dd484d8a406c49e2ba88d754468aa225e49dab27f1693f8ac9fb564fd2724ed193a6ba9d3454ed222748d9274ac9a45a4d22b268d59354889a25649d232641713168e939284a1a3a5a9352d46a941464a5a5252d192948c9413649c920020bd246d89206c40e2ba40d752068a9005e40cab2371691b8ac8db5646c27206519166ba8b34545d2222c0d9030ac8845a4422b220d59114888805640c2321c9710d68e8182c411a3a129350946a82046415a520ad190548c8203640c120020ad016d8634573edae9f6d14fb4bc7d95d3ec2f18cd58f18b47b25c3d8ae1ec170f18ac78b563c5271e2534f109c633463adae9d6d14ed48875a363ac2f18c958e48b472456391ab1cc910e44ac7204e319231c0db0e04d87006c318ab9b8d70dc4b86e05c318a39a4d74d268a6c2443491b1a4578d36a06a23034d221a44d8c60ac63c5a31e2b18ed58cd48863a56325a81948c0c94886395631ca718c1180104e62054301b6184150c02d86006c2b62b97c970bd68e569342ddae96ed14b849a5c2352dc1215a158ae8b45a15c2ba2b15cd58af69457b462bd2315c090ad08c008232a8b61541b0898ae5335d299a294c578894ac50c5a2862b142d58a129c44a46271ae938d149d4884e136224ab12d168968ac4b35625d2212c5588928c4a05c24da39124f08a68e47a4d23d1a9145188b69445b4622d231144d8892680081f2193610c1b0658ae4135d209a2904178652ac3ec5a1f62b0fad587d09c329461e1ae8f0d14794883c0361942b0e5168728ac393561cd220e41586508c3815c1bda38ca0f06668e35a4d1ad1a8cc1186769433b4619d230cc0d8650680081b18d3603715c5f4d82f96c17c36036d5c5b4b82d95c16c2e036d1c556ba2ab451552e8aa578550bc0da5612e2d0a0970502b82805c12e2b096d584b49a2594e12c27036918426b42435c109ab084d28458b0213461092b0849181b46c1db5d0eda287c9103b26c1d9260ec2f036558338b419c560cdab06c910332ac199260cc27036518286ba143450bd220504d82824c1405e0a5a80548c0294881403606c2b0391681c8ac0e35608d220385581c24c0f35007d1803c9101c0ac0e04e06c2300205c190a80aa6c05c2a02a5b0150d80145704cae024d1c022480635d031a281a9340d46a060140082b007168094b801c5600dab008d280468c0224600c0a004118010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 906 bds_32 (dagTraceF m_32 s_32 8 f_32) (cur_32 0) s_32 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 608 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_19 : treeBlockF 608 640 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_20 : treeBlockF 640 672 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_21 : treeBlockF 672 704 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_22 : treeBlockF 704 736 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_23 : treeBlockF 736 768 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_24 : treeBlockF 768 800 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_25 : treeBlockF 800 832 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_26 : treeBlockF 832 864 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_27 : treeBlockF 864 896 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_28 : treeBlockF 896 906 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nj_32_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_18 (fun _ h1 h2 => treeBlockF_at nb_32_19 h1 h2)
theorem nj_32_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_19 (fun _ h1 h2 => treeBlockF_at nb_32_20 h1 h2)
theorem nj_32_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_20 (fun _ h1 h2 => treeBlockF_at nb_32_21 h1 h2)
theorem nj_32_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_21 (fun _ h1 h2 => treeBlockF_at nb_32_22 h1 h2)
theorem nj_32_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_22 (fun _ h1 h2 => treeBlockF_at nb_32_23 h1 h2)
theorem nj_32_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_23 (fun _ h1 h2 => treeBlockF_at nb_32_24 h1 h2)
theorem nj_32_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_24 (fun _ h1 h2 => treeBlockF_at nb_32_25 h1 h2)
theorem nj_32_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_25 (fun _ h1 h2 => treeBlockF_at nb_32_26 h1 h2)
theorem nj_32_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_26 (fun _ h1 h2 => treeBlockF_at nb_32_27 h1 h2)
theorem nj_32_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := block_join nj_32_27 (fun _ h1 h2 => treeBlockF_at nb_32_28 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 906 (dagTraceF m_32 s_32 8 f_32) cur_32) i = true := nj_32_28
theorem lb_32 : LowerBin m_32 s_32 g_32 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff
def s_33 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_33 : Nat := 0x17770000777f
def ep_33 : Nat := 0x600800000000000000000000006000000008000006000000000800001222000022200000144400004440
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_19, s_19, 6, g_19), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_29, s_29, 5, g_29), (m_9, s_9, 4, g_9), (m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_21
  · exact lb_29
  · exact lb_9
  · exact lb_2
  · exact lb_7
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e031a0a320c11563fac7018a131406184c301705ae00590c9479260a481490091051049d1439827300de21b8137006d04d8098c927a81ad402c8001 0x1f230080d401e24400e9302645a09515824356012d380595a088558039490164e40592a0844980585a0741581c04e00e1240584200e1040384001e0b8058220120780481d18915c06b5b178d5c06b4b168d1c05a5b01696805a5715095805a4b01692805a4712891805a3f0168ec05a3a0168dc412360168cc0395b016568059570e85580394b016528059470c85180593f01e4f80393b0164dc039330164c80492f0124b80492d01216c0585a01615c2705601212c0584a01611c1b0460160fc0683e0120ec058370120cc0583200e0bc0382e00e0b40381f00e0780481b0120640381300e048048110440401315c0641501315c05c1501826c00e9801616c012580121240541b0038680201900386003c1500704404c5700595000e1600505403411004034048d1c06a4b01a91c06a3b01a8dc0594b01651c0593b0164dc0592f0164ac0592a01649c0692601648c0384b00e128038470301180383b00e0e80383700c0d80382f00e0ac0382700e08c0381f0160780381d0380500d01401610003b4e038934052450348d406935016124058390160680681600f1781035d020d540f34501a97406a5501a9140395900e5240392a01a498048590121240482a01a0980381d00e068038160120540c0140180500925c00e540048500140500401401610005840018d280534601091803a3e01a494058390160a40581a01a0580a45a0211580735600ed3806a4d01a91406a3500e5240393900e4a806926012124048390120a80682600e0740381a00e0580481500c0501445701ad6c06b5701ad2c06b4700e96c03a5700e92c03a4700e8fc03a3b00e8e803a3701a8d803a3301256c0495701252c049470124fc0493b0124e80493701a4d80493300e4bc0392d00e4ac0392a00e49c039260124941112400e16c0385a00e15c0b05600e12c0384a00e11c0204600e0fc0383b00e0e80383701a0d80383300e0bc0382e00e0b40381f0120780381dce0d1f3624bc6491f1523bb508ded214babc51eab13b9904de4012f8704ade712773848dcc04b67c11d9b03b5280dd2602f4080acc50272b008c8801f19006c1a01700404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00be1ba2b818f58c18828428408217e27c15355014c24c04a14624414214204013c21351010c2082080061022001000 0x7c488121402c0804c5c078bd00d75c1aabf345092b2165242c9d3d1360b254f0499d82f048590b0a41214424280583a3a06c1a0b82c110381e0703a120c024a8048506c288a4111b122048400b02012d31ca2d384566e6ac0ed382cad3515609292164e42c95341260b0b4a01599827048490b0841210424200682e0b0440e0781c0e838405e268a40d17922038500b0200ed7151a22a230566a0a4910262f3135d4a6aac0d141cac859490b274b84d82c952d126580bc0e1642c2903851070a0160e9401b0782e0b04412078240e83830072a00e14118a21e044464880e1002c081f344 12 4095 5 31 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe65f02e856c29e64f026853409a04d01f9cfc07e03f01f80f037413a01d00e805872c01600ac15602b015029c34818384102002 0x1849b02d34472640b4c10c8d300b6039600f2797c1b024300683c0d0201252024240394807091749702d2c442540b4a1088d2e0ae039500f2796c17024280683c0d020d84d1181a05c5eb26bb3cd56c1a2d725d8e4ab585782cae8593a6a26d541782c2e8583a4406d4897288ae5005c7c288bc1129a2d4f4569c6ac16d3a6926c42450b2b4f455a60a70594d0b0b4b815a58270584d906b9151601ca8048500d0200e500242006810926b51cd5a31a5443460d4b50c9583525422460b47c168f42cad3c1560b294d05183c9f0593d072520e4842c900585a5a0ac1612908230683e0b07a120a42410858200703c120641c09048110d02012101f09a1e034 13 8191 6 63 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0b380bb4eec0ba06e80b906a50a902a01a7069c0a6065909602502853e04481020407a1de807809e00711d42114f04c1043c1000208002 0x79044670248045a7f4567e35604b4e03949039410592a079260485a780567d04e0484d0482d0482a0782604825660240581604815790347924404c5e7b35d753557a34507a5d07a5505955059450592a0792603859048490483a780360481d048155115c73044732447645a754567435604b4e07a4d07a4505945059350592a079260485a7205603849048390481d048157015c039506f3470394b059470393b059370484b048470483b048370381f0481d0481b04817048150381304858680546b0446703404b4e6c24d682456b23506941038490384106940038406934a683466724604a3e0693103839038316d34707a4b07a4707a3b07a370394b059470393b059370592f0392b05927039230484b0484a048476a0460483b0483a04837660360482f0682e0382b0482704823048220381f0381e0481b0481703813038128545706b5b07b5706b4b07b4703a5b05a5703a4b05a4705a3f03a3b05a3a05a3707a3603a330495b0495a04957811560494b0494a049477c1460493f0693e0493b0493704933049320392f0392e0492d049270492503923039220485b0485a04857770560484b0484a04847710460483f0483d6e03c0483b0483a04837078360483565034048330482705826048250381f0381e0381d130106326c05a684f26405a60582544e24403968381643f15437144048682506430054240441201004958048580395803858 14 16383 6 63 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107440d007010c002fc1be06f80bd06b50ad02ac29c3e6049802600911e4408f0a3c0881d9e12bf0a42280468e19045c217001130304003 0x9d1349d24403c5e9f35d993559e34506a5d06a5503959039490393a9c13605855058450582a068260381a038165005c97144972449a45a994569835603b4e06a4d06a450395a96156039490393905845058350582a068260381a038169405c04850933470394b039470393b039370484b058470483b058370381f0381b0381a038170381603813039588c1548f1448b13403b4e9024d8c2458f23506941048490484106940048408d34a8c3468b24603a3e0693104839048319134706a4b06a4706a3b06a370394b0394a039478e1460393b0393a039378a1360392f0692e0392b0392703923039220484b058470483b058370582f0482b05827048230381f0381b04819038170381303811a945706b5b06b5706b4b06b4703a5b03a5a03a57a525603a4b03a4a03a47a024603a3f06a3e03a3b03a3703a3303a320395b0395a039579b1560394b0394a03947951460393f0393d9213c0393b0393a03937069360393589134039330392f0392e0392d0485b058570484b058470583f0483b0583a0583706836048330382b0382a0482903827038260382303821038170381605815510547002c038588726c03a60049687f164831547e1448606c0486875064048607a054740446f03c6d0346c024730346b02404c5e8435d7f3558334503959039510592a079268205e0485d0483a720360482d0482a07826048256a024058160481569024039501705c68024 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xad05416567281930c98248310a797bc05e00e84730b981c44e016652bbd02e7e13d117b8b825822c00ccc6022a31310980026000 0xbe25c07a50b0054b8044af034bd34707a4b07a4707a3b07a370594b059470593b059370592f0592d0592b059270592505923b7046ae0360782e0381eb9024b802407940b924db0245b823507949079390384903841058350581d05815bb35db3355ba3450595d0395905955039510594505925048590484904825b70240481a05816b1024b415c0395004850b0024af024079400384007940b134ab0346af24607939079290383903831058250581d05815b545ab3456b23560594d0394905945039410593505925048490483904825ae0240481a05816bf45705a5b05a5705a4b05a4705a350495b049570494b0494704935bc1340492f0492b0492a049270592604923b6056ad0460382e058260481e03958500549402c03a68a3264a7254a2244ab16c0396899164039609e154981449313c91134aa06c0486090124971348f12403c5ea835da3355a7345a615e0395d0393a961360392d0392a06926039258e12404859048510582a0682603816058158d1241915c8c124048509d1448b124a445aa3456a235603b4e0395a9c156a114e0394d0392d0392a06926039258a12404849048410582a068260381605815 13 8191 5 31 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428101d4c7501cc27301c817201c417101c016e096d35b0168158096005705581560154153094c0404c3340c002820a002020800008 0x128e009070de35c03dac110d500f6a0dd25c01c9c0d04d00b250dc05c024280160800d038d82346989a360911a8688d42306a9a834c910098bcda35d679aab64d140f49207a3a6b91b3585780f2a40793a6909b0124b80925a0385901c2881e0b45a04a0581902c0880e1419a488c914466922328d1194460cb350649223411699e8acce356025a701e969984ac07a3903cad3205598e29c07942024970124b4070920384103c168840940b032058118022b81ed6c0f6b407b577d1ab01ed2c0f69407b47781a301e9680f4aeea25603d2501e91dc648c04a3f0251f0128f40b2b6df15702ca5b6c51c0f27e0793d02c9d80e4e40f26e4113502c9980e4c40b2560592903493816484090b60785a03c2bb44158090960784a03c23b18118090560482902410af00800b03e0681e0240d81605c09026068125f0ae3101517c4b8c2054619b63045b0092c0bd134600362cc191740a8b2044 14 16383 6 63 11 2047 21 2097151
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d20d20d20b30b20b20b20b20aa4a62a60a60a608708418028007e17c15545214c34824804614411d41c018218000c 0xe6234cd03407c5eff35df5355fe345fd25e07a5d07a3ae5236fc15d039594715503951fb05e0785d0783acc036f825cf715c03950f605ced244d8044f945af5456f435607b4e07a5aec256f324e07a4df214d0394944145039410785ad7056f104e0784d04840ed234c9034ed24404c5cef35de8355ee34504a5907a4907a3aec23603959039510792d43125eb05e048590785204851048500783ac80360681e068120483004a500395004850e6244d3044e624404b4ce945ae8456e735607a5ae525604a4907a3903949039410792d421250785ad2056e404e048490784204841048400681e0681204a4804848e236c07b684736407b60e126c039383c13405928e006c04860058200681c 12 4095 5 31 11 2047 20 1048575
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc106f83bc0af00a94ea40a806a00a70659196025419406500930609182020416b599c467019c0611984060058005a190980fcc3810038000 0x20e028039506102e4180522e089050148f22d47515a386ac04b4e01ca480e5040b25a059250242d45815a3609c0484d03c130120940903a0481a02c0b01205608029170348b92201317a326bb133558c1a281e9540f48a0595d01cac816554072a20592d02c92812124090751603602416812095f04b9110448892245116a268ad12356025a701e9140f46a0594d01ca4816514072820592d02c9281216a200ac04839024168120961c4b90d3470352381a8dc072960394701c9d80e4dc0725a0392b01c9380e49409096048470241d8120dc0905a0482b024138120940703e0381b01c0b8121620c0a9090448281a012d3a1449b062458491a80e1240b08205840839a5418d1a0a48c04a3e01c1c8160c61668e07a4703d1b81652c0b28e0593b02c9b8164ac0b24e0484b0242501211e1008c0483b0241d0120de0806c0482b0241381207c0b03c048170240981204a468ae07b5703da381696c0b4ae05a4b02d238168f40b47605a3702d1a81256c092b4049578f8ab01252c09294049478d0a30124f40926e04935024978164b8092560492702491812488090b60485a0242bc54158090960484a02423c3c1180906e078360241a8120bc0705c0482d860160120ac090540482702c13012096060480482301c112f8082026d807b687a9b201ed81fc6a8f4344741323b8951ce48804868678323641519c088bd020 14 16383 6 63 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x91748824032008f0c1b20c1041810c082002e8c74039098dec03600300164eb205712b8140e7f125d11888c02cd15089884c0013 0x50916a828ad403569d12b4fc938072920394103492ca0490090920484103c1281a0680d02d3b2349d9224f4d766e6ab3c3459d11b01a574072b20695501ca881e1540f08a0681a0340b3d81726a489352449c22d4dd15a6c6ad34256034a680e5240d28a0394103c2281e0d40d034068169902e0121426268e0394b01ca380e4ec0726e0484b02c238120ec0b06e0381f01c0d80e0680702e0381601c09ca85525a2892913497126ca89165a46a0394902ca08121240908205940024204acd2a5468d2924601c9c8164c40907204831979a381a92c0d48e06a3b0351bcb051a5026c0592e0242581e11c0907607837034178120ac0d04e048230240cd1d15e866ad3e3469c92b4cc9180b2b60695702ca581a51c0b272039299809401a4964e2480485b03c2b81212c0f08e0483903c1281607c090360681a02c0b81a05809026f805487016494db0092d11d164908aa470512480d80486889832012182300a9120448681642c09214029110348480a01317a446bb1d355909a280e564072a20592d02c92c80178090ba0483a8801b01e0980904a0481d0240d0160580902b08014 13 8191 5 31 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0208c8201d4d7501d407405bc56e05b4163298c06205880610584060058005f0548d25b4940230860b170454215001ce06040840008000 0x2c06b806b58221aa01ad42be4b95e15c01ca8016480090702103402c1401e0600969c07a4d03d228165340b28a04855ae027012134090720482a03c130120680b02c04858ad22c564db2b06a8048580241c0128e00969004b4902524d4c4f59a26b5112d6c092d3c0f44606b4d02d17812d4c952a26894f254a69a201317aac6935525eaa1220128faa42bacc155a809eb5c4d69c0ba22055a601e8b80d7348b79745ac9a2be0515af66ac04b4e03d2ddd895eea49f7024d03d25db891de048a07a4302cadda455ed029f6314d02ca580e526c228e4a14502ca180e5040f25e0592bae89381648c090b75b05aab82bd2c158090720782f02415c680a80f04ec60260241181607c090367c01a02c0b86c05809026f61549900c504d928a6a940344a49364dc992784a936244988944bc492900d804860970924d48d25a2494635da09aad14d16884bd3423601cac80e5440d24b2c1240242c8121440f04a0681a0340b4ac491884b803950950920121427648929124 14 16383 6 63 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0ce0ca2a72a60a22a019848698037e17e07e07e060f6005845805425214a436a2e42c12c02c02a10ee0e0045040002 0x5f8092fa02804b59c01a4ddc916e847af4235b50a2d9c4f49c26b7f05e0242cdf0148090a358045aa0224700a99c04c7e01a1200b5e115196048ca024bc1a03b48d19a088c9024bd2365cd1a1ea8c979460bb9aa3b0910090d0cc0646401201e961e64a8c7024a88225d115ae66b5723567991b01e8d6c027a03939b889a80e4c40f25b5f12503c2d5401580f05a0782503dae3cc9300f4816f05cb5a2a0800503e0296b3401f09a08c1103c0296d46cb323413d192d88c16a35401ca40f4510090d0220640e80a00ed700b2b04c1540e00a5341100708167456b31ad594d5ac047b642352609b0164d40b2555e12602c2d530158070720581d02c0a80f1700b6b84c14c02ca05881700747003938 12 4095 5 31 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8101d0d6734eec3710dc03700acc2b00ac02b009072400900220888022007841e007801b0c6c01b006c017105c0170054215000150000000 0x4c5e03d2e81e9540b2ba05955cf02f01217409092048350241501e09809034058160262f01e9740f4aa0595d01cac816554072a2048490241a8120a80f04c0481a02c0b01ed6c0f6ae05a5b02d2b8168fc0b47605a3702d1981256c092b404957ce8ab0125140927e0493b0249d0124dc0f26c04933024978124ac092540492702c9301248c090b60485a0242be701580908a0483f0241d8120e80906e07836024198120bc0705c0482b0241501209c0b04c0482301c11649593008c804b48ab032648d56e647b99235b309e80e4e73026a03931ad02ac780a9a004c8001a1300b649162b26d99626c03d306545b00b2c19406cc60ae61c541f04b98b15c034a8614170078b98c15cc58a861c9700d4a05115cc202e614543080a19245ec89af64097b1e4bb8e25c7a92ae3494b142bd8915dc40ae00e5649e2ab8615201ca880e543060bd8205d8e81533c098fe03425016 14 16383 6 63 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c4a24388062008801e4f7901d447501d407309c816e11949611180160017c151394404c153004c0128249051443b28ec03908e402d3002d 0x98b3c334ede126bf89176446baf14d2c0a2e944d7840bc04859df829012146b006b5403490815364099060343001603d343f4991ac04953034de1aaed8d377668afd24603d22e8c53407293ba14501ca081e4b74424a0783aa901b01e0b40f04a07c6c7e92e01e943700d9b34546a81235009366680e62446c01a34c0936c8d9b54687aa326d1183646a8e52640242435c111a404803c6c02cb4158590580294f03401c286bcd575269bae345d1926eb4914ac28c0594502c95684498070920583aa701b0160740b02a03d6c02e361585700b2a1ab06cd322a0ac05054029a63401b0a20bc0d052029a946cd423413d1934e8c1a535401cb40d4590090902e0441400a00e92007291a336c035b411cd900d6c1a226cd08b600e5800b240048381681a0160a00f03004c5ee59aff20d77886af81355df1a2ef497f724ba07a5bdb92bbe89540f4a607a3bd891bec057f582ba0595b01cacea855ca82aa0595301ca88164ef4826e0792f02c95e8049c0b246048490241de740eaae06f4b03603c178120ae3e054078276881301208c0b03e0481b4080d01605c4e02c04813 14 16383 6 63 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74e981a506940a40668a8b3e2818a021848506140830a0817829a4f525d14d19b0544150054009302400900240021c08002000800200002 0x3be68e06a4b0352381a8ec0d46fd9146e809b01a4b80b0960584702c1d8160dc0b05e0582d02c1581609c0b04a058230240cf6c493b424806940ed926f48917b446a069490349c812124090820583502c0e816057ba6bbd5355ee1a280e5640729203925ec892016174090b205855024288161140b04a0381d02c0af4c490072a1d2124eb02e012143a2248069400242001a503a6695d2346e892301a4e40d25204839024188160940b03a05815eba2d75515ba86ac0394901c9c80e497a02480584d02424816114090820583502c1280e0740b02be145701d2d80e95c0749603a4701d1af788d3b02adcf14601c9701616c0b0ae0584b02c238160d40705e0382d01c1580e09c0b04a038230240c8160540969c07a4d03d22816534072920594501ca0812154090720482a03c130120680b02c07b4b03da381692c0b48e05a3f02d1d8168dc0b46604955024a58125280928f5b1460249f8124ec092740493703c9b0124cc0925e0492b0249501249c0b24c049230242a81212c0909404847e68230120fc090760483a0241b81e0d8090660482f01c170120ac090540482702c1301208c0704404c58c89b270cd52aa06991346db126f289175229a03949e48a280e506b206b2202a6d0132100686202d5a46cc89ae71c9b00f4c1c616c02cb07141b382049c0014 14 16383 6 63 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e05e947a01e027801dc17701d817601d41730981360017c15d097405c056c15b016815809600454c47411003c20f003420d001480500005 0x3b4c80d16a02456804d5806a5a7fc95803a4901a8e40695a7d0559fe14e00e5240694200e504039400121240484101a0b44202501e064068117e88d1f51347e8911f63447d88c1f73507d491003c5e7f0d75f13557ecd1406a4901a8e9f92367e05780695201a4e9f413600e4b80392d0121640485101a0b43c02501606405811012141ef2447ac511ef2447b0d11ec2307b4d41eb2447c9169f14567c0d5803b4e01a969ee25601a8e40695a7a8559e914e01a5080392e00e4b4048490121040682d0d0094058190160461a45701ad6c06b5a01ad5e1435601ad2c06b4a01ad1e0a34601a96806a5781095806a4a01a91dfd24600e8fc03a3e00e8f40395b01a568069577cc5580394b01a528069477a05180392b00e4a4039217784800585b68015c0584b57411c0683f01a0f40583b0120e4068371040d4058330120c40582b0160a4068270160840381f01606c0781901605c0381301a045e025c798551e025c790551e536c78c9b003a6077c8d1e216c754591dc154750511e025c01a941d2154768511d1134 14 16383 6 63 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a29857cd5814839200460918046011803640d803600d803600c843008c003000c0020407c11d087401c046c10750181030c0420100001 0x884d2a2034687c91803a3e0120e405831894d1c06a4701a8dc0394b00e528039478885180393b00e4e8039378784d80392b00e49c0584b01611c0583b0160dc0582b01609c0381b0160640381700e04c038118f515c06b5701ad1c03a5b00e96803a578e495803a4b00e92803a478d091803a3d00e8dc03a3500e56c0395a00e55e2f15600e52c0394a00e51e2914600e4dc0693600e4d40585b01615c0584b01611c0583d0160ec058370160d40382f00e0ac0582900e09c0382300e0840381f00e0740381b00e068048198980600381700e058058158740500381300e045e012086cdb006b6883cd9006b60860d520e34480899208254804910039687c4591fb1547c0511df1208008d1ef13401b17a1935d83cd561834585c97806a5d01a8e9ff2368585780695d01a4e9ee1368541740485911c154048518489721115c8401700485081c911fa14484d16a0f456838d5806b4e01a96a0625683493806a4d01a569f91568305380694d82c134048491101140484100e502072347ac4d20724400f1720935d808d560834500e96406a4901a8ea062368145780395901a5480395100e5400693a7a84d8048590121440682d10c0940781901a0440393000e94003950012142002447d451200244 14 16383 6 63 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8503c35dc2ea2750314d842bc35c12e01266920480a4011c26d13601a84d0268033091448804210bb03901c00e00130080002000 0x23f36c00e9a2372648ec952362448f85b0039688b4590039608c85522c14489c062250148900522b13488c05003c5e8f0d76373558ecd163a15e00e5740393a8a84d80692600e494048590121440582d0160940381d00e0680381601605622014884051e415c012142200148c45121f0148e116a374568d8d5803b4e00e56a301568d45380394d01a49803925012124048410160b40582500e0740381a00e05805815878052311348c491003c5e8ccd762d3558c8d1406a5501a9140394900e4ea3013600e4b40392501617404859016154048510160b4058258489722b1448ac9122e45a8b515a2c35600ed3806a4501a8d40395a8a85580393900e4b40392501613404849016114048410160b4058258a09722734701a91c06a3700e52c0394700e4ec0393700e4b40392b00e49c0392501212c048470120ec048370120b40482b01209c0482500e07c0381b00e05c039588805522314487c4d003b4e8909362024588c8d40484901610405840 13 8191 5 31 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x91041ba082fc47c13e01b9cdc06d0b681b02c0c6002f85782bc05d0a8b14409e24079e8cf407a03639b00d046802d38e440b4002 0x26035d96cd565f34597897a4e23600e5640395101a49404859012144078259180900681d01e0564502479897003950012142440249549124302497116a5b456968d5a542569649380394900e504069250121240484101e0964202401a074078159548d25524495cd7651355958d165423601a5540694501e1740485901e1540485101a074078158445724f24493c9125245a94515a503569389580694501a4d40784d012124078450121040681d01e0564c15c00e5424b34700e52c0594700e4ec0593701212c048470120ec0483700e07c0481d01206c04817012054038139109524724490c8d24824d910916472350125240594100e1240384101650003840914d2a4434690c918049390164c40383900e0c64934791891a4223601e52c0794701e4ec079370164a40384b01a11c0383b01a0dc0382901a07c0381b01a05c0381398515e5d356960d1a532569349180395b01a55c0394b01a51c0393901a4940585b01e15c0584b01e11c058390120a64a02801e0964102400e07c0681d01606c0581701e0540381384855228018 13 8191 5 31 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x86121807935e407901e017315c8171059ca67019816601941650190157354c453014815105440500508e4200f4510b44000e080cb0204002 0x1ad720d24c01a9027f15c00ed3806a4d01a914039559f45380394d00e4e40392a01a4980584d0161140381d016054039589ed1627a36c9e4d500395800e4e003a3800ed2003b4900e9267413d7bc4d67212d7e84967003d0d80d66902d0f8096742549c8d127024400f17a773499d897a7524400e8fa7315d7b85567113d7e44d66f05d0d41566803d0f40d404c5c0161604b0540cc0526914400e502692446a116a6c4569acd58de24d9a89140595a9a05580394912c118058450160a8dc0260160680581601317005b5c9985704b04c016102aa45ba9d16aa3457a4515a8b35600ed3806a5ba1895e8524fa0093406a4b9f891e0a24501a90c0395b9f056a781579b85580393901a4bc0392b8d04a8069277a04980392301616da40579b413e6704d01612c0484999411c4a04501610c0484101a0bc0582b36c09c0582300e07ca001d01606c058170c8054038138445524c01896cd925f354968d126326c944992562549409126216c00e5824b0289240924802493c8d247024 14 16383 6 63 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20aa4aa0a62a60a60a60a03a00a00a00a009846f56e06e06e06e06a24724604224013842692031e11e01e01e000f000 0x21225ca705729805c01e1429c150a4c14004c5ca6457298150a5097007a50a4c5705005ca8917aa135ea8097a9f25da789720f255a7494a9b15ea685763712a7c449a9705ea581769505c0121644f055a4814804851012140a301d0e00568e124a3405003b59a40d2687245a108f60e235a3c57803959a30548039519e4516751448d84a9f01266941166b03d1380d4a201d0dc056884547b4491ec124a20d02072347bc511eb124a291b28346883d19289460a1cd520624400e5a1ee1647a849006a58834951e91249c851284456a0cd6a823568348d806a3501a56a7115601a4b4069253780f404839a040d40483101a0b4dd025 12 4095 5 31 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902d44b502d40b30ac81ae12949a112840a0067c1913a4408c157ed5f0148d453466c1510540150024c0900240090008702000800008000 0x6c6c85c97006a50af85b2b94547dc491f6124ae4d02002447e84d1f5124af11b2bb46883d192ba460ae0d51ff26400e521f91447d049004d6c0161a0550640ec0527013400e5416d35dad4d56b4345388976b325500e5640593a9bc4d8550560161540582a3800980581a01605804d6c0171b2b116c1541700585000f17ad135fb38d76ca357a44d56c4345b0c97ebf25d01a96ebd25785095406a5301a8eeb723700e5240393bab44ea781379b84d80692f00e4ae3912a01a49df312600e48eb605fac81740585b012166b0057150154058530121440583b5a40dc0682f0160acdf02701608c0381f2940740581b01605c3a01500e04c03c5e01a97406a55ab85780395d00e5240393500e4a8069260161740585500e0740581500f17806a5d01a9540394900e4d40392a01a4980585d012164058550121440381d01605406b5b01ad5c03a5b00e96803a57ab495803a4500e8fc03a3b00e8e803a3701a8d803a3300e56c0395a00e55eac15600e5140393f00e4ec0393a00e4dc0693600e4cc0585b01615c0583f0160ec058370160cc0382f00e0b40382b00e09c0582500e08c0381f00e0740381b012064038170160540381300e046a2564a4119003b489dc592a2355a0c8f6a92359ec5563812a7c8499a803d0120e6a80350120c4a401d0e4056a24589e8db2a626c01a982a516ca901b005860a6417294050 14 16383 6 63 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb916d44b502d01b402cc1b30290fa4027c577a1a8d3eb0e843a00e802e30b802e00b80271c9c027009c0270094213484030f043c00f0000f 0xf17006b5cb7c9720c14c01a50004c5c01e160f1054390092da244b68911b545ab7115adb35601e96ad925617453403949b60514039413c41180784501e0a80782601e0685b01601317007b5cb58970f104c01e1031445bc4516b0d457bed15af5356bcc96aef257b9c9580695badc55ee614fb805340694b00e526de1478285140694300e5065812d01a4ac069277f44940785b6c415edd04fb5c1340784b012126d50473c0114078430121053e02d01e0ac0782738c0940681f01e06c5a01701a04c03b4e01a93406a4500e5540393900e4a806926016134048490161140484100e0740581501ad2c06b4700e95403a4b00e92803a479f091803a3f00e8ec03a3a00e8dc06a3600e8cc0395500e52c0394a00e51ed314600e4fc0393b00e4e80393701a4d80393301612c058470160fc0583b0160dc0583300e0bc0382d00e0ac038270160940382300e07c0381d00e06c0481900e05c0581500e04c0381100f162a1364b24d5276134a84d1abc24db409167a1358f04a9fc1265b413404849b3c114048412a0074400159ed1b2a135cb349b006a60b305b2cb06c016182c7124b1805003c59b24d3ac224d860916b8235b2057803959b14548039519e44d6751348ec4a9fb126ad0134580455a80d4a701d0fc05406a6885c991f81249d04d2c2355af0d36c134585c91806a4501a4ea7313601a4b40692538813404849b001140484101a0b4e1025 14 16383 6 63 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20ba48b88a08a08a08a086268f6805a75a05a05a05435405404484404214204012ab2242202012001e11e000f000 0x2fe25cbf4570059503d81730c45ec2cd7b0a25ec249770815ec1c5770615c00e5660f155c105480395100e5425b12d8084970105ec00176ff05c012164f5055bf0148048510121414102d3a0096f8124bdc092fa349be497af6252bc0916ec244ae0516e413d8384d65a12d804495b2045b6c0f4f40355000b4e7025bd09380694d01a5140692501e1340784501e096f2458bc4db2f0354bac4f600135b8c4b607125ba40f4e6035b680b4ed025bac912e9244bb8d26ed25ebb0912ea15d7fc556e213d8184d6e805d394156d903d3b00d403c5c01a5620c1547f8492e3244b8c912bb45ab9515ae435601a96ae22568305180694501a4a80692617413404849b841140484101a0745c015 12 4095 5 31 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8106040723dc806d151684500f873428910210c84021004ce13004c013003070c003000a08280070c1c007001c003100c003000030000000 0xba48d17a35dc7cd571e34501e8eae823618457403959c74554039513ec1580785501e0a80782601e0685f0160135b007c6cc6c9b0fb05c01e1433535fcc8d772e357becd5728345c5c8eaef237b9c8db2715fc8c5740695b00e567211578505540695300e5440693ba184de5d12d01a4ac069278104972005fc701740785b0121671a0573e8154078530121440783b5d80dd4302d01e0ac078273a80940681f01e06c5e01701a04f1825e01a5740695501a4940785d01e1540782501a5740395901a5540395101a4940785d0121640785501214407825c5cd5b1625601a56c0695701a4d40392901a4940785b01e15c078350120a40782501a07c0681b01a05c06813c31592fa464bb89930c355bc8956bb13d00e4e71313500e4c65c12d80c495b503d0120e7120350120c54202d3a40970c458bc4db31026cc3c5b006960c381b007860c14542fe05000f1730305cbf41430525c8445730205c01614004c5cc0c17302050 14 16383 6 63 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b0a5c49702542911220960a158a46410c343010c03538d403500d402e1cb802e00b802e00b021d3c6441900601180024f09001050010000 0x794001610004858cf8151c10445f80d00794001610004858cec151c00445f40d004968d00591bf1545f05118206ccfc0f33d034cf00b33a024e2497f8425ddfc96f78257bec9576f253ca0916f5235db857f6915dd9056c03959d7455e91155d5054c03951b105168b1359844be3d12b86849de1123d4c17f4e05dd2416c04859d0815d81055ce414c048516f81157b03551c0bd2302b40009cbf0232a407c8501b18805c1401301a5340394901a5140394101a4940784d0121240784501210407825bccd1b3724601a52c0694701a4d40392901a4940784b01e11c078350120a40782501a07c0681b01a05c06813c2cd932d354bb48d30b346bc48d68a14d00e5273414500e5066012d8244957a04d012127330450121054602d3bc096f246cc2cd733126ccc05b006960cbc1b007860cac4932a024cb4d3b2c25eca494af0235bb08d32514d8605168713597c4b608125c78134fe0455dc0d54502d3b809403d6c01a5a216164814492eb234a28d7726355c94d1406a3aba88da1615601a5540692a01a4986105d012167240550121440681d18005403d6c01b1b32226c858570069500135b0078683ec190eb024 14 16383 6 63 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa852e6584658c110a024007c4e918cac5580a4d48272378684b99702e049490120240408800e20b214002800 0xa4c5700595000f5b36346cd88db36126cd809829b15cd6c5435f06cd7818006a50d70573591240161435601401a5000584000e56359154b1c5128e13401a5000584000e56356154b185128d13400e9a35b264b149528c244a685b35a13cd604d357018d5405004d6cd341a1830647081117f034d48570039503d81735025c1401710125dd449546315d00e5674f15500e54583056d301554802e304088aa01e05804b410543e09705115c00e5434d16c0125834c064d2c1534a04461417007850610170058500135b34846cd1cdb34626cd149834416cd0c5818305cd0014007a500165434105ccf80933b014 11 2047 4 15 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x88110220422841009c438066acc1892e35c0b0949a1838a700c99902e42f0508730e01c01282004008001000 0xc1497006a50bf897007a50df91b37d36cc2897376250df05b37b160de81b379060ddc97006950dd049007850dc40900694001e10374254cac912f823401e50006840dc49532a244bdc8d376364ca4d52f6344c249b375128dcc49372028dc009003d6cda05a29b164b205128f1348445736d05c0121436b25c1445721b25ddb09569b156d9c5566212e78c4886305d0121676a055012144870190600475c1548489705005c0121436826c00e98367164d9855365144a7057006950 11 2047 4 15 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x753a1a3d05cd3c81221008004 0x1c1a68c2932658912f94690925ce202e009140f84b9c315c00ea861495b824ab0d95d00eacf0e55403aa31f92979490a02174048b3c285501228a4a0a4c3043bba54844ae007540f60b802450e0db6704993814a9c0244 9 511 4 15 10 1023 21 2097151
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_28 (Nat.sub p 896)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x3394bfc405ce14aaf0c573850ab9ca5de01b6700993804a9c0244ce52def31b3796d9bc96cde4b06f21b3790c19ca57ddd2e6e0d9370251ba254dc0926e00a3714a9b8024ce529e7257f6d0b9b5255dad2e6d4157392bbb2a6cd94b26ca553652899c95bd7a366bcdb35e4d9af260d78366bc183392afae15cd55326aa4f3592a9aa934d540c6ac553550299c953ce42fea45734f4aba825cd3caae721774a2d9a5064d282a694113390b7a1c6cd0db66869b3434c1a196cd0cb067215f410b99d164ce81e67c1533a0699d02ccec2a674093390a600b47cdd2300292f1a6bf99945ccc22e34d772f4d99796ccbc36634d5f2969d94a5eca892654093294a58d345c68afe48d572468b92055c68aee449b31a2af8d05fc75aae3ad171d2ab8d05dc6d3663415c0148f8c25ec59ab62c958014776ac5bc489ae240d6d58b58726cc38b661c1b2d58af7e45ebf1af5f897afc4bb7e15ebf0aedf8573054b97e152c082e604142fc0bd7e05dbf02e5fa972fd2b97e052b562b5ecd26f64bd7b924bdc125ec94ad56ad7a24eb552d5e1162f06d978354b552bdd0d26e84bd74244bad225d0576e94897405db552b5aa53ee18ad70b56b8d225c295ae108b6a94db7d2e5aa51ed509f6c456b61ab5b4912d84ad6c145b5426dac972d508e00a37b4ca300252eb06bf67a45b3c22d60d76cb4d96596cb2c36560d5ec569d6295eb189258c052c52a558345ac12fd80d56c068b60045ac12ed7c5b2b04af5c46cae234571182b96815c354ac11bd6017eb36ab59b45acd2ad60176b12d958057004a3d5c57aac4ad561560049dccb16ea846b540359962d5489b2a42d95206c9962bd2517a926bd4925ea492ed24972924a54e150a48af524576982b94c150a482f524176920b949a5ca4cae52414a658ad46349a30af51a4928d02946152995ab50f1b2878c144340a1daa4ca95e6549f40c56a05ad502d5a8106b32a4d9fcae4ca91e7d29d3295a9e62c4f2db2796a9329579bda4cde97a6f4893a2549bcaece4d126f27b382449bc2ecca55a6509f344569a1ab4d0916694893415699426ccc5726508e00937989364c45b2418af2f35d979a2cbc97a416ad2cc5a9662b4b2d5a5949d20b46951aeca8d16554892a2369052b49d16a4e8ad2735693d2249c95a4148d2615c92da3c820a24268f23a4d91d1ac8491a4369521b4690d234848da410480092f8f9b647c5b21d8af1d35d8e9a2c7457a1d4ad1ac5a8d62b46ad5a3529d0ea468c1aec60d163148918136874ab45516a2a8ad153568ad2245455a1d28d1425c89da3c3a0621e68f11a4d88d1ac3c51a1f6950fb4687d2343c4da1d0280092b86db63d115e156bb0ab458552f42a57a150baf435682e2d420972102b90805c82e2b416d5a0b49d0594e82c26bd0d1a056bb02b4581d2240a8da052bcf42567fa2d3fd159fe6ad002447f92b3fc539e848cfa35d7d1a2bf4911f446cfa15e7d5a83ec8c1f5488fa1367a0ab3d3169e98acf4b567bd223d2959eb6a0f62307ad223d2559e929cf414600493bcc551e26d8f2154789363c45b1cf8aef025c77da3b9e8d1d96baecb4576926bb48d5d9248e79567422d3ac171d08ace8356745a53a2d19d148ce812473ca300248dcd08c0084b681afb92915c928ad035d7153638a5b1c50d8d03576fda737e179c0048e00146fc29340d15a04bedd3556e9a2b74515a04badc06c6812bb651b1b28d0d94606cda0364d51a046ed015f6b5aab5ad15ad48ad015d6ac3634055da58d8d2c686963034cd01a56a8d0137685b63429b1a12d8d012700423b3c1799c2acce0560041da9716d9846acc13552e2d3289b1942d8ca06c52e2bb05179826bcc125e6092eb04971824a4c595c62ca8304579822bac115c61d2e304549842a0c20506082f3041754b8acbe3495f02f2fa0917d028be05252dab2ef1b1778c0bc3405ddaa29695d4b49eb8c565c5ad2e2d597126aa5a4d5bc2e29691d6a8d8b54605ada02d4d514b2aea594f5922b2c8d69646acb223552ca6ac41714b28eaf35c5792e2bc5714b24eae04e52c2d2b1161586d8ac35452c2ba98d254c4bca624454d2a29857551688a613d53d2a2981754d688a603d52c2b0020dd484d8a406c49e2ba88d754468aa225e49dab27f1693f8ac9fb564fd2724ed193a6ba9d3454ed222748d9274ac9a45a4d22b268d59354889a25649d232641713168e939284a1a3a5a9352d46a941464a5a5252d192948c9413649c920020bd246d89206c40e2ba40d752068a9005e40cab2371691b8ac8db5646c27206519166ba8b34545d2222c0d9030ac8845a4422b220d59114888805640c2321c9710d68e8182c411a3a129350946a82046415a520ad190548c8203640c120020ad016d8634573edae9f6d14fb4bc7d95d3ec2f18cd58f18b47b25c3d8ae1ec170f18ac78b563c5271e2534f109c633463adae9d6d14ed48875a363ac2f18c958e48b472456391ab1cc910e44ac7204e319231c0db0e04d87006c318ab9b8d70dc4b86e05c318a39a4d74d268a6c2443491b1a4578d36a06a23034d221a44d8c60ac63c5a31e2b18ed58cd48863a56325a81948c0c94886395631ca718c1180104e62054301b6184150c02d86006c2b62b97c970bd68e569342ddae96ed14b849a5c2352dc1215a158ae8b45a15c2ba2b15cd58af69457b462bd2315c090ad08c008232a8b61541b0898ae5335d299a294c578894ac50c5a2862b142d58a129c44a46271ae938d149d4884e136224ab12d168968ac4b35625d2212c5588928c4a05c24da39124f08a68e47a4d23d1a9145188b69445b4622d231144d8892680081f2193610c1b0658ae4135d209a2904178652ac3ec5a1f62b0fad587d09c329461e1ae8f0d14794883c0361942b0e5168728ac393561cd220e41586508c3815c1bda38ca0f06668e35a4d1ad1a8cc1186769433b4619d230cc0d8650680081b18d3603715c5f4d82f96c17c36036d5c5b4b82d95c16c2e036d1c556ba2ab451552e8aa578550bc0da5612e2d0a0970502b82805c12e2b096d584b49a2594e12c27036918426b42435c109ab084d28458b0213461092b0849181b46c1db5d0eda287c9103b26c1d9260ec2f036558338b419c560cdab06c910332ac199260cc27036518286ba143450bd220504d82824c1405e0a5a80548c0294881403606c2b0391681c8ac0e35608d220385581c24c0f35007d1803c9101c0ac0e04e06c2300205c190a80aa6c05c2a02a5b0150d80145704cae024d1c022480635d031a281a9340d46a060140082b007168094b801c5600dab008d280468c0224600c0a004118010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 906 bds_33 (dagTraceF m_33 s_33 8 f_33) (cur_33 0) s_33 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 906 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 906 (dagTraceF m_33 s_33 8 f_33) cur_33) i = true := nj_33_28
theorem lb_33 : LowerBin m_33 s_33 g_33 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x1777777f
def ep_34 : Nat := 0x60080000000000600008000000000600000800000000122222200000000014444440
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 6, g_23), (m_24, s_24, 6, g_24), (m_25, s_25, 5, g_25), (m_26, s_26, 5, g_26), (m_28, s_28, 5, g_28), (m_8, s_8, 4, g_8), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_24
  · exact lb_25
  · exact lb_26
  · exact lb_28
  · exact lb_8
  · exact lb_4
  · exact lb_6
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e031a0a320c11563fac7018a131406184c301705ae00590c9479260a481490091051049d1439827300de21b8137006d04d8098c927a81ad402c8001 0x1f230080d401e24400e9302645a09515824356012d380595a088558039490164e40592a0844980585a0741581c04e00e1240584200e1040384001e0b8058220120780481d18915c06b5b178d5c06b4b168d1c05a5b01696805a5715095805a4b01692805a4712891805a3f0168ec05a3a0168dc412360168cc0395b016568059570e85580394b016528059470c85180593f01e4f80393b0164dc039330164c80492f0124b80492d01216c0585a01615c2705601212c0584a01611c1b0460160fc0683e0120ec058370120cc0583200e0bc0382e00e0b40381f00e0780481b0120640381300e048048110440401315c0641501315c05c1501826c00e9801616c012580121240541b0038680201900386003c1500704404c5700595000e1600505403411004034048d1c06a4b01a91c06a3b01a8dc0594b01651c0593b0164dc0592f0164ac0592a01649c0692601648c0384b00e128038470301180383b00e0e80383700c0d80382f00e0ac0382700e08c0381f0160780381d0380500d01401610003b4e038934052450348d406935016124058390160680681600f1781035d020d540f34501a97406a5501a9140395900e5240392a01a498048590121240482a01a0980381d00e068038160120540c0140180500925c00e540048500140500401401610005840018d280534601091803a3e01a494058390160a40581a01a0580a45a0211580735600ed3806a4d01a91406a3500e5240393900e4a806926012124048390120a80682600e0740381a00e0580481500c0501445701ad6c06b5701ad2c06b4700e96c03a5700e92c03a4700e8fc03a3b00e8e803a3701a8d803a3301256c0495701252c049470124fc0493b0124e80493701a4d80493300e4bc0392d00e4ac0392a00e49c039260124941112400e16c0385a00e15c0b05600e12c0384a00e11c0204600e0fc0383b00e0e80383701a0d80383300e0bc0382e00e0b40381f0120780381dce0d1f3624bc6491f1523bb508ded214babc51eab13b9904de4012f8704ade712773848dcc04b67c11d9b03b5280dd2602f4080acc50272b008c8801f19006c1a01700404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00be1ba2b818f58c18828428408217e27c15355014c24c04a14624414214204013c21351010c2082080061022001000 0x7c488121402c0804c5c078bd00d75c1aabf345092b2165242c9d3d1360b254f0499d82f048590b0a41214424280583a3a06c1a0b82c110381e0703a120c024a8048506c288a4111b122048400b02012d31ca2d384566e6ac0ed382cad3515609292164e42c95341260b0b4a01599827048490b0841210424200682e0b0440e0781c0e838405e268a40d17922038500b0200ed7151a22a230566a0a4910262f3135d4a6aac0d141cac859490b274b84d82c952d126580bc0e1642c2903851070a0160e9401b0782e0b04412078240e83830072a00e14118a21e044464880e1002c081f344 12 4095 5 31 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe65f02e856c29e64f026853409a04d01f9cfc07e03f01f80f037413a01d00e805872c01600ac15602b015029c34818384102002 0x1849b02d34472640b4c10c8d300b6039600f2797c1b024300683c0d0201252024240394807091749702d2c442540b4a1088d2e0ae039500f2796c17024280683c0d020d84d1181a05c5eb26bb3cd56c1a2d725d8e4ab585782cae8593a6a26d541782c2e8583a4406d4897288ae5005c7c288bc1129a2d4f4569c6ac16d3a6926c42450b2b4f455a60a70594d0b0b4b815a58270584d906b9151601ca8048500d0200e500242006810926b51cd5a31a5443460d4b50c9583525422460b47c168f42cad3c1560b294d05183c9f0593d072520e4842c900585a5a0ac1612908230683e0b07a120a42410858200703c120641c09048110d02012101f09a1e034 13 8191 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0b380bb4eec0ba06e80b906a50a902a01a7069c0a6065909602502853e04481020407a1de807809e00711d42114f04c1043c1000208002 0x79044670248045a7f4567e35604b4e03949039410592a079260485a780567d04e0484d0482d0482a0782604825660240581604815790347924404c5e7b35d753557a34507a5d07a5505955059450592a0792603859048490483a780360481d048155115c73044732447645a754567435604b4e07a4d07a4505945059350592a079260485a7205603849048390481d048157015c039506f3470394b059470393b059370484b048470483b048370381f0481d0481b04817048150381304858680546b0446703404b4e6c24d682456b23506941038490384106940038406934a683466724604a3e0693103839038316d34707a4b07a4707a3b07a370394b059470393b059370592f0392b05927039230484b0484a048476a0460483b0483a04837660360482f0682e0382b0482704823048220381f0381e0481b0481703813038128545706b5b07b5706b4b07b4703a5b05a5703a4b05a4705a3f03a3b05a3a05a3707a3603a330495b0495a04957811560494b0494a049477c1460493f0693e0493b0493704933049320392f0392e0492d049270492503923039220485b0485a04857770560484b0484a04847710460483f0483d6e03c0483b0483a04837078360483565034048330482705826048250381f0381e0381d130106326c05a684f26405a60582544e24403968381643f15437144048682506430054240441201004958048580395803858 14 16383 6 63 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107440d007010c002fc1be06f80bd06b50ad02ac29c3e6049802600911e4408f0a3c0881d9e12bf0a42280468e19045c217001130304003 0x9d1349d24403c5e9f35d993559e34506a5d06a5503959039490393a9c13605855058450582a068260381a038165005c97144972449a45a994569835603b4e06a4d06a450395a96156039490393905845058350582a068260381a038169405c04850933470394b039470393b039370484b058470483b058370381f0381b0381a038170381603813039588c1548f1448b13403b4e9024d8c2458f23506941048490484106940048408d34a8c3468b24603a3e0693104839048319134706a4b06a4706a3b06a370394b0394a039478e1460393b0393a039378a1360392f0692e0392b0392703923039220484b058470483b058370582f0482b05827048230381f0381b04819038170381303811a945706b5b06b5706b4b06b4703a5b03a5a03a57a525603a4b03a4a03a47a024603a3f06a3e03a3b03a3703a3303a320395b0395a039579b1560394b0394a03947951460393f0393d9213c0393b0393a03937069360393589134039330392f0392e0392d0485b058570484b058470583f0483b0583a0583706836048330382b0382a0482903827038260382303821038170381605815510547002c038588726c03a60049687f164831547e1448606c0486875064048607a054740446f03c6d0346c024730346b02404c5e8435d7f3558334503959039510592a079268205e0485d0483a720360482d0482a07826048256a024058160481569024039501705c68024 14 16383 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xad05416567281930c98248310a797bc05e00e84730b981c44e016652bbd02e7e13d117b8b825822c00ccc6022a31310980026000 0xbe25c07a50b0054b8044af034bd34707a4b07a4707a3b07a370594b059470593b059370592f0592d0592b059270592505923b7046ae0360782e0381eb9024b802407940b924db0245b823507949079390384903841058350581d05815bb35db3355ba3450595d0395905955039510594505925048590484904825b70240481a05816b1024b415c0395004850b0024af024079400384007940b134ab0346af24607939079290383903831058250581d05815b545ab3456b23560594d0394905945039410593505925048490483904825ae0240481a05816bf45705a5b05a5705a4b05a4705a350495b049570494b0494704935bc1340492f0492b0492a049270592604923b6056ad0460382e058260481e03958500549402c03a68a3264a7254a2244ab16c0396899164039609e154981449313c91134aa06c0486090124971348f12403c5ea835da3355a7345a615e0395d0393a961360392d0392a06926039258e12404859048510582a0682603816058158d1241915c8c124048509d1448b124a445aa3456a235603b4e0395a9c156a114e0394d0392d0392a06926039258a12404849048410582a068260381605815 13 8191 5 31 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428101d4c7501cc27301c817201c417101c016e096d35b0168158096005705581560154153094c0404c3340c002820a002020800008 0x128e009070de35c03dac110d500f6a0dd25c01c9c0d04d00b250dc05c024280160800d038d82346989a360911a8688d42306a9a834c910098bcda35d679aab64d140f49207a3a6b91b3585780f2a40793a6909b0124b80925a0385901c2881e0b45a04a0581902c0880e1419a488c914466922328d1194460cb350649223411699e8acce356025a701e969984ac07a3903cad3205598e29c07942024970124b4070920384103c168840940b032058118022b81ed6c0f6b407b577d1ab01ed2c0f69407b47781a301e9680f4aeea25603d2501e91dc648c04a3f0251f0128f40b2b6df15702ca5b6c51c0f27e0793d02c9d80e4e40f26e4113502c9980e4c40b2560592903493816484090b60785a03c2bb44158090960784a03c23b18118090560482902410af00800b03e0681e0240d81605c09026068125f0ae3101517c4b8c2054619b63045b0092c0bd134600362cc191740a8b2044 14 16383 6 63 11 2047 21 2097151
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d20d20d20b30b20b20b20b20aa4a62a60a60a608708418028007e17c15545214c34824804614411d41c018218000c 0xe6234cd03407c5eff35df5355fe345fd25e07a5d07a3ae5236fc15d039594715503951fb05e0785d0783acc036f825cf715c03950f605ced244d8044f945af5456f435607b4e07a5aec256f324e07a4df214d0394944145039410785ad7056f104e0784d04840ed234c9034ed24404c5cef35de8355ee34504a5907a4907a3aec23603959039510792d43125eb05e048590785204851048500783ac80360681e068120483004a500395004850e6244d3044e624404b4ce945ae8456e735607a5ae525604a4907a3903949039410792d421250785ad2056e404e048490784204841048400681e0681204a4804848e236c07b684736407b60e126c039383c13405928e006c04860058200681c 12 4095 5 31 11 2047 20 1048575
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc106f83bc0af00a94ea40a806a00a70659196025419406500930609182020416b599c467019c0611984060058005a190980fcc3810038000 0x20e028039506102e4180522e089050148f22d47515a386ac04b4e01ca480e5040b25a059250242d45815a3609c0484d03c130120940903a0481a02c0b01205608029170348b92201317a326bb133558c1a281e9540f48a0595d01cac816554072a20592d02c92812124090751603602416812095f04b9110448892245116a268ad12356025a701e9140f46a0594d01ca4816514072820592d02c9281216a200ac04839024168120961c4b90d3470352381a8dc072960394701c9d80e4dc0725a0392b01c9380e49409096048470241d8120dc0905a0482b024138120940703e0381b01c0b8121620c0a9090448281a012d3a1449b062458491a80e1240b08205840839a5418d1a0a48c04a3e01c1c8160c61668e07a4703d1b81652c0b28e0593b02c9b8164ac0b24e0484b0242501211e1008c0483b0241d0120de0806c0482b0241381207c0b03c048170240981204a468ae07b5703da381696c0b4ae05a4b02d238168f40b47605a3702d1a81256c092b4049578f8ab01252c09294049478d0a30124f40926e04935024978164b8092560492702491812488090b60485a0242bc54158090960484a02423c3c1180906e078360241a8120bc0705c0482d860160120ac090540482702c13012096060480482301c112f8082026d807b687a9b201ed81fc6a8f4344741323b8951ce48804868678323641519c088bd020 14 16383 6 63 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x91748824032008f0c1b20c1041810c082002e8c74039098dec03600300164eb205712b8140e7f125d11888c02cd15089884c0013 0x50916a828ad403569d12b4fc938072920394103492ca0490090920484103c1281a0680d02d3b2349d9224f4d766e6ab3c3459d11b01a574072b20695501ca881e1540f08a0681a0340b3d81726a489352449c22d4dd15a6c6ad34256034a680e5240d28a0394103c2281e0d40d034068169902e0121426268e0394b01ca380e4ec0726e0484b02c238120ec0b06e0381f01c0d80e0680702e0381601c09ca85525a2892913497126ca89165a46a0394902ca08121240908205940024204acd2a5468d2924601c9c8164c40907204831979a381a92c0d48e06a3b0351bcb051a5026c0592e0242581e11c0907607837034178120ac0d04e048230240cd1d15e866ad3e3469c92b4cc9180b2b60695702ca581a51c0b272039299809401a4964e2480485b03c2b81212c0f08e0483903c1281607c090360681a02c0b81a05809026f805487016494db0092d11d164908aa470512480d80486889832012182300a9120448681642c09214029110348480a01317a446bb1d355909a280e564072a20592d02c92c80178090ba0483a8801b01e0980904a0481d0240d0160580902b08014 13 8191 5 31 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0208c8201d4d7501d407405bc56e05b4163298c06205880610584060058005f0548d25b4940230860b170454215001ce06040840008000 0x2c06b806b58221aa01ad42be4b95e15c01ca8016480090702103402c1401e0600969c07a4d03d228165340b28a04855ae027012134090720482a03c130120680b02c04858ad22c564db2b06a8048580241c0128e00969004b4902524d4c4f59a26b5112d6c092d3c0f44606b4d02d17812d4c952a26894f254a69a201317aac6935525eaa1220128faa42bacc155a809eb5c4d69c0ba22055a601e8b80d7348b79745ac9a2be0515af66ac04b4e03d2ddd895eea49f7024d03d25db891de048a07a4302cadda455ed029f6314d02ca580e526c228e4a14502ca180e5040f25e0592bae89381648c090b75b05aab82bd2c158090720782f02415c680a80f04ec60260241181607c090367c01a02c0b86c05809026f61549900c504d928a6a940344a49364dc992784a936244988944bc492900d804860970924d48d25a2494635da09aad14d16884bd3423601cac80e5440d24b2c1240242c8121440f04a0681a0340b4ac491884b803950950920121427648929124 14 16383 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0ce0ca2a72a60a22a019848698037e17e07e07e060f6005845805425214a436a2e42c12c02c02a10ee0e0045040002 0x5f8092fa02804b59c01a4ddc916e847af4235b50a2d9c4f49c26b7f05e0242cdf0148090a358045aa0224700a99c04c7e01a1200b5e115196048ca024bc1a03b48d19a088c9024bd2365cd1a1ea8c979460bb9aa3b0910090d0cc0646401201e961e64a8c7024a88225d115ae66b5723567991b01e8d6c027a03939b889a80e4c40f25b5f12503c2d5401580f05a0782503dae3cc9300f4816f05cb5a2a0800503e0296b3401f09a08c1103c0296d46cb323413d192d88c16a35401ca40f4510090d0220640e80a00ed700b2b04c1540e00a5341100708167456b31ad594d5ac047b642352609b0164d40b2555e12602c2d530158070720581d02c0a80f1700b6b84c14c02ca05881700747003938 12 4095 5 31 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8101d0d6734eec3710dc03700acc2b00ac02b009072400900220888022007841e007801b0c6c01b006c017105c0170054215000150000000 0x4c5e03d2e81e9540b2ba05955cf02f01217409092048350241501e09809034058160262f01e9740f4aa0595d01cac816554072a2048490241a8120a80f04c0481a02c0b01ed6c0f6ae05a5b02d2b8168fc0b47605a3702d1981256c092b404957ce8ab0125140927e0493b0249d0124dc0f26c04933024978124ac092540492702c9301248c090b60485a0242be701580908a0483f0241d8120e80906e07836024198120bc0705c0482b0241501209c0b04c0482301c11649593008c804b48ab032648d56e647b99235b309e80e4e73026a03931ad02ac780a9a004c8001a1300b649162b26d99626c03d306545b00b2c19406cc60ae61c541f04b98b15c034a8614170078b98c15cc58a861c9700d4a05115cc202e614543080a19245ec89af64097b1e4bb8e25c7a92ae3494b142bd8915dc40ae00e5649e2ab8615201ca880e543060bd8205d8e81533c098fe03425016 14 16383 6 63 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c4a24388062008801e4f7901d447501d407309c816e11949611180160017c151394404c153004c0128249051443b28ec03908e402d3002d 0x98b3c334ede126bf89176446baf14d2c0a2e944d7840bc04859df829012146b006b5403490815364099060343001603d343f4991ac04953034de1aaed8d377668afd24603d22e8c53407293ba14501ca081e4b74424a0783aa901b01e0b40f04a07c6c7e92e01e943700d9b34546a81235009366680e62446c01a34c0936c8d9b54687aa326d1183646a8e52640242435c111a404803c6c02cb4158590580294f03401c286bcd575269bae345d1926eb4914ac28c0594502c95684498070920583aa701b0160740b02a03d6c02e361585700b2a1ab06cd322a0ac05054029a63401b0a20bc0d052029a946cd423413d1934e8c1a535401cb40d4590090902e0441400a00e92007291a336c035b411cd900d6c1a226cd08b600e5800b240048381681a0160a00f03004c5ee59aff20d77886af81355df1a2ef497f724ba07a5bdb92bbe89540f4a607a3bd891bec057f582ba0595b01cacea855ca82aa0595301ca88164ef4826e0792f02c95e8049c0b246048490241de740eaae06f4b03603c178120ae3e054078276881301208c0b03e0481b4080d01605c4e02c04813 14 16383 6 63 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74e981a506940a40668a8b3e2818a021848506140830a0817829a4f525d14d19b0544150054009302400900240021c08002000800200002 0x3be68e06a4b0352381a8ec0d46fd9146e809b01a4b80b0960584702c1d8160dc0b05e0582d02c1581609c0b04a058230240cf6c493b424806940ed926f48917b446a069490349c812124090820583502c0e816057ba6bbd5355ee1a280e5640729203925ec892016174090b205855024288161140b04a0381d02c0af4c490072a1d2124eb02e012143a2248069400242001a503a6695d2346e892301a4e40d25204839024188160940b03a05815eba2d75515ba86ac0394901c9c80e497a02480584d02424816114090820583502c1280e0740b02be145701d2d80e95c0749603a4701d1af788d3b02adcf14601c9701616c0b0ae0584b02c238160d40705e0382d01c1580e09c0b04a038230240c8160540969c07a4d03d22816534072920594501ca0812154090720482a03c130120680b02c07b4b03da381692c0b48e05a3f02d1d8168dc0b46604955024a58125280928f5b1460249f8124ec092740493703c9b0124cc0925e0492b0249501249c0b24c049230242a81212c0909404847e68230120fc090760483a0241b81e0d8090660482f01c170120ac090540482702c1301208c0704404c58c89b270cd52aa06991346db126f289175229a03949e48a280e506b206b2202a6d0132100686202d5a46cc89ae71c9b00f4c1c616c02cb07141b382049c0014 14 16383 6 63 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e05e947a01e027801dc17701d817601d41730981360017c15d097405c056c15b016815809600454c47411003c20f003420d001480500005 0x3b4c80d16a02456804d5806a5a7fc95803a4901a8e40695a7d0559fe14e00e5240694200e504039400121240484101a0b44202501e064068117e88d1f51347e8911f63447d88c1f73507d491003c5e7f0d75f13557ecd1406a4901a8e9f92367e05780695201a4e9f413600e4b80392d0121640485101a0b43c02501606405811012141ef2447ac511ef2447b0d11ec2307b4d41eb2447c9169f14567c0d5803b4e01a969ee25601a8e40695a7a8559e914e01a5080392e00e4b4048490121040682d0d0094058190160461a45701ad6c06b5a01ad5e1435601ad2c06b4a01ad1e0a34601a96806a5781095806a4a01a91dfd24600e8fc03a3e00e8f40395b01a568069577cc5580394b01a528069477a05180392b00e4a4039217784800585b68015c0584b57411c0683f01a0f40583b0120e4068371040d4058330120c40582b0160a4068270160840381f01606c0781901605c0381301a045e025c798551e025c790551e536c78c9b003a6077c8d1e216c754591dc154750511e025c01a941d2154768511d1134 14 16383 6 63 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a29857cd5814839200460918046011803640d803600d803600c843008c003000c0020407c11d087401c046c10750181030c0420100001 0x884d2a2034687c91803a3e0120e405831894d1c06a4701a8dc0394b00e528039478885180393b00e4e8039378784d80392b00e49c0584b01611c0583b0160dc0582b01609c0381b0160640381700e04c038118f515c06b5701ad1c03a5b00e96803a578e495803a4b00e92803a478d091803a3d00e8dc03a3500e56c0395a00e55e2f15600e52c0394a00e51e2914600e4dc0693600e4d40585b01615c0584b01611c0583d0160ec058370160d40382f00e0ac0582900e09c0382300e0840381f00e0740381b00e068048198980600381700e058058158740500381300e045e012086cdb006b6883cd9006b60860d520e34480899208254804910039687c4591fb1547c0511df1208008d1ef13401b17a1935d83cd561834585c97806a5d01a8e9ff2368585780695d01a4e9ee1368541740485911c154048518489721115c8401700485081c911fa14484d16a0f456838d5806b4e01a96a0625683493806a4d01a569f91568305380694d82c134048491101140484100e502072347ac4d20724400f1720935d808d560834500e96406a4901a8ea062368145780395901a5480395100e5400693a7a84d8048590121440682d10c0940781901a0440393000e94003950012142002447d451200244 14 16383 6 63 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8503c35dc2ea2750314d842bc35c12e01266920480a4011c26d13601a84d0268033091448804210bb03901c00e00130080002000 0x23f36c00e9a2372648ec952362448f85b0039688b4590039608c85522c14489c062250148900522b13488c05003c5e8f0d76373558ecd163a15e00e5740393a8a84d80692600e494048590121440582d0160940381d00e0680381601605622014884051e415c012142200148c45121f0148e116a374568d8d5803b4e00e56a301568d45380394d01a49803925012124048410160b40582500e0740381a00e05805815878052311348c491003c5e8ccd762d3558c8d1406a5501a9140394900e4ea3013600e4b40392501617404859016154048510160b4058258489722b1448ac9122e45a8b515a2c35600ed3806a4501a8d40395a8a85580393900e4b40392501613404849016114048410160b4058258a09722734701a91c06a3700e52c0394700e4ec0393700e4b40392b00e49c0392501212c048470120ec048370120b40482b01209c0482500e07c0381b00e05c039588805522314487c4d003b4e8909362024588c8d40484901610405840 13 8191 5 31 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x91041ba082fc47c13e01b9cdc06d0b681b02c0c6002f85782bc05d0a8b14409e24079e8cf407a03639b00d046802d38e440b4002 0x26035d96cd565f34597897a4e23600e5640395101a49404859012144078259180900681d01e0564502479897003950012142440249549124302497116a5b456968d5a542569649380394900e504069250121240484101e0964202401a074078159548d25524495cd7651355958d165423601a5540694501e1740485901e1540485101a074078158445724f24493c9125245a94515a503569389580694501a4d40784d012124078450121040681d01e0564c15c00e5424b34700e52c0594700e4ec0593701212c048470120ec0483700e07c0481d01206c04817012054038139109524724490c8d24824d910916472350125240594100e1240384101650003840914d2a4434690c918049390164c40383900e0c64934791891a4223601e52c0794701e4ec079370164a40384b01a11c0383b01a0dc0382901a07c0381b01a05c0381398515e5d356960d1a532569349180395b01a55c0394b01a51c0393901a4940585b01e15c0584b01e11c058390120a64a02801e0964102400e07c0681d01606c0581701e0540381384855228018 13 8191 5 31 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x86121807935e407901e017315c8171059ca67019816601941650190157354c453014815105440500508e4200f4510b44000e080cb0204002 0x1ad720d24c01a9027f15c00ed3806a4d01a914039559f45380394d00e4e40392a01a4980584d0161140381d016054039589ed1627a36c9e4d500395800e4e003a3800ed2003b4900e9267413d7bc4d67212d7e84967003d0d80d66902d0f8096742549c8d127024400f17a773499d897a7524400e8fa7315d7b85567113d7e44d66f05d0d41566803d0f40d404c5c0161604b0540cc0526914400e502692446a116a6c4569acd58de24d9a89140595a9a05580394912c118058450160a8dc0260160680581601317005b5c9985704b04c016102aa45ba9d16aa3457a4515a8b35600ed3806a5ba1895e8524fa0093406a4b9f891e0a24501a90c0395b9f056a781579b85580393901a4bc0392b8d04a8069277a04980392301616da40579b413e6704d01612c0484999411c4a04501610c0484101a0bc0582b36c09c0582300e07ca001d01606c058170c8054038138445524c01896cd925f354968d126326c944992562549409126216c00e5824b0289240924802493c8d247024 14 16383 6 63 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20aa4aa0a62a60a60a60a03a00a00a00a009846f56e06e06e06e06a24724604224013842692031e11e01e01e000f000 0x21225ca705729805c01e1429c150a4c14004c5ca6457298150a5097007a50a4c5705005ca8917aa135ea8097a9f25da789720f255a7494a9b15ea685763712a7c449a9705ea581769505c0121644f055a4814804851012140a301d0e00568e124a3405003b59a40d2687245a108f60e235a3c57803959a30548039519e4516751448d84a9f01266941166b03d1380d4a201d0dc056884547b4491ec124a20d02072347bc511eb124a291b28346883d19289460a1cd520624400e5a1ee1647a849006a58834951e91249c851284456a0cd6a823568348d806a3501a56a7115601a4b4069253780f404839a040d40483101a0b4dd025 12 4095 5 31 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902d44b502d40b30ac81ae12949a112840a0067c1913a4408c157ed5f0148d453466c1510540150024c0900240090008702000800008000 0x6c6c85c97006a50af85b2b94547dc491f6124ae4d02002447e84d1f5124af11b2bb46883d192ba460ae0d51ff26400e521f91447d049004d6c0161a0550640ec0527013400e5416d35dad4d56b4345388976b325500e5640593a9bc4d8550560161540582a3800980581a01605804d6c0171b2b116c1541700585000f17ad135fb38d76ca357a44d56c4345b0c97ebf25d01a96ebd25785095406a5301a8eeb723700e5240393bab44ea781379b84d80692f00e4ae3912a01a49df312600e48eb605fac81740585b012166b0057150154058530121440583b5a40dc0682f0160acdf02701608c0381f2940740581b01605c3a01500e04c03c5e01a97406a55ab85780395d00e5240393500e4a8069260161740585500e0740581500f17806a5d01a9540394900e4d40392a01a4980585d012164058550121440381d01605406b5b01ad5c03a5b00e96803a57ab495803a4500e8fc03a3b00e8e803a3701a8d803a3300e56c0395a00e55eac15600e5140393f00e4ec0393a00e4dc0693600e4cc0585b01615c0583f0160ec058370160cc0382f00e0b40382b00e09c0582500e08c0381f00e0740381b012064038170160540381300e046a2564a4119003b489dc592a2355a0c8f6a92359ec5563812a7c8499a803d0120e6a80350120c4a401d0e4056a24589e8db2a626c01a982a516ca901b005860a6417294050 14 16383 6 63 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb916d44b502d01b402cc1b30290fa4027c577a1a8d3eb0e843a00e802e30b802e00b80271c9c027009c0270094213484030f043c00f0000f 0xf17006b5cb7c9720c14c01a50004c5c01e160f1054390092da244b68911b545ab7115adb35601e96ad925617453403949b60514039413c41180784501e0a80782601e0685b01601317007b5cb58970f104c01e1031445bc4516b0d457bed15af5356bcc96aef257b9c9580695badc55ee614fb805340694b00e526de1478285140694300e5065812d01a4ac069277f44940785b6c415edd04fb5c1340784b012126d50473c0114078430121053e02d01e0ac0782738c0940681f01e06c5a01701a04c03b4e01a93406a4500e5540393900e4a806926016134048490161140484100e0740581501ad2c06b4700e95403a4b00e92803a479f091803a3f00e8ec03a3a00e8dc06a3600e8cc0395500e52c0394a00e51ed314600e4fc0393b00e4e80393701a4d80393301612c058470160fc0583b0160dc0583300e0bc0382d00e0ac038270160940382300e07c0381d00e06c0481900e05c0581500e04c0381100f162a1364b24d5276134a84d1abc24db409167a1358f04a9fc1265b413404849b3c114048412a0074400159ed1b2a135cb349b006a60b305b2cb06c016182c7124b1805003c59b24d3ac224d860916b8235b2057803959b14548039519e44d6751348ec4a9fb126ad0134580455a80d4a701d0fc05406a6885c991f81249d04d2c2355af0d36c134585c91806a4501a4ea7313601a4b40692538813404849b001140484101a0b4e1025 14 16383 6 63 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20ba48b88a08a08a08a086268f6805a75a05a05a05435405404484404214204012ab2242202012001e11e000f000 0x2fe25cbf4570059503d81730c45ec2cd7b0a25ec249770815ec1c5770615c00e5660f155c105480395100e5425b12d8084970105ec00176ff05c012164f5055bf0148048510121414102d3a0096f8124bdc092fa349be497af6252bc0916ec244ae0516e413d8384d65a12d804495b2045b6c0f4f40355000b4e7025bd09380694d01a5140692501e1340784501e096f2458bc4db2f0354bac4f600135b8c4b607125ba40f4e6035b680b4ed025bac912e9244bb8d26ed25ebb0912ea15d7fc556e213d8184d6e805d394156d903d3b00d403c5c01a5620c1547f8492e3244b8c912bb45ab9515ae435601a96ae22568305180694501a4a80692617413404849b841140484101a0745c015 12 4095 5 31 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8106040723dc806d151684500f873428910210c84021004ce13004c013003070c003000a08280070c1c007001c003100c003000030000000 0xba48d17a35dc7cd571e34501e8eae823618457403959c74554039513ec1580785501e0a80782601e0685f0160135b007c6cc6c9b0fb05c01e1433535fcc8d772e357becd5728345c5c8eaef237b9c8db2715fc8c5740695b00e567211578505540695300e5440693ba184de5d12d01a4ac069278104972005fc701740785b0121671a0573e8154078530121440783b5d80dd4302d01e0ac078273a80940681f01e06c5e01701a04f1825e01a5740695501a4940785d01e1540782501a5740395901a5540395101a4940785d0121640785501214407825c5cd5b1625601a56c0695701a4d40392901a4940785b01e15c078350120a40782501a07c0681b01a05c06813c31592fa464bb89930c355bc8956bb13d00e4e71313500e4c65c12d80c495b503d0120e7120350120c54202d3a40970c458bc4db31026cc3c5b006960c381b007860c14542fe05000f1730305cbf41430525c8445730205c01614004c5cc0c17302050 14 16383 6 63 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b0a5c49702542911220960a158a46410c343010c03538d403500d402e1cb802e00b802e00b021d3c6441900601180024f09001050010000 0x794001610004858cf8151c10445f80d00794001610004858cec151c00445f40d004968d00591bf1545f05118206ccfc0f33d034cf00b33a024e2497f8425ddfc96f78257bec9576f253ca0916f5235db857f6915dd9056c03959d7455e91155d5054c03951b105168b1359844be3d12b86849de1123d4c17f4e05dd2416c04859d0815d81055ce414c048516f81157b03551c0bd2302b40009cbf0232a407c8501b18805c1401301a5340394901a5140394101a4940784d0121240784501210407825bccd1b3724601a52c0694701a4d40392901a4940784b01e11c078350120a40782501a07c0681b01a05c06813c2cd932d354bb48d30b346bc48d68a14d00e5273414500e5066012d8244957a04d012127330450121054602d3bc096f246cc2cd733126ccc05b006960cbc1b007860cac4932a024cb4d3b2c25eca494af0235bb08d32514d8605168713597c4b608125c78134fe0455dc0d54502d3b809403d6c01a5a216164814492eb234a28d7726355c94d1406a3aba88da1615601a5540692a01a4986105d012167240550121440681d18005403d6c01b1b32226c858570069500135b0078683ec190eb024 14 16383 6 63 11 2047 22 4194303
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa852e6584658c110a024007c4e918cac5580a4d48272378684b99702e049490120240408800e20b214002800 0xa4c5700595000f5b36346cd88db36126cd809829b15cd6c5435f06cd7818006a50d70573591240161435601401a5000584000e56359154b1c5128e13401a5000584000e56356154b185128d13400e9a35b264b149528c244a685b35a13cd604d357018d5405004d6cd341a1830647081117f034d48570039503d81735025c1401710125dd449546315d00e5674f15500e54583056d301554802e304088aa01e05804b410543e09705115c00e5434d16c0125834c064d2c1534a04461417007850610170058500135b34846cd1cdb34626cd149834416cd0c5818305cd0014007a500165434105ccf80933b014 11 2047 4 15 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x88110220422841009c438066acc1892e35c0b0949a1838a700c99902e42f0508730e01c01282004008001000 0xc1497006a50bf897007a50df91b37d36cc2897376250df05b37b160de81b379060ddc97006950dd049007850dc40900694001e10374254cac912f823401e50006840dc49532a244bdc8d376364ca4d52f6344c249b375128dcc49372028dc009003d6cda05a29b164b205128f1348445736d05c0121436b25c1445721b25ddb09569b156d9c5566212e78c4886305d0121676a055012144870190600475c1548489705005c0121436826c00e98367164d9855365144a7057006950 11 2047 4 15 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x753a1a3d05cd3c81221008004 0x1c1a68c2932658912f94690925ce202e009140f84b9c315c00ea861495b824ab0d95d00eacf0e55403aa31f92979490a02174048b3c285501228a4a0a4c3043bba54844ae007540f60b802450e0db6704993814a9c0244 9 511 4 15 10 1023 21 2097151
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_28 (Nat.sub p 896)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x3394bfc405ce14aaf0c573850ab9ca5de01b6700993804a9c0244ce52def31b3796d9bc96cde4b06f21b3790c19ca57ddd2e6e0d9370251ba254dc0926e00a3714a9b8024ce529e7257f6d0b9b5255dad2e6d4157392bbb2a6cd94b26ca553652899c95bd7a366bcdb35e4d9af260d78366bc183392afae15cd55326aa4f3592a9aa934d540c6ac553550299c953ce42fea45734f4aba825cd3caae721774a2d9a5064d282a694113390b7a1c6cd0db66869b3434c1a196cd0cb067215f410b99d164ce81e67c1533a0699d02ccec2a674093390a600b47cdd2300292f1a6bf99945ccc22e34d772f4d99796ccbc36634d5f2969d94a5eca892654093294a58d345c68afe48d572468b92055c68aee449b31a2af8d05fc75aae3ad171d2ab8d05dc6d3663415c0148f8c25ec59ab62c958014776ac5bc489ae240d6d58b58726cc38b661c1b2d58af7e45ebf1af5f897afc4bb7e15ebf0aedf8573054b97e152c082e604142fc0bd7e05dbf02e5fa972fd2b97e052b562b5ecd26f64bd7b924bdc125ec94ad56ad7a24eb552d5e1162f06d978354b552bdd0d26e84bd74244bad225d0576e94897405db552b5aa53ee18ad70b56b8d225c295ae108b6a94db7d2e5aa51ed509f6c456b61ab5b4912d84ad6c145b5426dac972d508e00a37b4ca300252eb06bf67a45b3c22d60d76cb4d96596cb2c36560d5ec569d6295eb189258c052c52a558345ac12fd80d56c068b60045ac12ed7c5b2b04af5c46cae234571182b96815c354ac11bd6017eb36ab59b45acd2ad60176b12d958057004a3d5c57aac4ad561560049dccb16ea846b540359962d5489b2a42d95206c9962bd2517a926bd4925ea492ed24972924a54e150a48af524576982b94c150a482f524176920b949a5ca4cae52414a658ad46349a30af51a4928d02946152995ab50f1b2878c144340a1daa4ca95e6549f40c56a05ad502d5a8106b32a4d9fcae4ca91e7d29d3295a9e62c4f2db2796a9329579bda4cde97a6f4893a2549bcaece4d126f27b382449bc2ecca55a6509f344569a1ab4d0916694893415699426ccc5726508e00937989364c45b2418af2f35d979a2cbc97a416ad2cc5a9662b4b2d5a5949d20b46951aeca8d16554892a2369052b49d16a4e8ad2735693d2249c95a4148d2615c92da3c820a24268f23a4d91d1ac8491a4369521b4690d234848da410480092f8f9b647c5b21d8af1d35d8e9a2c7457a1d4ad1ac5a8d62b46ad5a3529d0ea468c1aec60d163148918136874ab45516a2a8ad153568ad2245455a1d28d1425c89da3c3a0621e68f11a4d88d1ac3c51a1f6950fb4687d2343c4da1d0280092b86db63d115e156bb0ab458552f42a57a150baf435682e2d420972102b90805c82e2b416d5a0b49d0594e82c26bd0d1a056bb02b4581d2240a8da052bcf42567fa2d3fd159fe6ad002447f92b3fc539e848cfa35d7d1a2bf4911f446cfa15e7d5a83ec8c1f5488fa1367a0ab3d3169e98acf4b567bd223d2959eb6a0f62307ad223d2559e929cf414600493bcc551e26d8f2154789363c45b1cf8aef025c77da3b9e8d1d96baecb4576926bb48d5d9248e79567422d3ac171d08ace8356745a53a2d19d148ce812473ca300248dcd08c0084b681afb92915c928ad035d7153638a5b1c50d8d03576fda737e179c0048e00146fc29340d15a04bedd3556e9a2b74515a04badc06c6812bb651b1b28d0d94606cda0364d51a046ed015f6b5aab5ad15ad48ad015d6ac3634055da58d8d2c686963034cd01a56a8d0137685b63429b1a12d8d012700423b3c1799c2acce0560041da9716d9846acc13552e2d3289b1942d8ca06c52e2bb05179826bcc125e6092eb04971824a4c595c62ca8304579822bac115c61d2e304549842a0c20506082f3041754b8acbe3495f02f2fa0917d028be05252dab2ef1b1778c0bc3405ddaa29695d4b49eb8c565c5ad2e2d597126aa5a4d5bc2e29691d6a8d8b54605ada02d4d514b2aea594f5922b2c8d69646acb223552ca6ac41714b28eaf35c5792e2bc5714b24eae04e52c2d2b1161586d8ac35452c2ba98d254c4bca624454d2a29857551688a613d53d2a2981754d688a603d52c2b0020dd484d8a406c49e2ba88d754468aa225e49dab27f1693f8ac9fb564fd2724ed193a6ba9d3454ed222748d9274ac9a45a4d22b268d59354889a25649d232641713168e939284a1a3a5a9352d46a941464a5a5252d192948c9413649c920020bd246d89206c40e2ba40d752068a9005e40cab2371691b8ac8db5646c27206519166ba8b34545d2222c0d9030ac8845a4422b220d59114888805640c2321c9710d68e8182c411a3a129350946a82046415a520ad190548c8203640c120020ad016d8634573edae9f6d14fb4bc7d95d3ec2f18cd58f18b47b25c3d8ae1ec170f18ac78b563c5271e2534f109c633463adae9d6d14ed48875a363ac2f18c958e48b472456391ab1cc910e44ac7204e319231c0db0e04d87006c318ab9b8d70dc4b86e05c318a39a4d74d268a6c2443491b1a4578d36a06a23034d221a44d8c60ac63c5a31e2b18ed58cd48863a56325a81948c0c94886395631ca718c1180104e62054301b6184150c02d86006c2b62b97c970bd68e569342ddae96ed14b849a5c2352dc1215a158ae8b45a15c2ba2b15cd58af69457b462bd2315c090ad08c008232a8b61541b0898ae5335d299a294c578894ac50c5a2862b142d58a129c44a46271ae938d149d4884e136224ab12d168968ac4b35625d2212c5588928c4a05c24da39124f08a68e47a4d23d1a9145188b69445b4622d231144d8892680081f2193610c1b0658ae4135d209a2904178652ac3ec5a1f62b0fad587d09c329461e1ae8f0d14794883c0361942b0e5168728ac393561cd220e41586508c3815c1bda38ca0f06668e35a4d1ad1a8cc1186769433b4619d230cc0d8650680081b18d3603715c5f4d82f96c17c36036d5c5b4b82d95c16c2e036d1c556ba2ab451552e8aa578550bc0da5612e2d0a0970502b82805c12e2b096d584b49a2594e12c27036918426b42435c109ab084d28458b0213461092b0849181b46c1db5d0eda287c9103b26c1d9260ec2f036558338b419c560cdab06c910332ac199260cc27036518286ba143450bd220504d82824c1405e0a5a80548c0294881403606c2b0391681c8ac0e35608d220385581c24c0f35007d1803c9101c0ac0e04e06c2300205c190a80aa6c05c2a02a5b0150d80145704cae024d1c022480635d031a281a9340d46a060140082b007168094b801c5600dab008d280468c0224600c0a004118010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 906 bds_34 (dagTraceF m_34 s_34 8 f_34) (cur_34 0) s_34 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 906 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 906 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 906 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := nj_34_28
theorem lb_34 : LowerBin m_34 s_34 g_34 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def g_35 : Nat := 0x171717771777777f
def ep_35 : Nat := 0x60600800000060000060080000006000600008060606000600000812121222122222201414144414444440
theorem epk_35 : ep_35 = edgePack fullMask g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 9, g_30), (m_31, s_31, 9, g_31), (m_32, s_32, 9, g_32), (m_33, s_33, 9, g_33), (m_34, s_34, 9, g_34)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_30
  · exact lb_31
  · exact lb_32
  · exact lb_33
  · exact lb_34
theorem sub_35 : ∀ b ∈ bds_35, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x381 0xf3f79dbcdde6723f91dc8de466e1f70db85dc2603f 5 31 4 15 9 511 13 8191
def f_35 : Nat → Nat × Nat := unpackForestF 0x3f 1 6
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 fullMask g_35 ep_35 1 bds_35 (dagTraceF fullMask rootStock 10 f_35) (cur_35 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 1 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 1 (dagTraceF fullMask rootStock 10 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 1 (dagTraceF fullMask rootStock 10 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin fullMask rootStock g_35 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def wg : List Gate := [⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [14, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3907577992 * 2 ^ 32 + 3901261952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3907577992 * 2 ^ 32 + 3901261952)) (12 - 1) := by
  rw [show canon fullMask (3907577992 * 2 ^ 32 + 3901261952) = g_35 by decide]
  exact lb_35

end PEqualNP.Outside.L_meta_88367

theorem PEqualNP.Outside.L_meta_88367 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3907577992 * 2 ^ 32 + 3901261952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3907577992 * 2 ^ 32 + 3901261952) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88367.table2_from_lowerBin (3907577992 * 2 ^ 32 + 3901261952) 12 PEqualNP.Outside.L_meta_88367.root_lb PEqualNP.Outside.L_meta_88367.wg 17 rfl PEqualNP.Outside.L_meta_88367.wfits PEqualNP.Outside.L_meta_88367.weval
