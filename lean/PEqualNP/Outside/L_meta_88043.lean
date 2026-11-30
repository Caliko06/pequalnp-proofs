import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88043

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

def m_0 : Nat := 0x2200220022002200
def s_0 : List Nat := [0x200020002000200, 0x220000002200, 0x22002200]
def g_0 : Nat := 0x20002002200
def ep_0 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2200220022002200 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2200220022002200 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa000a000a000a00
def s_1 : List Nat := [0x200020002000200, 0xa0000000a00, 0xa000a00]
def g_1 : Nat := 0x20002000a00
def ep_1 : Nat := 0x200080000000200000008000000000000000000000000000000000000000200020000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa000000aa00
def s_2 : List Nat := [0x220000002200, 0xa0000000a00, 0xaa00]
def g_2 : Nat := 0x20000002a00
def ep_2 : Nat := 0x280000000000000000000000000000000000000002000000080000000200000020000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa000000aa00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa000000aa00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x44444444
def s_3 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_3 : Nat := 0x40444
def ep_3 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x44444444 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x4444444400000000
def s_4 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_4 : Nat := 0x4044400000000
def ep_4 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x4444444400000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaa00aa00
def s_5 : List Nat := [0x22002200, 0xa000a00, 0xaa00]
def g_5 : Nat := 0x2002a00
def ep_5 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaa00aa00 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaa00aa00 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf000f0
def s_6 : List Nat := [0x500050, 0x300030, 0xf0]
def g_6 : Nat := 0x100070
def ep_6 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_6 : ep_6 = edgePack 0xf000f0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf000f0000000000
def s_7 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_7 : Nat := 0x100070000000000
def ep_7 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_7 : ep_7 = edgePack 0xf000f0000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xcccc00000000
def s_8 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_8 : Nat := 0x44c00000000
def ep_8 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_8 : ep_8 = edgePack 0xcccc00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_10 : Nat := 0x2222222222222222
def s_10 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_10 : Nat := 0x2020202022222
def ep_10 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0xa020a020a0a0a
def ep_11 : Nat := 0x20008000000020000000800000a000800080000000000000000000000000200020000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaa00aa00aa00aa00
def s_12 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_12 : Nat := 0x20002002a00
def ep_12 : Nat := 0x200280000000200000028000000000000000000000002000200080000000200020020000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaa00aa00aa00aa00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_12 : ∀ b ∈ bds_12, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_12_1 (Nat.sub p 32)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 43 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 43 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x3300330033003300
def s_13 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_13 : Nat := 0x1100130013003300
def ep_13 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000001100100010000000
theorem epk_13 : ep_13 = edgePack 0x3300330033003300 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f0
def s_14 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_14 : Nat := 0x10005000100070
def ep_14 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf000f000f000f00
def s_15 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_15 : Nat := 0x100070003000f00
def ep_15 : Nat := 0x20008000000060000000c000000000000000000000000000000000001000200030000000100040000000000
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaa0000aaaa
def s_16 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_16 : Nat := 0x20a00002a2a
def ep_16 : Nat := 0x2820000000000000000000000008000000000000020a0000080800000200000020200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaa0000aaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccc0000cccc
def s_17 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_17 : Nat := 0x44c00000c4c
def ep_17 : Nat := 0x800000000000000000000000048000000400000040800000c0800000000000000000000044000000040
theorem epk_17 : ep_17 = edgePack 0xcccc0000cccc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_17 : ∀ b ∈ bds_17, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff000000ff00
def s_18 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_18 : Nat := 0x170000003f00
def ep_18 : Nat := 0x2800000000000000000000000000000000000000060000000c0000001200000030000000140000000000
theorem epk_18 : ep_18 = edgePack 0xff000000ff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x55555555
def s_19 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_19 : Nat := 0x11151555
def ep_19 : Nat := 0x4400000000000040040000000000004040000000000111010000000000000000000
theorem epk_19 : ep_19 = edgePack 0x55555555 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaaaaaa
def s_20 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_20 : Nat := 0x20a2a2a
def ep_20 : Nat := 0x2820000000000008000000000000020a080800000000020020200000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaaaaaa g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x5555555500000000
def s_21 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_21 : Nat := 0x1115155500000000
def ep_21 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_21 : ep_21 = edgePack 0x5555555500000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccc
def s_22 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_22 : Nat := 0xc0c4c
def ep_22 : Nat := 0xc4000000000000c004000000000000c0c0800000000000000000000000000000040
theorem epk_22 : ep_22 = edgePack 0xcccccccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccc00000000
def s_23 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_23 : Nat := 0xc044c00000000
def ep_23 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_23 : ep_23 = edgePack 0xcccccccc00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0
def s_24 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_24 : Nat := 0x10103070
def ep_24 : Nat := 0x20600000000000000040000000000000000000000000101030200000000010100040
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f00000000
def s_25 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_25 : Nat := 0x10f070f00000000
def ep_25 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff
def s_26 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_26 : Nat := 0x1f007f
def ep_26 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_26 : ep_26 = edgePack 0xff00ff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00
def s_27 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_27 : Nat := 0x13003f00
def ep_27 : Nat := 0x2c0000000000000000000000000002000c0000000000130030000000000010000000
theorem epk_27 : ep_27 = edgePack 0xff00ff00 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff0000000000
def s_28 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_28 : Nat := 0x1100170000000000
def ep_28 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_28 : ep_28 = edgePack 0xff00ff0000000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff00000000
def s_29 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_29 : Nat := 0x175f00000000
def ep_29 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_29 : ep_29 = edgePack 0xffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_29 : ∀ b ∈ bds_29, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xaaaaaaaaaaaaaaaa
def s_30 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_30 : Nat := 0xa020a020a2a2a
def ep_30 : Nat := 0x20028200000020000002820000a000800080000000a020a020a080800000200020020200000000000000000
theorem epk_30 : ep_30 = edgePack 0xaaaaaaaaaaaaaaaa g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_30 : ∀ b ∈ bds_30, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 7 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x3333333333333333
def s_31 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_31 : Nat := 0x1113131313133333
def ep_31 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000001110101010100000
theorem epk_31 : ep_31 = edgePack 0x3333333333333333 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_31 : ∀ b ∈ bds_31, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xcccccccccccccccc
def s_32 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_32 : Nat := 0xc044c000c0c4c
def ep_32 : Nat := 0x8000000044000000c40000c0048000c0040000c0408000c0c0800000000000000000000044000000040
theorem epk_32 : ep_32 = edgePack 0xcccccccccccccccc g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_23, s_23, 5, g_23)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_22
  · exact lb_3
  · exact lb_23
theorem sub_32 : ∀ b ∈ bds_32, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x183c3830382818242c586450094c5140184c3840325c2a5421280924382818242b4f2b4b2b472b432a4f2a4b2a472a43823f723b42371233094f094b0949094709430941093f093b09370933092f092b09270923184f184b284a184718461843183f183e183b183718333832182f182b382a182718261823081f081e081b081708130812001f 13 8191 6 63 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 9 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 9 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f0f0f0f0f0f0f
def s_33 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_33 : Nat := 0x10f070f030f0f0f
def ep_33 : Nat := 0x20008000000060000000c00000e0008000c0000000000000000000001000200030000000100040000000000
theorem epk_33 : ep_33 = edgePack 0xf0f0f0f0f0f0f0f g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f0f0f0f0f0f0f0
def s_34 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_34 : Nat := 0x1010105010103070
def ep_34 : Nat := 0x202000000040000020600000004000000040000000000000000010101000101030201010105010100040
theorem epk_34 : ep_34 = edgePack 0xf0f0f0f0f0f0f0f0 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff00
def s_35 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_35 : Nat := 0x1100170013003f00
def ep_35 : Nat := 0x20028000000060000002c0000000000000000000000060002000c0011001200130030001100140010000000
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff00 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 7 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff
def s_36 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_36 : Nat := 0x175f00003f7f
def ep_36 : Nat := 0x2820000000000000000000000048000000400000060a00000c0800001200000030200000145000000040
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_29, s_29, 5, g_29)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_18
  · exact lb_29
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x3601 0x74f3a59d1ce8664f325991cc86e3f71db8ddc6654f2a5951ca86d3f69db4e9a6ed36699d4bea57527a91913c89644a2239118886c3f61db0dd867c2fe15f09f84741fa0dd05e82601f 7 127 6 63 10 1023 13 8191
def f_36 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 1 bds_36 (dagTraceF m_36 s_36 6 f_36) (cur_36 0) s_36 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 1 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1 (dagTraceF m_36 s_36 6 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1 (dagTraceF m_36 s_36 6 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff
def s_37 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_37 : Nat := 0x131f3f7f
def ep_37 : Nat := 0x2c6000000000000c004000000000020e0c0800000000131030200000000010100040
theorem epk_37 : ep_37 = edgePack 0xffffffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 5, g_22), (m_19, s_19, 5, g_19), (m_24, s_24, 5, g_24), (m_20, s_20, 5, g_20), (m_26, s_26, 5, g_26), (m_27, s_27, 5, g_27), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_5, s_5, 4, g_5)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_19
  · exact lb_24
  · exact lb_20
  · exact lb_26
  · exact lb_27
  · exact lb_3
  · exact lb_6
  · exact lb_5
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e44f3a58d6b1806204a8714e0a9c05284a309401a7c13ec47d00f809f003e007a08bce17022c08550caa014c229025200a40140227822d880360001 0xf1781c5a071583c520ad380b4d0a9741a5a069582a551a9500a4e029340a3e0a8e40a32028c4494d16524494516504093d024e80936124d4793480134e04928115f041020f540350a0b4902502d3c0b4b02d1c0b430e93c8a4d0692c1a471a9142a43028fc0a3b028dc0a330e53c194b0651c3943024dc0936124d4292f164ac59270a48c384f0612c18470e10c083f020ec0837020cc282f440ac70270a08c581f1606c58171604c3b4f06d2c4b4906d1c3b4312d040a4f0292c0a470290c0a3f128f80a3d0e53c794d0652c19471a5142943124fc293b124dc2933024bc092d024ac09271e49409230e13c184b0611c3843120fc483b120dc4833020bc082b0209c08230a07c781b1e05c2813124f059306cd746b55029280a4606568195602538094d4c5140942404e851360e178185a0615838520211930450a0f8e03a680d82832160b8482a12098582202078081d06d7174580f1401b580ed402b401a9504024021303c5e071686c59071601c560f14984510f141334e02d35625d1a955524d0a924a2450a9040a3d508d4494d16524494516504093a024d8185a06158084e02134083e4c0e40832020c4f02a0c0980814071603c500ad742b55449287a4640528f1460a4f8293d084d42932124a849260e178185a06158385202138e04a3411808420a0d82035160b8482a1209858220a078281d124b05920071603c50125305940029007934100d0813c164c0493c029004134020f03b5e06d681b560ed480b4e2cd28a34602d082a5d0a9542a4a24918223e0a8f4714a1e518793e124f4493c164e44935184c85931164c0504a0c118283e0a0f4282e080a428220a084481a120583b4f02d2c1b4702d0c3a4f889341a4b0691e12450a90c0a3f0a8ede237028cc394f0652c19470e50c093f164edd13a124ddc136024cc292f164ac49270a48c384f0612c18470e10c083f640ed2037020cc282f300ac10270a08c581f1206c48171604c001f 15 32767 6 63 11 2047 18 262143
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xce91ad180006 0x1f4f074b1f4707430e470e460e45063f163b163706331d4f1d4b1d471d43053f2d3b453a25373d360533152f152b152715231c4f1c4b1c471c43043fd83bb0370433142f142b142714232c1f241b24172c130f4f074b0f4707430e4f0e4e164d063f163b163a1637363606330d4f0d4e0d4b0d470d430d42053f2d3b353a253735360533152f152b152715230c4f0c4b0c470c43043f343b34370433142f142b142714232c1f241b24172c131c5c0c54144404342c2c2424 12 4095 6 63 10 1023 16 65535
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_37_1 (Nat.sub p 32)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xa4d0a45f84df8410a37093a0936d35dd036083b9c51bc589a5d9a4d9a35983908376a4a694a6946684a6846082b134a13461246413c114a1132104a2134104610290827001f 5 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 35 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 35 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 35 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 35 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 35 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 35 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := nj_37_1
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff00000000
def s_38 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_38 : Nat := 0x111f175f00000000
def ep_38 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_38 : ep_38 = edgePack 0xffffffff00000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25), (m_28, s_28, 5, g_28), (m_29, s_29, 5, g_29), (m_7, s_7, 4, g_7), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_23
  · exact lb_25
  · exact lb_28
  · exact lb_29
  · exact lb_7
  · exact lb_4
  · exact lb_8
  · exact lb_9
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c490d24049012404510a5c01a0001 0x2b5d0b5a0b560b550a5e2a5d1a4e6a4a6a461a420a3e0a3d592d392959253921482dd029482520216c5e1c520b5a0b561b4e1b4d2b451b426a5e0a5a0a566a521a462a451a3e1a3d592d392959253921482d7829482578210c5e3c5d6b4d1b496b451b412a5d0a552a4d5a492a455a41095a09590956395109460945592e3922484d8849484588416c5e0c5a0c566c526b5e1b523b4e1b4d2a4d5a492a455a411a3d2a35095a0956194e194d193e393919321931592e3922484d784948457841183d4835381d48150c591c51495d095a09560955194e1942493e6132892a4926085e485d184e684a68461842803e283a28362032382e882a88263822081e081d293408540814184c4044382c30242a393a31495e6152794a4946493d293a29362935392e3922505e085a08562052184e784a78461842283e483d382e582a58263822281e281d6b4f0b4b0b471b432a4f0a4b0a47c2431a3fb23b2a371a33a14f094b09473943193f393b91371933592f292b29273923484f084b08477043183f783b48371833482f282b28271023381f881b48173813001f 14 16383 6 63 11 2047 16 65535
def f_38 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 14 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38 : treeBlockF 0 14 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 14 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 14 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := fun _ h1 h2 => treeBlockF_at nb_38 h1 h2
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0x6666666666666666
def s_39 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_39 : Nat := 0x6064602062666
def ep_39 : Nat := 0x200202000000640000024600006004000040040000606020206040000000000000000000000000000000000
theorem epk_39 : ep_39 = edgePack 0x6666666666666666 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_0
  · exact lb_4
theorem sub_39 : ∀ b ∈ bds_39, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb032c0cb03185bf1efc0be06f80be02f02bb067dc9f027c09f027c0991a64099024c66aa5a026609980660180660018005a18aef01a8001 0x716006281c24c010980a100052e01a5432468585100c920282801048649000d20162300127802d780dad01b56016a478d38e9a51b34634684069680d2b01a4a3048c508f80d1e9714a2a28c064f80c9e8192e28252064880c908185e030a4020f4141c808350506206d6005a810348016803c4f00c980085c030a80213068220182c1804802d3c05a700b4d0149e0292c052380a430147e028ec051b80a330129e0253404a5809470328a0250c049f8093b0126e024cc0c978192b0324e0648c04278084b0108e0210c041f8083b0106e020cc90179102b1c04e2c08c0c0f8181b0302e0604c05ae01b54032b0025400e2c00c500e49806900302600840012b8065500c9e04134010300c05005a780b4d0169602d1c0da280b430149e0292c0d2480a4701486029040d1f81a3b0346e068cc04a78094b032920251c04a1809411227e204ec289b821330325e064ac0c93819230109e0213804268083f01076020dc04198082f0105a020ac041380825010460207c040d808170102602d3c0da581b47016860293c0d2581a47014878c8fc0d1ddf237034660253c0ca58194701287744feb89dc31374e266064bcf89593127032460213c50270084b0108e0210c08210083f05076020dc14198082f050560209c0c118081f050360205c14098001f 14 16383 6 63 11 2047 19 524287
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xce2e217101841c205c16e01700b80561ab01484a405202805400a00500258b2c09604b0230a922460a2050828014001f04d0a01a 0x3551d13c6e4d0141801050055c034f1b1345e061581401511d15c03550c9345c06150146e571b154034f1892c5a0614814624e9a136181382042624d005240557179545c4f1693401050045c56151503c520d0141c76935824a82919fa4501579f15d015700d5a03559e95503550055278539d94d034f9c93d034f1013a704d9a935664d00d32644b9812d16178105201075601a050641418500580415010501411384d00d24039000d3838930055c03550c9340506004144cd380f424a9292246038f80e3d288d40e32015780d5a03558055246539114a425190142034d8a135034b80d2d031780c52010741419010541411 13 8191 6 63 10 1023 18 262143
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8501bd66e05b4167199c061192584414fc53f00fc03a14e803808e003314c813104c403100c402c14b002c00b0027140e403000420100001 0xb5e036b406d5805a95834e7669a788f40d1cde235034637052ad8a4cd14676283344dad09a9205e120a4020f4141c8083505063084d200a201c58018a0709300d200084c05080025700caa0193c322680a060040a5c24eb649b3091581212523a2e46c025780cad01956012a56851a60a28193e44275644d80c995812e6025a4417840290081d0503202054140880b5ca84b806942582e47050036b94c97279280085c050a1511629a2801a4c9409918100782707042038b13d140e1264904c8a0800293004a64b458018a00ad3250a6491408e8b00b14231264524001098031780e2d56459038b007158062955451018a130d3991a6d224ea249b409300d249b2459c484069040d204d14e7829b344fa609cc11327e262904a8a8930e05e0a0a52013804268084c05092021162021028410508108531a0924014c 14 16383 6 63 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1c8342b5a642c8180818 0x1b58016a0708f0041e02830016bc06d680dab00b520369c06d340d2d01a560349406927112301a41c446c068d4f09ee5139c826a804c5309481921030bc06148041e828390106a0a0c4052619134018bc071680e2b00c520369c06d37112701a4dc447c068e40d1901a31c229a88524d8a2e01410325a604940c2f018520109a0a124042282841 11 2047 5 31 11 2047 19 524287
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_39_3 (Nat.sub p 96)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xc84e72135028ff023ec05370141028def235024fec24eb0936c146b04dac12e024ee2459891469c58a7142224e88936224c9f1422242884fa213993162494c92502204e8b1622a4c8a9022042024de114c5091a014c50915415d50555414e50535d15c504f541366c571b154504d5a136504d1412e624d1412d5a551693c5a4d1401a52151483c520d14016024cd034e40929024640539014a405190142024aca34e28d28e24c28d18a34232900a24628528b23028518a1290249c582f160ac7b481e4f058271811060241608c084e044fc113b0c930304c044dc193406050113302108001f 7 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 102 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 102 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 102 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 102 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 102 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := nj_39_3
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x5a5a5a5a5a5a5a5a
def s_40 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_40 : Nat := 0x101a125a121a1a5a
def ep_40 : Nat := 0x20008000000024000000840000a004800080040000000000000000010101200121010000000000000000000
theorem epk_40 : ep_40 = edgePack 0x5a5a5a5a5a5a5a5a g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_1, s_1, 4, g_1)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_1
theorem sub_40 : ∀ b ∈ bds_40, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81dc02e016c1b605a06d01680b405906c81640b20590298d4c0a2151028814409a24d026812c2960490a4032008e0ad680d8001 0x3e4900806800c14070160340b0160a00a04c002220030f0130680902c0440e01e100008780685c0302a0030f00b06800c340201400c53000a88004240020a04e578232a41114e080a103c4e81d26c0212d008950364981924a0c05e05c2d02a158100a40704e002250011180a08400c3e0241d00e0d8018640282e010168060780203a0074f999a5801d1e5e6872ba4f00725c9c91c01c8600e3f0031d8018dc01c672394f8f8a5c5a51dfb286f513f0029d8014ddd926600d2f72c95b7049c01a46d984f6a425b4411d77086b103f4f41f0010ec0086e930333e4190030bce70566602a2d41391a098018463201f12c0d85205c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198330641c8188700e00bc3782f0583b01586b0560ac140e804c29424f0901012004008008410020002000 0x1e150744f1c82c6e541a940014e1a038649300d305e4a1703058130042c010b2525e9296a3a568894a0a4e019280646809080e3e7e8e9f236038c9e95a76559512e064b5c05a6c159984e62109803a5a0d9582e0a0b5581e54064d8123204540444c531293448490b01442490784c011100414 11 2047 5 31 10 1023 18 262143
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c03616a1d0398730660cc1716e0582b01602a1540a05402801da380700e01a1340680730e01c020c21002 0xba530e0143409088482c072b84c011100c3cac0d1e024a8100043ca21300444030d27828c656b1156c253b0142be4eaf136b84bad92d544941122b417ac85ab015aa852a6138044a0111a9042030fa803a9c0d80c329a099502598078101d90172314c015100d3c8a4d1e1246e0521b5c84d5190406a13004105e0d00c10 11 2047 5 31 10 1023 18 262143
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04d06195081820c101f84f427a03b09c06dc16e03605b00d41602b001704b805812c01504a8054026103401410808400104002 0x1f9264014a7f28cec139d0213e83e6b064d20a99c132e81a2c02c0c53018a63c94c00a88030e198122404476078740f1c812380143a078e40f1c01e3a14c73098e20d1bc121c8146d098010d1aca60054469298015119c260044401878cc092312d45256892bd0e56a18ab419528229d02535f0a60054a00a8cf651402a23d14201a7cf04e9dc9b00d324c25c084b5d42f370526c09cd4109a01d328365c054b60a4ac13020212b02c9a054440a1405c54298010513c9a00c14 13 8191 6 63 10 1023 19 524287
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x981cc02601300980490e481240920490218d0c0860400df04f807a092ac8044001c10d046802c21408a005001450418008000000 0x14055006a44f9449c4b93694268a24c04c008892e0f2581a00c2c95049241300222330242f2791e0823c9a0074f01e9601d1c07a1d9a4fb24975a91ea52180e3f01c7c018ec031b80e3301c640353c06a580d4a01a8f4851806a180d3f00a76014dc069980d2fa125c034b67827ce84b9908f2810c061f8043b0086e030ce4c17c882b9004f1c08c060f80c1b0182e0304e0126091247f2791614048a44414c00a889017214a60054401a79084d0dc0a3684c6b080010c002a216014 13 8191 6 63 10 1023 19 524287
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81510e8033829c04e027012068e0a3911808813e19f00f807c03e01a14d00680320921c90048024010082181000800010000000 0xb81200c1401c9003522d0a25182801ca160572e826004440185950092e40e5c0140087996d7b29ad63356c26a403d3803a50074601e840396b012b5b23e01c7b7e4f5e09c9f135be2637a17af02d5d856b70a40313802250044601884030f8061e80c2e018556c0a6841400c2201842ca079780d168161d025685129d2a5192801a4001d72c5a85815caf0b95c14298a252a54ac29801510069654124ab03154050029a5301401e9c03d34031e80635a3293505069c9cd293101a5c0348a801ecd035a309544118021700c2d 13 8191 6 63 10 1023 19 524287
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0471a3811c08a144062011008804401f8afc07a13d01d06e4172037087523801a08d0068034012209004802400630300084001 0x7094c00a88034f3809a6f818de029464d36c1a51024d8098011135c1a6b02cd5049a653002a26884c008889e0d33808671240806801d3c07a58074701e860393c072580e4701c86038fc031d8063701c67cc53f94a5f1147dd286034fc029d8053701a66034bc069580d2701a47b813f6825ec847d4086030fc061f0043b0086e030cc061900c270184d42097480fe801bcf02f9a04c06120075cc96a1905731ca862a4c00c89828d310946192401849829428c2c00c24 13 8191 6 63 10 1023 19 524287
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06c07601ac1ca33aadd00e027003801c00e006433105802b825c02e01700a45520260d2040a204002001000800010000000000 0x7f0147e014801247f85c7e8540784c00c3c7d8340074f0074b007470074300e4f00e4b00e4700e430063f0063b00637006339294f9194b8f9478d1430053f8b93d0053b00537005350053300d2f00d2b00d2700d238b04f8a04b89847850430043f0043e8303d00c2f00c2b00c2a00c2700c2600c238201f8181b808177d0136d83400c147a84c004446b8347a02c7982400c1400c485193400c50510247704c00444608347682c760247514c0054400c1800c200f8107c15e7b95a7b1567915200d4e0054a0054600d4200d3e00d3d00d365b1355093400d323412e2f92a181260f1227885e7805a778567585200c4e0044a0044600c4200c365b0357482e2802a740260482200c1e00c1d7205c71850 13 8191 6 63 10 1023 20 1048575
def cc_40_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8320c8320b1ac0b020c80200789c264d90605805c5705c1614190040100298a01cc611802400800 0x8f14c0054400d3c8e9348e0188d8148c94a8c146005360053500d2e00d221903d3583500c2a00c268281d810158414c8a84c890408383c8883c8782486014888448784486044891548804c00c3c870348682c858241913d849358404a83846004360043582a4c3594c005442a04c1924c006448114c800107f0447e024 10 1023 4 15 10 1023 20 1048575
def cc_40_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0caae4052008c14602283140880bd1de02ec17603b01c06d436a03501a80d40602af05684ac20f207003801030800400182003 0x3684c0074f0074bb0b4a007470074600743ada4faaa4ba9a47a8a430063f0063e8323d00d4f00d4b00d4700d430053f0053b005370053300d2f00d2d00d2b00d2700d2500d23a784fa704ba5847a30430043f0043b0043700433a182fa002b9f8279f02300c1f00c1b00c1700c131914c030448a94c0041499044988448814c00d3c9c1349b92c9b1249805400414004488414c8883c990249881400450980408383c9704c00c3c968349602c95824004440314c0041800420108109e24d006459d95e9d15a9c9569a9520054e9494d8314c0054a005460054500d3e00d3a00d3600d323512e3012a18926101229a05e9985a97856950520044e9484d00c3e00c3a00c3600c329402e2902a93826050220041e0041d8ca4c9214c00544908248c13c9105c90050 13 8191 6 63 10 1023 20 1048575
def cc_40_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x94250941d8705c0701b16c1745c143501314c11244110440f23c0f03c0f025881200350c02104401 0xb0358afb4800744ad25800d48af144ae848ae044ac028ac24cad35caca4cab828ab0248435800754aa348a924ca834800744a6a5ca6250a504c00444a483ca403400c2ca3824a10281934ca2a5ca22541aa4ca0838a124ca093c84a3c 10 1023 4 15 10 1023 20 1048575
def cc_40_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607323981cc0e6073037892668e147023811c0803c002000f827a0bd01d84e426c1b505a80c836403201900b061120020000000 0x5e412afe08d6403e9b0193cc0a97004c6f01ebf0095ec132f4069790240040a670576f02b5a0156cf0aad8c53a6a284f213a5b89b1b84b8462459d05ece02ee6c13b3409b9704c0042500211b2c08a00844950210060fb2807a0183c7581d64c0db2006b8d03400c196300bb0e05b8602c2a81561409b0004b7d024080115f007af003b2e344840184b8d200349175244ba0a45cc512d00a800844b889c5c04d0010b8340240040a0021321206152348005a200291210081593500052e5a0932be0980084400c16598092ca03964014bb22d00315ae46bd6f35ab71ab5b4d480169d2934d00d1e8068e40346a01a312089edb04e6d626a7a131b502f5a416ace0ad63052004250021240108c0084294820c181000106c0083500c170060a80304c018223600f1840686602c22012b01a6d50d140148c00a458411d57c8d80327a01935 13 8191 6 63 11 2047 21 2097151
def cc_40_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x803001f8bc36ccd81a8ad850aa011aa03400800d31a03404a090120240480900d512818c300600c018003000 0x19f5c006a57d32208000bc0062654f324698b2cc2125ec7222897b4acca357cfb3064f52a5d131cc784c252e4c00de644d314598324caa6007118269892cc112006d1ae50a824c926645100379882cc0925e872f4958f46b31f4e0cb1c54a826388f0944b16998a44c49e620d07849653e9b993d0a9724c1620378e0904308998344c11e604d02459791c 11 2047 4 15 7 127 17 131071
def cc_40_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023051618b04581b7cd626913481a029da4d0a60530094248124011468a03f312e88c442221010047c23c104d0200008000 0x34a1bd1440049e728d7b926b5c5356e09a9006d380169400b4600da100696b7e4adbb23e00d1eef856b782ac0094a004a30064f80327a0192edd894806488032420184e00c216e80f4a00723e035dc8188060a80304d5204c00418006161680484805cd522f6711740169bb7349005a2db4d059649a01a49db1228069049429bb5149da0a2a0c507640b5b1059d202b6701474808db0045b501f4ec0c9f0054bd0263a80f09c04b420899f0548a8200020f003068db028d68a6002510220312e04c004220060f1820681202c1e0126c857b622bba3155bc0a95a453a74284f713a5e09b18c4a87024db0056d182aebc1380109400846998210060f9e0075ae03600c196b00b8b2055ab0260b8116a807af003b5904c004180061016004837014005ae002173468bd7c45d005aedbcd64016aba8351d392e8069658c4aa01a51d30aea1c5648e2aba5151d202f6741774809da3049d0021678106ce07d390327b0152ec098c403436016d082e6640f31e0497f014 13 8191 5 31 11 2047 21 2097151
def cc_40_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a059e19e09e067c6416406216206206205e25e05e05e054554054019e180180180180180104100100100046040002 0xf094c00d3cf0134ef818ef01400544f4a5af4256ee24d0064a006460064500e3e00e32f395ef315af1156ee9520054eee14d00d3e00d3a00d3600d320052e0052d0044e0044200c3a00c363d01ded819ed0150501100d2400d48ea05ce9850e894c00544e0134e8018e781400f4e00f42ec25aeba560064a0064600e3e00e3ddda3500e32eb15eea95ae9156e715200d4e0054a0054600d4200d36dd93500d2e00d2d00c4e00c4200c3a00c363c01de6819e6015048110075ce4350e385ce3050e224c00644e023400d24e1828e1024e0250de944 12 4095 5 31 10 1023 20 1048575
def cc_40_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806402f0cea4720b805c00e00623b101880bc25e02f01702b805a0aa0d500a410d184082000c106003001800810010000000000 0x800529ff1465240f9fe0327f40a89602689c9761025a8ac95a292558a057a2715d89853a2514d8845300094a00251a20145002511dd1420064fa1e13d0064f1ce13a8744da1a1358504d00193284c4ba1012d5181391a0423740e89403620c0760b01a8280660701880805a010157f005010011784d11ef144784d2001a487e4911ee154002511f80487dc111f50387d00d1190407bc4d000a5c7b893118030018d01fa45a003159f635e7ccd69f23567c4d4800b4e770d3401a4d00291401a3d0068e401a350068c5f015a7b45580094a00252400946770504009360024d40192e0064880084e002124008424f0105170401040f5ec0397ac0d4520310060a80182600291000924002521e4024794171e3050 13 8191 6 63 11 2047 22 4194303
def cc_40_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x99624882206ddb06c1b06c1b04e1304c1303d0f03c0f03c0a5280a02806418060180600180000000 0x87d4c0074470134834188101437c382583438028254248655c8714c86d440073c8452c8301880c148654d8454a8614685d4551c3e474328582a854268494c84534003248001483d4c839448353c831340dc148243e4703237c2a820268184c814448103c80c348002c0441c 10 1023 4 15 9 511 20 1048575
def cc_40_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0f560aa05500a21d0067833819c04e02701284920c70a3811c08231d90e806443201708b805422220b185802c0160051800a000 0x91897a4525d8e0956102527c0939e92427608e9be23691055a3815590c5380094a002519e61420064f9d513a9084d8019329044ba1012d538139230423940e89d0362300b43d02521c076400198fc054170115300f120030270130e3040007141bd12426809000b5c0025701645c8d49254c241270536341451201708b12c0f00923003e4800c8e302a8bc0988b01d5f80563845e84d17400b5d7ccd6400b558f4d463c25d006965c52550069463b24d8e89163915e8a05763914e8e05262b1428a4505ed13e7a04c9d712a6f049a3705e8d81763305c164164470558c814a310518b81414b03e47c0c8e202a2640988a01d0ec0562c15c8904f2181247fc0522a15c85c4d0009548644d14a04c4781014903c4700c00094487c4f21c1348484b20f0188180521214a89051a2303e8880c8e102a260099e114c0064f21b13483806205014 13 8191 6 63 11 2047 22 4194303
def cc_40_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8c7307981cc0e21710388155ca80d402a01500a804e1a701341551a9054029c14c0a60130031a1608a044041c10e00118002000 0x31766545a00315800c55002d7800b5d002d3a6534d0068f401a390068d401a317c44f6641399844d5dd131002138008425b40f66003997c0d52a0310060a8018260065725c04c96c10001c5e00717400b5d002d5400b4d006d2400b45006d0401a5a00696656256006946562460069164c15d8ec555ca14d9745265a145738504cb04d964126580453ac1040183e0060c80182a00609800b5c0065525414c002511c013494c062520143040d001c5e00717400b5d006d6400b55006d4400b4d002d165625e0069765624e00692401a4200690401a3e0068ca5515d754565c51559445464b14d8e85140192d6fc4965005d3c0164c605593c1440183e0060c80182d0060a801826300094a402454013001c542800909f02490517a2745d002d364d349002d15f13419309764b25572893401a4992891401a4191856a451598e455a271518e451a44145128136490499201145504153c0f9250323980a89e0268b05122a15412017016050490101e114c0025100193c7004d0110180dc0501202c 13 8191 6 63 11 2047 22 4194303
def cc_40_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x2604c08c718220c400fe1042004008000800000 0x7845326c0189ac0512e04c00317800c5d00315665452002d5800b55002d3a6534d00693400a450068f401a390068d401a317e8534009457cc4f66a1399a44d5e61310021397604d584130008450021096f03d9a00e6670354cc0c40182a00609800b4498c0f262030 11 2047 5 31 11 2047 22 4194303
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_19 (Nat.sub p 608)) (cc_40_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_40_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_40_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_40_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_40_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_40_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_40_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_40_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_40_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_40_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_40_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_40_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0x1358189ac0a4ce4e66726b3383999c1a802d2e5f69b2f9399881e4c40c25f26b2f83997c1a802d0e582932d84c96c204b0516580932c04500527c9e93a4f2bb2914c9480c4a40524f2a32785d93c2880291e486932425d9212ac909164809324045004a7c7e97a3f4bb1f9568fca747e4da3f25d1f8198fc0a80252e2e6a31725d8b926c5c9162e29d171498b82f45c176344931a1458b82e45c14a2e0a31783e8bc1345c1400128f1615c7f12b454571fc4aafe15e7f0aebf8539fc29b111468881f4440c9fc298fe14587ca63f84f5fc26d0d94c86ca23f84d61529b0a946854a2c2a0aa1504cfe1347f09742253211268fe12d830a64185120c279061347f00d3f80660807d040267f00c406132030890183c80c1a3f8059fc02afe94a7f4a33fa0c9fd054fe014004a1bd7169f7488fb8487dc223d6d79f4070fa0347adad3d6d59eb6a4f595a7bc9a3dc931eb2acf58397ac1a8024fdda4b4ed256768af3b4569e30b8f202478c283b4559de298ef1347780c3bc051da2a4ed14d7680cbb405401266e625a7312b398579cc2b4e985c74c28398559cf298e781873c0a398549cc032e601500495b72d79b96b4e33507182e38c141b96ace124c70814384091b96a4e02506e52b372569bd288dc9566e494b720f5b9062009276d1a4b68915b4292da14500427b54579aa2bad50566a8273540d9ad298d502e6a81335407801096d1b5168d2eb46575a32a2d184e68c2480211da10b8bc15667c2e2f0555780bcbc05d5e0272f01359808ccc0325e0262f011595098bc03d5e01b32213191088bc0356382331c0a978068bc02e6202631011188078c40345e016af00b17804cc084c604223020f181068bc0255f8232fc04978048bc01e5e4262f20d179048bc01d00421ac716973488b99485cca22c6d7970270b813458dad2c6d59636a4b193958c9aac6179630b4b424c58c2b2c809164038b201458c290020fd3e694ae358571a42b85115c090ae0444f927aacd7156498ac24c558142ac0913e496aa3484f923aa49313e486a83484f827a7c12d4c4b8a62504f823a8e13147078a383451c1227c10d444b8a22544f817a84931412789f02b4f813a7c08c0107c93a4d49caf24e569272ac9b1344d89626c491272a49385e49c2d262091310289804049c2b2561312b0689582c4ac1224e1492709a9382e49c130020ccfa29e9214c3e8a5a4017121048900503e8a3a365311b2688d81846c0a1f450d182948c1463e89e9f413d150987d04b3e823a16551110888584c43c222160d10b0588604442c121f410d0726a8384a41c231f40f5054987d01f3e80da04530fa02e7d9243ec2e1fc050fb0a87e0143ec1a1f404c010647415e3a0ad1d0558f30987982c3cc121d0548e80bc7405a3a02b1d8130ec058760243a0291d4530e805c740260041599a53ccd2967185c38c2819a51cde2986f1343780c1bc050cd2866684f36c1a19a12ccd08e6a84c3541a1aa0b0d50486684334ca619a07cd10986681b3340b99c490cd0260082a2d9af16cd68c76a06395c31ca816cd58c34986192830c9216cd48c14a05b2562d89e96c4c4b60bc5b05a2d82b170130b80385c0142d82916c0a40104e5a1442392791c92cae6a05715c2b82e15c1408e48e5514c2a80c1540508e486529412949c94c050a526247146288251441188e25c4f95427ca211c13c8e0964d25c269281345108e08e4a84c2541e12a0d09504847043238179241308e0564702723c9a11c08c0104c32a5a22c280ca958652bc4414c194ad0ca5588429842134194a90ca5386529a3e94a1f4a30fc9307d07c3294c194a28ca508792983293a1949b0ec0f0650bc3794c1bc260e40f06f0683803c1bc120ca1486d0983284e1aca60ca108692983283a198260cc0906506c0081f130ad0985584c29c261421309d0984d85d2982612e130968981784c0b426056158260ac0d04c0a42a04013027098108510982603a13c140980d84c04c2601e0040d8549782a4b42405c0a92b08a5304526815252109ae084d502a49c152420a91d0548d82a2b41e1500a8ab0744f0390581505a0dca8054158342801a0380a8270649302a0841503a0b89405c0c02a06c1604c0a80f0540640102e14044008af0485302426812124008a9004538212480114207c920044e80226c0e02c008930340b00224a0105e0082d02c140020ac0884c0441a0220b0110380105203c200041380b0b80585402c1a00410802074040280081b00c5300205c0102d0080f004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 621 bds_40 (dagTraceF m_40 s_40 7 f_40) (cur_40 0) s_40 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 256 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_8 : treeBlockF 256 288 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_9 : treeBlockF 288 320 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_10 : treeBlockF 320 352 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_11 : treeBlockF 352 384 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_12 : treeBlockF 384 416 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_13 : treeBlockF 416 448 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_14 : treeBlockF 448 480 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_15 : treeBlockF 480 512 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_16 : treeBlockF 512 544 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_17 : treeBlockF 544 576 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_18 : treeBlockF 576 608 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_19 : treeBlockF 608 621 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nj_40_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_7 (fun _ h1 h2 => treeBlockF_at nb_40_8 h1 h2)
theorem nj_40_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_8 (fun _ h1 h2 => treeBlockF_at nb_40_9 h1 h2)
theorem nj_40_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_9 (fun _ h1 h2 => treeBlockF_at nb_40_10 h1 h2)
theorem nj_40_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_10 (fun _ h1 h2 => treeBlockF_at nb_40_11 h1 h2)
theorem nj_40_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_11 (fun _ h1 h2 => treeBlockF_at nb_40_12 h1 h2)
theorem nj_40_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_12 (fun _ h1 h2 => treeBlockF_at nb_40_13 h1 h2)
theorem nj_40_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_13 (fun _ h1 h2 => treeBlockF_at nb_40_14 h1 h2)
theorem nj_40_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_14 (fun _ h1 h2 => treeBlockF_at nb_40_15 h1 h2)
theorem nj_40_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_15 (fun _ h1 h2 => treeBlockF_at nb_40_16 h1 h2)
theorem nj_40_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_16 (fun _ h1 h2 => treeBlockF_at nb_40_17 h1 h2)
theorem nj_40_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_17 (fun _ h1 h2 => treeBlockF_at nb_40_18 h1 h2)
theorem nj_40_19 : ∀ i, 0 ≤ i → i < 621 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := block_join nj_40_18 (fun _ h1 h2 => treeBlockF_at nb_40_19 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 621 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 621 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := nj_40_19
theorem lb_40 : LowerBin m_40 s_40 g_40 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xaaaa5555aaaa5555
def s_41 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_41 : Nat := 0xa1555020a1555
def ep_41 : Nat := 0x20000000000000000000000000a004000080040000a0400020a040000001000020010000000000000000000
theorem epk_41 : ep_41 = edgePack 0xaaaa5555aaaa5555 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_41 : KnownBin bds_41 := by intro b hb; simp [bds_41] at hb
theorem sub_41 : ∀ b ∈ bds_41, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_41] at hb
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_41] at hb
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20d70ab03541a80d4029834c0a40d106881440a204c166012c1940ca024832018e0c606301180881410e080d0d68033040e4001 0x40240f140031240db4c040240d82c0c8240b834040240a82d0602a0a02609825090240813407a4c04024060400412403a3404130039200524004a30031440fa4d0ea450e14e0d1490c1420b141089400713e069320592a029260201e0101d0101c8cb4f8b34b89b478934388a4f86a4d84a4b83247812457f2437e23f7ba3b79a3774a337414f7294b711476d9436d13f6a93b67137639336012f5e12b5d127599235904f5584e5484b5404752843450424303f3a03e3903b3883738033308322e82f2e02b2882a278271c0261a0231981f1901b1201a1001701816008130001f 13 8191 6 63 10 1023 20 1048575
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0a1a80a02716b5a0681a05cd615455050540501314c1214451044110404f1168501404104c01 0x1f93c824fa01327c4b9e922740743015749126a4e9890a523e928ca414d8c52a214686515e144764b9a92d720b428256e171b0546a07128140849138245c0916134569313944365018a4d60915784e5a109503e520c9402a4c0992816080551134469610a50080606140 10 1023 4 15 10 1023 18 262143
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x94214806007c5f0785d1705c06c5a1644fa3c0d2304a22448118851104400c430048100400100000 0x30354be972f254a8091d9348e09228247e4d2ba4c8e5104024a6502da4db4916c84eb010ab03eaa0caa02676095401aa405a8254760a211349c8e209448a491f93496931f1447a91239448e5122940824f21128 10 1023 4 15 10 1023 18 262143
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02b5a8691a067194a418c6305b560545414c5304852048120408f1384e0380d1340c12c41a00400 0x7727b024ea009b3f9357e268d2931a5263ba4c3f268f2930f8961f934776990893a0926bea4c7c48af6909cd1f33a3d7a29af05152896bb1250e05aea095cc0e3404c67298cc091b012358143f268d293198a23202463280de935b922b684e6a084d00f99c1eaa82a6504c52069880b23824 10 1023 4 15 10 1023 19 524287
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8368692520a0338660cc090520230c4188110210c20840f89933011e2380608c00c61802084004200400000 0x11c09020124f1449d2691a0d06c0a4a824694988a0925ca620144950987e4d2451a4703408049268f6491ac813d4026b1e0e634188d940a369b44d168526d02459f293385066c274d04d9907cd40ca6016ac02a9604d2809630121681a8b02d1291221ae43b54670810a4d20ca21f934 11 2047 5 31 10 1023 19 524287
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa86919ca618ce308c2308c2308c1d6705c06c5a168191640fa384d1304c02c4831c4430c42104401 0x10092f8205f818bd0280c092ed2a140380506972572e0aa5b94cb62896a062d00a4d050ae288824f2b89e5534e9a69b628e5ed18d814daf28a9a4f6b49a8e03dac06a8a092a80e4d85c95099345729c1e530343f06948911a42249824920492e091001247834 10 1023 4 15 10 1023 19 524287
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x84c2202cf5d2e170b154a6930984c2613098371a0d068341a0d03e188c06030180a40a00 0x9d0401b040e114ce0144df13cde1349c050dd018dc0140e03c29030d8024d7040d9018d6014d4458d3450d224cd1240d004ccf040cd15ccc154cb13cca134c9018c8014c2024c2244c6354c525cc4254c3028c1024 9 511 3 7 11 2047 20 1048575
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xfbf1dbd8d8d8d8bcb1a9a89a8a8888888881808079473230301b18180a080100 0x80a5c800287f8241f02c7ea542503c2a8307da5c7d2547c8287c0241f9347b34c7a84c7a04077124758247724475a447935478a5c78254779287692476028750240e04c168404f85073818730147205c718504f040 8 255 3 7 10 1023 20 1048575
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408218208017657607607227207206c36825e55c156354140a3e13e03e0364360341286261241221011000000000 0x5204034b408ea488e244518508d8488d0448c0388b8348a85c8a050510403d83c3503082a545805c508502684c2c040211348823820944571344b82482a46862458784e870423d03e378322d82a240261881a0f81623824862542303485828850242282482a4c8405c838505784c50040220242083c2093c2002482a4e80a4d7ea3e792326312d5d9258204e818423c03e370323002d2d02a21826280251e0241801a0e816 12 4095 5 31 10 1023 20 1048575
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_8 (Nat.sub p 256)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x8d2488d2448d0488d04400b4f8b8388b83400b4b8a05c8a05000b4700b4300a4f882388704e8704200a4d85254850288502400a4b8385c8385000a4781a4e8184e8184200a457fa5c7f8287f82400a437ea5400a3f7c25c7c2547c0287c02400a3b7b34c7a04c7a04000a37753547525c752547512877244751247502875a447502400a330094f73018730140094b7185c71850009476e14c6e1446e13c6e1346e0186e014009430093f6b0186c0246b8406b0140093b67c5867c5067a4c67a406784c67840009376415c641546413c6413464018640140093360b5460a5c60a546082861244608240092f5e8185f0405e8140092b5da54009275a15c5a1545a14c5a1445a0185a014009230084f562395614d561455713c56135560350084e5501c0084b008475303c53034008435224445b4d45b4545a4d45a45459494e9444e934459414584e4584d4583e4582d4b94c458264a84c4582546a3d46a3548a344693d46839470344683145824458160084244a4443b5c43b540083f429343aa4e419443aa4d3f13a3f1363f1353f1343aa4c3aa453aa423a94d3ca4c3a9453bb4c3a9253a8250083e3981c0083b00837008333124d312453104e35824358143104234a4c3103e3103d3314431026320243194031016008322f3542f25c2f2540082f0082b2924d292452904e290422ba4c2903e290322902629940290160082a2825400827272381ca4e1ca4225a4c1ca3e1ca321c94d239441c94a229401c9461c945211281e93e1e9321f93c1e92e1e9221c9441c92e1d2441c82d008261a85c1a8541a81c008230081f0081b12a4d12a451284e17024128421613415a4c1283e128321282a1394412826128160081a10a581113410a50008170224d0f140022450214e0d82c021490c824021420b834021410902d090260902509024021400813407a4c0213e02132060400212a0324003230039300392003144021260201e008160101c008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 286 bds_41 (dagTraceF m_41 s_41 6 f_41) (cur_41 0) s_41 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 286 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 286 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 286 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 286 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := nj_41_8
theorem lb_41 : LowerBin m_41 s_41 g_41 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xc3c3c3c3c3c3c3c3
def s_42 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_42 : Nat := 0x103034303030343
def ep_42 : Nat := 0x200000000000240000000400002004000000040000000000000000000000000000000000100004000000040
theorem epk_42 : ep_42 = edgePack 0xc3c3c3c3c3c3c3c3 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_42 : KnownBin bds_42 := by intro b hb; simp [bds_42] at hb
theorem sub_42 : ∀ b ∈ bds_42, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_42] at hb
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_42] at hb
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa605302981403a004e0a6833409a04b0a5812819404a025012808e1c7023811428a044062011008413439a00d0064131040e0001 0xe8440e024078140d04406014050100b9380b0380a14408b4008130078300694c06018051240404c0382c1014a0f9460f13e0d9320c92a0c1260a84e098420903a070360582e048220301e0101d02044018240101c9d34f9cb4b9934795b439324f90a4b902478da438d23f8aa3b8723783a338114f7e94b7e1477b9437b13f7893b75137719336f12f6c92b6c127699236904f6684b5f84a5f04754846538435303f4d83e4c83b4c037488333a8323a02f3782b2e02a2d827208261f0231e81f1c01b1181a1101702816008130001f 13 8191 6 63 10 1023 20 1048575
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46c1ac6b0a86a095623881f37c1d2741d0741d068da05cd7050d4050140489204804e0c43004801 0xfc1c901420141c141924f05cec54e83ce4341044a02420141044d8245814b42c9c24c044bc243c14b4440c241c14ac440c243014a04c9c44dc4dd44ad046cc45c844c43eb832b02da82aa42698259424901618151818842458145030 10 1023 4 15 9 511 16 65535
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8b2093a318c212806008020074dd0741b26c1a1681a0681a05cd705c152541324c1124042e08002 0xc0132f844dc137604ad611b5045d2113403eca0cb20268e097101d5406b0816bc056e8148e0a29924b40528130ac5126124aa0529938a40e282449ad026130960c2484c90072314406492204c060b05124b292ac246ae8faa232a253a79429c4ea51368e4b9f92d8a0b4c025860661011801106014 10 1023 4 15 10 1023 18 262143
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8158eb0560ac1582b04e49c0b4550a81500985301c52c658081900184300600c018018c3006000600000000 0x7f111f8240f051ec4c7a111e42c78092404d8c12a2c468a1162444880fa1c3d850b5942a8409a042580091f41d2e069f01677055d814640912424480911d3473171c854710b1c02440111242460051004453091b414630717c14671113024660518c44480903014 11 2047 5 31 9 511 18 262143
def cc_42_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c270949d868d916058060180601806011738ce0380e02ccb01d0701c0701c043100401000400000 0x13cd22749e52a4aa248d348fa1d1eab92d9f24a3c0b67012c78444c0481e052680e4404c872992e172582a4a83c94069260b248124784483048f60523c22470248d0290c0b208123f81c7a0290c11130123c8148309904111f80e3c014 10 1023 4 15 10 1023 19 524287
def cc_42_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0262982608ce308c23080e00789e0709b16c192641725848e1885110440100400882008002 0x5d848bd059780723d225d124b90491ed02d8a05a84040689660d100a6588185048808d12b89a0204cac05828512eda75434da549370906dd1eda235b229ab0516c09cd7931ad09a3e116ac1cd5031530482c052a00e43840a42994613285a45003c 10 1023 4 15 10 1023 19 524287
def cc_42_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5701c02f1bc2a59ce6198251942057c5e1781d1741856018054d504c9304c10340100400e23800e 0x3892e70a54e0051be0902c0a2202403049ba57370aa21834db031b40535c9015038180681409358226ba344206812093540c6a014cc0897a112f0225d954d1079a00d33c1667024bd088a60930c0a6301cc20297811318120b014c30598409330235d845cb07d180cb2816b602ac904d900971c126281d350358805b040ae0014 10 1023 4 15 10 1023 19 524287
def cc_42_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047606f97c3c5e0cd5d2e170aa5424d2089442050079239008040201008016048200200 0x8089e4004d1560a8ff0187f00a3ec5006a0b01f0540a0223e8091f64a8aa054098123e4061f00281e03c170183d4111e8048120247980c3c805022028100140780a3c1161de8a0ee24c769203b0131d60800e014748ae3a0551ce278e61347280c3900501a0280c014 9 511 3 7 11 2047 21 2097151
def cc_42_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x984a65105793c1e0e27032d90c1602e570b13f9e0f0783c1e0f04e2090072380a8241001 0x23c0291f3545782a13c0d23a0511c0242b81e1940c232089180142701a45c0a22c0484d02425812130092288b113450890a6444502200990f04025012434972184a90b128850924240a210048170140b00a4189220a48904048818220540515808804044 9 511 3 7 11 2047 21 2097151
def cc_42_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4522753891c4a21098440600f963b0180c060301809644a2102802e944a049240941601 0x9f0249e8145b8549e0489d8445283c460305b0445a844478449c25c9ba509b15c9a9509a05c998505a04498a38982349793897134968389603429024298249514894944940489384428824588442004492928921245805491828910248fa40360582c05428044 9 511 3 7 10 1023 20 1048575
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_42_9 (Nat.sub p 288)) (cc_42_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_42_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_42_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_42_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_42_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_42_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0x9e8249e8149d8489d84400b4f00b4b99a5c99a509995c999509985c9985000b4796238962349613896134960389603400b439394893944938489384400a4f9112891124910289102400a4b00a478e3548f0148e0288e02400a4300a3f8c0448c0148b0288b02400a3b87c5887c508794c879408784c8784000a378425c842548412884124840288402400a3381a4881a4481848818440094f7f13c7f1347f0187f0140094b009477c2547d0247c0187c014009430093f7a0447a02479018790140093b75c5875c5075a4c75a407584c75840009377215c721547213c721347201872014009336fa5c6fa546f8286f8240092f6d15c6d1546d0186d0140092b009276a2346b0446a0186a014009230084f6703c670346702c670240084b600466003e6002d600266002560024630246001d600166102c6102460015600140084a008475e02c5e01c5534e5c9245c824552415523d5a9405a84055235598345514d588185513955131571345504d5602c5503955031008465401c008430083f4e24a5194c5184c4e246503485003c4e1254eb484e93c4e0250083e4d01c0083b008374905c490544903c490344902c49024008333b04d4684446824468143b04a3b0463b0453b0443b03e3b03d430443b02d3b0264104c410443b0253b0243f0443f0243b01d3b0163c04c3c0443c02c3c0243b0153b014008320082f3805c380543802c380240082b2e84d368142e84a2e8462e8452e8442e83e33044330142e8322e826318442e81d2e8162f84c2f8442e8152e8140082a008272d0142124a212462123e2a9442a8142123229138290382114e28244211422113a25b402593025830211362404c2401c2112e231442102d2204c210192101100826200441f81c008230081f1c85c1c8541c83c1c8340081b1204d1b0241204a1204612045120441203e178441782412032168441202d158441202a120261384c138441202512024120160081a00817108240314a031460313e0e0440e024031320d0440312a031260b1380b0380304e0a144030420303a07b400793007830030360614c060180302e05124030220384c0382c0301e0081601844018240101c008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 319 bds_42 (dagTraceF m_42 s_42 6 f_42) (cur_42 0) s_42 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 128 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_4 : treeBlockF 128 160 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_5 : treeBlockF 160 192 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_6 : treeBlockF 192 224 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_7 : treeBlockF 224 256 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_8 : treeBlockF 256 288 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_9 : treeBlockF 288 319 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nj_42_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_3 (fun _ h1 h2 => treeBlockF_at nb_42_4 h1 h2)
theorem nj_42_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_4 (fun _ h1 h2 => treeBlockF_at nb_42_5 h1 h2)
theorem nj_42_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_5 (fun _ h1 h2 => treeBlockF_at nb_42_6 h1 h2)
theorem nj_42_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_6 (fun _ h1 h2 => treeBlockF_at nb_42_7 h1 h2)
theorem nj_42_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_7 (fun _ h1 h2 => treeBlockF_at nb_42_8 h1 h2)
theorem nj_42_9 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join nj_42_8 (fun _ h1 h2 => treeBlockF_at nb_42_9 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 319 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := nj_42_9
theorem lb_42 : LowerBin m_42 s_42 g_42 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0x33cc33cc33cc33cc
def s_43 : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def g_43 : Nat := 0x110c134c130c334c
def ep_43 : Nat := 0x200200000000240000020400000000000000000000c0208020c000800000000000000001100104010000040
theorem epk_43 : ep_43 = edgePack 0x33cc33cc33cc33cc g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_13
  · exact lb_0
theorem sub_43 : ∀ b ∈ bds_43, 0x33cc33cc33cc33cc &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb825c02e016c1b605a06d01680b015802c01600ae0d702b815c0ae0511a881440a204d126812c2960490a4032008e0ad680d8001 0x7c920010f00806800414070160340b0018a80b84804c20003170110a80043c0401a01e0b00e03800c5c0302a0161300a08800434020140014f006268004240020a04e568262ac1214e080a103c4e81d26c0212d008950364981924a00c5e0602d02c158018a40a84e050250241180d0840043e0241d00e0d8008640282e010168060780203a00f4f999a5cbad1c01e8600e4f0032580391c00c872b23f0031dc9c8dc00c6600d4f91ca5c7a51c01a871a93f8a49dc224ddda2660052f72c95b7049c00a4600c4f6c825b321298f08eb584600621ac40fd53076a283742c198010bcf60566682a2d81391a098008463201f12c0d85205c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8790320621c41883105c3b81686c0d80ac3582a0d40a8138e704a2902470800a31402804088010020002000 0x203487ed018828785000d5072521c0506c491a82c665018a34014c179285c0c16034010b0042c0397a525a929580e529093a3a4a8a91a1242018fa0a3a7c8d806327a529d946544b8192d74169b856681299046600e96836560b8282d56079501936048c81150490b854030512834465511134424909814 11 2047 5 31 10 1023 18 262143
def cc_43_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a8331641c8180b005c2b43606c0580b01396704e09452825017a244480901202404048010008c00800000 0x17534380a1a09004796834032a5812070704c1c032e53150047948347812008d278518d5ac4ab6152b028d7d3abc9b5c4bada5aa92504910197ac8b55c5603295613aa8955046a221008fa8075383601194d099504b301e040eb91500c21184c03ae4455006790d3478923305178680210 11 2047 5 31 9 511 17 131071
def cc_43_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0ca0e4052009004802382f4a7a03b09d80ec06e23701a84c836403105802c005e0aa15500a0250026083401020800304102002 0x189a0043868050cc090029e1601479460f64e9e89b3b04a7308ce20f9bc193402a7804cba068b00b0053c7626803171d0220042c730488c0d1c4123704436048d6051b8121b0246b048de4d1b42a360346a0486a050029e3413400878cc09231254524601abd1056a1cab00d528629d0852a0ca34014200a7cfe4f4029e3f13a7d26cf84d5dc9a005324c25c084b5d42d390567009cd21099c1d328365c054b60a4ac13020212b02c9a05560aa00c140e0284a1313c9a00414 13 8191 6 63 10 1023 19 524287
def cc_43_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f026853409a04d026811c68e04606283140880bf15f80f817a092ac8044001c10e0060428212089003841810c0060008a001 0x13c932752000c5c9b0a9340f2641a0042c980492c8f19812480309369124d00bc9e1892c8f041208c23c9a00f4f01e9603d1c07a180e4f01c9603928072380e4601c87688fecd1dd7a37a94660153c02a58054700a86014fc029d8053a00a6f4a4d802998052fa225c014b4062780c4b0188e0310e801fcf83b9c06f2e0ce5417ca02b9104f1c08c020f8041b0082e0104ded1a079247a24916100029e44934018b0e81103c9c0053c852688c13006ae4115400a79024d0cc0a03134 13 8191 6 63 10 1023 19 524287
def cc_43_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0026873409a04d0238d18145222010827833c01e00e826443201804c00600300102080040020008204002000430200004000 0x5202800c817a8c2c8a600c5cbb0a8010b2a0125d01cb9028010f007af00f5a01eac03d4b31a765b4ac868d88d08032561246b747c018f7049ebf1393e26b804c4062f00c5a018ac0314afc275f04abc08d70108021f0043d0085c010aadc14d10280084401085940f2f01a2d02c3a04ad49a53a44a425001482b91856a30b229962132c02057030ad6894c91006ae5615400a5950492ac0c5501400c7c018f406a500d46a4273504c69c94d31219625a62496901d518360085c010b4029c50934 13 8191 6 63 10 1023 19 524287
def cc_43_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0d702b81581a03500268730198048123051808a0c5022811017c313ac9804812401200804400200100048e2400e10508184003 0xdf069b80d388a200c5ce00a9bc0d374166d824d9468014f1a09a2783400c78628d3589a6a010d3089a00d34c0a68014d424803173482a6884ccf088100d007a780f4b01e8e03d0c03278064b00c8e0190c031f8063b00c6e018cc06a780d4b01a8e0350fd49ff993bef26fd44cc02978052d00a560149f9c92805230189e0312c062500c470188c0310f981ff203be306fb40cc021380426a204bb007f5c0dea817ce0260109328a66494001cb98e9530d1a63128c52497a110021261a40a40912c0e002121702400828018e0029c5a934 13 8191 6 63 10 1023 19 524287
def cc_43_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21ce0e7013809c0491638514243221010807833c01e00e826833401a00d006802831400a0020c10008003041020218100002000 0x800446f8247f814004407f0305182400c5c7e054618347d82c7d0240313400418004200f8100063d8523500d5e00d5a00d5600d528494e8414a83946819420053e0053d005365b93551134005323392e2f92a181260f12200c5e00c5a00c5600c528104e8084a7e8467c842004365b8357c02e2802a7b826048220041e0041d74a340053c7a13478844741247904c7804000d5c771540053c76934760187581400d4e00d427493a741360052e0052d00c4a00c463402d188256c81d6b01552134728347103051824708446f8246e01470834 13 8191 6 63 10 1023 20 1048575
def cc_43_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04e025091c38e047023811c082341020810408203921c80e407203901a883e61a10d005842c01408a004820870208004000000 0x23c254744682854ba09826101a81c108211a172322a4603c8b8680f0b21a0e4544a8a08d0d0ea261b4102a5c84c6a07a240943c54870690d090010a5115aa1aad3053618a5505469fa8b034e9709b1a52e102440197a7c2e8065c9c8b53715a6c2acc85400ca53113a60268023e9707a008f1f21d4b4369506b250d001194902e8f85b1c0b0a21546c268b04b110901a114401e8603a314d00c1e3943400429000d1fe1a3f94400cb906151bc1a4142c8204800850011c29134 13 8191 6 63 9 511 19 524287
def cc_43_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd730cc330cc2e5b82b395a5094250761d0705c05d54350140398e0380e034458140501405014005 0x9eaa006f25869232c8d124f55001793c349d964e89003a938489a22007725e792b349116464921e39354a9a2343cea666d062a5d931b478462400c400ee4bd518669212c8c12002d1bc50a824962e4ad500179202c8b9243871be69294a9423438ea4e6d262a54131b0784425235c912a484f240683c24 10 1023 4 15 7 127 17 131071
def cc_43_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01c00be1be0ba2ba0b62b60b03b00a4671a6c26c06c06c06446026005e15e05e05a258156123a1660a60a0024020001 0x140044ae8aa006152b609000834728140024f2ae2680e01800c2e4f415001078c3034078160f0092c22b560156af8a75785368c28b0c1428409d2f84d8c22543412600c2f57016ab40ac01852ac8235181140107d0103aac01b0020caac05c5502aaa81305008aa803d0c01da482a0060c2a24b800a50a80ae53c54001060b20241980a006d429269000a4c0042600717aa48b54e45600e29518d3a2069b4d24d00524b20914014834c14d420a4914516962834a05aa402b51c13a6209b4703ea301cd040ca7e0630702a5e0131800686402d380540041e4a40d23c0591502400c0a006132680880082c940124740722802933054a102649c092260294004c 12 4095 5 31 11 2047 21 2097151
def cc_43_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606303007782bc05d06e81740b41da02d01680b40570eb815c0ae0570288c9ab4c02409104880420a10108078308d0208082001 0x3a0440042cbe8241cb5cbd040bd154bc34400e4cbba44ba358b9b50b9244b805cb785400c4cb70440042cb682400f4fc6b4e00f4dc624fc5a4bc3a47c1a4300e3f00e3d00e3b00e37bfa3500e3300d4f00d4d0054b00d4700d450054300d3f0053b00d370053300d2f0052b00d2700523bf04fbe04bbd847bc84300c3f00c3b00c3700c33bb02fba82bb8827b60230041f00c1b00c170041300c58b2044004485a8242304c00e5c00e4cb224400f5eb535ab4b5600f52aa34e9834d6623d00639b4235006312413db3939b313540131b285ab1856af84aaf049a384698041a3836ac8358482a5f8263801e12012ad95400c14ae848a1034 13 8191 6 63 10 1023 20 1048575
def cc_43_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020037f05fc07d0952953054c053014c04d192c24a0520247048e423007c41c0c6c11b006c01b00585160058015043870e003800c0800c 0x160150010799e034cd80866c4902e0a801b4f00da5806d1c0368601a4f0052580691c0148601a3f0051d8068dc014660194f00ca580651c03287b113fd809deb44df502660092f00c9580649c012460184700c236341174e07fa603bd281be840cc0105e0182b00c1500609c0304c00823cf80fe7406f3802f9a01300c224f4d500147197234cb09c6544d0030693d450ae82c00611070048018140042e641178038bb9835db51acd38d57286a201b4dc99a2806974014b201a5500528e48575102b249155c88a8806178030ba0184e00c256401271a0900184200c20d8c0fac007548036a18190020b80305401826004111c8078c403437016130090021380309b5d03ac701b574d200368182244b2122524d73142b800950c482e620143024698034400d264d09100125186124c28146100900125181024ae9a4cd0d040349c01a4dc111f6008c80327a0193500494802486f005b72025 14 16383 6 63 11 2047 21 2097151
def cc_43_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xca06407087801be0df01e46ec17213901b06d0225112009004802401008800400200100050c28010107043801c00e00214100002 0xdf14400640dea30740180053c0323400f5e00f5a00f5600f52e534ee4b4ae3346e13420065a00e560064ae0246dda3e0063d00d5e00d52df94ade1460053e0053d0052edd929005220052100c5a00c56dd03d280391f035dc8310042a8502973828004260042100c38c705400c400053cda93400c1800c201401000d5e00d5d00d56c8155c695400d52b294eb094aa5146a21420053e00d3a00d36005323a92e3192a1d1261392200c56c8055db84eae04adb0469c8420043e00c3a00c3600432da02e2c82ad98260c02200c1e00c1dd784cd704000d5cd61540053cd5934d5018d4814ae954ad854c70549c0540043cd2034d182cd10240053cd0134 13 8191 6 63 10 1023 20 1048575
def cc_43_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05d02e815c66723109880c016003001800bc15a12d01680b40502a80140031c1800c0060030014109044802400438200082001 0xef93a7789b3ba1296f08cee02a264133fa935ef49507a468352280357a0c2ba00d5c81cad40c55a052ab00154006a93fe539fd29a0053e7ec9e8014f1ce274fd1367dc9abe64d000a64f912e7bc96b501696c0ac7503a25c1b100075ea034f48197980c3c2059e002aed814034088014f000a4800538750223aa131d308000d5c744aa3824d1d0030e78140072f003949d9494ec2460031f0018f5bb46a00632006af00356801aac00d5275ca73ac529d228ce71420029b3764d400a5c0052d0062d00315800874004361f80eb9a065cc02a048117202638e101be26800e5c7152a3828d1bd2880052471014386091c148074828 13 8191 6 63 10 1023 21 2097151
def cc_43_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa850a811d7e3e1f0ce64321909e4c261307c3c1e0f0782a940a0501a0c06030180180000 0x3fcaa0034400eb9fc553829a7b018f1828ec0e1321a3b4284c049f9573f0aa0033cf8259eb063c40a7c13afb26dab12ada237d42afa04df1553e09a00324ef829ee573daaa7b13cf5a683305354257a04676055e709bca2e79054f1879e20d3be160381c 9 511 3 7 9 511 19 524287
def cc_43_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xae15606a83501a805402a014049e0cd0a6813408e323911807c43e01d08c0a6003001800c004c51e2081c4002001000800010000 0x1b5087c91000a4c0025301334c5d0d2a193462784f6181351181308b12c0f0091ae04a850118f002a84c0988b01d44805401c5e8a116a2445600714a2335a888d5a1c34e7c8d362124d002925c62450029062015a87855a1d14e7fc5361d13e8704e60f1328344c5d812a6f0499ad05a5c415a1b04e8681361704c1541244504585810a15041848100ef02a2700988a01d0ec05604154840531f6124778052031548385320b1540064f1f91347b8061e501482c5500093c8284d209018820051aa0585bc151ac0485b81100195c7f8531fc13c7e04d1f112c7b4061e40147f84f5f113a8104da0313580812a010463b80a89b026 13 8191 6 63 11 2047 22 4194303
def cc_43_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40a9ea61a41a40a21a01a00a006da6a16a068166166066062260154652152017e1221201201200a40a0043002000000 0x90117801c5d918d763a359890d5642351006d364134500697400a5900695400a510065780195d00653a40149006508019418cc4ea1e1360024b8009228fc174590591241563e051006128018460060a801826006d11780445dc110a10248f116a3b456006d7a3a35a8e4d5801b528b0d39fd34d7288f400a398e08d400a318c852a31149874519fd1418744da2e1356c4169760561200f6370398d80d4510313d40a8a0026006492101348385104604c04c100f40280065720b1540024f1c11340380603301403c0b23425a8cc95a3224e8c49361c2457bc909d923a6fc8d80195e8c056a2f15600654a2e1468705140093e7584ea2d1360024ca2c12e7bc4b5b005a5d4158f303a27c0d88c02d0f40948401d8ac0662a0150500457403c6b80c22725c0029422605c89414001b5087c511720442780f0f0030 12 4095 5 31 11 2047 22 4194303
def cc_43_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b05a236801a00680198266019804e613414d013404d012834a012412a7ca412900a4027089c0270025e0900240090024003180420004000 0x4f41526545e00717401b5e006d7401b4e994d2401b42006d0401a5d00296401a5500294401a4d00691400a390028c66415d8c0566241559805440194d9045163b13d8884d65f05d5701654e0559781440184d0061280184664c1157f0440060a80182696c0f25a030006d7801b5a006d5801b52002d3800b4d00292800a4995491800a419548d800a357284f65c1399644d5ce131006168018563300f65803995c0d4f90310020a800826002931c113494c0625201430c0d001c5e00716801c5600714800b4e002d3400a5a00695a5524e0029365523e0028e400a320028c65414d758525c61459445040092d7004940185a00615a5004d404124c804593c1040082d0020a800826308094a50240064e24c04c92c10001b5d006d5401a5e0069764025500694a3424a88091800a3e0028c8019569005564d14e8c052a4a14681c5080093e0064e8019360024c80192e0064b40185a0061580183a0060d88801d924066480150600460b3540028e2452340064d24403890c0d20b45087c4d00095c 14 16383 6 63 11 2047 22 4194303
def cc_43_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x250ca094118a304601f8304600c018030003000 0x65326b03c9a80c001c5e0071766545500714801b56994d5401b4e006d3400a4900290401a3d0028e401a350028c63c14d88c5163a13d9b04e66913581c4c40185a0061596a03d9a00e6670354e40c40182a00609800b5c82c550019440024f26313498806261014 11 2047 5 31 11 2047 22 4194303
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_43_19 (Nat.sub p 608)) (cc_43_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_43_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_43_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_43_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_43_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_43_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_43_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_43_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_43_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_43_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_43_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_43_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_43_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_43_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_43_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_43_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_43_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_43_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0x1339399a81e4d40c26726b3383999c1a802d2e5e6932f15d9849a4c2062610292f1519782ecbc1440168f2b9399681e4b40c25726b2b83995c1a8028fe4f47d2794d9480c4a40524f2832784d93c208028de4829d2584c92c2049051a4803324015004a5c7cd76434692183890c1a47cd463e68b1f1498f82ec7c1440128f1b45a8da2b46cd6a366ad1b2358d81cc6c0d40127f1525a8a92b45493a2a49b1515a8a8ab45451a2a26d1512e8a80cc54054012770945a8952e44a172250a109456849ad424d5a1249b0915a87d2242455a1227d09139848274241361868d0c1358482642410a120830984684c134241000126f0814c76d2341c531db48aed95d820aa4104d2080310401476cad3b6559db2ab009368049ac0212a0108ced95476ca73fc551db29afe15476c9ebb64d9f82b8fc15476c9abe84d9f4054fa02676c9a3b64b9f02a8f813476c96bd6571eb2a8f593c7ac9a3b6069db032f384679c133b6061e20b8f10547881e3c40d1db02ced8157709d3b84d9dc094ee02a76c0a0024cdcc494e6246730a7398529d3098ea04474c20398519cf2a8e781873c0a398509cc032e601500495b72d39b9694e384c71c20372d19c34a8e182870c12372d09c1480dca466e4a537c511bd460dc9466e494b720f5b9062009276cc27366119b5268d982e6cc1300212d9a27ecd13b6b82635c1019a26ed49546a49a352061a9028cd1336681fb340ed9a06ed1034688163440919a066d01346680fb3c0d19a036cd01766c9233404c01094c835d6551a32a4e195268c8351641a2b20575902a2c804900423b1c0d96c69cb624f5b125b10571880b8c40505b123b0849184050c20245b121b008f981048c02325b11aad813d7d048b604b5b023af45516c086bbb445dd222d80bd6c056b93585c9a82e49116c04eb685c5b42a2da1116d048b6023004232c6d69636acb1a3558c9cac64d5630b4b224458c2b0020fd542b4aa156550a72a85355d2a8aa05a56c242a81595408caa03655c9a2a80b95404caa01e0041da8d1694f4b8a795c53ca828d1594649aa314d518a0a8c16949690a30565181f28c0e40106e8615a430ab2841310c28ca004c430a2a181753a0a89d0344e8162740910c0b49c0484302b21815533094998464cc1b2181510c09c8604d4bc2a2180f50c06c9585c4ac2a2180d526094930464981b24c0a90c0688602e4802e240151200789003443016a3a1291d08c8602c4301322e171170a88b83c45c1a21809512094890464481b2240490c0488601e4342a21a0d10d0488601d004199ee8d4f729c7b94a3dca320815104058820243dca11ee138f70947f8443fc0a1fc0c0f708c7d0543e8161f4090f70847b82e3dc130020acce27e7a1343389d9e0130f1088780403389b9d6550eb268758183ac0a19c4cce8274741363389299c0fce50686703b3381b9b6510e10686d85437c1a1b60d0db0586e03436c1219c0ccd94686701f3380d9ac4d0ce02e6792434c0a19e150cf0986801433c2219c04c010545bb4e2dda5192530c92805bb463152a18a4a0c52485bb4230d2016e918b727a5b9312dc2716e128bd4605b8462e42a172070b90285b8422dc1480209cb52684723f2391d960530b0098580402391b95c0c0aa688551542a80c1540508e466531312989494c4848e26c5183a28c1b11c4b8a12684703f2381d93a9309d480470372602a1300f0980684c0242381992c8f08e05e4702b249a4124d008e04e4823023c9a11c08c0104c32a4a22c200ca918892683295a194ab0ca538852683294a194a310255081268329421949e8ca4e86526c329351e09d0f04d8794603c0261949a0ec4d0650b4398441cc120ca158710483284e1a89a0dc0906a0a8350341ac120d409065084341341941d0cc0906506c0081f130ad0985584c294261461309d0984d85d2682612e130968b40d04c0b42c0481302b0981384c094260461482a0a40d04c0842603a13c140980d84c04c2601e0040d8549682a4ac1524e0a92508c1302a48c2195410c9a0549082a4741fb480fda00548d82a2941e1400a8a3054168382901c0500a82b06c490350581504a0cca0054118314681503a0b89405c0c02a06c160340a80f0540640102e14124008ad004558250680114e084aa0424d0212480114207c920044e80226c0e02c008930340b00224a0105a05c240041580209c0104a04c200041180e0a8070340381601c07002084050540282601411002074040280081b00c4d00205c0102d0080f004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 621 bds_43 (dagTraceF m_43 s_43 7 f_43) (cur_43 0) s_43 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 64 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_2 : treeBlockF 64 96 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_3 : treeBlockF 96 128 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_4 : treeBlockF 128 160 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_5 : treeBlockF 160 192 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_6 : treeBlockF 192 224 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_7 : treeBlockF 224 256 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_8 : treeBlockF 256 288 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_9 : treeBlockF 288 320 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_10 : treeBlockF 320 352 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_11 : treeBlockF 352 384 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_12 : treeBlockF 384 416 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_13 : treeBlockF 416 448 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_14 : treeBlockF 448 480 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_15 : treeBlockF 480 512 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_16 : treeBlockF 512 544 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_17 : treeBlockF 544 576 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_18 : treeBlockF 576 608 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_19 : treeBlockF 608 621 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nj_43_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_1 (fun _ h1 h2 => treeBlockF_at nb_43_2 h1 h2)
theorem nj_43_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_2 (fun _ h1 h2 => treeBlockF_at nb_43_3 h1 h2)
theorem nj_43_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_3 (fun _ h1 h2 => treeBlockF_at nb_43_4 h1 h2)
theorem nj_43_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_4 (fun _ h1 h2 => treeBlockF_at nb_43_5 h1 h2)
theorem nj_43_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_5 (fun _ h1 h2 => treeBlockF_at nb_43_6 h1 h2)
theorem nj_43_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_6 (fun _ h1 h2 => treeBlockF_at nb_43_7 h1 h2)
theorem nj_43_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_7 (fun _ h1 h2 => treeBlockF_at nb_43_8 h1 h2)
theorem nj_43_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_8 (fun _ h1 h2 => treeBlockF_at nb_43_9 h1 h2)
theorem nj_43_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_9 (fun _ h1 h2 => treeBlockF_at nb_43_10 h1 h2)
theorem nj_43_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_10 (fun _ h1 h2 => treeBlockF_at nb_43_11 h1 h2)
theorem nj_43_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_11 (fun _ h1 h2 => treeBlockF_at nb_43_12 h1 h2)
theorem nj_43_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_12 (fun _ h1 h2 => treeBlockF_at nb_43_13 h1 h2)
theorem nj_43_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_13 (fun _ h1 h2 => treeBlockF_at nb_43_14 h1 h2)
theorem nj_43_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_14 (fun _ h1 h2 => treeBlockF_at nb_43_15 h1 h2)
theorem nj_43_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_15 (fun _ h1 h2 => treeBlockF_at nb_43_16 h1 h2)
theorem nj_43_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_16 (fun _ h1 h2 => treeBlockF_at nb_43_17 h1 h2)
theorem nj_43_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_17 (fun _ h1 h2 => treeBlockF_at nb_43_18 h1 h2)
theorem nj_43_19 : ∀ i, 0 ≤ i → i < 621 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_18 (fun _ h1 h2 => treeBlockF_at nb_43_19 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 621 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 621 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := nj_43_19
theorem lb_43 : LowerBin m_43 s_43 g_43 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xff00ff00ff00ff0
def s_44 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_44 : Nat := 0x110075003100f70
def ep_44 : Nat := 0x20008200000064000000c600000000000000000000000000000000001100200031000200110045000100040
theorem epk_44 : ep_44 = edgePack 0xff00ff00ff00ff0 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_14, s_14, 5, g_14), (m_7, s_7, 4, g_7), (m_6, s_6, 4, g_6)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_14
  · exact lb_7
  · exact lb_6
theorem sub_44 : ∀ b ∈ bds_44, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_44_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc267080c203080c202ec7bb02e8191a5e587901e017801dc17509d017305c816d1594864058c163018c061097835e017415910b6c01b0001 0x3d35a3c3562224d1f24a3a246382452a2440095e2815a24156009522314e2214d0093e0193a01936009322112e1f12d1705a020560381d0281903815028111b45800c5001a4c00a40181301a04c028401824400b4f00b4b00b4700b4300a4f00a4b00a4a00a4700a4600a4300a3f00a3b00a3700a330094f0094b00947009431d13f1c13b19137171330092f0092b00927009230084700846028450283f0283b02837028330082f0082b00827008230281f0281b028170281303a3f03a3b03a3703a330093f0093b00937009330092f0092b00927009230383f0383b03837038331402f1202b0c0270a0230081f0081b008170081314148122480e1480903000920080300702003b480e3400d13c009300602003b58103500f34800b400c1480193c00930050200613408138082300712c092400613804034040240a248051340084c0304400b4f02b4e00b4d03a4f03a4b03a4703a4300a3f00a3b00a3700a330094f0094b00947009430093f0093b0093a0093915138009370093600933009310092f0092b00927009230384f0384b03847038430083f0083b00837008331302f1102b0b027020230081f0081b008170081300b4f8534b8134700b4300a4f00a4b8024a00a477f24600a4301a3f00a3b01a3700a330094f7b14b77147009437013f6513b3e1371e1330092f0192b01927009230084f0284b1604a0384701046008430383f0283b03837028330082f0182b01827008230381f0281b03817028130001f 14 16383 6 63 11 2047 20 1048575
def cc_44_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa299048c18c08818808418407c27816c36c06c06816806806806806806412ce2c02812412401c2103100082080080002 0xc5ec88b58d166ea2c5c456018a56914406285935aae6ad1cd3909a6d425aa44ad3c9380d2681a4c0149206916692100a41014812c56a48ab4814e4629b204fa389cba13270262a84c0c82d0b0568609c0e1341c26028490708afc108142082840684880257138aa0a05466468ec531c8a63224c580801c0d1a91e261440c088c8d0161a0373496c682d092999233123e60464a452928a32f13e5c27a6012828232d03e56064a4911309a26138080689c921289a030444048802511012200924 12 4095 6 63 11 2047 19 524287
def cc_44_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x92115202c0074cdcdb8352682c89542a046e8c1109c6380598b0133260448790d21a0340680760e018430006 0x6223ec24657c0faf0195b45c034b8029401c2e02850b66b9409700528361408a0b90414006284c1585226002d42c0a80383c6a26034112b22c00c50aa49802901a0980c054070980a1000dac00b50a669002d0198900383c05060c85028a2c5045001498c44c01c26400409c8b0031400d2630130880980a10006284c3585226002d42512800a4c40478025310096464588a8a00ad301ca6441405a040b0502122c41450804980a90158980384c 11 2047 4 15 11 2047 19 524287
def cc_44_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x91148062cadfc6f03689b02a5a510a881440a20500a800db46a13501a04d006613209900c805672a088682100460200084040001 0x130952d8a200938b68b00693005200384c05081f9164062880b5a016ac02978052ef8255014a5b492a592300956f02abf453b48a57c14650284024f8049d0093601264024b804968085a010ac0e074140c838150502328510049a0095cf08bc03177d1aef4359b86abe4d44052e80a59014aa02944052500a46012bc0257404a7781490128402507609d49136070ba0a1641c2a82851010940211805a214054ec8b5d515805af7435ae66ac02d4b31a72234de44b5c49580d1e80a390346a028c758a56a1499028c88506409b671353a0b44c1581c1e828390706a0a0c4902a0092476268e4512da2c00c50034980290100980384c050808091379ad6e356da4b5b095b59276a24d8e48a7c90804af6915ad02ac0254b38a3471450127c064e80c9b00932cc25c7c4b4e02d110560703a0a0641c0a82811ac4b14c9500d1e00a30360b03c1501c1e02830016b9449727128371408c0b908143001e60130 13 8191 5 31 11 2047 19 524287
def cc_44_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x24c18e15c9c7105c406f0955a29b0029 0x94c5b35801a3c00a300383c0283000c5e00c5d8445500c5200b568435500b4e00b4d00a5a00a5600a3d00a3900a3500a317e159009517614d591457413d8713986135281310085a008560383d02839038350283100b5c58244009448445e00c5d00b5e00b5d00b4e8434900b4200b4100a5d00a5900a5500a5100a4a00a468315d691595c155821517513d571350385d0285903855028510084a0084600b4f00b4b00b4700b4300a4700a4600a4500a3f00a3b00a3700a330094f0094b00947009437213f6f13b541373d1330092f0092b00927009230084f0084d0084b0084a00847008460284515044008430283f0283b02837028330082f0082b00827008230281f0281b028170281300b4f00b4e00b4d00a4f00a4b00a4700a4300a3f00a3b00a3700a330094f0094b00947009430093f0093b00937009337112f6e12b521273c1230084f0084b00847008430083f0083b0083a0083700836008330382f0282b03827028230381f0281b0381702813 14 16383 6 63 11 2047 20 1048575
def cur_44 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_44_4 (Nat.sub p 128)) (cc_44_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_44_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_44_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_44_0 p) (Nat.blt p 32)
def f_44 : Nat → Nat × Nat := unpackForestF 0x862730c4d405a5c1349822bb0454405a380a4a0148cf9165f0a73e14601296f0d75e1a8bc1490128ee3169c62b38b5a716ace2969c52b0093f666b4ccd59992d332566649ccc93598ad331566628ccc4b8049d9fc5a3f8b2bc8f97919301305e07cbc0c8fe2c1fc565b6b87f144fdad2c1503f6acab16155261fa5a536907e959422c284503f49c9d160fd21263583f2b494940fcab1f93e3f272891611228221403f09c8116102282024c3f084024dc7dad0fb563b2983e918e4a60fa452b69256d04d51e15a4a2b48c64d00ad1f15a322b27c564f4ac1f163402b0643e910a5220f95a254904c4e0949a0f9561f29c3e5347c97102441f25a024cc5c9f8b93b1a8b0341305c9b8c2441726602128089c0a1480205e249200815863500c6901ad00349e061480204e06920192003a30072580c4e00c9a02024030880408c04230001f 8 11
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 136 bds_44 (dagTraceF m_44 s_44 7 f_44) (cur_44 0) s_44 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_0 : treeBlockF 0 32 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_1 : treeBlockF 32 64 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_2 : treeBlockF 64 96 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_3 : treeBlockF 96 128 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_4 : treeBlockF 128 136 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) = true := by decide +kernel
theorem nj_44_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_44_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_44_1 h1 h2)
theorem nj_44_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) i = true := block_join nj_44_1 (fun _ h1 h2 => treeBlockF_at nb_44_2 h1 h2)
theorem nj_44_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) i = true := block_join nj_44_2 (fun _ h1 h2 => treeBlockF_at nb_44_3 h1 h2)
theorem nj_44_4 : ∀ i, 0 ≤ i → i < 136 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) i = true := block_join nj_44_3 (fun _ h1 h2 => treeBlockF_at nb_44_4 h1 h2)
theorem nc_44 : ∀ i, 0 ≤ i → i < 136 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 136 (dagTraceF m_44 s_44 7 f_44) cur_44) i = true := nj_44_4
theorem lb_44 : LowerBin m_44 s_44 g_44 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xf0f00f0ff0f00f0f
def s_45 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_45 : Nat := 0x1010070f10100f0f
def ep_45 : Nat := 0x80000000000000000000000000800000000000000000000000010100200101000001010040010100000
theorem epk_45 : ep_45 = edgePack 0xf0f00f0ff0f00f0f g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_45 : KnownBin bds_45 := by intro b hb; simp [bds_45] at hb
theorem sub_45 : ∀ b ∈ bds_45, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp [bds_45] at hb
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_45] at hb
def cc_45_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa07402804c29432825046288308610401801002003e17c0f81e0bc0780f01c12c6580a85502a054090c18801 0x425120268f814741a38090e288c8446012164d14048a02440921a4d0a06848243c9d1c4d8c2545926180c90044605020440c1a0409284953a46911d468da2252f1216c25341197074b0365416a60a9204c88251c120a0781024001f 11 2047 5 31 10 1023 17 131071
def cc_45_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe72d18414508000 0x548d29048704499224a090b068301c 5 31 2 3 10 1023 17 131071
def cur_45 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_45_1 (Nat.sub p 32)) (cc_45_0 p) (Nat.blt p 32)
def f_45 : Nat → Nat × Nat := unpackForestF 0xa634a424064a064696449424063a063605297d447d347c14052170347024044a044660446024043a0436042d5024042a042604254124213a21363534212a212624342424201104241828041e0844083408240412001f 6 10
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 43 bds_45 (dagTraceF m_45 s_45 5 f_45) (cur_45 0) s_45 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_0 : treeBlockF 0 32 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 5 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_1 : treeBlockF 32 43 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 5 f_45) cur_45) = true := by decide +kernel
theorem nj_45_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 5 f_45) cur_45) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_45_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_45_1 h1 h2)
theorem nc_45 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 5 f_45) cur_45) i = true := nj_45_1
theorem lb_45 : LowerBin m_45 s_45 g_45 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def g_46 : Nat := 0x111f175f131f3f7f
def ep_46 : Nat := 0x20028200000064000002c60000e0048000c0040000e060a020e0c0811101200131030201110145010100040
theorem epk_46 : ep_46 = edgePack fullMask g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 8, g_30), (m_35, s_35, 8, g_35), (m_36, s_36, 7, g_36), (m_37, s_37, 8, g_37), (m_38, s_38, 8, g_38), (m_32, s_32, 7, g_32), (m_12, s_12, 7, g_12), (m_31, s_31, 6, g_31), (m_34, s_34, 6, g_34), (m_33, s_33, 6, g_33), (m_11, s_11, 5, g_11), (m_39, s_39, 8, g_39), (m_44, s_44, 8, g_44), (m_40, s_40, 8, g_40), (m_43, s_43, 8, g_43), (m_14, s_14, 5, g_14), (m_10, s_10, 5, g_10), (m_42, s_42, 7, g_42), (m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17), (m_41, s_41, 7, g_41), (m_15, s_15, 5, g_15), (m_3, s_3, 4, g_3), (m_16, s_16, 5, g_16), (m_24, s_24, 5, g_24), (m_8, s_8, 4, g_8), (m_18, s_18, 5, g_18), (m_45, s_45, 6, g_45), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_0, s_0, 4, g_0), (m_20, s_20, 5, g_20)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_30
  · exact lb_35
  · exact lb_36
  · exact lb_37
  · exact lb_38
  · exact lb_32
  · exact lb_12
  · exact lb_31
  · exact lb_34
  · exact lb_33
  · exact lb_11
  · exact lb_39
  · exact lb_44
  · exact lb_40
  · exact lb_43
  · exact lb_14
  · exact lb_10
  · exact lb_42
  · exact lb_13
  · exact lb_17
  · exact lb_41
  · exact lb_15
  · exact lb_3
  · exact lb_16
  · exact lb_24
  · exact lb_8
  · exact lb_18
  · exact lb_45
  · exact lb_6
  · exact lb_9
  · exact lb_0
  · exact lb_20
theorem sub_46 : ∀ b ∈ bds_46, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_46_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4822d200b4802ce08aa9228942a102a7e0c9a4aa317083919edc16d3c993c2577b1598856601530d47da11f0047214fac436cfca370278289c042543874420f9b01fbd002f80001 0xb6340031800f8b003c500f8a60065000509803840005360129900b4b807a5400c9407449038050028240062f80316c018ae00c53005af802d6c016b404b59005ab802d58016a600b5101da781ed2c0768e03b430052f802974014b600a570b92a80294c0b49e07a4b03d2381690c4247e2023b0f11b86c8cc012be0095b004ab80254c0b29e0194b034a380650c0d27e0193b0349b8064cc0d25e0192b0349380648c010be0085b0042d00215c010ac008530142780a13805096028490042380a10c0b084028410141f80a0ec0506e028330141780a0ac0504e0282300c0f80a06c0502e0181301e2f80f16c078ae03c53015af80ad78056b602b59015ab80ed4c076a404b51005a781ed2c0168e00b4301d2f80e96c074ae03a5302d2781e92c0f48e05a430851f8268f42147610a3704d1a8428cc072be0195b01cab80654c0b29e0194b034a380650c0d27e0193b0349b8064cc0d25e0192b0349380648c050be0285b0142b80a14c0509e0284b0042380a10c0507e0083b0041b8020cc0505e0282b0141380a08c0303e0281b0140b80604c076bc03b5203d2501e9180147a00a350142700a1240b08402841025ac866d44014bc00a5d03d2501e9181b2bc069520142700a1240b0840284101eb480f584058dc09c6a016348271a0058cc0dc6201630861180058bc03c5a0162c80f160058ac03c520162885d1400569c10b4d005370029b4074bc03a5204d2680a9240548a08a4103d1d01e8d81b2dc06962034a68065240528a019410142700a1340507c0283902c1900a0c401ade03d6e006b680b1bc058dc02c6b01e3500b1a4078d002c670163300b18c078c402c610d23000317c018bc00c5b0062d00b164328b000c570062b00314c018a400c510062800edbc076d603b6701db1802d7c016b600b57005a980ad3c0569c10b4d01d3780e9ac074ce03a630052f802974014b600a570b12a80294c0549e0aa4d0152580a9240548e02a45015218629040b47e07a3b03d1b8168cc072de0196b01cb380658c012be0095b004ab80254c0529e0694d00ca58065240528e0294500ca18065040b27e0193b0349b8064cc0d25e0192b0349380648c050de0286b0143380a18c010be0085b0042d00215c010ac008530142780a1380509a0283f0141f00a0ec050720283302c1900a0c40505e0282b0141380a08c0303e0281b0140b80604c078be03c5b01e2c80f15c078a603c51005af80ad6c016ae00b5301da780ed380769603b4701da180ed082d4be09a5d0b52d85a95c134aa16a5301d2780e92c0748e03a4302d1f8168ec0b46e05a33034af80656c0d2ae0195301ca780652c0728e0194302c9f8064ec0b26e01933034978064ac0d24e019230042f84216c010ae008530142780e138070960284701c2180e1080507e0583b02c1d00a0dc0b06c00833014178380ac0504e0502300c0f81a06c0502e018130062f80f178018ba03b5f01daf00ed6c076ae03b5301da9002d3c0169600b47005a180e97c074b603a5701d2980293c0149a00a4b0052385a9140148605a3f02d1d8168dc0b4660395f01cad80e55c072a60094f004a580251c012860293f00c9d8164dc0b2660f92f07c9583e49c1f2460285f01c2f00e16c050ae0385301c2900213c01096008470042180a0fc0b076028370041980a0bc390560282707c1180607c1f03602817034098035bc07adc00d6d01e3780f1b8078d603c6701e3180f188018be00c5b0062b80314c076de03b6b01db380ed8c016be00b5d005ad802d5c2d6aa00b5302da7816d2c0b68e05b4301d378069ac074ce01a630052f80296c014ae00a5302d2780692c0b48e01a430351f8068ec0d46e01a33014b780e5b8072d60296701cb180e588012be0095b004ab80254c0529e0294d02ca58165280528e05946014a280a4fc1a27602937020998064bc0d2560292700c9180e1bc070dc0386b01c3500e19c070cc0386301c3100217c010bc0085d0042e00216c010b4008570042b016154280a8008530042900a13c0509c0284d02c1f8620f80b0760583a02c1b82a0d80b0660583200c178060b80b05a0182c02c158160a80b04e0682602c1284c090030460182202c0f8420780b03a02c5f01e2d80f164058ae02c530162885ad7c276b616b5709da980ed3c0769603b4701da180297c014ba08a5b0052b802954014a603a4f01d2580e91c074860aa3f0451d82a8dc114660695f00cad81a55c032a60394f00ca580e51c032860693f00c9d81a4dc032660692f00c9581a49c032460085f0042d80a15c010a60284f0142700a12c0508e0284301c2100a0fc0507602837014198020bc05056028270141180607c050360281700c098035bc07adc00d6d01e3780f1ac078ce03c630062f80316c018ae00c5301db780edac076ce03b63005af802d74016b600b570c5aa802d4c1569e08b4b055a3822d0c054de03a6e0153580a9a8054ce03a660153180a988014be00a5e0052e802970014b600a5a0052b802958054aa11254005298029480549e05a4e0152580a9280548e10a460152180a9080547e18a3e0151e80e5bc032d60396700cb180257c012b600957004a981a53c032960694700ca181a4fc032760693700c9980a4bc0525a0192b00c9480a49c0d24a0192300c9080a1bc050dc0286b0143380a18c070c40085f0042d80215c010a60284f0142580a11c050860283b0541d00a0e40506e028360141980a0c40504e028260141280607c050360281700c098165700f2a81384c04c220160700f0300581403c0800a9500b2b81095400436038190310980984400c1e0720d00f038058180840a01604001ade03d6e006b680f1bc078d603c6701e3180317c018b600c570062980edbc076d603b6701db1802d7c016ba00b5b005ab826d54016a609b4f055a5826d1c1568603a6f00d3580e99c034c600a5f0052d80295c014a606a4f00d2581a91c0348606a3f00d1d81a8dc034660296f01cb580a59c072c60095f004ad80255c012a60294f078a580a51c1a2860293f0549f00a4f40526e029350549982a4c80325e0692b0349500a49c0d24c0192301c3780e1b8070d60386a01c3380e198070c6038620042f802178010b60085a0042b802158010a60085205427816138130960a84a0542384211813086058420141b80a0d80506a0182f00c1701a0ac0d054068270341300608c030440a81f0c40f02a07433ad000d6009d2000a170070a000c5f0062d80315c018a600b5f005ae802d6c016ae09b55005a9826d3c1569609b47055a180297c014b600a5a0052b802958014a613a4f0592582891c2748603a3f04d1d80e8dc074660095f004ad80255c012a60694f00ca581a51c032860693f00c9d81a4dc032660692f00c9581a49c032460085f0042d80215c010a60284f0142580a11c050860283f0141f00a0ec0106e028330541900a0bc05056028270141180607c050360681a0140b80a0580302600c5f01e2f003174076be03b5b01dab80ed4c0169e00b4b005a3802d0c074be03a5b01d2b80e94c0149e00a4d0052580291c1348a00a4304d1f82a8ec1346e0aa3301caf80e56c072ae03953004a780253401296009470aca280250c2727e0f93b0ac9b83e4cc0325e0992b0349381a48c050be0285b0142b80a14c0109e0084b0042380210c0507e0283b0141b80a0cc0505e0282b0041380a08c0503e0181b0140b80a04c01ade03d6e006b680f1bc078d603c6701e3180317c018b600c570062980adbc056dc02b6b01db500ada4076d002b67015b300ad8c076c402b61049b0002d7c016bc00b5b005ad002d5c016ac00b53005a900ad3c0569c02b4b085a500ad1c0568c02b4302da100e9bc074d603a6701d3180297c014ba00a5b0052b826954014a609a4f0552582691c1548602a3f0151f02a8f4072de0196b01cb380658c012be0095b004ab80254c0d29e0194b034a380650c0527e0293e0349e8204f003276019390149b80a4d4032660293200c988064c00d25e0192b0349380648c050de0286b0143380a18c010be0085b0042b80214c0509e0284b0142380a10c0507e0283e0141e80a0bc0505c0282b0141480a08c150440282100c0f80a06c0d034028170140b00604c112980a9440043605a1900b0b80785403c0e0160600b028078100543602a1900b09810844004b6014590112980a94400c9e03e4d0010d81686402c2e0421500b038078180540a016040078be03c5b01e2c80f15c078a603c510b5af85ad6c2d6ae16b5301da780ed2c0768e03b430052f802974054b600a570052a80294c0749e03a4b01d2380e90c1547e08a3b0551b8228cc0d2be0195b034ab80654c0729e0194b01ca380650c0d27e0193b0349b8064cc0d25e0192b0349380648c010be0a85b0042b80214c0509e0384e01c2580a11c07086038420141f85a0ec0506e168330141782a0ac0504e0082300c0f81a06c0502e01813006b780f5b801ada03c6f01e3580f19c078c600c5f0062d80315c018a603b6f01db580ed9c076c600b5f005ae802d6c016ae18b55005a982ad3c116960ab47045a180e9bc034d603a6700d3180297c014b600a570052981a93c0349606a4700d2181a8fc0347606a3700d1980a5bc072dc0396b014b380e58c072c40095f004ad80255c012a60294f030a580a51c082860293f0149e82a4ec15274029370549b00a4d40325e0692b0149380648c070de0386e01c3580e1a8070ce0386601c3180e188010be0085e0042e802170010b60085a0042b802158310aa03054004298021483109e0584e044258421283108e10846044218161080507e0283e0141e8060bc0305c0682b0341501a09c0d04c0182300c1102a07c1503c0a81d0062f80f178018ba03b5f01dad80ed5c076a600b4f005a5802d1c0168603a5f01d2d80e95c074a600a4f0052680292c0148e39245005218d88fc64476282371291980e57c032b60395700ca980253c0129600947004a181a4fc032760693700c9981a4bc032560692700c9180e17c070b60385701c2980213c0109600847004218900fc4407615037090198400bc18056070270101180607c0d0360681700c0980317f588b79b45700629802d7f306b792357005a9e34d3ef669769347b09a180297c034b606a5700529d6c93c034975224700d21d288fc034773b23700d1980257e642b72a157004a9c8053e1e296fd147768a1b844fd78276b0137398998064bcbc2565612700c9180217c090b63a05a01c2b804158010a60384f0242580e11c090860383f0241d80e0dc090660182f0241580e09c030460381f0240d80e05c090260003f 18 262143 7 127 11 2047 21 2097151
def cc_46_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9dbae700b9216b2e4a54ee73c3950fe4322835b1ed4073109ba2460bbd828060a018005600017b895631935474d20520a83a5bcc7442d0987e6c129a03726009a80102000080000 0x1ade035ac06b380d63018de031b8063580c6a018ce03198063180c62058be0b178162d90c5a058ae0b158162985c52016de02dac05b380b63136be2ad6c4dab8ab530569e0ad3855a680a6f014d60299c053186a5f034b61a95c0d2982a4f0549c1a936012601a4b034920a91c152281a4305484069040d2006a3f034761a8dc0d198096f012d60259c04b18295f052b60a55c14a98294f0529c0a534149f8293e052760a4e414998a93205262064bc14958692a0524e0a4980c9180867010cc0e194242f8485b090ae1214c14278284e0909afc1301425828490508e0a1141421828420908212100241f8483b0906e120cc0c178482b0904e0608c140f8281b0502e0a04c2cb607958112a0f41b0243000d6f01ad60359c06b180c6f018d60319c06318ac5f118b62b15c462980b6f016d602d9c05b186b5f036b61ad5c0da986b4f036961ad1c0da180a6f014d60299c053182a5f334b60a95ccd2982a4f0549a2a92c552502a471548c0a9140d1f86a3b0546e068cc04b78096e012d6025a804b380966012c602588ccaf8595e112b642569e0ab90956112a61654814a78294e0529a064fc0c9f0693b0d2741a4dc349b01933032642a4bc54970a92d010ce021981c328485f090b61215c24298484f090961211c24218183f09076120dc0c198482f050560a09c24118481f0903a1206c240c848170902a1204c240880c5f018b60315c062980b5f016b602d5c05a9d434fa46973cd1e71a180a5f014b60295c052986a4f034961a91c0d2186a3f034761a8dc0d198095f012b60255c04a9cc14f962971c51e20a1c313f82276f84ddd8998192f0d2561a49c0c9180857010ac0e15424278484b0908e1210c241f8483b0906e120cc0c178482b0904e0608c240f8481b0902e1204c1e2f83c5b078b20f15c1e2983c511b6be26d6c4dab8db530769e0ed2c1da383b43014be02978052e83a4f0749c0e92c1d2383a4307484268fcc51db523a1346eac8d8b5198695f1b2bc0656c34ab819530d2a40e53c0ca583947032861a4fc0c9d86937032661a4bc0c9586927032463617c4c2d898571b0a60e13c1c2583847070865a0fd181d960372d066620bc4c1589827310460607c340d86817030260317c1e2f00c5d076be0ed6c1dab83b530169e02d2c05a380b43074be0e96c1d2b83a530149e0292cad2480a4701486029042d1f81a3b0b46e168cc1caf8395b072ae0e54c04a78094d012960251c4ca2809430127e164ec2c9b859330d25e1a4ac4c9381923070be0e16c1c2b838530109e0212c0423808430b07e160ec2c1b858332705e3e0ac7c13958231503e2606c4c0b8a81307adc035b405ae89b55072dc0e58804ad009560b29c165084c9d09936070dc0e1a81c3303862010bc02168042b008520b09c0a1281423058420507c1e0e84c1b028320305c1a0a83413018220b03c1607406b783d6e01ada0f1bc1e3583c67078c60317c062d80c57018a60edbc1db703b6b076d40ed9c1db303b63076c402d7c05af00b5b016b402d5c05ab00b53016a416d3c2da705b4d074de0e9ac1d3383a63014be02974052d80a57134aa0294c2d2585a4a154921691c2d2305a430b482168dc2d1b0aa35072de065ac1cb381963012be0256c04ab809530b29e165340ca5859470d28a0650c2c9f8593d03276164e80c9c819380b26e164d8349ab813403266064c434978192b0d24e0648c1c378386b070ce0e18c042f8085b010ae0214c2c278584b0b08e1610c2c1f8283d0b076dc0e42c1b828350b066160c454178982b1304e2a08c0c0f8681b0d02e0604c1e2f83c5b078ae0f14c05af85b5b0f6ae16d4c1da783b4e076960ed1c1da183b421b4be36978852e83a4f0749c0e92c1d2383a43074841e8dc4d1b09a350d2be365780cad86957032a61a5481ca78194b0728e0650c2c9f8193b0d26e064cc34978192b0d24e0648c6c2f8985b130ae3614c1c278384b0708e0e10c2c1f8783b0f06e160cc3c179082b2104e1e08c0c0f8681b0d02e0604c1e2f83c5b078b20f15c1e2983c51016be02d6c3dab80b530769e0ed381da583b47076860ed08052f80a5d0b4b60295c052a80a530749e0e92c1d2383a430b47e028ec3d1b85a330d2be0656c34ab819530729e0652c1ca3819430b27e064ec349b819330d25e064ac349381923210be4216c842b908530709e0e12c1c23838430b07e1e0ec3c1b858331105e2a0ac5413888230303e1a06c340b8181307adc035b41e3703c62016ba62d541cb7039620f2941e518449f089320d2541a4981c370386a070cc0e188042f0085a010ac0214814270784a0f08c0a1082c1f0283a0506c160c80c170682a0d04c060883c0f0781d01ade0f5b806b683c6f078dc0f1ac1e3383c63078c40317c062d80c57018a60edbc1db583b67076c602d7c05ae80b5b016b402d5c05ab18b556a6a802d4c2da785b4e1569a1ed1c55a285b430b6840e9bc1d3703a6b074d40e99c1d3303a63074c40297c052f00a5d014b80296c052d00a57014ac42955a12a00a53014a41e91c55230aa450b47e168f82d1e8396f032d60e59c0cb18095f012b60255c04a98594f032961a51c0ca18693f032761a4dc0c998692f0d25a064ac0c94869270d24a0648c0c908386f070d60e19c1c318085f010b60215c04298584f0f0961e11c2c218883f150762a0dc44198782f0505a420ad9814908270504a1e08c84108181f0d0361a05c0c0996c68018c01f1601e282e0305c288021b024320585c0f0a8620f02c1a0182c390480317c062d80c57018a602d7c05ad80b5a016ae02d5805a983b4f0f6960ed1c1da180a5f014ba0296c052d00a57014ac26954052985a4f0f4962a924052385a4315482168fc1d1d83a37074660257c04ad80957012a61653c34a68194b0d28e1a5140ca18693f032761a4dc0c998692f032561a49c0c918085f010b60215c04298584f0f0961e11c2c21b103f60076bc0dd68198a82f130562609c54118181f0d0361a05c0c0983c5f078b60f15c1e2980b5f016bc16d6c05ab80b53016a40ed3c1da703b4b076920ed1c1da183b42136821e97c4d2f05a5b014ae1694c4d2903a4f074960e91c1d2187a3f1347c428f434af8995e032b61a55c0ca9869520729e0652c1ca3819430d27e064ec349b819330b25e1a4b40c95869270d24a0648c4c2f8985b130ae2614c1c278384b0708e0e10c4c1f8783b0f06e260cc2c178782b0f04e1608c0c0f8681b0d02e0604c043603d6e01ada02d744daa8396e072c40257804a90794a0f28c264e84c9b0192e032440e1b81c3503866070c402178042e8085c010b402159502a96854010a40a1383c2507846050840a0f82c1d0583605064060b8341506826030441e0783c0e80d6f07adc035b41e3783c6e078d60f1a81e3483c68078ce0f1981e3183c62158c2b1180062f80c5e018b603168062b80c56018a6031481db783b6b076ce0ed8c05af80b5b016ae02d4c3da78ab4e2169a0e9bc1d3583a67074c60297c052e80a5b014b40295c052b09a55564a80294c2d2785a4e0b49a168fc2d1f07a3b15472168cc2d190aa31072de065ac1cb381963012be0256c04ab809530d29e1a5340ca5819490d28e1a5140ca1819410b27e1a4f40c9d869370d26a064cc34978192b0d24e0648c1c378386b070ce0e18c042f8085b010ae0214c54278284d0f0962a1243c238284515086a41042c1f8783b0f06e160cc54178982b1304e2a08c0c0f8681b0d02e0604c1e2f83c5b078b20f15c1e2983c51016be16d6c05ab80b530769e0ed381da583b47076860ed08052f80a5d114b60295c052a80a530749e0e92c1d2383a430b47e168ec2d1d05a370b46c028cc34af8195b0d2ae0654c1ca78194b0728e0650c2c9f8193b0b26e064cc34978192b0d24e0648c9c2f9685b270ae5a14c1c278384b0708e0e10c2c1f8583b0b06e160cc44178a82b1504e2208c0c0f8681b0d02e0604c1eb700d6d078dc0f18805ae96b55072d40e59804ad009560b29c16508449f089320d2541a4981c370386a070cc0e188042f0085a010ac021482c270284a0508c16108441f0283a0506c1e0c80c170682a0d04c060882c0f0581d01ade0f5b806b683c6f078dc0f1ac1e3383c63078c40317c062d80c57018a60edbc1db583b67076c602d7c05ae80b5b016ae5ad5405a985b4f0b69a16d2c2da505b470b68c2ad141d3783a6e074d60e9a81d3383a66074c60e988052f80a5e014ba02970052d80a5a014ae029582d2aa7254014a6029482d2785a4e0b49a168fc851f05a3d072de065ac1cb381963012be0256c04ab809530b29e0652c2ca3819430d27e064ec349b819330b25e164b40c95819290b24e1a4940c9181921070de0e1ac1c3383863010be0216c042b808530b09e1612c2c23858431107e2a0ec541b888330b05e0a0b42c15a60290b04e0a0942c11858210303e1a06c340b8181301ade0f5b806b683c6f078d60f19c1e3180c5f018b60315c062982b6f076dc0adac15b502b67076cc0ad8c15b100b5f016bc02d6c05ad00b57016ac02d4c05a902b4f0b69c0ad341d3783a6b074ce0e98c052f80a5d014b60295cb52a80a530b49e1692c2d2385a430547e0a8f4151d98a390546e2a8d4151982a31072de065ac1cb381963012be0256c04ab809530b29e0652c2ca3819430527e0a4f40c9d819390526e1a4d40c99819310d25e064ac349381923050de0a1b8143582867050c60e188042f8085b010ae0214c14258584a050920a11c142302843050820a0dc141b028350505e0a0ac1413828230303e0a06c140b8181307ad20f5846e370dc62078bc0f14805b700b6d076bc0ed483da507b461b4dc1a9882ca70294d0528a165086c370986a130cc361881c2f0385a070ac0e1481423028451107c260e84c1b088320305c1a0a83413018220b03c1607406b783d6e01ada0f1bc1e3703c6b078ce0f18c1e3100c5f018b60315c062983b6f076d60ed9c1db180b5f016ba02d6c05aba3355016a616d3c3da587b470b6860e9bc0d3583a67034c60297c052d80a57014a61693c0d2586a47034861a8fc0d1d86a37034660a5bc1cb582967072c60257c04ad8095a012ae0255804a98294f0b29c0a53414a3829450b28616508149f8f13b0526e184cc0c978692b0524e0648c1c378386e070d60e1a81c3383866070c60e188042f8085e010b602168042b80856010a6021481423828460508a420fcc41f0783b15074420dc541b0783321064060bc0c170682b0d0541a09c341301823030441607c2c0f0581d096d002d80053616a64 18 262143 7 127 11 2047 19 524287
def cc_46_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x970d7290a23f65c486d81de6f41f5cd75b6e59671d6c6ced73352d71e548cca4c8939a023d6c416c87f078e532197662ee805a078a3a11106e2004038aec577407ce40df340f3980f9d8003e 0x35bc36b586d6701ac6031bc363586c67018c7c917c7e2df04571f8a602dbc0db581b67016c606d7c0dad81b57036a606d3f79a701b4b0368e06d0c0da100a6f0d4d60a99c053182a5fda4b60a95f592982a4fd04979c9281523e62461f486068fc0d1f01a3d0346e0a8d40d1981a32012de025b834b58696a0d2ce1a59804b180962352be165787cad8e95a352af905587ca9859521f29f8c5387ca58c94a1f28f885187ca1df1420326e064d8149a8192f0325c064b404378486b0d0d40e19c343300863070be1216c1c2b848530709e1212c1c23848430307e060ec0c1b818330705e0a0ac1413848230703e0e074240d848190702e0e0542409848110d8d41b1982e2f05c52036ba06d683dab01b55014dc1a9a8353300a62054bc1e968152b02a520549c16928152302a420347c068e80d1b01a32132940a5180c9f0293903264064c40c96829290324a064843435068660705a120a41c128482101cfc1b9e8373b00e721fadc3f5b4363d06c760b8dc171b42e2f0fc590b8a43f14405bf06b7a056ec02dc815b702b6d056d81eda815b487b68056cc0ad9415b212b62056c374d8015af07b5a056ac16d4815a709b4a0568c22d080d3681a69034ca069840d2e81a5a0f4ac069547d2a02a3e0347a0a5b414b482965052c22652814a30193e0327a064b8149481922032421a1e8343b1286e070da0e1b0243483865250c41218424300383d050720a0d4241880d6f0bad61b59c06b180c6f0d8d61b19c063185c5f0f8b61f15c2e2980b6f036d606d9c05b181b5f036ba06d6c0dab81b55036a606d3c0da581b4703686029bc053706a6b0d4d41a99c353300a63014c40a95c152b02a550f49e229383d2587a4a0f48e269183d2187a420347e068f80d1d81a3a0346e068d80d1981a32012de0a5ac14b380963052be0a5740cad82957052aa0a54c14a78294b0528e0a50c0c9f8193b0326e064cc0c978192d052560a4a40c9381925032460648404378486b0d0d40e19c343300863070be1216c1c2b848530709e1212c1c23848430307e060ec0c1b818330705e0e0b42415848290704e0e0942411848210503e0a06c140b8281301ade1b5ac36b380d63018de1b1ac363506c670d8cc0318c4e2f89c5e138b62715c4e298fc52016de06dac0db380b63036be06d6c0dab81b530369e06d340da581b470368a06d0c053780a6e0d4d61a9a8353386a66014c6029884d2f85a5e134b61e9684d2b87a56134a616948152382a460548a068fc0d1f01a3b03474068dc0d1b01a3303464025bc14b582967012c60a57c14ad82957052a60a53c14a68194b0528e0a51414a18193f03276064dc0c998192f0325a0a4ac1494819270324a0648c0c908086f090d61a1a81c3386866010c60e17c242d83857090a60e13c2425848490708e1210c24208183f03076060dc0c198382f0705a120ac2414838270704a1208c24108281f050360a05c140980d6f0dad61b59c06b180c6f0d8d61b1a8363386c66018c62317c9e2f08c5b118ae2314c462900b6f036d606d9c05b181b5f036b606d680dab8fb56036a606d3c0da681b4b0368e06d140da180a6f014dc1a9ac353506a670d4cc0298c053108a5f0b4bc2296c3d2d08a570f4ac2294c2d2902a4f0549c0a9340d1f81a3e03476068e80d1b81a3603466068c804b78296b052ce0258c14af8295b052ae0a54c14a78294d052962252814a3829460528a0a5100ca18193f032760a4e40c9b8193303262064bc0c968292b112540a4a40c93819260324a064900c9181921010de121ac3435038670d0cc0218c1c2f8485b070ae1214c1c278484b090920e11c2421848410307e060ec0c1b818330705e0e0b42415848290704e0e0942411848210503e0a06c140b8281301ade1b5ac36b380d63018de171ac363380c63038be071780e2e80b6f0d6d61ad9c05b18eb5f0f6b61ed5c75a985b4f1f69a1ed2c3da38fb450b686029bc153586a6a054ce0a998053182a5f054bc0a96c152c82a57054a616948152885a500549e0a938152582a490548e0a90c2d2102a410547e0a8f8151d82a37054663e8c804b78296b052ce0258c14af8295e052b60a56414ab829531d2a40a54414a78294b0528e0a50c149f8293b1f2740a4dc149b029330325e064b80c968086f090d61a1a81c3386866010c60e17c242d83857090a60e13c242583847090860e0fc241d83837090660a0bc1c168282b0504e0a09414118281f050360a05c140980d6f0dad61b59c06b180c6f0d8d61b19c063189c5f1f8b62715c7e2980b6f056d60ad9c05b182b5f056b60ad5c15a982b4f0569c06d2c15a382b4311684029bc0d3581a67014c60697c0d2d81a5a034ae3e9580d2981a4f034960691c0d2181a3f0547c068f404b78696b0d2ce0258c9caf8995b2b2ae2654c14a3829460528a0a4fc149f1593d0325e064b80c9581927032460648804378486b0d0d40e19c343300863070be1216c1c2b848530709e1212c1c23848430507e0a0ec141b828330305e060ac0c13818230703e1206c1c0b8481301ade1b5ac36b380d63018de1b1ac363380c63278be3f16ee22b8fc53016de02db815b586b6a056ce0ad9805b180b62056be0ad7815addb35a056ae0ad5815a985b520569e0ad3815a5da34a0568e0ad1815a1d9342014de069ac0d3380a63034be0696c0d2d01a57b04ac0694c0d2781a4b0348e0690c0d1f82a3e0347a025bc14b582967012c60a57c14ad82957052a60a53c14a5d714a0528e0a51814a18193f0327c064f40c978192e032560a4a40c918192203242021bc24358686a070ce1a19804318385f090b60e15c24298384f090960e11c24218283f0707a0a0ec141c828370506a0a0cc24188182f030560609c0c118281f050360a05c140980c5f018b60315c062980b5f016b602d5c05a985b4f0369616d1c2da180a5f014b60295c052980a4f0b4961691c2d2186a3f0d476268dc0d198095f012b60255c04a98594f0b2961651c2ca19393f1f2763e4dcac998a92f132562649c549180857010ac0e15424278484b0908e1210c241f8483b0906e120cc24178482b0904e1208c240f8481b0902e1204c06b780d6b01ace0358c063780c6e018d6031a8063380c66018c6031882e2f85c5e0b8ba02dbc05b580b67016c616d6c2dad0ab590b6ae16d582da985b510b68e16d1855a280a6f014d60299c053185a5f0b4ba0696c2d2b86a55034a61693c2d2681a4b0b494069240d2405a470b48c1a916a92201a43034821a8fc0d1d86a3703466025bc04b580967012c61657c2cad859570b2a61653c14a68594b332921651c14a2859430b2822a4fc4c9d8993715266064bc349586927032460219c043303865090be1216c242b848530909e121342425848490908e121142421848410907e120ec241b848330305e120ac2413818230903e1206c240b848130f4b41e958452708a420d4741a8d804b70096a012cc0258814af0795a0f2ac0a5482ca70294a0528c165080c9f0693a0d26c064c83c970792d010cc0e194240e848190902a1204406b780d6b01ace0358c063780c6b018d40319c063300c630b8be17178562e87c57158aa1714c2e2900b6f016dc02dac05b500b67016cc02d8c05b107b57156ac2ad542da785b4e0b69a029bc053580a67014c61697c0d2d86a57034a61a93c0d2586a47034861a8fc351e81a3b034721a8dc351a81a3303462025bc04b580967012c61657c3cad879570b2a62253c54a58a947112861e4fc149e9093ba6272424dc149a8793321262064bc349586927032460219c043303865090be1216c242b848530909e1212c2423848430907e120f4241d848390906e120d42419848310305e120ac2413818230903e1206c240b84813014dc029883d2d07a5613494269180d1f01a32012dc025a804b300962052bc1e5683cab029520529c165282ca3029420327c1a4e8349b019320f25c1e4b40433038650905a12094240e848190902a12044062f80c5b018b40315c062b00c53016be02d6c05ab80b530f69e12d2c25a384b43014be0296c052d00a57014ac0294c2d2784a4b0948e1290c2d1f87a3b0146e168cc04af8095b012ae0254c34a78194b0d28e0650c2c9f8193b0d26e064cc34978192b0d24e0648c042f8085b010ae0214ccc279f84b3308e7e10c2c1f8783b0f06e160cc54178982b1304e2a08c0c0f8681b0d02e0604c06b780d6e01ad6035a806b380d6601ac603588063780c6b018ce0318c3e2f8ac5e218ba02dbc05b580b6a016ce02d9805b185b5f0b6bc16d742da785b4e0f6962ad242da185b4215682029bc053580a67014c61a97c352e81a5b034b21a95c352a81a53034a21693c352681a4b0d48e1a9140d2186a3f034761a8dc0d198096f012d60259c04b18a95f052ba1e56c54ac87957052aa2a54e88a88594f0f2961e51c2ca18a93f13276264dc54998192f0d2561a49c0c9180867010cc0e194242f8a85e090bb40170242d84859090ae12154242984852090a21214024278484b0908e1210c241f8483b0906e120cc0c178482b0904e0608c240f8481b0902e1204c06b780d6b01ace0358c063780c6b018ce0318c2e2f85c5d0b8b6171682e2b85c56158aa02dbc05b700b6b016d402d9c05b300b63016c416d7c2daf05b5d0b69e42d382da680a6f014d60299c053185a5f034b61695c0d2986a4f034961a91c0d2185a3f0b47a068ec0d1c85a370d46a068cc0d188096f012d60259c04b18595f0b2b61655c2ca98894f152962a51c44a18593f0527a164eccc9c859370526a164cc2c988192f0d2561a49c0c9180867010cc0e194242f8485b090ae1214c24278484b0908e1210c241f8483d09076120e4241b8483509066120c40c178482b0904e0608c240f8481b0902e1204c063500c660b8bc1714805b700b6a016cc02d882daf05b5a0b6ac16d4815a702b4d0d47a068e4351a81a310529a0a514149e829390526a0a4c40433038650907a120e4241a8483101ade035ac06b380d63018de031b8063580c6a018ce03198063180c62058be17178162e80b6f016d602d9c05b185b5f0b6b616d5c2da982b4f0569a0ad2e69a482b471568a0ad0c15a080a6f014d60299c053185a5f034b61695c0d2982a4f0549a0692c0d2482a470d48a0690c0d2086a3f034761a8dc0d198096f012d60259c04b18295b0b2b40a56414ab82956052a60a54414a3829460528a0a4fc149d8293705266064bc149582927032460219c043303865090be1216c242b848530509e0a1341425848490508e121141421828410907e120ec241b848330305e120ac2413818230503e0a06c140b8281301ade035ac06b380d63018de031ac063380c630b8be1f16c3e2b85c53016de02dac05b380b630b6be06d6c35ab81b530d69e06d2c35a381b43014de029ac053500a67014cc0298c152f85a5e054ba0a95c152a85a530b4a40a93ccd2582a4733486068fc351d82a3703466025bc04b70096b012d40259c04b300963012c40a55c14ab029552129e665383ca58a94a2128e2a5183ca1909420327e064f8349d8693a0d26e1a4d80c99819320b25e164b82c9680867010cc0e194242f8485b090ae1214c24278484b0908e1210c0c1f8483b0906e060cc24178282b0504e1208c240f8481d0903612064240b848150902612044062f87c5b018ae0314c2daf87b5b0f6ae16d4c85a790b4b2168e42d0c2d2f81a5b0d4ae0694c352781a4b0d48e0690c351f81a3b0d46e068cc14af8295b012ae0a54c14a78094b0128e0250c149f8293b0526e0a4cc0c978292b0524e0648c242f8485b090ae1214c1c278384e0709a0a12c142382845050860a108241f8483b0906e120cc0c178482b0904e0608c140f8281b0502e0a04c3e2d07c56016dc02da805b300b620b6bc1ed683dab05b520569c0ad340d2481a410d47a068e4351a81a310529a0a514149e829390526a0a4c40433038650907a120e4241a84831018be0316c062d03c59018ae03158062980c51016be02d6c05ab80b530f69e12d2c25a384b43014be0296c052b80a533349e6692ccd2399a430b47e1e8ec3d1b85a33012be0256c04ab809530d29e0652c34a3819430b27e064ec349b819330d25e064ac349381923010be0216c042d00857010ac0214c14278284b0508e0a10c141f8283b0106e0a0cc14178282b0504e0a08c0c0f8281b0502e0604c06b780d6e01ad6035a816b4ca56801ace0359806b180d6201ac203580063780c6b018ce0318c162f82c5e218ba02dbc05b580b67016c60ad7c55ae82b5b056b20ad5c15aa82b53926a216d3c3da587b470b686029bc053580a67014c60a97c352e81a5b034b20a95c152a81a53034a21693c0d2586a47034861a8fc0d1d86a3703466025bc04b58096a012ce0259804b18295f052bc0a57414a78294e052960a52414a185942052820a4fc149d8293705266064bc149582927032460219c043303865050be0a178242ec805c050b60a164142b82855050a60a1482428848500909e1212c2423848430907e120ec241b848330305e120ac2413818230503e0a06c140b82813018d4031982e2f05c52016dc02da805b300b62056bc16d682dab02b520b69c16d34351e81a390d46a068c4cca4889410527a424e4149a87931010cc0e1942426848450907a120e4241a84831018be0316c062b80c53016be02d6c05ab80b530b69e16d2c2da385b43014be0296c052b80a530549e0692c2d2385a431f47e3e8ec7d1b8fa33012be0256c04ab809530529e1652c14a3809430527e664ec149b8f9330325e3e4ac149386923010ae021581c2a8484f090961211c24218483f09076120dc24198482f090561209c24118481f050360a05c240980d6f01ad60359c06b180c6f018d60319c063185c5f0b8b61715c2e2980b6f016d602d9c05b185b5f036b616d5c0da986b4f036961ad1c0da180a6f014d60299c053182a5f054ba1696c2d2d02a570b4ac0a954152799a4b0548e6690c0d1f86a3b0546e068cc04b78096e012d6025a804b380966012c60258814af8295e052ba1653e30a70594b0b2941651c54a3059430b284064fc0c9f0593d03278164ec2c9d059370d26c164d6289a0193303264164bc84970592d010ce021981c328485f090b61215c24298484f090961211c24218183f09076120dc0c198482f050560a09c24118481f0903a1206c240c848170902a1204c240880d6f01ad60359c06b180c6f018d60319c06318ac5f118b62b15c462980b6f016dc02dac05b500b67016cc02d8c05b102b5f0b6bc0ad6c15ad02b57216ac0ad4c15a902b4f8469c0ad34053780a6b014ce0298c352f81a5b0d4ae0694c352781a4b0d48e0690c151f82a3d03476068e4151b86a3503466068c404b78096b012ce0258c14af8295b052ae0a54c14a58a94a052920a51c14a302943052820a4dc149b029350325e0a4ac149381923010ce021981c328485f090b61215c24298484f090961211c24218283f0507a0a0ec241c828370906a0a0cc14188182f090561209c0c118281f050360a05c140982a4d014940a91815228096e012d40259804b10595e0f2b41e5582ca90294e0529a064f8349d0693603264024b8049680866070ca12074240c8481509022035bc06b580d6701ac6031bc063580c67018c62717c562d89c57158a602dbc05b580b67016c61ad7c0dad86b57036a61ad3c0da586b4703686029bc053580a67014c60a97ccd2d82a57334a60a93c552702a4d0548e0a91455218aa420347e1a8ec351d02a370d46c068cc04b78096e012d6025a804b380966012c60258854af8595e132b62a56854ab90956132a61654814a3829460528a064fc0c9f0693b0d2741a4dc349b01933032642a4be10970a92d010ce021981c328485f090b61215c24298484f090961211c24218183f09076120dc0c198482f050560a09c24118481f0903a1206c240c848170902a1204c240880c5f018b60315c062980b5f016b602d5c05a989b4f1569626d1c55a180a5f014b60295c052993a4f1f4965691c7d2181a3f134761a8dc35198095f012b60255c04a98294f052960a51c14a18293f05276024dc14998292f032560a49c149180857010ac0e15424278484b0908e1210c241f8483b0906e120cc24178482b0904e1208c140f8281b0502e0a04c062f80c5b018ae0314c05af80b5b016b402d5c05ab00b532769e66d2ccda393b43014be0296c052b80a531349e2a92c4d238aa431347e128ec251b84a33012be0256c04ab809530d29e0652c34a3819430d27e064ec349b819330d25e064ac349381923010be0216c042b808530509e0a12c1423828430507e0a0ec141b828330505e0a0ac0413828230303e0a06c140b81813 19 524287 7 127 11 2047 19 524287
def cc_46_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5a1b5307c63d71605c48230e87c360b088aba6fab569a295a56e78cb222f0782139d4e774619aace69c1d80cd5f8157a8753b611d633b978e4142a7d470f20dfc834860c2200061 0x1394c079480f944079400e9380193001a400e94c059480f944059400193c0f93400d6f06d6b06d6700d6300c6f06c6b06c6700c630fc5f08c5b0fc5708c5300b6f00b6e06b6b06b6a06b6706b6600b6300b620fb5f05b5e0fb5b07b5a0fb5707b560fb5305b5202b4f02b4e01b4b01b4a01b4701b4601b4301b4200a6f01a6b01a6a01a6706a6600a6301a5f01a5b01a5a01a570fa5601a5301a4f08a4e01a4b01a4701a4301a4201a3f08a3e01a3d0096f0696b02967009630295f7e15b029577d1530294f0f94b0f94a029470f946019430193f0193d0f93b09939019370193501933019310192f0192b0f9290192701923019210086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430383f0383d0483b04839038370383504833048310182f0182d0182b0182703825018230381f0281b028170481308a5c09a5405a34009340992408a5c09a5401a4c0fa4408a3478164009340992408a600296c0296802964059601395c079540f9340792409a60782500296c0296802964059600595c079540386c0486000b7e0ab7a02b7600b7202b6e7b36a02b667a36202b5e02b5d02b5c02b5602b5502b5401b4e0fb4a02b4601b4200a7e09a7a0aa7600a7205a6e09a6a7926605a6202a5602a5502a5401a4e09a4a0fa4601a420097e0897a0a976009721396e0896a77166089620295e0295d0295c0194e0894a0f946019420a87a0a8760383d0283902835048310382d0482903825048210381d04819038150481100d6f0ad6b0ad6700d6300c6f08c6b09c6700c6309c5f08c5b09c5708c5300b6f01b6b06b6700b630fb5f01b5b0fb5701b5308b4f01b4b09b4701b4300a6f02a6b02a6700a6302a5f02a5b02a5702a5302a4f02a4e02a4d02a4702a4502a4308a4201a3f02a3b0fa3a02a3702a3601a330096f0096e0996b0996a099670a96600963009620995f0595e0995b0795a099570795609953059520294702946029450193f0193e0993b0993a099370c93601933019320292f0292e0892d0086f0486b0a86a038670a866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330282f0282b02827028230381f0381d0481b048190381703815048130481100d6f0ad6b0ad6700d6300c6f08c6b08c6700c6308c5f08c5b08c5708c5300b6f01b6b06b6700b630fb5f01b5b0fb5701b5308b4f01b4b08b4701b4300a6f09a6b09a6700a6309a5f09a5b09a5709a5302a4702a4602a4501a3f09a3b09a3701a330096f0896b08967009630895f0895b08957089530294f0294e0294d0193f0893b0893a089370f93601933029270292600925009240086f0486b0a86a038670a866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0482b03827048230381f0481b038170481300d6fae56ba756700d6300c6f08c6ba546700c63a345f08c5ba245708c5300b6f01b6b06b6700b630fb5f01b5b0fb5701b5308b4f01b4b0fb4701b4300a6fa126b02a6700a6302a5f9f25b02a579c25302a4f02a4d7624b7424a02a479a24602a4501a3f0fa3b02a3701a330096f0096e0896b9916a941679316600963009628f15f0595e0895b8d15a821577f15608953059520294f0294e0294d0193f0193e0893b5f13a0f9377c13601933019327612f7512e7412d0086f0486b3b06a0386702066008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0282b02827048230381f0381d0481b048190381703815048130481100d7e05d7a06d7600d7205d6e05d6d05c6a0fc6905c6605c6105c560fc5501b6d01b6501b5d01b5a01b5901b5805b5601b550fb5401b510fb4e01b4202a5d13a5902a5505a5109a4a09a4601a3e01a3d02a3501a320097e0697a06976009720596e0596a05966059620595e0595d0595c0595a0f9590f958059560f9551a9540595205951059500894e0994a099460894201936029350192e0192d0687a068760385d0485903855048510381d04819038150481101a3c0194c0f9440792c01928019240192000e7e06e7a06e7600e720fd6e0fd6d06c7a06c7605c6e05c6d05c5e0fc5905c520fc510fb6e01b6d0fb6c01b6901b6501b6201b6101b6001b5d01b550fb4e01b4202a6d12a6902a657126109a4a09a4601a3e01a3d02a3501a320097e0697a06976009721296e0f96d1a96c0796a0c96907968079660f965079640f9620f9610f9600595e0795a07956059520894e0994a099460894201936029350192e0192d0687a068761286e0386d0386c04869038651286204861048600381d04819038150481100d6f06d6b06d6700d6300c6f06c6b06c6700c630fc5f08c5b0fc5708c5300b6f06b6b06b6700b630fb5f08b5b0fb5708b5301b4f01b4e01b4d00a6f06a6b02a6700a6302a5f6e25b02a576c25302a4f0fa4b0fa4a02a470fa4608a4302a3f02a3d0fa3b0fa3a02a370fa3602a3508a330096f0096e0696b0696700963009620f95f0f95b0e95a0f957651560f9530894f0f94d0c94b0994a0f947099460f945089430293f0293d0c93b0993a0f9370c9360293502934089330192f0192e0192d0086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430383f0483b03837048330382f0282b02827048230381f0481b038170481307a6402a440894c1394401928019206e45e01c5206b7a02b7602b6e02b6d02b6505b626a35a02b5601b4e01b4d02b4501b4200a7e06a7a06a7600a7205a6e13a6d05a6c01a6a07a6612a6507a6405a621aa5e0ca5a1aa566125201a4602a4501a3e01a3d0097e0697a069760097202966029650f95e1295a139560f9520194e0194d0194c0194a01946129450f944019420293e0593d0592e0592d0592c0192a01929019280192601925019240192201921019200687a0687602839048310382d0482903825048210381d04819038150481102b641aa6402a440894c159440792c019246c45e01c5200b7e00b7202b6d05b6a02b6602b6502b646935a02b5601b4e01b4d02b4501b4200a7e06a7a06a7600a7205a6e05a6d05a6c05a6a05a661aa651aa6401a621aa5e0ca5a1aa566025201a4602a4501a3e01a3d0097e0597a06976009720296e0296d0f95e0595a15956059520194e0194d0194c0194a01946059450f944019420293e0593d0e92e0592d0792c0192a01929019280192601925019240192201921019200687a068760382d0482903825048210381d04819038150481101a34099540f94401934059241ab6412a6401a34099540f944019340f9240fc5e01c5200b7e06b7a02b7600b7202b6e6a36a02b666936202b5e02b5d02b5602b5502b540fb5201b4e01b4d01b4602b4502b4401b4200a7e06a7a06a7600a7205a6e0ea6a1aa6605a6208a5e0fa5d1aa5c01a5a09a560fa5509a5408a5201a4602a4501a3e01a3d0097e0697a06976009720596e1296a129660596202956029550194e0194d0194c0194a019460f9450f944019420293e0f93d0f92e0892d0892c0192a01929019280192601925019240192201921019200687a068760383d0283902835048310382d0482903825048210381d04819038150481100d6f06d6b06d6700d6300c6f06c6b06c6700c6309c5f0fc5b09c570fc5300b6f01b6b01b6700b6301b5f01b5b01b5701b5301b4f0fb4e01b4b01b4701b4301b4200a6f06a6b06a6700a630fa5f0fa5b0fa570fa530fa4f08a4e0fa4d01a4b09a470fa450fa4308a4201a3701a3602a350096f0696b06967009631595f0995b15957099530294702946029450193f0193e0193d0193b019370f93501933019320f92f0892d0192b0192a01927019260192501924019230086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430183f0183b01837018330382f0482b03827048230381f0481b038170481300d6f06d6b06d6700d6300c6f02c6b02c6700c6302c5f02c5b02c5702c5300b6f06b6b06b6700b6309b5f0fb5b09b570fb5302b4f02b4e0fb4d00a6f01a6b01a6700a6301a5f01a5b01a5701a5301a4f02a4e01a4b01a4901a4701a4301a4201a4101a4001a3f0fa3e01a3b01a3701a3301a320096f0696b06967009630f95f0f95b0f9570f9530294f0294e0f94d0f93f0893e0993b019370f933089320192701926029250086f0486b0686a0386706866008630385f0485b03857048530284f0284e0284b0284702843028420383f0483b03837048330182f0182b01827018230381f0481b038170481300d6e00d6207c5e07c5d09b5d07b550fa5d07a5501a3e01a3d0195901951079491a9410292d029250686a068660785e0785200d6f00d6e06d6b06d6a06d6706d6600d6300d6200c6f05c6b06c6700c6307c5f07c5e07c5d00b6f06b6b06b6700b6307b5f09b5d07b5b07b5907b5707b5507b5308b5105b4f07b4b07b4705b4300a6f01a6b01a6700a6301a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f01a4d01a4b01a4701a4501a4301a3f6523e01a3b01a3701a3301a320096f0696b02967009630295f0295d0195b01959019570195501953019510294f0794b0794901947059431a9410293f1a93b029370f9330192f0192d0192b0192702925019230086f0486b0686a0386706866008630385f0785e0385d0385c0485b048590385703855048530785204851048500384f0484b03847048430383f0483b03837048330182f0182b01827018230381f0281b028170481300d6f06d6b06d6700d6300c6f06c6b06c6700c6308c5f08c5b08c5708c5300b6f00b6e06b6b06b6a06b6706b6600b6300b6208b5f05b5e08b5b07b5a08b5707b5608b5305b5208b4f08b4e08b4d00a6f01a6b01a6700a6301a5f01a5b01a5701a5301a4f01a4d01a4b01a4701a4501a4301a3f01a3d01a3b01a3901a3701a3501a3301a310096f0696b02967009630295f1a95b029571a9530194f0894b0894a1a949029470894608943089410193f0193d0193b0193a019390193802937089360293501933019310192f0192b01927019230086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430383f0383d0483b04839038370383504833048310182f0182b01827018230381f0281b028170481300d6f06d6b06d6700d6300c6f00c6e06c6b06c6a06c6706c6600c6300c6209c5f05c5e09c5b07c5a09c5707c5609c5305c5200b6f06b6b06b6700b6309b5f09b5b09b5709b5309b4f09b4e09b4d00a6f01a6b01a6700a6301a5f01a5b01a5701a5301a4f09a4e01a4d02a4c01a4b01a4901a4701a4501a4301a4201a4101a3f09a3e01a3d01a3b01a3701a3501a3301a320096f0696b02967009630295f1a95b029571a9530294f0294d0194b01949019470194501943019410293f0993b0993901937099330f9310192f0192b01927019230086f0486b0686a0386706866008630385f0485b03857048530384f0384d0484b04849038470384504843048410383f0483b03837048330182f0182b01827018230381f0281b02817048130596c079640792c05928059240792001a4c0fa440596c079640592c07928079240592000d6f06d6b06d6700d6300c6f06c6b06c6700c6308c5f08c5b08c5708c5300b6f01b6b01b6700b6301b5f01b5b01b5701b5301b4f01b4b01b4701b4300a6f06a6b02a6700a6302a5f6125b02a576025302a4f08a4b08a4a02a4708a4601a4301a3f01a3b01a3701a330096f0096e0696b0696a069670696600963009620895f0595e0895b0795a089570795608953059520894f0894e0894d0193701936089350892f1592e0892d0086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430183f0183b01837018330382f0282b02827048230381f0381d0481b0481903817038150481304811 18 262143 7 127 11 2047 20 1048575
def cc_46_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8362a049277739bebe63f79605f574195d005661d56864d904fc743ee04f8863d220d4c031678965f248209083240048c8722a1088052141884021f8307c04169104a200ee740077 0xa700a97c079780a974089700096c149640595c109540506402a4d02a4501a3e01a320a96a0a9660595e059520994e1394d0292e0992d0a86a0a8660984e098420381d0381500b7e00b7202b6d05b6a02b6602b6502b5d7a35a02b5602b5501b4e01b4200a7e05a7a9e27600a7202a6e02a6d08a5e05a5d08a5c05a5a09a5605a559d25405a5201a4e05a4d01a4c05a4a0fa4605a450fa4401a4202a3e05a3d0097e1697a16976009720596e0596d0596c0596a059668616580164059620295e0295d0194e6014a7d146019420293e7a13d0592e0592d0592c0592a08929079280592688125811240592205921059201987a040760382d0482903825048210381d04819038150481100c5f0ac5b0ac5700c5300b5f0ab5b0ab5700b5313b4f1bb4b1bb4713b4300a5f08a5b08a5700a5308a4f08a4b08a4708a4302a3f02a3b02a3702a330095f0195b06957009530f94f0194b0f947019430f93f0193b0f937019330892f0192b08927019230085f0485b0a85a038570a856008530384f0484b03847048430383f0483b03837048330382f0482b03827048230181f0481b038170181300d6f0ad6b0ad6700d6300c6f02c6b02c6700c6302c5f02c5b02c5702c5300b6f08b6b08b6a08b6709b6600b6308b5f08b5b08b5708b5302b4f02b4e08b4d00a6f01a6b06a6700a630fa5f01a5b0fa5701a5302a4f02a4e01a4b02a4701a4302a4208a3f01a3b01a3908a3701a3301a310096f0896b08967009630895f0895b08957089530294f0294e0894d9b14c0293f0293e0293d0192f0892b0892a089270f926019230086f0486b0a86a038670a866008630385f0485b03857048530284f0284e0284b0284702843028420383f0483b03837048330182f0482b03827018230381f0481b038170481300d6f00d6b00d6700d6300c6f00c6b00c6700c6308c5f08c5b08c5708c5300b6f00b6b00b6700b6306b5f01b5b06b5701b5306b4f01b4b06b4701b4300a6f00a6b00a6700a6302a5f16a5b02a5716a5302a4f08a4b02a4700a4301a3f06a3b02a3701a330096700966089650895f0595e0895b0795a089570795608953059520894f0894e0894d0193f0193e0693b0693a069370693601933019320892f0a92e0892d0086f0086b0086a0086700866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0282b02827048230381f0381d0481b04819038170381504813048110096c0596800964009601695c0795405e709727008978089700096c0b95c8515402b5400a7c08a5c0097c009280092008e7e00e7d9857d05d790bd7505d7100d6d9656500c7d02c7900c7500c7108c6900c6106b7d01b7906b7501b7100b6d06b6500a7d09a7900a7500a719526900a6102a4d08a4a08a4602a450097e0097d0097c0096e0096a08969089680096200961009601695e0895a84156089520294e0294d0193e0693a06936019320a92e0892d0387d0487903875048710086d0086a0086603865188640381d04819038150481100d6f08d6e00d6d16c6f07c6d16c6b05c6916c6707c6516c6305c6100c5f00c5d00c5b00c5716c5500c5300b6f00b6d02b6b02b6900b6700b6500b6300b6100b5f00b5b08b5900b5700b5300b510ab4f08b4b0ab4708b4306a6f06a6d01a6b01a6906a6706a6501a6301a6100a5f00a5d00a5b00a5706a5500a5306a4f01a4b06a4701a4306a3f01a3b06a3701a330096f0096d0a96b09969009670096500963009610095f0095b149590095700953009510294f1694b02947169430293f0a93b02937009330192f0692b02927019230386f0386d0486b04869038670386504863048610085f0085d0085b0085a00857008560385503054008530384f0484b03847048430383f0483b03837048330182f0482b03827018230381f0281b0281704813079549227008978089700096c0b9640795402a7c0aa700097c0097807974009700096c1696405e7a9167600d7e05d7a9057600d7205d6e05d6d08c6905c6105c5d02c5908c5502c5105b6d0fb6505b5d01b590fb5501b5113a6905a6102a5d13a5902a5505a5102a4d08a4a08a4602a450097e0897a16976009720596a0896908968059660596205961059600595608955079540294e0294d0193e0893a0f936019321392e0892d1987a188760386d038650385d0485903855048510381d04819038150481107a5a02a5602a4e08a420fa3a02a360096e1096a10966009620295e0795a02956029520294e0294a02946059420193e0f93a0f936019320292e0792d1086a108660381d04819038150481100d6f05d6b07d6700d6300c6f08c6b08c6700c6305c5f07c5b07c5705c5300b6f01b6b06b6700b6305b5f01b5b07b5701b5308b4f01b4b08b4701b4300a6f10a6b02a6700a6302a5f07a5b02a5705a5302a4f08a4b02a4708a4301a3f0fa3b02a3701a330096f0096e0796b0796a079670b96600963009620795707956079550794f0894e0794d0193f0193e0793b0793a079370e93601933019320792f8e12e0792d0086f0486b1086a0386710866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0282b02827048230381f0381d0481b04819038170381504813048110097c169740595c0095800954009500385c048500596c08958059500096c00d708a27007978089700096c851640595c02a5c02a540993c0592c00a6c08a5c0596c059280792008a5c0fa440596c7813c079280592005d6000c6000d7c05d7800d7400d7016d6800d6007c7c05c7085464188640385c048500596c07958089500386c00e7e8c67a0be7600e728b57a8957608d6e08d6d05c6d02c6908c6502c6108c5908c510fb6d01b690eb6501b610fb5d0fb5502a6d09a6902a6588261872598625102a4d08a4a08a4602a450097e0897a84176009720596e0596d0596c0595e0795a08959079580595208951089500294e0294d0193e0893a0f936019327712e0892d3c07a188761886e0386d0386c04869038658306204861048600385d038550381d04819038150481100a6e00a6205a5a02a5609a4a02a4601a3e01a320096e0a96a0a966009620295e0595a02956029520294e0594a02946029420193e0f93a0f936019320292e0792d0a86a0a8660381d04819038150481100a6e00a6202a5d07a5a02a5602a557824a02a4601a3e01a320596a109660795e0595d0894e059420593d0593a0f936059350f9340292e0592d1086a108660785e078520381d0381500d6f00d6e07d6b0bd6a07d6707d6600d6300d6200c6f05c6b10c6a07c6707c6600c6307c5f07c5e07c5d00b6f08b6b10b6700b6305b5f05b5d02b5b02b5907b5705b5507b5302b5105b4f07b4b07b4907b4705b4308b4100a6f01a6b06a6700a6307a5f0ea5d01a5b01a5907a5707a5501a5301a5105a4f0fa4d01a4b07a4707a4501a4308a3f01a3b0fa3701a330096f1096b02967009630295f0295d0795b07959029570295507953811510294f0794b079490294705943801410293f7713b02937089330192f0f92b02927019230086f0486b1086a0386710866008630385f0785e0385d0385c0485b048590385703855048530785204851048500384f0384d0484b0384703845048430383f0483b03837048330182f0482b03827018230381f0281b0281704813 18 262143 7 127 11 2047 20 1048575
def cc_46_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3a2b1b67b9ba6d5a2ac7227873903be30a083d0df7307374d8f7d60869633e4abc5290341d11018b4060101803ce70f20339468c04a2f4189bc322e806d3d13af4284d09418004a 0x2a7cc0270bf17c0797807974089700096c169640595c0795400d6f13d6bbe56700d6300c6f08c6b08c6700c6308c5f08c5b08c5708c5300b6f01b6b06b6700b630fb5f01b5b0fb5701b5308b4f01b4b08b4701b4300a6f02a6b02a6700a6302a5f02a5b02a5702a5302a4f02a4d02a4b08a4a02a4702a4602a4501a3f02a3b02a3701a330096f0096e0896b0896a089671696600963009620895f0595e0895b0795a089570795608953059520294f0294e0294d0193f0193e0893b0893a089370f93601933019320292f0292e0892d0086f0486b4206a0386718866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330282f0282b02827028230381f0381d0481b048190381703815048130481100d6fe056bdd56700d6300c6f0ac6b09c6700c6309c5fdc45b09c57db45300b6f01b6b06b6700b63da35f01b5bd635701b5315b4f01b4b09b4701b4300a6fd526b02a6700a6302a5fd325b02a57ce25302a4fcd24e02a4d02a4702a45762437424201a3f6823b6723a02a375723601a330096f0096e0996b0d96a0a967cc1660096300962cb15f0595e0995bca15ac6157c415609953059520294702946029450193f0193e0993b0c93a15937c113601933019327612fbd12e7412d0086f0486b4106a038670c066008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0282b02827048230381f0381d0481b048190381703815048130481100d6e05d6900d6200d6100b6e00b6a00b6600b6202b5e00b5a00b5600b5207b4e09b4a09b4607b4206a3d01a3906a3501a310294e0a9420293d0293902935029310692a029260086a008660383d04839038350483105e7e00e7d00d7e00d7d00d6e05d6900d6200d6102c7e02c7d02c7c07c7a02c7907c7802c7602c7502c740bc7202c71bb47000c6e00c6a00c6600c6202c5e07c5a02c5605c5209b7d08b7909b7508b7102b4e0ab4d06a7d01a7906a7501a7102a4e06a4db224c01a4902a4502a4201a4101a400297d0297902975029710294e0294d0293e029390a932029310692a029260387d0487903875048710086a008660284e0384d0384c028490284502842048410484000d6f00d6b13d6900d6700d6300d6100c6f00c6d00c6b00c6709c6500c6309c5f0ac5b09c570ac5300b6700b6602b650ab5f05b5e0ab5b07b5a0ab5707b560ab5305b5200b4f00b4e09b4b09b4a00b4700b4600b4300b4200a6f00a6b00a6700a6306a5f01a5b06a5701a5306a4f01a4b06a4701a4306a3f06a3d01a3b01a3906a3706a3501a3301a310096f0096d0096b0096702965009630295f0295b02957029530294f0294b00947029430293f0293d0093b00939009370093500933009310192f0292b02927019230086f0086b0086a0086700866008630385f0485b03857048530384f0484b03847048430383f0a83e0383d0383c0483b048390383703835048330a83204831048300182f0482b03827018230281f0281b028170281300d6f00d6e05d6b07d6700d6300d6200c6f0ac6b09c6700c6305c5f09c5d07c5b07c5707c5505c5300b6f00b6e07b6b07b6a07b670bb6600b6300b6202b5702b5602b5505b4f05b4e07b4b07b4a07b4709b4607b4305b4200a6f01a6b06a6700a6305a5f01a5b07a5701a5312a4f01a4b09a4701a4307a3f07a3d01a3b01a3907a370ea3501a3301a310096f0296b02967009630295f0295d0295b0295702955029530294f0294b02947029430293f0293d0293b02939029370293502933029310192f0292b02927019230086f0486b1086a0386710866008630385f0485b03857048530384f0484b03847048430383f0383d0483b04839038370383504833048310182f0482b03827018230281f0281b028170281308c5d08c5500b6e0ab6a0ab6600b6202b5e07b5a02b5602b5202b4e02b4a02b4605b420fa3d01a390fa3501a310294e089420293d0293902935029310f92a029260a86a0a8660383d04839038350483100d7e0ad7a02d7600d7202d6e07d6a02d6605d6208c7a09c7605c6e08c6d08c6505c6202c5e08c5d00b7e08b7a0ab7600b7209b6608b6502b5e08b5db735c05b4e05b4d02a5e0fa5d0fa5c01a5902a5502a5201a5101a5008a3d01a390fa3501a310295e0295d0294e0294908942029410293d0293902935029310f92a029260a87a0a8760285e0385d0385c02859028550285204851048500384d038450383d04839038350483109c5d09c5500b6e06b6a06b6600b6202b5e01b5a01b5601b5207b4e09b4a09b4607b4201a6a06a6605a5e01a520fa4e01a4205a3e01a3d01a3901a3501a3201a3101a300294e029490f942029410293d0293902935029310192d0192a0192602925029240686a068660383d0483903835048310182d0382500e7e06e7a06e7600e7201d6e01d6d00c7e06c7a02c7600c7202c6e02c6d02c6c07c6a02c6907c6802c6602c6502c640ec6202c61b546002c5e07c5a02c5605c5209b6d08b6909b6508b6109b5d09b5502b4e0fb4d01a7a06a7605a6e01a6d05a5e01a5901a5201a5102a4e01a4d0fa4c01a4901a4501a4201a4101a400fa3e01a320296d0296902965029610294e0294d0293e029390f932029310192d0192a0192602925029240687a068760386d0486903865048610284e0384d0384c02849028450284204841048400182d0382500d6f06d6b06d6700d6300c6f06c6b06c6700c6309c5f0fc5b09c570fc5300b6f00b6e06b6b06b6a06b6706b6600b6300b620fb5f05b5e0fb5b07b5a0fb5707b560fb5305b5201b4f01b4e09b4b09b4a01b4701b4601b4301b4200a6f00a6e01a6b01a6a01a6706a6600a6300a6201a5f0fa5e01a5b01a5a01a570fa5601a5301a5201a4f0ca4e01a4b01a4a01a4709a4601a4301a4201a3702a3601a350096f0296b02967009630295f0295b02957029530294f0294b01947029430293f0293d0193b01939019370193501933019310192f0192d0192b02929019270292501923019210086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430383f0383d0483b04839038370383504833048310182f0182d0182b04829018270382501823018210281f0281b028170281305d6e00d6d00c6e00c6d00c5e05c5900c5200c5109b6d08b6909b6508b6115a6d0ba690ba650fa610296d0296902965029610386d0486903865048610085a0085600c5f13c5bb245700c5300b5f0ab5b09b5700b5309b4f0fb4b09b470fb4300a5f0fa5b15a5700a5313a4f0fa4b15a470fa4301a3f09a3b09a370ca330095f0295b02957009530294f0294b02947029430293f0293b02937029330292f0192b02927029230085f0485b4005a0385708056008530384f0484b03847048430383f0483b03837048330382f0482b03827048230281f0281b028170281300d6f13d6bba56700d6300c6f00c6e02c6bb946a02c6702c6600c6300c6202c5f02c5e02c5bb845a02c5702c5602c5305c5200b6f0ab6b09b6700b6309b5fb635b09b5713b5302b4f02b4e7534d00a6f01a6b06a6700a6313a5f01a5bb425701a5302a4f02a4eb324db124c01a4b01a4902a4702a4501a4302a4201a4101a4015a3f01a3b09a3701a330096f0296b02967009630295f0295b02957029530294f0294e0294d0293f0293e0293b02939029339a132029310192f0292b6612a0292702926019230086f0486b3e06a0386707066008630385f0485b03857048530284f0284e0384d0384c0284b028490284702845028430284204841048400383f0483b03837048330182f0482b03827018230281f0281b02817028130595c0385c0485000e7e00e7d05e7500e7200d7605d7500d6e00d6d05c5d08c5909c5505c5105b5d01b5906b5501b5113a7900a7102a5d13a5902a5505a5102a4d0aa4a0aa4602a450097e0097a00976009720596e0596d0596c0596a059668b16510964059620595e0595d0595c0595a089590895805956af155109540595205951059500294e0294d0193e0693a06936019320a92e0a92d0087a008760385d0485903855048510381d04819038150481102b5c08a5c09a540097c149740596c079640992c07928079240892005d6900d61ac24d09a4a09a46ab2450096d0096a00966971659215d0795a079568a155079540294e0294d0693a069360992d0792a0792609925079240086a00866048190481102a7c09a700797400d6d00d6900d6500d6100c6d05c6900c6500c6107b6d02b6907b6502b6106a6d01a6906a6501a610296d0996902965099610386d0486903865048610085a0085605e7e00e7d00d7e00d7d00d6e05d6900d6200d6109c7d08c7909c7508c7106b7d01b7906b7501b710ba7e02a7d02a7c0ba7902a750ba72ad271aa27002a4d0aa4a0aa4602a450b97ea917da817c0797a0897907978079760b975079740b97208971089700096e0096d0096c0096a009669616516964009620595e9115d0595c0795a079568915507954059520294e0294d0193e0693a06936019320a92e0a92d0387d0487903875048710086a008660381d0481903815048110796c0596816964079600595c0795408e7e00e7da657d05d7909d7505d7100c7e00c7d00c6e08c6900c6200c6108c5a09c5609b7e06b7d0fb7c01b7906b7506b7201b7101b7000b6d06b6501b4901b4102a7d09a7902a7500a7102a4d08a4a08a4602a4509a440997e0897d1797c0096e0096a00966009620595e0895a10956059520294e0294d0193e0693a06936019320992e0892d0387d0487903875048710086d0086a0086603865188640381d04819038150481100c6e0ac6a0ac6600c6202c5e05c5a05c5602c5208b5905b5105b4d02b4905b4502b4105a5d0fa550fa4d01a490fa4501a410294d0794902945059410893a089360a86a0a8660384d04849038450484100d7e05d7a0ad7600d7205d6e05d6d05c6a08c6905c6605c6105c5608c5505b6d0fb6505b5d05b5a01b5901b5805b560fb550fb5401b5101b4901b4102a5d13a5902a5505a5102a4d08a4a08a4602a450097e0897a0a976009720596e0596a05966059620595608955a41540294e0294d0193e0893a0f936019320992e0892d0a87a0a8760385d0485903855048510381d04819038150481100e7e0ae7a09e7600e7208d6e08d6d08c7a09c7605c6e05c6d05c5e08c5905c5208c510fb6d01b6909b6501b610fb5d0fb5502a6d09a6902a658826102a4d08a4a08a4602a450097e0897a0a976009720996e0896d1396c0595e0795a07956059520294e0294d0193e0893a0f936019320992e0892d0a87a0a8760986e0386d0386c04869038650986204861048600381d04819038150481113e7900e7100b7e00b7d02b7500b72a036a02b6602b5d0ab5a02b5602b5502b5401b4e01b4200a7602a7505a6e0ba6a17a6605a6208a5e17a5d08a5c09a5a09a5617a5517a5400a5201a4e06a4a06a4601a4200a3e00a3d0097e0097d0097c0097a009769517514974009720596e1096a10966059620295e0295d0194e0694a06946019420293e0a93d0a92e0992d0992c0092a00929009280092600925009240092200921009200087a008760382d0482903825048210381d0481903815048110ab5400a3414974079640593400924a037a02b7602b6e02b6d02b6505b6202b5d7b35a02b5602b5500a7e0ba7a13a7600a7202a6602a6508a5e13a5d08a5c09a5a09a5613a5513a5408a5201a4e0ea4a0fa4601a4202a3e05a3d0097e1697a16976009720596e1396d0596c0796a079668716507964059620295e0295d0194e6114a7e146019420293e7b13d0792e0992d0792c0592a05929059280592613925059240792208921079201987a0607602839048310382d0482903825048210381d048190381504811 18 262143 7 127 11 2047 20 1048575
def cc_46_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa907a844099ee64b398a90a22108742a0d2078f4dbdcc6ec15954c64e0d9007624397a1e54f3528d63c9b4d43c28b8ca084278149b851f6f0768e101b43d060e61c0171000080000 0xd6d00d6900d6500d6100c6d05c6900c6500c6102b6d07b6902b6507b6106a6d01a6906a6501a610296d0896902965089610a93e0a9320692a069260386d0486903865048610085a0085605e7e00e7d00d7e00d7d00d6e05d6900d6200d6109c7d08c7909c7508c7106b7d01b7906b7501b7102a7d0ba7902a75df2710aa4e02a4d02a450aa4206a3a06a360b97e0a97dde17c0797a0997907978079760a975079740a97209971099700096e0096a00966009620595e0795a079560595202946029450193e0693a0693601932be12e0a92d0387d0487903875048710086a008660381d04819038150481108d7a09d7605d6e08d6d08d6505d6200c7e08c7a0ac7600c7209c6608c6505c5e05c5d08b4d01b490fb4501b4108a5e02a5d02a5508a5202a4dc924902a4508a410fa3a0fa360097e0997a0a976009720596e0796a079660596202956029550894609945139440193e0993a0f936019320892e0892d0a87a0a8760384d0484903845048410381d04819038150481105d6d05d6a05d6608d6500c7e05c7a0ac7600c7205c6e05c6d08c5e05c5d01b5901b5105b4d01b490fb4501b4108a5e02a5d02a5508a5202a4d13a4902a4505a410fa3a0fa360097e0997a0a976009720596e0596a059660596202956029550594609945b71440193e0993a0f936019320892e0892d0a87a0a8760384d0484903845048410381d04819038150481100d7e05d7a06d7600d7201d6e01d6d05c6d09c6505c5d08c5909c5505c5101b6a01b6905b6601b6105b5601b5502a5d13a5902a5505a510fa4e02a4d02a450fa4201a3a01a360097e0697a06976009720596e0596a05966059620595e0595d0595c0595a099590995805956159551295405952059510595002946029450193e0193a01936019320f92e0f92d0687a068760385d0485903855048510381d04819038150481108c5d01c5502a4d02a4501a3a01a360795a0795608946159450193a019360892e0892d0686a0686601a4c0fa440fa3c0895c09954029440792c08928079240992000d6e06d6a06d6600d6201c5d05c5901c5501c5102b5d07b5902b5507b5109b4d09b4501a5d01a5901a5501a510295d0895902955089510f93e0f9320192a019260686a068660385d04859038550485100e7e06e7a06e7600e7201d6e01d6d0ec6e09c6d09c6c08c6909c650ec6208c61d946009c5d09c5501b7a06b7605b6e01b6d05b5e01b5901b5201b510fb4e01b4202a6d0ea6902a65d82610fa4e02a4d02a450fa4201a3d01a3a01a3602a350fa340097e0697a06976009720e96e1596dd716c0796a0996907968079660e965079640e96209961099600595e0795a079560595202946029450193e0193d0193c0193a019360f9350f934019320f92e0f92d0687a068760386d0486903865048610183d038350381d04819038150481113e7900e7100b7e00b7d02b7500b72d436a02b6602b5e02b5d02b550ab5206b4a02b4600a7e00a7d00a7c00a7a00a760aa7514a7400a7205a6e0aa6a10a6605a6202a5602a5501a4e06a4a06a4601a4202a3e0aa3d00976029750596e0b96a17966059620895e1795d1795c0095a099560a95509954089520194e0694a06946019420093e0093d0092e0092d0092c0892a14929089280092600925009240092200921009200087a008760382d0482903825048210381d04819038150481114b7407b6405a340093400924d437a02b7602b6e02b6d02b6505b6202b5e02b5d02b557b3526a34a02b4600a7e0da7a16a7600a7205a6e13a6d05a6c07a6a07a66c826507a6405a6202a5602a5501a4e0ca4ac324601a4202a3e7b23d0097e0b97a139760097202966029650895e1395d1395c0995a099561395509954089520194e0e94a0f946019420293e0593d0592e0592d0592c0892a07929079281392605925059240992207921079201987a0f0760383d028350382d0482903825048210381d04819038150481105d640485803854d217c0797810974099700d968009600e06402a4d02a450d96a169660595e0595208946139450292e0892d1986a188660381d0381505a5a02a5602a4e02a4d02a450fa420fa3a02a360096e0d96a16966009620595e0595a059560595202946029450f93e0793a0f9360f9320292e0f92d1986a1c8660381d04819038150481102b6d05b6a02b6602b6502b6402b5e02b5d02b557a3526934a02b4600a7e0da7a16a7600a7205a6e05a6d05a6c05a6a05a66c7265c526405a6202a5602a5501a4e0ca4ac224601a4202a3e7a23d0097e0597ad1176009720296e0296d0895e0595dd015c0595a099560595509954059520194e0594d0194c0594a0f94605945cf144019420293e0593d0992e0592d0792c0592a0592905928c9126059258e1240592205921059201987a0d0760382d0482903825048210381d04819038150481100d6f0ad6b0ad6700d6300c6f08c6b08c6700c6308c5f08c5b08c5708c5300b6f02b6b02b6700b6302b5f02b5b02b5702b5302b4f08b4e02b4d00a6f01a6b06a6700a630fa5f01a5b0fa5701a5308a4f01a4b08a4701a4302a3f02a3d01a3b02a370fa3501a330096f0996b09967009630995f0995b09957099530294702946029450293702936099359b1340192f0992b09927019230086f0486b0a86a038670a866008630385f0485b03857048530384f0484b03847048430283f0283b02837028330182f0482b03827018230381f0481b038170481300d6f09d6e00d6d0ac6f07c6d0ac6b05c690ac6707c650ac6305c6100c5f00c5b00c5700c5300b6f00b6d00b6b00b6902b6702b6500b6300b6100b5f00b5d00b5b00b5709b5500b5309b4f0ab4b09b470ab4306a6f06a6d01a6b01a6906a6706a6501a6301a6100a5f00a5b00a5700a5306a4f01a4b06a4701a4306a3f01a3b06a3701a330096f0096d0a96b08969009670096500963009610095f0095b149590095700953009510294f1694b02947169430293f0093b029370a9330192f0692b02927019230386f0386d0486b04869038670386504863048610085f0085b0085a0085700856008530384f0484b03847048430383f0483b03837048330182f0482b03827018230381f0281b028170481300d7e05d7a0ad7600d7205d6e05d6d05c6d09c6502c5d08c5902c5505c5105b5d01b590fb5501b5113a6905a6102a5d13a5902a5505a5109a4e02a4d02a4509a4215a3a13a360097e0997a0a976009720596a09969099680596605962059610596005956099550795402946029450193e0993a15936019321392e0992d0a87a0a8760385d0485903855048510381d04819038150481100d6f05d6b07d6700d6300c6f09c6b09c6700c6305c5f07c5b07c5705c5300b6f01b6b06b6700b6305b5f01b5b07b5701b5309b4f01b4b09b4701b4300a6f0aa6b02a6700a6302a5f07a5b02a5705a5302a4f09a4b02a4709a4301a3f12a3b02a3701a330096f0096e0796b0796a079670a96600963009620795707956079550794709946079450193f0193e0793b0793a079370c93601933019320792f8112e0792d0086f0486b0a86a038670a866008630385f0485b03857048530384f0484b03847048430183f0483b03837018330382f0282b02827048230381f0381d0481b0781a048190481803817078160381503814048130481102a5c02a540893c0592c05a6c0096c099540592c0792002b6405a6c099540792c0592000e7e0ae7a0ae7600e7209d6e09d6d02c6d08c6902c6505c6109c5d09c550fb6d01b690eb6501b6102a6d08a6902a65c9261c8259c725109a4e02a4d02a4509a4215a3a15a360097e0997a0a976009720596e0596d0596c0595e0795a099590795805952099510995002946029450193e0993a15936019327912e0992d0a87a0a8760386d0486903865048610381d04819038150481102a5d02a5512a3a02a360795e0595d0594a099460593d059350292e0592d1086a1086600d6f00d6e07d6b0bd6a07d6707d6600d6300d6200c6f05c6b07c6700c6307c5f07c5e07c5d00b6f0ab6b09b6700b6307b5f02b5d07b5b05b5902b5702b5505b5305b5105b4f09b4d07b4b07b4707b4505b4300a6f01a6b06a6700a6307a5f0ea5d01a5b01a5907a5707a5501a5301a5105a4f01a4b07a4701a4312a3f01a3b09a3701a330096f1096b02967009630295f0295d0795b079590295702955079538e1510294f0794b079490294705943c51410293f0993b02937791330192f1292b02927019230086f0486b1086a0386710866008630385f0385d0485b04859038570385504853048510384f0484b03847048430383f0483b03837048330182f0482b03827018230381f0281b02817048131394c079480f944079400e9380193002a640e94c059480f944059400193c0f93400d6f06d6b06d6700d6300c6f06c6b06c6700c6309c5f0fc5b09c570fc5300b6f00b6e06b6b06b6a06b6706b6600b6300b620fb5f05b5e0fb5b07b5a0fb5707b560fb5305b5201b4f01b4e01b4b01b4a02b4702b4601b4301b4200a6f00a6e01a6b01a6700a6300a6201a5f01a5b01a5a01a570fa5601a5301a4f01a4b01a4a01a4709a4601a4301a3f09a3e01a3d0096f0696b02967009630295fc315b02957c21530294f0194b029470f9430193f0193d0f93b08939019370193501933019310192f0192b0f9290192701923019210086f0486b0686a0386706866008630385f0485b03857048530384f0484b03847048430383f0383d0483b04839038370383504833048310182f0182b01827018230381f0281b02817048130795407924 18 262143 7 127 11 2047 20 1048575
def cc_46_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xee17b7ff1dec275748d4a275280d166b4501cd67f12c6b63d2a071997d6277d85c81f83e70fa58e6b6007180005dc49564254c1941a348309013f31dd08fef161bc24e700f080007 0x1ade00d6e006b580b5a401ace00d63006b100358401ac000c6f006358171a4018ce00c630063080b17c058bc10c5d005b7802dac016ce00b63015af80ad6c056ae02b5302da781ed2c0f68e05b43005378029ac014ce00a630152f80696c054ae01a5302d2780692c0d48e01a430351f8068ec0d46e01a33004b3802598052ca0295f014af05a5740b29e0594e03ca580251c0b286059420b49f8524ec2d26e1493300c9781a4ac0d24e01923004378021ac010d4008670043300218c050be0285e0142d80a15c050a60285201c2781212c0708e0484301c1f8120ec0706e0483300c178120ac0704e0182301c0f81206c0702e04813006b78035b805ad70e56a016b4c2d5a005ace02d66006b180358805ac200d60006378171ac0f8ce00c630162f80b179dc8ba00b6f851b5c1cd9c016c602b5f831ae80ad6c056b202b57015aa80ad4e0a6a205b4f03da581ed1c0b68600a6f00d3581a99c014c602a5f8212e80696c034b202a570152a80694c034a205a4f00d2581e91c034870223f00d1dbfc8dc034660096f014b5bf85a8052ce02966004b180a57c052bc0295d014a780a5380529602949014a1816508052820293f0149d80a4dc052660192f0149580a49c032460086f0243591c1a8070ce150660043180a17c050bc0385d01c2e00a16c050b2028570142a80a14c050a4048510242800e13c09096038470242180e0fc0907603837024198060bc090560382700c1180a07c05036028170140980ad900b4d807a6400ca603e5100f2580592803c92016480018fc06c7a0363b0031c80b8dc05c6a02e33017188038bc01c5d005bf002dc8036d405b6600dad006d64196ac01b51065a3006d14054da05a6a02d3300a9940549afc24901522980904d847201a31004bf0165e80d2ec00972014b700a5b4112bc0595a04cab0165481129c0594d044a60165280b292059480aca30165142b2880594202ca08165000327c0193d00c9e0064e80326c0593507c9a0064c82525c0592d0343d01a1d80709a0484901c228121040703a0481901c0a812044056d801a4c07d220165b00f2c80592c03c9401e4900b2400cb4e00da10169a80d4cc02a5e0152e8169281348c01a3d00d1d0068d80b46a0595d02cad016559f22aa0795402c968164a80b24c0992503c9201a1a80d0cc0482902410806930018dc06c6a03633003188058bc05c5a02e2b00b1480369a05b4900da2806d05ee49c01a4d00d248069140348401a4100d200328f8034640294d03ca480a5140f2820686a0343300e1340909203845024208035f80daf406d76006b90175b80bad405d6602eb1007178038ba0cb5e00dae832d380369201b4200da080a9b40b4d405a6601532832978054ba02a5c0652c80a954194a4fa2517c1280025f80b2f406976004b900a5b8052da0c95e02caebd85700b2b40595902cac0265580b2aa0995402ca90165440b2a00894e02ca50265180b2840193e00c9e8064f0032740193602c9a83e4d0032641292e02c9681a1e80d0ec0385d0242c80e154090a20381d0240c80e0540902200d6f02eb70035b4018de00c6d0163580b1a4018ce00c6500631803184018be00c5b02e2c80315c018a600c510b5b7826db42d6d608b690b5b3826d942d6c608b61005af802d74016b600b570b5aa802d4c0b69e05b4b02da3816d0c0d4de06a6d00d358069a40d4ce06a6500d31806984014be00a5b0052b80294c0b49e01a4b02d2380690c0d47e01a3b0351b8068cc012de0096d084b581e5a4012ce00965004b1802584012be0095b0a4ac80255c012a600951014a781652c0b2940294702ca300250c0527ed113b0149ba784cc0325e0692b0149380648c070de0386d024358121a4070ce0386502431812184010be0085d0042d802168010ae0085601c2a850150010a60384f0242580e11c090860383f0241d80e0dc090660182f0241580e09c030460381f0140d80a05c0902600d6f02eb581759c01ac600c6f046358231a8118ce16c660063181717c0b8bc05c5b02e2b81714c0b8a400b6f005b7022dac116d408b670b5b3002d8c016c405b5f015af016d6c0b6b405b5702dab00ad4c056a405b4f02da7016d34014de01a6b0353380298c0b4be01a5b02d2b80694c1149e01a4b0452380690c1147e08a3d00d1d8068e41146e0fa3500d198068c4012de1696b014b380258c052be0595b014ab81654c0529e0894b680a480a51c11286089410149f80a4f4112768e1390149b80a4d4112660793100c9783e4ac0524e01923004378121ac8c0d4038670c43300218c070be0485b01c2b81214c0709e0384d0242580e11c0708a0484301c1f80e0f4090760483901c1b80e0d4090660483100c178120ac0704e0182301c0f80a06c0502e04813006b78175ac0bace00d63006378031b8138d60ac6a04e33827198018c600c620162f80b1780b8b605c5a02e2b8171580b8a602c52005b7826dac156d409b6704db3002d8c0b6be05b5e02dad816d5c0b6a605b5202da7816d380b69a00a6f00d3581a99c014c605a5f00d2d81695c034a609a4f0652680692c0349209a4704d2280690c0348209a3f00d1d8268dc034660096f054b580a59c012c60295f02cad80a55c0b2a60294f014a682652c0f29202947014a282650d022820293f04c9d8264e40526e099334e8988064bc2b2560292700c918021bc090d60a86a01c3382a198010c60385f0242d80e15c090a60384f04c2700e134070980484b0242480e11c0708a0484304c21012104090800383f01c1e8120ec0706e03835024198060bc090560382700c1180e07c0503602817024098035bc0bad605d67006b18031bc0d8d606c670063181717c0b8b605c5702e29802dbc016dc06b6b035b501ad9c0d6cc00b63005b100ad7c056bc01b5b00dad006d5c036ac01b5300da903ed3c1169c0fb4b04da503ed1c1368c0fb43045a10029bc014dc01a6b00d3500699c0d4cc00a630053100697c0b4bc01a5b00d2d00695c0b4ac01a5300d2900693c1f49c01a4b00d2500691c1f48c01a4300d210068fc0b47c01a3d004b781a5ac052ce00963014af81656c052ae01953014a783e52c0528e0f94300c9f8064f41f2760793900c9b8064d4032660193100c978064b4032560f92900c9380a4940324601921004378121ac0d0d4038670343300218c070be0485b01c2b81214c0709e0484b01c2381210c0707e0383d0241d8120e40706e03835024198120c40305e0182d00c158120a40304e0382500c118060840703e0281b0140b81204c1f69c0fb4202d2d00a9580549c0fa4200d1e81e8e80346c01a35004b701a5a80d2cc00962014af006568032ac0195207ca703e5281f28c0f94200c9f0064f40525c0792d0343501a1980703a0481901c0a812044018be05c5b02e2b80314c016be0fb5b0b5ab802d4c0b69e05b4b02da3816d0c014be16a5b07d2b80294c0549e01a4b02d2381690c1f47e0fa3b07d1b83e8cc012be1695b014ab80254c0529e0594b014a381650c0527ecf13b0149b83e4cc0325e0f92b01493bc048c010be0485b2282d00e15c260ac0085301c2781212c0708e0484301c1f8120ec0706e0483301c178120ac0704e0482301c0f80a06c0502e04813006b78175ac0bace00d63006378431ac218ce00c6302e2f81716c0b8ae05c53005b7806dac0d6ce00b6302daf806d6c0b6ae01b53095a7806d2c2568e01b430053780a9ac214d402a670153300298c054be02a5e0152e80a95c054aa02a5302d2900a93c0549602a47015218068fc0547602a3700d198025bc012dc0796b03cb501e59c172cc00963004b100a55c052ac0295503ca78225380f2960794a03ca38265180f2860794200c9f8064f80f2760793a03c9b83a4d803266019320149780a4b80b25a0086f024358421a8070ce108660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980a0bc05056028270141180e07c0703a0481b0240c80e05c0702a04813024088035bc0bad605d67006b18031bc2d8d616c670063181717c0b8b605c5702e29802dbc036d606b67005b1816d7c036b605b5700da9becd3c03696f534700da18029bc2d4d602a670053180a97c054ba05a5b02d2d00a95c0b4ac02a5501527b3892c0548e9c24300d1f9ac8ec0546e01a33004b78025b80b2d60596a02cb3bd0598012c600962014af80a578052ba0594f798a701652c0b29405947790a301650c0b2840193f00c9f0164f4032780593b02c9d0164dde226c059357789a0064cc032640592f770970164b4010de0486b2203500e19c240cc0086301c2f81216c070ae0485301c2781212c0708e0484300c1f8120ec0706e0183301c1780a0ac0504e0482301c0f80e074090360481901c0b80e0540902604811006b68035a401aca00d610063680b1a4018ca00c6102e2c8031440f6da08b6903db2822d840d4da01a6903532806984052da02969014b280a584070da0486901c32812184010b40085602eb4803584016d400b66015ad01ed598069c02b4d0151e81a8d413294099460149b3ac4d4010d4008660241c80a0c40bcfc00e7d006bf0035f401adc05d69006b1003584138fa08c7904e3a8231c4176fc02b7d761be00ade8056f202b7803dbb00add40f6e802b72015b880adc0016dc00b6a005b3002d880b6bc02b5a03dab00ad497c69c02b4d0353e8069e40d4ea01a710151e8068e40d46a01a31014bf00a5f4052f802979014ba82e5c8052e2ea170054a500a5240528c029410149b00a4d4070fa0487901c3a8121c4010d4008660141e8120e40706a0283103db600ada02d6c802b6002dae01ed5001adc00d6a006b30035880f8ba05c5903e2a817144116d200b61005ae802d64016aa00b510053681a9940d4ba01a590352a806944012ba02959004aa8025441127402936004368021a8010cc038650c43200e174090b203855024288239f801cfae857d02ebc8275d40bae200c7e0063e8031b8118d200c6200630823168138ac09b7e015beb9cdf0016dc00b6a005b3002d880b6bc02b5a085ab00ad481169c02b4d04d3f01a9f41f4f801a790353a81a9c8034e201a700053681a9940d49a06a450151e8068e40d46a01a31004be80a5e4052ea02971044a500a5240528c029410149b00a4d4070fa0487901c3a8121c4010da0086a0043300e194310c80283d0241c80e0d40506200e7e0573d0279d801ce408d6e046b68231e8138ec05c6e02e36817178118b205c5204628802df8056f40ab76005b9026db8056daa436c02daf00ad680f6ac02b52045a700ad341f4da01a6904d328069841f4ba0fa550151e8068e41f46a01a31014b680a5a4052ca02961044a500a5240528c029410149b00a4d4150f40a87604c3700e1b4070d80486901c32826188090c20486001c2680e1140507a0483901c1a80a0c401ade02d6e006b685b1bc0f8da13c6b02e3485b19c0f8ca13c6302e3080317c018b613c590062b80314c018a200b6f005b6822dac116d200b67005b2802d8c016c200b5f005ad822d64016ae00b53005a882ad3c116960ab47045a181a9bc0d4da01a6b00d3481a99c0d4ca01a6300d3080297c014ba00a5b0052b81a954014a606a4f00d2581a91c0348606a3f00d1d81a8dc034660096f004b68025ac012d202967014b280258c012c20095f004ae80256c012ae02955004a980a53c0529602947014a18024fc0527602937014998064bc052560292700c9180e1bc070da0486b0243480e19c070ca048630243080217c010ba0085b0042d00215c010ac038550882a00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0503e0281b0140b80a04c01ade00d6e03eb582f5a80face07d66006b1803588018de05c6b03e3380318c058be02c5e0162e802dbc116d610b67005b1816d7c0b6ba07b5b03dac81ed5c0b6aa07b53045a8816d3c0f69607b4903da3816d0c1168200a6f00d3581a99c014c607a5f0752e80696c034b207a5703d2a80694c034a205a4f07d2680692c0f48e07a4500d218228fc034760fa3700d198025bc052d602967004b180a57c052ba0295b014ac80a55c052aa02953014a880a53c0529a0294b014a380a514052860293f0149d80a4dc052660192f0149580a49c032460086f024358421a8070ce108660043180e17c070ba0485b0242c80e15c070aa048530242880e13c09096038470242180e0fc0907603837024198060bc090560382700c1180a07c0503602817014098035bc0dad606d67006b18031bc018dc06c6b0363501b19c0d8cc00c630063103f17c0b8bc0fc5b03e2d03f15c0f8ac0fc5302e29002dbc0d6d606b67005b183ed7c116b60fb57045a9806d3c0369a08b4b045a4806d1c0368a01b4300da08029bc034d601a670053180697c034b601a5700d2980693c0549c01a4d00d1f8228f80347601a3700d198068c8012de0296b014b380258c052be0295b014ab80a54c0329e0194d00ca58065240528e0294500ca18065040327e0293b07c9d00a4dc0526c0293300c978064b403256019270149280648c010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484101c1f8120ec0706e0483300c178060ac0304e018230140f80a06c0502e02813006b784f5add2ace00d63006378231adcc8ce00c6309e2f82316dca8ae08c53005b7802db8056d602b6a015b3b90d98016c600b62015af816d78056b602b5a015abb8cd58056a602b52015a7af4d380569a00a6f00d3581a99c014c60fa5f00d2d83e95c034a608a4f00d2583e91c0348602a3f0151e8068ec0347202a377111a8068cc034620096f014b580a59c012c60295f014ad80a55c052a60294b668a500a5240528e02946014a180a5040526e029360149a8064bc052560292700c918021bc090d64306a01c33840198010c60385f0242d80e15c090a60384f0242580e11c090860283f0141e80a0ec090720283701c1a80a0cc050620182f0241580e09c030460281f0140d80a05c0502600e7e0073e8179d401ce400d7602eba8035b801ada05c5d0462c8271540b8a205b5d00dac81ad54036a213a790053880a974274b202a5502d2882a9380549a02a450552101a8e80d46c0097e004bd0025d8012e40596e02cb50165980b2c40595e02cae8165700b2b40995904cac016558152aa1095402ca90165440b2a002946014a28064f80d2740693600c9904e4b81525a0087a0043b00e174090b2038550242880e074090320381502408b008f0112b80995403c960224a00f24809920 18 262143 7 127 11 2047 21 2097151
def cc_46_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a74288b1c884078354f82f067e54a7de0779e40746586e36368c5761f6d5b26d541714d46d46b693e8833ab3d36e3d3303e2e64a2ba2c29624243531d46f1656f0f66f0d6200845206a1a0482200048 0xd7e006be8375d401ae407d6a03eb30031d81b8ea05c6e03e3501f1980b8c400c5e0062e81ad340369206b4500da08029e8014ec05a6e0153680a9940b4c402a4d8f92480a9142d4820097e004bd0025d8012e402966014b2822578132b409956044a90225382129a0894c054a501e5240f2900a946084a282a510112840794103ca00064f80d2740693600c990164b80b25a0087a0043b00e13409092038450242080e074090320381502408802968014ac05a4e0152680a9140b4840f96e084b50565981d2c40095e004ad002558012a402946014a28224f81327409936044990164b80b25a0085a0042b00e0740903203815024088168f00b2d80796403c960164a00b2480792006f3f0039f41bafc07d7d03ebe0175e40faea0dd7202eb88175c0018fc00c7d006370371a4018c400c6103e2d01f1581b6fc06b7d8e9be006de40d6ea06b7200db8806dc0016da06b650153e8369e4054eb1c271005350029980b4bc02a5d0152a8169481b2fc1097d09cbe0265e80f2f20797804cbb0365d4132e80d97203cb881e5c0012dc0096a004b3002588052ac02955044a70265281328c0894200c9f01a4e80d26c0193202c970164b4070fa0487901c3a8121c4010da0086a0043300e194460c80381d0240c80e0540902205a6c03d320164b00f2500592403c900031f80d8f406c76006390171b80f8d407c6602e31007178038ba00b7e005b9006da80f6cc01b5a00dac832d58036a20cb4600da281a9e80d4ec05a6e0153680a9940b4c402a4d8d12480a914c24826e23900d188025f80d2f406976004b900a598052ca0895e04cad026558112a40894e094a6822530252940794903ca40565182528a13944044a101e5040f2800193e00c9d01e4e41d2700193600c990064c4032600592e02c9681a1e80d0ec0384d0242480e114090820381d0240c80e0540902205a3c02cb601e5900f2580592802c9201e48001afc06d7a036bb0035c80badc07d6a03eb3017588038bc01c5d065af006d741969c01b4900da1006d040d4f406a7602d3700a9b4054ca05a620152e832964054ab18251004bf01a5e80d2ec00972014b300a594192bc1295d09cae0265680f2b20795804cab032554132a80c95203ca881e5401129c0994a04ca30225080327c0193a00c9b0064c80b25c0592d0343d01a1d8070ba0485901c2a8121440703a0481901c0a8120440bcf200e71005bf002df4016ec02b75015ba002dc8056dc02b6d015b300ad94056c805b62015af350d68056aca035200da701ad280568c01b420053f0029f4014f800a7a0053b0429d4274e800a720153300a994274bc0aa5a0552b0429480349c06a4a035230069080547c05a3d004bb00a5d40b2dc1396d02cb60025a80f2cc1096503cb20165882f2bc0d95a0bcab05a5480329c0694a034a30065080127c0093d004970024b4012580592a02c948164a00124c009250049200248801242009200043d0021d80707a028390141a8120c40705a0482901c128120840703a0481901c0a81204401ade00d6b02eb480359c01ac600d61006378031ac018ce00c6302e2f81f16c0f8ae05c53005b7802dac016ce00b6302daf806d6c0d6ae01b53035a7806d2c0d68e01b43005378029b8014da00a6b00533842994014c600a620152b80a958054aa10a4f03d2584291c0f48601a3f0351d81a8dc0346600967004b300a5940b2be0595e0b4ae80256c0f2ae1095502ca98165482d29e1494b0b4a385250c0327e0693b0349b8064cc0125e0092d02c958164a80124e0092600492802490012460086f004358021a8010ce008660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980e0bc09056038270241180e07c0903603817024098035bc05adc00d6d0063780b1ac058d202c6701631817184018be00c5b0062b80314c056de02b6b015b380ad8c016be00b5b005ab802d4c0b69e07b4b03da3816d0c054de01a6b0153380698c014be00a5b0052b80294c0b49e01a4b0352380690c0d47e01a3b0351b8068cc052de0296e084b680257c012bc0095b004ab80254c012a402947014a300a5142127e0793b0849b81e4cc0325e0692b0349380648c050de0286b0143380a18c010be0085b0042d00215c010ac0085301c2781212c0708e0484301c1f8120ec0706e0483300c178120ac0704e0182301c0f81206c0702e04813006b781f5b801ada00c6f006368031ac018d202c670163280318c018c200c5f0062e80316c018ae07c5500629842dbc136da10b6b045b4842d9c136ca10b63045b0802d7c016b600b57005a9816d3c0f69607b4702da181a9bc0d4da01a6b00d3481a99c0d4ca01a6300d3080297c014b600a570052981693c0349606a4700d2181a8fc0347606a3700d198025bc012da0596b02cb480259c012ca00963004b080257c012b613959004ab80254c012a20294f004a580a51c0b2860293f09c9d80a4dc272660192f0349580a49c032460386f01c368121ac090d20386701c3281218c090c20085f0042d802168010ae008560042980e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0503602817024098035bc0bad607d67006b18031bc118d608c670063181717c0f8b607c5a03e2b81f1580b8a600b6f005b7022dac116d408b670b5b3002d8c016c405b5f02daf00ad6c056b407b57015ab016d4c0b6a407b4f03da701ed34014de01a6b0353380298c0b4be01a5b03d2b80694c1149e01a4b0452380690c1147e08a3d00d1d8068e41146e0fa3500d198068c4012de1396b014b380258c052be0795b014ab81654c0529e0894b09ca480a51c11286089410149f80a4f411276059390149b80a4d40b2660593100c9783e4ac0524e01923004378121ac330d4038670c43300218c070be0485b01c2b81214c0709e0484b01c2381210c0707e0383d0241d8120e40706e03835024198120c40305e0482b01c1380608c0703e0281b0140b81204c01ade05d6b03eb380358c018de00c6e04e3582b1a8138ce09c66006318031880b8be05c5e03e2d80b168058ae02c5602e29817148016de09b6b04db3802d8c0b6be07b5b03dad01ed5c0f6ac05b5303da781ed380f69a00a6f00d3581a99c014c605a5f00d2d81e95c034a609a4f04d270329341949801a4b00d2482691c1348a01a4304d210069040348009a3f00d1d8268dc034660096f054b580a59c012c60295f03cad80a55c0b2a60294f014a681652c0b29202947014a282650c0b2820293f04c9d8264e40526e0993309c988064bc272560292700c918021bc090d60a86a01c3382a198010c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820383f0241d80e0dc090660182f0241580e09c030460381f0140d80a05c0902600d6f02eb581b59c01ac600c6f0363581b19c018c605c5f03e2d81f15c0b8a600b6f005b701adac0d6d406b67035b3002d8c016c401b5f00daf006d6c036b402b57015ab006d4c036a40fb4f045a703ed2c136940fb4704da303ed0c1168400a6f00d3580699c014c601a5f00d2d806968034ae07a5600d2980693c0349601a4700d218068fc0f47c01a3d004b781a5ac052ce00963014af80656c052ae05953014a783e52c0528e0f94300c9f8064f40b2760593900c9b8064d4032660193100c978064ac1f2520192700c91806484010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484301c1f80e0f4090760483901c1b80e0d4090660483100c178060ac0304e0182301c0f80a06c0502e04813006b78175ac0face00d6300637c791ae368ce00c6302e2f81f16c0f8ae05c53005b7806dac0d6ce00b6302daf806d6c0f6ae01b538c9a7806d2e2e68e01b4300537c589ae2a4d402a678a13300298c054be05a5e0152e80a95c054aa05a5302d2900a93da649602a474f9218068fcda47602a3700d198025bc012dc0796b05cb504259e262cc00963004b100a55c052ac0295509ca7c485380f296ca14a09ca3c445180f2868d14200c9f8064f80f2760e93a0949bc404d8032660193202c978164b80b25a0086f0243592c1a8070ce220660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980e0bc05056028270241180e07c0703a0481b0240c80e05c0702a04813024088035bc01ada00d6b02eb480359c0faca00d63006b080319c018cc02c650062f8031780f8b607c5a0062b803158018a600c52005b7802db4016d616b69005b385ad94016c600b6102daf81ed6c0f6ae05b53085a7826d342169608b49085a3826d142168608b41005378029b4014d601a690053381a994014c600a6102d2f80696c0d4ae01a530352781a9340349601a490352381a9140348601a410351f8068ec0d46e01a33004b78025b4012d602969004b380a594012c600961014af80a56c012ae02953014a780a5340129600949004a380251401286009410149f80a4ec0526e0293300c9780a4ac0524e01923004378021b4010d60086a024349281a0010ce0086601c32864190010c60086101c2f81216c070ae0485301c278421380709a0384c024258121240708e0384502421842108090820484001c1f8120ec0706e0483300c178120ac0704e018230140f80a06c0502e028130062f81f16c0f8ae05c5301daf80ed6c076ae03b5301da7812d380769a05a5f03d2d81e95c0b4a610a4f0b52684292c2148e10a450852180e8fc0747603a3701d1981657c032b60795700ca984253c032961094700ca180e4fc032760393700c9987a4bc032561e92700c9180a17c050b6028570142980a13c01096028470142180a0fc05076028370141980a0bc05056028270141180607c050360281700c0980317c0f8b607c5702e29816d7c0f6b607b5702da9842d3c2169610b47085a181697c034b607a5700d2984293c0349610a4700d218768fc034761da3700d1980a57c052b602957014a980a53c0129602947014a180a4fc0527602937014998064bc052560292700c9181217c090b6048570242980e13c0709c0384d0241f8120ec0906e0483300c178120b409056048270241280608c0503e0281b0140b80a04c018be07c5b03e2b81714c0b6be07b5b03dab816d4c2d69e10b4b085a385ad0c0b4be01a5b03d2b80694c2d49e01a4b0852380690e0647e01a3b8091b8068cc052be0295b014ab80a54c0529e0094b014a380a50c0527e0293b0149b80a4cc0325e0292b0149380648c070be0485b01c2b81214c0709f0d04e0242580e11c090870c04201c1f8120ec0706e0483300c178120ac0704e018230140f80a06c0502e028130073f0039e805cf216e780073b0039c801ce200e70016b70435b4018fc00c7d06e3a8031c8138da02c69016328231840f8b407c56005bb036dd4056dc0ab6d055b600ada8056d202b68015b300ad94056c802b62045b0822d800b6bc07b5a03dab016d480169c00b4d035368069a4054ca01a610351e8068e40d46a01a31004bd0025d8052dc0296d014af00a5640b2a4029510149e80a4e40526a029310043d0021d8050dc0386d01c3600a1a4050ca02862024308121800707a0483901c1a8120c4018dc00c6a0b634803198018c400c61006300171780f8b407c5602e29036da4016c207b5a03dab002d340569200b45005a08029b40d4ca06a4d00d2481a914034820096a004b300a578052b205952014a880a5340529202945014a08021b4010d40086601c328601900709a0484901c22812104058dc15c6a0163303f188018bc00c5a0162c85b160018ac00c52006288031400569c10b4d04d2680a9240548a08a41004ad0025580529c0294d0149f00a4e40b264029310042d0021580509c0384d01c2600a1240508a02842024208121001bcfc00e7d016bf00b5f405af809d7a016bc8275e005aec02d75016ba0375c805ae309570006b70035a805ad216d68006b300358801ac200d6003e3e8171e40f8ea05c710162f043174016fc00b7d005b7036da4016c400b6104dae80ad64056aa08b5103da501ed181b4fc06a7d8413e0069e40d4ea06a7200d388069c0014da06a650352e806964054aa01a51014be80a5e4052ea02971004b5002598052bc0295d014a700a5240b2840294101c3e8121e4070ea04871004368021a8010cc038650b03200a178070ba0385c0142c80a154050a404851024280035bc0bad607d67006b18031bc018dc09c6b04e3502719c158cc00c630063101717c0b8bc07c5b03e2d01f15c0f8ac05c5302e29002dbc136d609b67005b1816d7c0f6b607b5a03dab81ed580b6a602b47015a300ad14014de01a6b0353380298c0b4be01a5b03d2b80694c1349e09a4d00d258069241348e0ca4500d218069041347e01a3b00d1c8268dc0346601a31004b780a5ac052ce00963014af80a56c052ae02953014a780a5340529602949014a380a51405286029410149f80a4f405276029370149a80a4cc0325e0292b0149380648c010de0486b0543500e19c150cc0086301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484101c1f8120ec0706e0483300c178120ac0704e018230140f80a06c0502e02813006b78175ac0face00d63006378231ac118ce00c6302e2f81f16c0f8b407c5703e2b01714c016de00b6e045b5822da8116ce16b66005b1802d880b6be05b5e03dad81ed680f6ae07b5602da9816d480569e02b4e015a68029bc034d606a670053181697c034b607a5700d2982293c0349601a490452380690c0348208a3f0451e8068ec0347208a3707d1a8068cc034620096f014b580a59c012c60295f014ad80a55c052a60294f014a680a52c0528e02945014a180a4fc0527a0293b0149c80a4dc0526a02933014988064bc052560292700c918021bc090d64906a01c33862198010c60385f0242d80e15c090a60384f0242580e11c090860383f01c1e8120ec090720383701c1a8120cc090620182f0241580e09c030460281f0140d80a05c0502600d6f02eb581b59c01ac600c6f0063701b1ac0d8d406c670363300318c018c401c5f00e2f01f16c0f8b401c5700e2b00714c038a400b6f035b581ad9c016c605b5f03dad81ed5c0b6a60fb4f04da683ed2c116920fb4704da283ed0c1168200a6f00d3580699c014c601a5f00d2d806968034ae07a5600d2980691c0548c01a4500d1f83e8f80347601a3700d198068c8012de0296b014b380258c052be0295b00cab80a54c0529e0294d00ca58065240328e0194500ca18065040527e0293b0149b80a4cc0325e0192d00c9580649c0524a01923004378121ac0d0d4038670343300218c070be0485b01c2b81214c0709e0384d024258121240708e03845024218121040707e0483b01c1b8120cc0305e0182b00c1380608c0503e0281b0140b80a04c0b6dc07b6a03db3016d882d6bc10b5a085ab05ad480369c01b4d00d3501e998034b410a5600d250069241948c01a410651b0068d40527a029390149a80a4c405252019210f42f0761480707a0483901c1a8120c401cfc06e7a0173cc0d9e005cec00e72017388039c005adc12d6d04e3680b1a4058ca08c61005bf01ade80d6ec00b72015b7056db42b6d802b6a015b480ada0056cc02b65015b200ad88116c208b6002daf01ed680f6ac05b5200da7006d34014fc00a72015370069b41f4d801a6900d32806988034c201a6000d2d01e9580349401a49065230069041946c01a35034bd00a5d8052dc0296d014af00a5640b2a4029510149e80a4e40526a02931014948064840d0f4068760143700e1b4070d8028690143280a188090c20486001c1e8120e40706a0483102e3701f1a80f8cc05c620662f043168198ac16c5200da7006d341949c01a4d0651f0068e40346401a31014a680a5240528a029410f42f0761480709a0484901c22812104016dc06b6a035b3002d880b6bc07b5a03dab016d480569c01b4a00da3006d081949c01a4900d210069040347a01a3900d1a8068c40d2d402966014af0165480527a029390149a80a4c40d0d40686601c1e8120e40706a048310073f01b9e805cf3016780173b0039c805ce200e70016b704b5b4018fc06c7a0363b0031c8058dc09c6d04e3600b1a8058d202c680163300b194058c802c6206630c011800b8bc07c5a03e2b017148136da02b69015b2822d840369c01b4d00d368069a4034ca01a61065270069341947c01a3900d190068c40d2f402976014b700a5b4052bc0295902ca900a5440529a02949014a280a5040d0f4068760143700e1b4070d8028690143280a188090c20486001c268121240708a04841 20 1048575 8 255 11 2047 21 2097151
def cc_46_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9140321c1a267ac19677d1c2f9619e0e43be0772e9cd71d992f6aed7156fd69f9cd23f6a116d4024077918e5931a7482e5d24edbc81f78cc6f125e61bb20304e060800af240db0801b380006 0x92402d364fc990032980f9449f09e01e4b001ade06d6b036b380358c018de06c6b0363380318c138be0fc5b04e2b83f14c016de01b6b00db3802d8c036be01b5b00dab806d4c0369e0cb4e00da5806d1c0368601b420053781a9ac0d4d402a670353300298c054bf2225e8c12d80a95df44a6f82520152782692c1349402a4704d2300690c0347e01a3b00d1d0068dc0346c01a33004b78025b80d2d60696a034b381a598012c600962a30af81657a862b60795aa08ab81e55a7a2a605952014a780a538032960194a00ca3806518032860194200c9f8064f8032760193a00c9b8064d8032660193204c978264b81325a0086f0243581a1a8070ce068660043180e17c090b6038570242980e13c0909603847024218060fc030760183700c1980e0bc05056048290141381208c090420381f01c0e81206c090320381701c0a81204c0902200d6f036b581b59c01ac600c6f0063701b1ac0d8d406c670363300318c018c409c5f02e2f03316e8e8b409c570662b03314c0b8a400b6f035b581ad9c016c609b5f07dad826d5c1f6a601b4f00da7006d34014de01a6b00d3380298c034be01a5b00d2b80694c0349e0ca4e00d268068fc1947c01a3b00d1c8068cc0346401a31004b781a5ac0d2ce00963908afc5c56dfe2aef5153064a780a534132960c94904ca380a514192873c14107c9f8264ec1326e0f93300c978064ac0324e01923004378121ac0d0d4038670343300218c070be0485b01c2b81214c0709e0384d024258121240708e03845024218121040707e0483b01c1b8120cc0305e0182b00c1380608c0703e0481b01c0b81204c01ade00d6e006b68171bc0b8d605c6702e3181717c0b8b605c5702e29816dbc036d605b6700db1816d7c036b605b5700da981ad3c0369606b4700da180a9bc0b4d605a6a015338169980b4c602a5f0152e81696c0b4b402a5702d2b00a9540b4a602a4f09d2580a91c2748601a3f0351d80a8dc034660596f02cb68165ac0b2d40596702cb305a5940b2c60295f014ae81656c0b2b40595702cab00a554052a8059530b4a785252c2d28e1494300c9f81a4ec0d26e01933004978024b80125a0386f0243580e19c090c60385f0242d80e15c090a60384f0242580e11c090860183f0241d80e0dc030660382f0141580a09c090460381f0240d80e05c0902600a7c0a53a0024b00f25000924004900179e401ce200d7a006bb0175b815ada0ad6502eb10031f8018fa00c7c0063d0031d8218ea16c740063902b198158ca05c5e02e2e81ad340369206b4500da08029f8014fa02a750053901e9a80f4cc02a4d9c92480a9142148200976014ba8165b80f2d40796602cb1022578132b409956044a901e5382129a0794c084a505252429290109460b4a285e5100f2840b94103ca00064f80d2740693600c990024b80125a0087a0043b00e13409092038450242080e0740903203815024088028f0012f81497403c960024a001248009200073f0039e815cf216e780073b0039c801ce200e7002ebc8035c415adc10d6d0063d0031d80b8dc05c6d02e2f02b1640b8a40ac51035b6806da40d6ca01b61035ae81ad54014fc00a7d0153a8029c8054da0aa6901532cdc9840f4b407a56004bb00a5d4152dc1696d0bcb601e5a8152d20796803cb302a5940f2c80a9620a4b08525800b2bc0795a03cab0165481129c0994a04ca30225080327c0693a0349b0064c80125c0092d0043d0021d8150dc0386d01c360121a4070ca0a862024308121800703a0481901c0a81204401ade00d6e006b58035a80fad202d68006b380359801ac600d62006b08031bc018d600c6a02e3480319c018cc00c630063081f17c0f8bc07c5d005b7802dac016ce00b6303daf826d740f6b607b5903dab81ed540f6a608b5102da781ed2c0f68e05b43005378029ac014ce00a630352f81a974034b601a590352b81a954034a601a5102d2780692c0d48e01a430351f8068ec0d46e01a33004b78025ac012ce00963014af80a574012b600959004ab802554012a600951014a781e52c0f2920094702ca185a5040527e1793b0149b85e4cc0325e0692b0149380648c010de0086b0043500219c010cc0086301c2f81e178070ba0385c0242d812164070ae038550242981e148090a20485001c2781212c0708e0484301c1f8120ec0706e0483300c178120ac0704e0182301c0f80a06c0502e04813006b78035ac01ace00d63006378031ac018d400c670063300318c118be08c5b0462b82314c016de00b6e005b5802da8016ce00b66005b1802d88116be05b5e045ad81ed68116ae07b56045a9816d481169e08b4e045a68029bc014d600a670053181a97c034b606a5700d2981a93c0349606a4700d2181a8fc0d47a01a3b00d1c81a8dc0d46a01a3300d188025bc012d600967004b180a57c2f2b6029570b4a980253c1129617949014a382250c112820093f0049e8024ec01272029370149a8024cc012620192f0349580a49c032460086f004358021a8010ce008660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc090560382700c1180e07c0503602817024098035bc01ad600d67006b18031bc018dc00c6b0063500319c018cc00c630063102717c0b8bc09c5b03e2d02715c0f8ac09c5302e29002dbc016d600b6a005b3802d98016c609b5f04dad826d5c136a609b4f04da7026d34014de00a6b0053380298c0d4be01a5b0352b80694c0d49e06a4d00d258069240d48e06a4500d218069040d47e01a3b0351b8068cc012de0096b004b380258c052be1795b014ab85a54c0529e0294d004a58025240128e00945004a18025040527e0993b04c9c8024dc132661793100c9781a4ac0524e01923004378021ac010d4008670043300218c070be0485b01c2b81214c0709e0984e01c2680e130090960484901c2380e1140908609842024208121000707e0483b01c1b8120cc0305e0482b01c1380608c0703e0281b0140b81204c01ade00d6b9d2b480359c01ac600d61006378031ac018ce00c630b62fce116e6c8ae16c53005b7802dac016ce00b63035af806d6c0d6ae01b53035a7806d2c0d68e01b43005378029b8014da00a670153280298c014c402a5f8b12dc54968054aefe2560b52980a93daa49602a47509218068fc0d47602a3700d1980259c012cc029650b4af816578292b60b95a0b4abcd4558292a6059520bca7cd0538292960d94a0bca3ccc518292869914200c9f8064f80d2760693a0349b81a4d80326601932004978024b80125a0086f004358021a8010ce008660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980e0bc05056028270241180e07c0703a0481b0240c80e05c0702a04813024088035bc01adc00d6b006b500359c01acc00d63006b10031bc018d600c6a00633803198018c602c570162b00b154016de00b6b005b3802d8c0f6be07b5d03dad822d640f6ae09b5503da981ed440b69e07b4b03da481ed1c0b68613b41005378029ac014ce00a630352f81a974034b601a590352b81a954034a601a5102d2781a9340349606a470352280690c0d47e01a3b0351b8068cc012de0096b004b380258c012be0095d014ad80a564012ae00955004a98025440529e0294d004a580a51c0528a029430149f80a4ec0526e0293300c9780a4ac0524e01923004378021ac010d4008670043300218c070be0385d0242d812164070ae03855024298121440709e0484b0242480e11c090860484101c1f8120ec0706e0483300c178120ac0704e018230140f80a06c0502e02813006b78035b801ad600d6a006b380359801ac600d62006378031ac018ce00c6304e2f81f174138b605c5904e2b81f154138a605c51005b7802dac016d400b67005b3002d8c056ae02b56015aa826d3c1369609b4704da18029bc014d600a670053181a97c0d4ba01a5b00d2c81a95c0d4aa01a5300d2881a93c0349606a4700d2181a8fc0347606a3700d198025bc012d600967004b180257c012ba0295b014ac80255c012aa00953004a880a53c0529602947014a180a4fc0527a0093b0149b80a4d4052660192f0149580a49c032460086f004358021a8010ce008660043180e17c070ba0485b0242c80e15c070aa048530242880e13c09096038470242180e0fc0907603837024198060bc090560382700c1180a07c0503602817014098035bc01ad600d67006b18031bc018d600c6a00633803198018c608c5f0462d82315c118a600b6f005b7002dac016d400b67005b3002d8c016c408b5f02daf022d6c0f6b408b5703dab022d4c0b6a402b4f015a700ad34014de00a6b0053380298c0d4be01a5b0352b80694c0d49e01a4b0352380690c0d47e06a3d00d1d8068e40d46e06a3500d198068c4012de0096b004b380258c052be0295b014ab80a54c0529e0294d014a580a51c0528a009430049f8024f405276029390049b8024d4012660093100c9780a4ac0524e01923004378021ac010d4008670043300218c070be0485b01c2b81214c0709e0484b01c2381210c0707e0383d0241d8120e40706e03835024198120c40305e0482b01c1380608c0503e0281b0140b80a04c01adc00d6a006b30035880f8ba02c590162a80b144016d400b66015ae80ad64056aa05b510352e8069640d4aa01a51014b4802584012ba02959004aa8025440f2940294600435002198070ba0485901c2a81214405cfc00e7d016bf01f5f40faf802d79016ba80b5c80bae205d7004e3e80b1e4058ea08c71006350031980b8bc0ac5d0562a817148056fc10b7d971be00ade8056f202b78015bb00add4056e802b7203db881edc0016dc00b6a005b3002d88156ac0ab5502da7016d340d4fa01a790153a8069c40d47a01a390351a8068c4012fc0097d004b700a5a4012c40096103cad00a5580527a029390149a80a4c4070fa028790143a8121c4010d40086601c1e8120e40706a04831006370031a8018cc00c620162f01f168058ac02c52005b5002d98156b20ab5102da680ad240568a02b410352e81a9540d49a01a4903522806904012dc02969004b10025840f2b402956004a680a5240128a00941004350021980709a0484901c2281210405cfc00e7d016bf01f5f40faf802d7a016bc80b5e005aec02d75016ba00b5c815ae32c570006b70035a801acc00d6203e3e80b1e4058ea05c710562f043174136fa02b79015ba822dc4016d400b6602daf016d740b69c0ab4902da102ad040d4fa01a790153a8069c40d4ba01a590352a8069440d49a06a45004bf0025f4012dc02969004b1002584052ba02959014aa80a5440f2940294601c3e80a1e4050ea0487100435002198150bc0385d01c2e012164070aa0a8520242881214001ade02d6e006b680b1be628da02c6b0163480b19c058ca02c6302e3080317c018b600c570062980adbe606da02b6b015b480ad9c056ca02b63979b0802d7c016b600b57005a984ed3e5a6972b34709da180a9bc0d4da01a6b00d3480a99c054ca01a6300d3080297c014b600a570052981a93c0349606a4700d2181a8fc0347606a3700d198025bc012dc0096d004af802578012b602959004a9802548012a20294f014a5c505280528e02946014a180a4fc0527602937014998064bc052560292700c9180a1bc070da0286b0143480a19c050ca028630243080217c010b60085a0042b802158010a60384f0242580e11c090860383f0241d80e0dc090660182f0241580e09c030460281f0140d80a05c0502600d6f016b70035b4018de00c6d02e358171a4018ce00c6500631803184018be00c5b02e2c80315c018a600c510b5b7826db42d6d608b690b5b3826d942d6c608b61005af802d6c016ae00b5302da7816d2c0b68e05b430353781a9b4034d601a690353381a994034c601a610052f80296c014ae00a5302d2780692c0b48e01a430351f8068ec0d46e01a33004b78025b4012d600969014b380a594012c600961004af802574012b600957014aa80254c0129e0294b02ca500a51c0528c029430149f80a4ec0526e0293300c9780a4ac0524e0192301c3780e1b4090d60486901c3380e194090c6048610042f80216c010b4008570042b00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0503e0281b0140b80a04c01ade05d6b02eb380358c018de08c6b0463502319c2d8cc00c6302e2f8171780b8b605c5702e29817148016de00b6e045b5822da8116ce16b66005b1802d880b6be05b5e02dad816d680b6ae05b5602da9816d480569e02b4e015a68029bc034d606a670053181697c034b605a5700d2982293c0349608a4700d218228fc1147a01a3b00d1c8228dc1f46a01a3300d188025bc052d602967004b180a57c052b602957014a980a53c0529a0294b014a380a514052860293f0149e80a4ec05272029370149a80a4cc052620192f0149580a49c032460086f024359341a8070ce188660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc090560382700c1180a07c0503602817014098035bc01adc09d6b056b502759c13acc00d63006b10031bc0b8d605c670063181717c0b8ba05c5b02e2c81715c0b8aa05c5302e28802dbc136d60ab6a04db3826d98016c602b5f015af00ad740b69e05b4e02da5816d1c0b68605b42005378069ac0d4ce00a6304d2f832974034b601a5904d2b826954034a601a5102d2780692c0b48e01a4304d1f8068ec1346e01a33004b780a5ac052ce00963014af80a574052b602959014ab80a554052a602951014a780a52c0528e029430149f80a4f405276029370149a80a4cc0325e0292b0149380648c010de0486b0543500e19c150cc0086301c2f80e174090b60485901c2b80e154090a60485101c2781212c0708e0484301c1f8120ec0706e0483300c178120ac0704e018230140f80a06c0502e02813006b78035b80dad606d6a036b381b59801ac600d62006378171ac0b8ce00c6300e2f8071740b8b605c5900e2b807154038a601c51005b781adac0d6ce00b6307daf826d741f6b608b5907dab826d541f6a608b5102da7816d2c0b68e05b43005378069ac034d401a670353300298c034be02a5e00d2e80693c0b49c01a4b00d2380690c0348401a3f07d1f0068ec0346e01a3300d190025bc052d602967004b180657c032ba0195b00cac80a55c052aa0195300ca880653c0529602947014a180a4fc0527602937014998064bc0325a0192b00c9380a494032460086f0243581a1a8070ce068660043180e17c070ba0485b0242c80e15c070aa048530242880e13c09096038470242180e0fc0907603837024198060bc0305a0182b00c1380e094030460281f0140d80a05c0502600d7e016bd01b5d801ae405d6e016b680b174118b209c5501628802df80d6f406b76005b9016db80b6d405b6602db100ad78056ba02b5c015ad022d64116b002b560adaa856d50056a402b51015a8006d380369a00a7e005390069a80b4cc01a5d00d2d006964034b002a5600d2a83e950034a201a4a00d24832918034820ca3600d1a8165a8052d202966014b080a558052aa0293d0149c80a4d4052620292900c9081a1e80d0ec0285d0242c80e154050a20383d0241c80e0d40906200b6e035b501ad98016c405b5e02dad016d580b6a402b4e00da5006d18036840ca4e00d210068f40347201a3500d1880a4f405272029350149881a1a80d0cc0383d0241c80e0d40906202c6a03633017178058ba02b4d04da28069340348a0ca3e00d190165680b2ac02946918a281a1a80d0cc04849014208035f805af406d76006b90175b805ada00c7e0363d01b1d8018e405c6e02e350171980b8c402c5e0162e80b170058b40cc599222c00b158138aa09c540162900b144058a002b5d045ac826d54056a201b4e00da6806974034b201a5500d288329380349a0ca3e00d1c8068c8034620596a014b480a598052c202956014aa80a5380529a0294c014a480a5141928402941910a001a1e80d0ec0285d0242c80e154050a20384d0242480e1140908200d6f02eb581759c01ac600c6f0063700b1ac058d402c6794a3300318c018c402c5f02e2f00b174016de16b6b0b5b3802d8c0b6be05b5b02dab816d4c0569e02b4d015a5ca0d240568f27345015a180ad04014de01a6b0353380298c0b4be01a5b02d2b80694c0549e02a4d00d258069240548f2624500d218069064a47e01a3b9091b8068cc012de0296b014b380258c052b60595a014ac80a55c052ac02953014a880a51c0528c029450149f80a4ec0526e0293300c9780a4ac0524e01923004378121ac980d4038671203300218c070be0485b01c2b81214c0509e0284d014258121240508e038450142180a1040707e0483b01c1b8120cc0305e0482b01c1380608c0503e0281b0140b80a04c0b4d807a6402c9601e4a00b24807920 19 524287 7 127 11 2047 21 2097151
def cc_46_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd69db22efbadbeb6e99f3d26ba28c7d200e2729b5c6877042d8676537c54d014ee8d037140c00f718303b48a6d14fb4530110e7c0c6f02418088101e08058401600008a002000001 0x1ade05d6b02eb380358c018de06c6b0363501b19c0d8cc00c6302e2f8171780b8ba01c5b02e2b8231540b8a605c52005b7802db80d6d606b6a035b381ad98016c600b6200daf806d78036ba01b5c00dad806d680b6ae05b56045aa806d4c036a405b4f02da7016d34014de01a6b00d3380298c034be01a5b00d2d00695c0b4ac01a5300d278069340349601a4700d2280690c0347e01a3d00d1d8068e40346e01a3500d198068c4012de0696b034b380258c0b2be0595b02cab81654c1129e0894b044a382250c1127e0293d0449dd7c4e41126e02935044998224c40325e0192b00c9380648c010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484301c1f80e0f4090760483901c1b80e0d4090660483100c178060ac0304e0182301c0f81206c0702e04813006b78035b80dad606d6a036b381b59801ac600d62006378171ac0b8ce00c6302e2f817174038b601c5900e2b807154038a601c51005b781adac0d6d406b67035b3002d8c0b6be05b5e02dae816d3c0b69c05b4b00da3816d0c0b68400a6f00d3580699c014c601a5f00d2e80696c034b201a5700d2a80694c034a201a4f00d2580691c0348601a3f00d1e8068ec0346e01a3500d198025bc0d2d606967004b182657c052ba0995b04cac82655c052aa0995307ca881653c0b2960594702ca18264fc132760993704c998064bc032560192700c918021bc090d60686a01c3381a198010c60385f01c2e81216c090b20385701c2a81214c090a20384f0242580e11c090860383f0241d80e0dc090660182f00c1580609c030460381f0240d80e05c0902600d6f02eb581759c01ac600c6f0363581b19c018c605c5f02e2d81715c0b8a600b6f00db5806d9c016c601b5f00dad806d5c036a601b4f00da5806d1c0368600a6f0353581a9a8054ce06a660053180a97c0b4bc01a5b0152b81694c0b4a402a4f09d2580a91c1f48601a3f00d1d8068e80346e01a3600d198025bc012dc0696b034b501a59c0d2cc00963004b100657c032bc0195b00cad00a55c052ac0195300ca903e53c1129c1294b04ca504a51c1328c0f943044a10064fc0327c0193b00c9d0064dc0326c0193300c990164bc0b25c0592d004378121ac0d0d4038670343300218c070be0485b01c2b81214c0709e0484b01c2381210c0307e0183b00c1b8060cc0705e0282b0141381208c0703e0381d0240d8120640702e038150240981204401ade05d6b02eb380358c018de00c6e02e358171a80b8ce06c6600631803188038be01c5e00e2e802dbc0d6d606b67005b1816d7c0b6ba05b5b02dabd80d540b6a605b4f02da6816d2ebc69205b47ae9a2816d0c0b68200a6f00d3580699c014c601a5b00d2d006964034ae05a5600d298069440348e05a4600d228068fc0347601a3700d198025bc0d2d606967004b181657c0b2b60595702ca981653c0529a0594bae0a481651c0528a0594302ca083e4fdb42761393707c998064bc032560192700c918021bc090d60686a01c3381a198010c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820383f0241d80e0dc090660182f00c1580609c030460381f0240d80e05c0902600d6f02eb581b59c01ac600c6f0063701b1ac0d8d406c670363300318c018c405c5f02e2f00716c038b401c5700e2b00714c038a400b6f035b581ad9c016c601b5f03dad81ed680f6ae07b5602da981ed1c0f68c07b45005378069ac034ce00a6300d2f80696c034ae01a5300d278069340349601a4a00d2480691c1348c01a4502d2200690c0348201a3f04d1f0068f40347601a3700d1a8068cc034640096f034b581a59c012c60595f03cad81e55c0b2a60994f014a682652c1f29209947014a282650c132820993f04c9d8264e41326e0993307c988064bc032560192700c918021bc090d60686a01c3381a198010c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820383f0241d80e0dc090660182f00c1580609c030460381f0240d80e05c0902606a6a035330169780b4a408a4e045210068e80346c0096e034b501a598012c40595e03cad01e5580b2a40794e014a500a5180f2840193e00c9d0064d8032640892e0449681a1a80d0cc0382d01c1280e0740903203815024088035bc0bad606d67006b18031bc0d8d606c670063181717c118ba07c5b03e2d01f15c0f8ac08c5500e29802dbc016dc06b6b035b501ad9c0d6cc00b63005b1016d7c0b6bc08b5d00dad806d68036ae01b5600daa806d50036a601b5203da781ed380f69a00a6f00d3580699c014c601a5f00d2d80695c034a601a4f00d2680692c0348e01a4500d218068fc0347a01a3b00d1c8068dc0346a01a3300d188025bc0d2d606967004b181657c0f2b60795702ca982253c11296d9149044a382250c112820893f0149e8224eeb2272089370149a8224cc112620192f00c9580649c032460086f0243581a1a8070ce068660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc030560182700c1180e07c0903603817024098035bc0dad606d67006b18031bc0b8d605c670063181717c1d8bc05c5d005b781adac0d6ce00b6300daf81ed6c116b207b57075a9822d440b68e05b4603da28029bc034d601a6a00d3381a998014c601a5f02d2f0069740349e01a4b00d250069240349001a4702d2300690c0348201a3f07d1f0068ec0346e01a3300d190025bc0d2d606967004b183a57c0f2b607957074a981653c0b2960594702ca183e4fc132760993707c998064bc0325a0192b00c9383e494032460086f0243581a1a8070ce068660043180e17c090b6038570242980e13c09096038470242180e0fc0907603837024198060bc0305a0182b00c1380e094030460381f0240d80e05c0902600d6f036b581b59c01ac600c6f0363581b19c018c607c5f03e2f00716c038b201c5700e29807148038a201c50005b781adac0d6d406b67035b3002d8c0b6be05b5e02dae81ed3c0f69c07b4b03da4806d1c0f68607b42045a08029bc034d601a6a00d3381a998014c601a5f03d2f00696c034b201a5700d29806948034a201a4f02d270069340347e0fa3e00d1d8068dc0346601a32004b781a5ac0d2ce0096303caf81e56c0f2ae0795303ca781e52c0f28e0794307c9f8264ec1326e0f93300c978064b4032560192707c9280648c010de0486b0343500e19c0d0cc0086301c2f81e178090b6038570242981e1480709e0484b01c2381210c0707e0483b01c1b8120cc0305e0182d00c1580609c0704a0182301c0f81206c0702e0481307d2e0269501f4880194c02ca203e4f0112580fb5c00da800a9700f4a00fa40044ae0265201f2800f93401c2e01214001ade05d6b036b380358c018de06c6b0363380318c0b8be07c5b03e2b81714c016de01b6b00db3802d8c036be01b5b00dab806d4c0369f4d34e00da5806d1c0368601b420053781a9ac054ce00a630152f81e96c0f4b402a5703d2b00694c0549e0fa4e6c12580a91c1f4860fa4200d1f8068f40347601a3a00d1b8068d80546a01a33004b78025b80d2d60696a034b381a598012c600962014af80a578032b60195a00cab806558032a60195207ca782253aaa2960994aaa0a38265181f2860894200c9f8064f80327a0193b00c9d0064dc0326cf013502c9a0064cc032640792f03c9701e4b4010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484300c1f8060ec0306e0183301c1780a0ac0504e0482301c0f80e074090360481901c0b80e0540902604811006b78035b80dad606d6a036b381b59801ac600d62006378171ac0d8ce00c6300e2f807178038ba00b6f035b581ad9c016c60eb5fad1ae81ed6c1d6b207b57065aa83ad4eb06a205b4fab9a681ed2c0f68f5634502da18029bc034d601a6a00d3381a998014c601a5f02d2f0069740349e05a4e00d258069240348601a4200d208068fe9847c01a3b00d1b8068cc034640096f034b581a59c012c60e95f014ae81e56c1d2b207957014aa83a54ea62a20594f03ca581e51c0b2860f93f6b09dad04dc1f2660192f00c968064ac0324e5812500c918021bc090d60686a01c3381a198010c60385f01c2e81216c090b20385701c2a81214c090a20384f0242580e11c090860383f0241d80e0dc090660182f00c168060ac0304e0382500c1180e07c0903603817024098064f0014dc00a6203d2d01e9582b49415a4600d1f0068c8012dc0696a034b3002588052bc0795a03cab00a5481129c0594a02ca30225080327c0193d00c9e0064e80326d5113500c9901e4b80f25a0686a0343300e0740903203815024088035bc01adc06d6b036b501b59c0dacc00d63006b10031bc0b8d606c670063181f17c0f8bc07c5d005b781adac0d6ce00b6302daf816d74036b601b5900dab806d54036a601b5102da781ed2c0f69201b4702da1822d04014de01a6b00d3380298c034be01a5d00d2d806964034ae01a5500d298069440349e01a4d00d2580691c0348a01a4300d1f8068ec0346e01a33004b781a5ac0d2ce0096303caf80a5740f2b60795903cab80a5540f2a75015102ca781e52c0f28e059430449f8564ec2b26e0893300c978064ac0324e01923004378121ac0d0d4038670343300218c070be0785e01c2e80e170090b60485901c2b80e154090a607852024288121400709e0484b01c2381210c0707e0483b01c1b8120cc0305e0182b00c1380608c0703e0481b01c0b81204c0369c01b4d03d2d01e9581149c08a420451f00a8f40546a08a32004b7002588032b40195604ca50265181f27a0f93a07c9b5384d40f25c0792d0343501a19801ade00d6e036b581b59c01ac600d62006378171ac0d8ce00c6300e2f807178038ba00b6f035b581ad9c016c60eb5f075af026d740f6b607b5704daa822d4c1d6a405b4f07da681ed2c0f68e0fb4502da18029bc0d4d606a6a0353381a998014c60ea5f02d2f0329740b4b807a5b03d2b8269540b4a605a5202d278169381f49a07a4b03d2383a9140b48605a4200d1f8068f80347a0096f034b581a59c012c60e95f03cad83a5640f2ae0e953a68a881653c0f2960794702ca18224fc1f2760f937044998224bc0525a0f92b07c9380a494112460086f0243581a1a8070ce068660043180e17c090b6038570242980e13c09096038470242180e0fc09076038370241980e0bc0705a0482b01c1380e094090460381f0240d80e05c0902600d6f036b581b59c01ac600c6f0363581b19c018c615c5f0462d85715c118a600b6f00db5806d9c016c601b5f00dad806d5c036a601b4f00da5806d1c0368600a6f0353580a99c014c602a5f8d12d80a95df84a602a4f0452700692c0548e08a43045210068fc0347601a3a00d1b8068d8034660096f004b701a5ac0d2d406967034b300258c012c41595f02caf05656c0f2b41595703cab05654c0b2a40194f00ca700652c0329402947014a300650c032840193f00c9f0064ec032740193700c9b0064cc032640892f044970224b4010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484300c1f8060ec0306e0183301c1780a0ac0504e0482301c0f80e074090360481901c0b80e0540902604811006b781b5ac0dace00d630063781b1ac0d8ce00c630ae2f82316c2b8ae08c53005b7802db80d6d606b6a035b381ad98016c600b620adaf816d78116b60eb5a0adabd3cd58116a605b5200da7806d380369a00a6f005370069ac034ce00a630053100697c034b601a5a00d2bd30958034a601a4b00d250069240348e0ca4600d218069040346e0ca3600d1a8025bc0d2d606967004b1c9457e322b7021577d8a982253c2b29615947044a18224fc0527a1593ba589c8564dc0526a089332f8988064bc032566f12900c9380648c032420086f0243581a1a8070ce068660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc030560182700c1180e07c0903603817024098064f01969c01b4203d2d01e958012dc0696a034b3002588052bc0795a03cab00a5480b29c0994a04ca30165080327c0193d00c9e0064e80326d4913500c9901e4b80f25a0686a0343300e0740903203815024088035bc0bad606d67006b18031bc0d8d606c670063181717c138ba01c5b03e2b81f1540b8a600b6f005b701adac0d6d406b67035b3002d8c016c407b5703dab01ed540b69e05b4e00da5806d280368e01b4600da1806d08014de01a6b00d3380298c034be01a5d00d2d80695c034aa01a5300d278329380349601a4700d218069080347e01a3d00d1d8068e40346e01a3500d198068c4012de0696b034b380258c0b2be0795b03cab81654c1f29e0994b04ca383e50c0f27e0293d03c9dd204e40f26e0293503c9981e4c40325e0192b00c9380648c010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484301c1f80e0f4090760483901c1b80e0d4090660483100c178060ac0304e0182301c0f81206c0702e0481302d3000a9700b4a14516802cb001e552802a807954004925149b00f4c94413c02c965099e001ce002a6c04d303e49400b2d8079589f8a800e1b0090c14015c 18 262143 7 127 11 2047 21 2097151
def cc_46_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x91907155be1b1f401e978eeae676db1f6336da5fce2b6d195c232b6045650eac21156c3275714c84494c890ff3a0ea23b6ce68fbcbbec16427252ec3d3a472108a9f50e0e60f39c07ad8001e 0x4be0525a0012c000d6f02eb581f59c01ac600c6f04635e0119c018c605c5f03e2d81f15c0b8a600b6f00db581ad9c016c605b5f00dad81ed5c036a608b4f00da583ed1c0368600a6f9c93580a99c014c602a5f03d2d81e968054ae07a5602d2980a93c1149cc924b0152382290c1148401a3f07d1d83e8e80546e0fa3600d198025bc012dd7f16b0a4b55f859c2d2cc00963004b100a57c052bc0795b03cad01e55c0f2ac05953014a902253c0b29cc914b014a500a51c0528c0594302ca10064fc0327c0f93b07c9d03e4dc1f26c0193300c9901e4bc0f25c0792d004378121aca60d4038671983300218c070be0485b01c2b81214c0709e0484b01c2381210c0307e0483b01c1b8060cc0705e0282b0141381208c0703e0381d0240d8120640702e038150240981204411af410d7602eb70235b40faca05d620063f0431e8058ec00c720163701f1a8058cc05c620162f023168058ac05c52005bf01ede8216ec00b7203db301ed940b6bc05b5d015a701ed351c6980fa4d00d2480a9140348207a3d00d1c83e8d4034620796a014b300a578112a40294e014a680a4f80527a0293c0149c81e4c8052620793007c9500a498210f41087601c2680a1240508a0484101c1e8120e40706a04831006b78175ac0face00d63006378231af188d588467c3a3300318c0b8be05c5e08e2e81f15eee8aa05c5302e29002dbc016dc07b6b05db5042d9f0c6cc00b63005b101ed5f0a6ad7735502da7816d380b69a00a6f00d3581a99c014c605a5f00d2d81e95c034a608a4f00d2583e91c0348607a3f0751e8068ec034720fa37c211a8068cc034620096f9c0b5cb459c012c60595f03cad81e55c0b2a60894f6e0a5ad851c112860793f0149ee0c4eefa2737c1370149a81e4cd1a2620192f07c9583e49c032460086f024359481a8070ce320660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc090560382700c1180e07c0903603817024098035bc01ada00d6b006b381f59401ac600c670063301f194018be00c5e03e2d81f168018ae00c5600629803148016de00b6d005b5802d9c136ca00b6302daf81ed6c016ae05b5302da7816d340169600b49005a3802d140168600b41005378029ac034d200a67005318029840b4be01a5b0352b80694c0d49e06a4d00d258069240d48e06a4500d218069040d47e01a3b0351b8068cc012de0096b0b4b480259c012c60096102caf81e56c0f2ae05953054a780a534152960a949054a380a51415286149410549f8264ec1326e0a93300c9781a4ac0d24e01923004378021ac010d4008670043300218c070be0485b01c2b81214c0709e0a84e01c2680e130090960484901c2380e114090860a842024208121000707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade00d6e006b580359c01ac600d62006378031ac018ce00c6303e2f823178118ba00b67005b3026d94156be0ab5e055ae816d3c0b69c07b4b005a3816d0c0b68400a6f0053580299c014c606a5f00d2d81a95c034a605a4f0352680692c0d48e06a4500d2181a8fc0347606a3700d198025bc012d600967004b182a57c0f2b607957054a981653c0f2960794702ca18224fc152760a937044998064bc0d2560692700c918021bc010d60086a00433802198010c60385f0542f01216c070ae048530542900e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc13adc00d6d006378031b80b8d605c690063380318c018c400c610063000317c018bc00c5b04e2c80315c018a600c520062881edbc136dc05b6b02db4802d9c0b6c609b6202db0802d7c016b600b57005a981ed3c1369c10b4d035378269b8034d606a6700d3181a988014be00a5d0052d80295c0d4aa00a530352780692c0d48e01a4302d1f81a8f40347606a370351a8068cc132de0996b04cb382658c012be0095b004ab80254c1329e0794b03ca382650c0b27e0793b03c9b8164cc0325e0692b0349380648c070de0486b01c3381218c010be0085d0042d802168010ae0085601c2a8ac150010a60384f04c2701212c0708e0484304c2100e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc0fad607d67006b18031bc118d608c6a04633827198018c605c5f02e2f017174016de07b6b03db3802d8c0b6be00b5e005ae802d700b69e05b4e02da68029bc034d606a670053181e97c034b607a5700d2982293c0349608a4700d2181e8fc0f47a01a3b03d1b83e8d4034660096f054b582a59c012c60795f03cad81e55c0f2a60894f044a582251c112860793f03c9d81e4dc0f2660192f07c9583e49c032460086f0243582a1a8070ce0a8660043180e17c0f0bc0485b01c2b81214c0f0a40384f0242580e11c090860383f0241d80e0dc090660182f0241580e09c030460381f0240d80e05c0902600d6f006b701b5ac0dad406d67036b300358c01ac400c6f02e3581b19c018c607c5f03e2e80716c038b201c5700e2a80714c038a200b6f035b581ad9c016c605b5f02dae806d6c036b201b5700daa806d4c036a205b4f03da5806d1c0b68600a6f005370069ac034ce00a630053100695c0f4ac01a5500d2780692c0349401a4703d2300690c0347e01a3b00d1d0068dc1346c01a33004b781a5ac0d2ce0096307caf80a5741f2b61295907cab80a5541f2a60f95102ca781e52c0f28e0594307c9f8264ec1326e0f93300c978064ac1f2520192700c91806484010de0486b0343500e19c0d0cc0086301c2f80e174090b60485901c2b80e154090a60485101c2781212c0708e0484301c1f8120ec0706e0483300c178060ac0304e0182301c0f81206c0702e048130073f02b9e80fcec00e72006bf00b5e815aec00d7203eb700b5b502ad807c6e03e3680b1740b8b207c550162882ade8136ec05b6e02db680ad74116b205b55015a8816d380f69205b4204da084a9b4034d207a6500d3080a974034b20fa5500d2884a9340f48a0097e004b901e5a8052d207968014b300a594052c802961014ab00a5540f2940294604c9d00a4d80325c019220543d02a1d80f0dc0386db70360121a4070ca0786202430866180050ba0485901c2a80a14401cfc0ae7a03f3b0039c80fadc07d6d0563d0271d80b8dc05c6d02e2f01f1640b8a409c51095b6806da40f6ca01b61095ae81ed54014fc00a720153681e9a80f4d207a6803d3300a9940f4c807a5a03d2b0269281348c01a3e00d190025f8152f40a976004b900a5b8052da0296c014af01e5680f2ac05952014a70165280b28c0894200c9f03e4e81f26c0193203c9701e4b4150f40a87603c3700e1b6da0d80486901c3281e188090c36b06001c0e8120640702a048110053e0529d0152780092c0053e0029c0014c00097c0a4b4002580540c801a4c07d2204a4f00325801a4c00d200068c0032980f93800c980035bc0bad607d67006b18031bc158d609c670063181717c0f8b607c5702e29802dbc036d606b67005b1816d7c036b607b5700da9856d3c0369609b4700da18029bc014dd3726b0153380298c014c402a5f03d2d81e968054ae07a5602d2980a93c1349609a4a015238269191048601a3f00d1f1c48ec0546e01a3300d190025bc012dd7316b0a4b55c859c2d2cc00963004b100a57c052bc0795b03cad01e55c0f2ac05953014a900a53c0529c0594b02ca502651c0b28c88143014a10064fc0327d7113b07c9d5c04dc1f26c0193300c9901e4bc0f25c0792d004378121aca20d4038671483300218c070be0485b01c2b81214c0709e0484b01c2381210c0307e0483b01c1b8060cc0705e0282b0141381208c0703e0381d0240d8120640702e038150240981204407ad40ad660063700b1a8158cc00c6201e2f00b168078ac02c52015a6816d240f68a02b41015268229240b48a02a41014a68065241f28a0194100437002188070b4028560142300a1140f0740283604c1500a0980303c0181201eb502b598012dc0096201cad00e5580f2940794604c9d0264d80325c019220043702a1a8150cc008620142f00e168070ac038520142701e1280f08c058420141f0160e80b06c0883200c1703e0a81f04c0182203c0f01e07401ade00d6e03eb582b5a80face07d66006b1803588018de03c6b01e3500f19c158cc00c6301e2f813178078ba04c5c005b7816dac0f6ce00b6303daf81ed780f6ba03b4f01da580ed1c0768600a6f04d3582a9a8134ce09a660053181697c0b4bc05a5d01d2780e92c0748e03a4302d1f8168f80f47607a3902d198168c8134620096f00cb581a59c012c60795f094ae80656c032b20795703caa80654c032a20394f00ca580e51c032860593f0949e8064ec0f26e0793500c998264bc032560992700c918021bc150d60a8670043181e17edc0ba0785b03c2c81e15c0f0aa07853b682880e13c070960384701c218160fc0f0760783702c198260bc130560982704c1180607c250361281700c098029b8014c407a5a03d2b0269281348c01a3e00d190025b8152d40a966004b100a5780f2b40795602ca900a5380b29405946044a10064f81f2740f93600c9901e4b80f25a0486a054330120b40904a0381d0140c8120540902200d6f006b701f5ac15ad407d6703eb300358c01ac400c6f02e3581f19c018c607c5f03e2f01f174016de09b6b055b5026d9c136cc00b6302daf816d780b6ba05b4f02da701ed2c0f69205b4302da1026d04014de01a6b0353380298c0f4be12a5d00d2d8069640f4ae07a5500d298069440b49e12a4d00d2581e91c0f48a01a4304d1f8068ec1346e01a33004b782a5ac152ce0096303caf8665740f2b60795903cab81e5540f2a76b15102ca781e52c0f28e0594304c9f8264ec1326e0993300c9784a4ac2524e01923004378121ac090d4048670543300218c070be0385e01c2e80e1700709e0484b0242381210c0707e0483b0241b8120cc0305e0482b0241380608c0903e0481b0240b81204c01ade00d6e056b5de95a80face0bd66006b1803588018de05c6b03e3380318c0f8bf7745eb2a2e802dbc156d77936a04db3de0d98016c605b5f02daf016d740b69e05b4e03da5ddcd240b68605b42b41a08029bc034d606a670053184a97eec4ba01a5b00d2c81e95c194aa01a5300d2881693ec049a01a4b03d23d589140348615a3f00d1d8268dc034660096f9b0b5cac59c012c77515f014ae81e56d942b207957014aadd054ede2a20594f03ca581e51c0b286e513f04c9d8264dd442660192f3809597049c032460086f0243593c1a8070ce280660043180e17ed80bc0385d01c2e01216c090b20385701c2a81214ed40a4048510242800e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc13ad607d67006b18031bc118d608c670063181717c0b8bc05c5d005b7816dac0b6ce00b6302daf826d780b6ba11b5c02da781ed380b69a00a6f00d3581a99c014c609a5f00d2d81e95c034a608a4f00d2582291c0348605a3f02d1e8068ec0b46e0fa3500d198025bc152d60a967004b182657c0f2b60795704ca982253c1129608947044a18164fc0b2760593702c998064bc1f2560f92700c918021bc090d60a86a01c3382a198010c60385f04c2f01216c070ae0485304c2900e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098175a401ac200a6d00535002998054ca0096e004b68025a8012cc0596502cb20025880b2bc0095a004ab0025481129c0094a004a30025080327c0693a0349b0064c82725c1492d00435002198090520482101c0e86606809032048180b40b00e0540702804811006b78175b801ada00c6f006368171ac0b8d200c670063280318c018c200c5f0062d817164018ae00c5300628802dbc016da08b6b03db4802d9c016ca00b63005b0802d7c016b608b59005ab802d4c016a205b4f02da5816d280b68e05b46005a181a9bc0d4da01a6b00d3481a99c0d4ca01a6300d3080297c014ba00a5b0052b81a954014a605a4f00d2581691c0348606a3f00d1d81a8dc034661396f014b685a5ac292d213967014b285a58ece2c20095f004ae80256c012ae13955004a981653c0b2960594702ca18224fc152760a937044998064bc0d2560692700c9180e1bc070da0486b0243480e19c070ca048630243080217c010ba0085b0042d00215c010ac038551382a00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade05d6b02eb380358c018de08c6b0463502319c218cc00c6302e2f8171780b8ba05c5703e2a81714c0b8a400b6f005b701edac0f6d407b6705db3002d8c016c405b5702dab01ed540b69e05b4e02da68029bc034d606a670053181697c034b605a5700d2982293c0349608a4700d2181e8fc0f47a01a3b00d1c81e8dc1d46a01a3300d188025bc212d610967004b181657c0b2b60595702ca982253c1129608947044a181e4fc0527a0793b4709c81e4dc0526a0793303c988064bc1f2560f92700c918021bc090d61086a01c33842198010c60385f0242d80e15c090a60384f0242580e11c090860383f01c1e8120ec090720383701c1a8120cc090620182f0241580e09c030460381f0240d80e05c0902608b4e00da10068f40347401a360151a8025b80d2d406966004b1016578032b40195600ca9022538032940194600ca10064f80327a0193a00c9b0164d40b2680193207c9703e4b40d0d40686601c0e8120640702a04811006b78175ac0bace00d630063781b1ac0d8ce00c6302e2f8171740b8b605c5707e2a80714c016de00b6e035b581ada80d6ce06b66005b1802d880b6be05b5e00dad806d68036ae01b5600da9806d481169e07b4e00da5806d280368e01b4600da1806d08014de01a6b00d3500699c0d4cc00a6300d2f816978034b601a5700d298069480349e08a4e00d2580691c0348601a4200d1f8168f80347a0096f034b581a59c012c60595f02cad81655c0b2a60894f07ca583e51c112860f93f0149e83e4ec1f2720f9370149a83e4cec82620192f00c968064ac0324e0f92500c918021bc090d60686a01c3381a198010c60385f0242d80e15c090a60384f0242580e11c090860383f01c1e8120ec090720383701c1a8120cc090620182f00c168060ac0304e0382500c1180e07c0903603817024098035bc0bad605d67006b18031bc118d616c670063181717c0b8b605c5702e29802dbc036d606b67005b1816d7c036b605b5700da9822d3c036960fb4700da18029bc274d616a6a0153384e998014c602a5f02d2f01696c054ae05a5302d2900a93c1149c13a4b0152382290c1148401a3f07d1d83e8e80546e0fa3600d198025bc012dc1396b0a4b504e59c272cc00963004b101657c0b2bc0595b014ad00a55c052ac0595302ca902253c1129c1394b014a500a51c0528c0894303ca10064fc0327c0f93b07c9d03e4dc1f26c0193300c990164bc0b25c0592d004378121ac330d4038671303300218c070be0485b01c2b81214c0709e0484b01c2381210c0307e0483b01c1b8060cc0705e0382d0141580a09c0704a0482301c0f80e074090360481901c0b80e0540902604811006b78175ac0bace00d63006378231ac2d8ce00c6302e2f8171740b8b605c5a02e2b81715ad08aa00b6f005b7016dac0b6d405b67b31b3002d8c016c405b5f02daf016d740b69f6534e02da68029bc034d606a670053181697c034b605a5700d2982293c034960fa4700d218168fc0b47a01a3b00d1c8168dec646a01a3300d188025bc2d2d613967004b181657c0b2b60595702ca982253db629613947044a18164fc0527a0593bb109c8164dc0526a0593302c988064bc1f2560f92700c918021bc090d64e06a01c33894198010c60385f0242d80e15c090a60384f0242580e11c090860383f01c1e8120ec090720383701c1a8120cc090620182f0241580e09c030460381f0240d80e05c0902600d6f036b581b59c01ac600c6f02e3581719c018c605c5f0962f017174016de06b6b035b501ad9c0d6cc00b6302daf816d780b6ba05b4f02da5822d240368e05b4302da08029bc034d601a670053180697c034b601a5900d2b80694c034a201a4702d230069140347e01a3b00d1b8068cc012de0696b034b380258c252be0795b03cab84a54c0b29e0594b02ca381650c1f27e0993b04c9b83e4cc0325e0192b00c9380648c010de0486b0343500e19c0d0cc0086301c2f84a178090b6038570242984a1480709e0484b01c2381210c0707e0483b01c1b8120cc0305e0182b00c1380608c0703e0481b01c0b81204c0b4b405a56045270229080347401a36004b701a5a80d2cc0096202caf0165680b2ac0595202ca700a5280528c0594200c9f0064e80326c01932044970224b40d0d40686601c0e8120640702a04811 19 524287 7 127 11 2047 21 2097151
def cc_46_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8be03164320f7abeb67763e6de9bda2f4b0d715dc7cbb01173852aef14ebe48f9bcfffe9e0be350e25c7b4a0b094100259524a41c81270d35e132e8187bc153780b3e015020240c018600006 0x2490114b9a0254004be0165d00b2d80096400ca667c5133c2780992c0240c00e05001ade00d6b02eb480359c01ac600d61006378031ac018ce00c6302e2f81f16c0f8ae05c53005b7802dac016ce00b6302daf806d6c0d6ae01b53035a7806d2c0d68e01b43005378029ac014d400a670053300298c054be07a5b03d2d00a95c0f4ac00a5301527ba8939be49602a4756921aa89080347e06a3b0351d00a8dc0d46c01a33004b78025b8012d60096a004b3802598012c600962014af80a578012b60095a004ab802558012a600952d38a782253b482960994ad10a382651b3a2860894200c9f8064f80d2760693a0349b81a4d8032660193203c9781e4b80f25a0086f004358021a8010ce008660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980e0bc05056048290141381208c090420381f01c0e81206c090320381701c0a81204c0902200d6f02eb70035b4018de00c6e0063680317c018bc00c5b02e2c80314c018a400c5105db7ea8db40f6d60bb6903db382ed94176c7a8361005af802d6c016ae00b5302da781ed2c0f68e05b430353781a9b4034d601a690353381a994034c601a610052f80296c014ae00a5302d2780692c0d48e01a430351f8068ec0d46e01a3305cb780a5b40f2d60b96903cb380a594172c79c161004af80256c012ae0095302ca781e52c0f28e059437489fb744ed7426ea713300c9781a4ac0d24e0192301c3780e1b4090d60486901c3380e194090c6048610042f80216c010b4008570042b00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade00d6e006b58035a801ace00d66006b1803588018de00c6b0063500319c018cc00c6303e2f81f1780f8ba00b6f005b5802d9c016c605b5f02dae802d6c016b200b57005aa802d4c016a205b4f03da581ed240168e05b43045a08029bc014d600a670053181a97c0d4ba01a5b00d2c81a95c0d4aa01a5300d2881693c0d49a01a4b0352381a9140348606a3f00d1d81a8dc034660096f004b580259c012c60795f014ae81e56c0f2b207957014aa81e54c2d2a20594f03ca581e51c0b2860893f0549d82a4dc112660192f0349581a49c032460086f004358021a8010ce008660043180e17c0f0bc0385d01c2e01216c090b20385701c2a81214c0f0a4048510242800e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc01ad600d67006b18031bc018d600c670063182b17c118b60ac5704629802dbc016d600b67005b181ad7c036b606b5700da981ad3c0369606b4700da18029bc014d600a6a00533802998014c602a5f8f92d80a95c2d4a602a4f0452700292c0548e08a43045210068fc0d47606a3a0151b81a8d8034660096f004b70025ac012d400967004b300258c012c40a95f02caf02a56c0f2b40a95703cab02a54c0b2a40094f004a700252c0129402947014a300250c012840193f00c9f01a4ec0d274069370349b0064cc032640892f044970224b4010de0086b0043500219c010cc0086301c2f81216c070ae0485301c2781212c0708e0484300c1f8120ec0706e0183301c1780a0ac0504e0482301c0f80e074090360481901c0b80e0540902604811006b78035ac01ace00d63006378031b8018da00c6706e3280318c018c40ac5f0462de31168158af7945604629802d9c016cc0db65055af816d78116b60bb5a055abe68d58116a605b52005a7802d380169a00a6f0053580299c014c606a5f00d2d81a95c034a606a4f00d2581a91c0348606a3f0351e8068ec0347206a370351a8068cc034620096f004b580259c012c61695f8f0adc2855c2d2a60894f054a582a51c112860893f0149e82a4ef322720a9370149a8224cd322620192f0349581a49c032460086f004358021a8010ce008660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc090560382700c1180e07c0903603817024098035bc01adc00d6b006b500359c01acc00d63006b10031bc018d600c6a00633803198018c607c5703e2b01f154016de00b6b005b3802d8c016be00b5d02dad816d64016ae00b55005a9802d440b69e09b4d005a581ed1c0f68a05b43005378029ac014ce00a630352f81a974034b601a590352b81a954034a601a5102d2780692c0d48e01a430351f8068ec0d46e01a33004b78025ac012ce0096303caf80a5740f2b61695903cab80a5540f2a60795102ca781e52c0f2920794702ca185a505d027e0993b04c9ba984cc0325e0692b0349380648c010de0086b0043500219c010cc0086301c2f80e174090b60485901c2b80e154090a60485101c2781212c0909203847024218121040707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c018be00c5b0062b80314c1f6be15b5b0adab83ed4c0169e00b4b005a3802d0c014be01a5b0052b80294c0149e00a4b0052380290c1347e0fa3b04d1b83e8cc1f2be1595b0acab83e54c0129e0094b004a380250c2d27f1d13b8409b85a4cc1f25e0992b04c9383e48c070be0485b01c2b81214c0109e0084b0042500211c0108c0084301c1f8120ec0706e0483301c178120ac0704e0482301c0f81206c0702e048130b53601e9902d2780592c0b73c0039c0054d809a600b5280165b00f2b01695001c3601218001ade00d6b006b380358c018de00c6b0063380318c138bf8945b04e2b85b14c016de00b6b005b3802d8c0d6be01b5b035ab806d4c0d69e01b4b035a3806d0c014de00a6b0053500299c014cc00a630152f85a97a384b602a570b52985a9480549e09a4b04d2500a91c1348c00a4300d1f81a8ec0546e01a33004b78025b8012d60096a004b3802598012c6009620b4af81657b2a2b60795aca0ab81e5582d2a605952014a780a538012960094a004a3802518012860094200c9f8064f80d2760693a0349b81a4d8032660193204c978264b81325a0086f004358021a8010ce008660043180e17c090b6038570242980e13c0909603847024218060fc090760383700c1980e0bc05056048290141381208c090420381f01c0e81206c090320381701c0a81204c0902200d6f06eb70035b41b8df9746d04e358171a4138ce0bc6506e31817184018be00c5b0062b80314c016de00b6e005b6802d7c016bc00b5b06dac802d4c016a400b5104da7e20d2f0e69409b47bc1a305ad0c0d4de0da6e03536e589b0034d601a690353381a994034c606a6200d30806980014be00a5d0052d80295c0d4aa00a530352780692c0d48e01a430351f8068ec0d46e01a3306cb780a5b4132d60d96904cb380a5941b2c793161004af80256c012ae009530b4a7c6c52e0e28e169437309f8264ec1326ea513300c9781a4ac0d24e0192301c3780e1b4090d60486901c3380e194090c6048610042f802174010b60085a0042b802158070aa390540042980e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc0badc00d6d006378031b40b8d605c6900633803194018c600c610062f80316c0b8b200c5700629803144016de00b6d005b5802da4136ce07b65005b1802d84016be00b5d005ad802d5c136aa00b53005a7816d2c0b69405b4702da3016d0c0d4de06a6d00d358069a40d4ce06a6500d31806984014be00a5b0052b80294c0b49e01a4b02d2380690c0d47e01a3b0351b8068cc152de0296d054b58525a4152ce02965054b182a584012be0095b004ab80254c0b29e0594b02ca381650c1527e0993b04c9b82a4cc0325e0692b0349380648c070de0386d024358121a4070ce0386502431812184010be0085b0042d00215c010ac0085301c2781212c0708e0484301c1f8120ec0706e0483300c178120ac0704e0182301c0f81206c0702e04813006b78175ac0bace00d63006378031b80d8d606c6a0363381b198018c600c6202e2f817178038b601c5a00e2b807158038a601c52005b781adac0d6ce00b6300daf816d6c0b6ae05b5300da7806d340369601b4904da381ed140368601b41005378029b8034d601a6a00d3381a998014c600a6200d2f816978034b601a5a00d2b816958034a601a5200d278169380349a01a3f0651f0068ec0347401a3704d1b0068cc034640096f034b581a59c012c60595f02cad81655c0b2a60f94f014a683e52c1f2920f947014a283e50c2b2820f93f04c9d8264dc1f2660192f00c968064ac1f2520192707c9280648c032420086f0243581a1a8070ce068660043180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0fc0907603837024198060bc0305a0182b0241480609c0704a0182300c1080e07c09036038170240980317c0b8b605c5700629802d7c2b6b60fb57005a9816d3c0369605b4702da180297c154b609a570052981693c0b49605a4702d218268fc1947609a3700d1980257c2d2b613957004a981653c0b2960594702ca184e4fc1f2760f9370ac9983e4bc132560992707c9180217c090b65505a01c2b8e0158010a60384f0242580e11c090860383f0241d80e0dc090660382f0241580e09c090460381f0240d80e05c0902600d6f02eb581759c01ac600c6f0563582719c018c605c5f02e2d81715c0b8a600b6f00db581ad9c016c605b5f00dad816d5c036a615b4f00da5826d1c0368600a6f09d3585a9a8054ce13a660053180a97c0b4bc05a5b0152b81694c0b4a402a4f04d258269280548e09a4609d218068fc2747602a3700d198025bc012dc1396b0a4b504e59c272cc00963004b101657c0b2bc0595b014ad00a55c052ac0595302ca900a53c0529c0994b03ca502651c1328c13943014a10064fc0327c1393b07c9d04e4dc1f26c0193300c990164bc0b25c0592d004378121ac330d4038671b83300218c070be0485b01c2b81214c0709e0484b01c2381210c0307e0483b01c1b8060cc0705e0282b0241480a09c090460482101c0f80e074090360481901c0b80e0540902604811006b78175ac0bace00d63006378031b80b8d605c6a02e33e45198018c600c6202e2f8171780b8ba00b6f055b5826d9c016c605b5b02dad046d640b6ae05b5602da9816d440b68e05b46c29a28029bc034d606a670053181697c0b4ba01a5b02d2bd5c954034a605a4f02d2680692c0b49401a4900d2401691c0b48d90245c792200690c0348215a3f00d1d8268dc034660096f0b4b584e59c012c60595f02cad81655c0b2a60594f014a681652f1c29205947014a281650c0b2821393f04c9d8264dd462660192f3909584e49c032460086f024359501a8070ce360660043180e17c090b6038570242980e13c0709a0484b0242480e11c0708a048430242080e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc01ad600d67006b18031bc018dc00c6d0063580319c118ca00c630063101f15c158ac08c55005b3802d98116ca05b5f02daf022d74016b607b57045aa816d4c0b6a400b4f005a6816d2c0b69400b47005a3002d140168800b43005378029ac014ce00a6302d2f80696c0d4ae01a530352780692c0d48e01a430351f8068ec0d46e01a33004b78025ac012ce0096302caf81e56c0f2ae0595303ca782252c1128e079430449f8224ec1126e0893300c9781a4ac0d24e01923004378021ac010d4008670043300218c070be0485b01c2b81214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01adc00d6a006b3003588018ba05c590062a803144016d408b69005b3002d84016ba00b5a005ac802d58016aa00b51045a6802d280f68c08b450053681a9940d4ba01a590352a806944052bb8b159014aae04544010da0086a0043300e194310c80385d0242c80e154090a3822480152200255005299811480bca201e50011cfc00e7d006be8175e40faea05d710063f0031f4018dc00c6a046348231a0018c400c6102e2f0231740f8ac08c5504e2a017148136fc08b7dc51be002db8016d400b66005b1026d58116aa05b4e02da68269f80d4fa0fa7c00d3c81a9d40d4e401a7100d380029b40d4ca06a4d00d2481a9140348206a3d00d1c81a8d4034620297d04cbc80a5d7122e20894d04ca4826514112820293dc009c80a4d4112620387d0243c80e1d4090e20086d00435002198070ca1886401c268121240708a0484101c1e8120e40706a04831006b78235b801ada00c6f02e358171a40f8ce05c6302e3080317c018b600c5700629836dbc1b6dc10b6d005af802d78016b600b57005a9802d480f68e09b4604da281a9bc1b4dc01a6b0353380698c0d4c400a5f0052e80296c014ae06a550052981693c0349606a4700d2181a8fc0347606a3700d198365bc132d60996706cb180257c012b600957004a981653c0f2960794702ca181e4fc212761093703c998064bc0d2560692700c9180e1bc090d6038670243180217c010ba0085b0042d00215c010ac038551a82a00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade07d6e006b68031bc018da00c6b0063481f19c0f8ca00c630063080317c018ba00c5b0062b81f154018a600b6f005b6816dac0b6d200b67005b2802d8c016c200b5f005ad822d64016ae00b53005a8816d3c0169607b4702da181a9bc0d4da01a6b00d3481a99c0d4ca01a6300d3080297c014ba00a5b0052b81a954014a605a4f00d2581a91c0348606a3f00d1d81a8dc034661096f014b68425ac292d210967014b284258c212c20095f004ad85a564012ae00953004a881653c0f2960794702ca18224fc152760a937044998064bc0d2560692700c9180e1bc070da0486b0243480e19c070ca048630243080217c010ba0085b0042d00215c010ac038551a02a00214c0709e0484b01c2381210c0707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade00d6e03eb582b5a80face07d66006b1803588018de05c6b02e3380318c0b8be07c5e02e2e802dbc116d60ab6a04db3826d98016c605b5f02daf016d740b69e05b4e02da581ed240b68605b4202da08029bc034d606a670053181e97c194ba01a5b00d2c81e95c0f4aa01a5300d2881693c0b49a01a4b02d2381e9140348608a3f00d1d8268dc034660096f054b582a59c012c60795f014ae81e56c0f2b207957014aa81e54d022a20594f02ca581651c0b2860893f04c9d8264dc112660192f07c9583e49c032460086f0243582a1a8070ce0a8660043180e17c0f0bc0385d01c2e01216c090b20385701c2a81214c0f0a4048510242800e13c09096038470242180e0fc0907603837024198060bc090560382700c1180e07c0903603817024098035bc0bad606d67006b18031bc0d8d606c670063181717c1f8ba01c5b03e2b83f1540b8a600b6f005b701adac0d6d406b67035b3002d8c016c401b5f00daf006d6c036b407b5703dab006d4c036a405b4f02da7006d2c0369401b4700da3006d0c0368400a6f00d3580699c014c601a5f00d2d806968034ae07a5600d2980693c1149c01a4b00d2380690c0348401a3f03d1f0068f4012de0696b034b380258c0b2be0795b03cab81654c1129e0f94b07ca382250c1f27e0293d07c9d83e4e41f26e0293507c9984a4c40325e0192b00c9380648c010de0486b0343500e19c0d0cc0086301c2f81216c070ae0485301c2781212c0708e0484301c1f80e0f4090760483901c1b80e0d4090660483100c178060ac0304e0182301c0f81206c0702e04813046bd0435d80badc08d6d03eb2817588018fc07c7a0863b0031c80f8cc07c6502e2f0171740f69a01b4907da2806d040f4d407a660452f0229480f49c02a4d03d2600a9140f48407a4103d2003e8e81f46c0097e084bd0425d8012e40296e03cb501e5980b2c40595e044ad00a5580b2a402946014a280a5100327c0f93a07c9b0064c80f25c0792d0843d0421d80709a0484901c228121040703a0481901c0a81204401248059640240c00e0501f6f801b700153e6089c0272f809978014ba6045c0012d81696402ca6062190014f814a7400ca603e510212780092c 19 524287 7 127 11 2047 21 2097151
def cc_46_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x5f87a8fdb37a07fb8b23b528d2871a287690a7018da0906044081e080b08058000450020000020000 0xb4b405a56045270229080d47406a36004b70025a8012cc0096202caf0165680b2ac0595202ca700a5280528c0594200c9f01a4e80d26c01932044970224b4010d40086601c0e8120640702a04811006b78035ac01ace00d63006378031ac018d400c670063300318c0b8be05c5e0062d81715c0b8a605c52005b7802db8016d600b6a005b3802d98016c600b62005af802d78016b600b5a02dab816d58016a600b5202da7816d380b69a00a6f0053580299c014c605a5f00d2d81695c034a606a4f00d2581a91c0348606a3f0351e8068ec0347206a370351a8068cc034620096f004b580259c012c60595f02cad81655c0b2a60894f044a582251c112860893f0149e8224ef62272089370149a8224cc112620192f0349581a49c032460086f004358021a8010ce008660043180e17c090b6038570242980e13c09096038470242180e0fc0707a0483b0241c80e0dc0706a04833024188060bc090560382700c1180e07c0903603817024098029b8014c405a5a02d2b0269281348c01a3e00d190025b8012d400966004b10165780b2b40595602ca900a5380b29405946014a10064f80d2740693600c990264b81325a0086a0043300e0740903203815024088035bc01ad600d67006b18031bc018dc00c6b0063500319c018cc00c630063100317c018bc05c5b02e2d00315c018ac00c5300629002dbc016d600b6a005b3802d98016c605b5f02daf016d6c016ae05b5302da9016d3c0b69c05b4d005378029ac014ce00a6302d2f80696c0b4ae01a530352781a9340349601a490352381a9140348601a410351f8068ec0d46e01a33004b78025ac012ce0096302caf81656c0b2ae0595304ca780a534132960994904ca380a51413287af14104c9f8264ec1326e0993300c9781a4ac0d24e01923004378021ac010d4008670043300218c070be0485b01c2b81214c0709e0984e01c2680e130090960484901c2380e1140908609842024208121000707e0483b01c1b8120cc0305e0482b01c1380608c0703e0481b01c0b81204c01ade00d6b006b380358c018de00c6b0063380318c0b8be05c5b02e2b81714c016de00b6b005b3802d8c0b6be01b5b02dab806d4c0d69e01b4b035a3806d0c014de00a6b0053500299c014cc00a630152f816978014b602a5702d298169480549e13a4b0152384e90c0347e06a3b0151b8068cc012de0096e004b58025a8012ce00966004b1802588012be0095e004ad802568052ae02956004a98025482129e0894e084a58265282128e09946084a18225080327e0193e0349d81a4e80d26e0693600c998064c80b25e0592e02c968021bc010d60086a00433802198010c60385f0242d80e15c090a60384f0242580e11c090860183f0241d80e0dc030660382f0141580a09c090460381f01c0e81206c090320381701c0a81204c0902200d6f006b70035b401ace05d65006b1803588018ce00c6602e3280317c018bc00c5d005b7802dac016ce00b6302daf816d6c0b6ae05b5302da7816d340b697b034902da3eb8d140b68605b41005378029ac014ce00a6302d2f80696c0b4ae01a5302d278169340349601a4902d2381a9140348601a410351f8068ec0d46e01a33004b78025ae742d200967004b18025840b2be0595b02cab81654c0b29e0294d02ca5eb45240b28e0294502ca18165042727ee013b09c9bab84cc0325e0692b0349380648c010de0086b0043500219c010cc0086301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484101c1f8120ec0706e0483300c178120ac0704e0182301c0f81206c0702e0481304d25026918012dc0096a004b30025880b2bc0795a03cab0165480529c0794a03ca300a5080327c0693a0349b0064c81325c0992d004350021980703a0481901c0a81204401ade00d6d006b58035a401ace00d65006b1803584018de00c6d02e358171a4018ce00c6500631803184018be00c5b0062b80314c0f6ce07b6603db2802d7c016b600b5a005ab802d58016a600b4f03da581ed280f68e07b4602da181a9bc0d4da01a6b00d3481a99c0d4ca01a6300d3080297c014b600a570052981693c0349606a4700d2181a8fc0347606a3700d198265bc052da0996bd58b482659c052ca0996304cb080257c012b600957004a981653c0f2960794702ca18264fc132760993704c998064bc0d2560692700c9180e1bc070da0486b0243480e19c070ca048630243080217c010b60085a0042b802158010a60384f0242580e11c090860383f0241d80e0dc090660182f0241580e09c030460381f0240d80e05c0902608a4e0452101a8e80d46c0096e004b5002598012c40595e03cad01e5580b2a40794e014a500a5180f2840193e0349d01a4d8032640892e044968021a8010cc0381d0240c80e0540902200d6f006b580359c01ac600c6f006358031a8018ce00c660063181717c0f8b607c5a03e2b81f158018a600b6f005b7002dac016d400b67005b3002d8c016c405b5f02daf002d6c016b400b57005ab002d4c016a407b4f03da701ed34014de00a6b0053380298c0b4be01a5b0352b80694c0d49e01a4b0352380690c0d47e06a3d00d1d8068e40d46e06a3500d198068c4012de0096b004b380258c0b2be0795b03cab81654c1129e0894b044a382250c1127e0293d0449dea44e41126e02935044998224c40325e0692b0349380648c010de0086b0043500219c010cc0086301c2f81216c070ae0485301c2781212c0708e0484301c1f80e0f4090760483901c1b80e0d4090660483100c178120ac0704e0182301c0f81206c0702e048135612800a9300f481a6158044a80265134228807a5400492698970134a9a513c0449668cd70036a002a5c03d282ac900112b809948d00a000e170090a1a114c 17 131071 7 127 11 2047 21 2097151
def cur_46 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_46_13 (Nat.sub p 416)) (cc_46_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_46_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_46_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_46_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_46_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_46_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_46_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_46_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_46_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_46_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_46_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_46_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_46_0 p) (Nat.blt p 32)
def f_46 : Nat → Nat × Nat := unpackForestF 0xd8939d6b49d7941d6b45d694900c5bd5969ce36dd4939ce361ce94fd2a5cd293cce94bd1b5cce947d094ccf254cf144cf13cce943ce16100c57ccb56cc93900b5bc9c6dc9a6cca15bca157c996100b57c7466c7245c7244c714900b4fbe46ac5959c4b7cc4971be467be466be366be356be235be13bc0a70c0970bf467bf16bbf167be139be13700b4bb556ab536ab5366b5349b525db515fb5153b816bb8167b813bb8137b5151b685db6851b505eb5951b505200b47b1455b3961b1366b134eb2131b1235b113900b43ae355af939ae349ae345ae14900a4fa9b5dac939a9b51a9b4da9b45aa14baa147a995100a47a8935a8151a5b56a7135a6951a5a56a593900a3fa4935a41399e45a9e95fa226ca213c9e95ba16789e957a015c9f2649f13c9e9539e14100a3799d699ca4999c5b9ba6199c57999569994e999460095b95c6d95b6d95b619737c95b4b9657095b470095790c6690b4990b4590a4590a3f91458919459114090a370094f8fa498846b8e37c8e271884678d2498834f8c251883478826b8826a88266881668814e88146881360094b7f56a8604e860427f5687f36b845708427c7f3677f35d7f3517f25d81e787f23f80678804607f2377f16a009477e2497734f7b2517c9557b2507ba4e7b15c77347771667714e771467713678123771347712e009437537c75935751707156773d7d73b7c71467714577136671356712350093f5ed6b6f2716f17c5ed675ec5b5ec535eb5f6bc606ba616b96c5eb575ea6b6a37a5ea5b6917c679766795c679445ea535ea4e5e9665e95f5e95a63a6163a5963a515e957629415e9566115b611535e9365fa705f97c5f5675e92e0093b5dc7058d6758c6a58c5a5bb5c58b5b5ac6058a5758a4d5945758a4c00937579553a56b5427155a4d55a45542705417d5417c3a5675357d3a467521543a45f3a4573a26b5037a3a25b4ea764ea543a2534d94c3a2463a16a4ad7d4ba704ad654aa693a1673a1664927048676485763a15f4712e3a15a41e7a41d7a4527041d7641a6141a5941a5142c6441976418623a15740151401413a1563e95b3e9533a1363bb6a3bb623ba663c2503b9663a12f3a12e3a12d009332fc5f38a612fc572fb4e3745e2fa5b3645e2fa5334b6a34b622fa4b2fa4a2fa4632a3e2f9562f94e2f9463025b302532f9420092b2eb602bc572bb5a2bb4a2bb422ba562b94a009272aa441db4f299391db4b281512805c1db471db4326b491d94f1d94b24568243512405c1d9472294e229341d9431d93f2112e1d93b1fa4c1f84c1d9371e86c1e1571d9330085a012451b9341b8390123f19b5419a54198290123b1683f1683b16837171441683314c6014a541505514841012371325413029012330103f11b550103b0da3f0da3b0f94c0da370e1240e0280da330b4600b4580bc600bc500b2550103709854098240103308a540102f0694b07064069430102b0524b05247043600413c010270194b02964019430185401023008560003f 9 11
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 fullMask g_46 ep_46 434 bds_46 (dagTraceF fullMask rootStock 10 f_46) (cur_46 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_13 : treeBlockF 416 434 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
theorem nj_46_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_46_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_46_1 h1 h2)
theorem nj_46_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_1 (fun _ h1 h2 => treeBlockF_at nb_46_2 h1 h2)
theorem nj_46_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_2 (fun _ h1 h2 => treeBlockF_at nb_46_3 h1 h2)
theorem nj_46_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_3 (fun _ h1 h2 => treeBlockF_at nb_46_4 h1 h2)
theorem nj_46_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_4 (fun _ h1 h2 => treeBlockF_at nb_46_5 h1 h2)
theorem nj_46_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_5 (fun _ h1 h2 => treeBlockF_at nb_46_6 h1 h2)
theorem nj_46_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_6 (fun _ h1 h2 => treeBlockF_at nb_46_7 h1 h2)
theorem nj_46_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_7 (fun _ h1 h2 => treeBlockF_at nb_46_8 h1 h2)
theorem nj_46_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_8 (fun _ h1 h2 => treeBlockF_at nb_46_9 h1 h2)
theorem nj_46_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_9 (fun _ h1 h2 => treeBlockF_at nb_46_10 h1 h2)
theorem nj_46_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_10 (fun _ h1 h2 => treeBlockF_at nb_46_11 h1 h2)
theorem nj_46_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_11 (fun _ h1 h2 => treeBlockF_at nb_46_12 h1 h2)
theorem nj_46_13 : ∀ i, 0 ≤ i → i < 434 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_12 (fun _ h1 h2 => treeBlockF_at nb_46_13 h1 h2)
theorem nc_46 : ∀ i, 0 ≤ i → i < 434 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 434 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := nj_46_13
theorem lb_46 : LowerBin fullMask rootStock g_46 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def wg : List Gate := [⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [9, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3974152320)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3974152320) = g_46 by decide]
  exact lb_46

end PEqualNP.Outside.L_meta_88043

theorem PEqualNP.Outside.L_meta_88043 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88043.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3974152320) 12 PEqualNP.Outside.L_meta_88043.root_lb PEqualNP.Outside.L_meta_88043.wg 17 rfl PEqualNP.Outside.L_meta_88043.wfits PEqualNP.Outside.L_meta_88043.weval
