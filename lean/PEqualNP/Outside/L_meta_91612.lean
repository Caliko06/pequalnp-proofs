import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91612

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

def m_0 : Nat := 0xa0a00000a0a0000
def s_0 : List Nat := [0x202000002020000, 0xa0000000a0000, 0xa0a0000]
def g_0 : Nat := 0x20000020a0000
def ep_0 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa0a00000a0a0000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa0a00000a0a0000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaa000000aa0000
def s_1 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_1 : Nat := 0x20000002a0000
def ep_1 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa000000aa0000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x2222222200000000
def s_2 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_2 : Nat := 0x2022200000000
def ep_2 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x2222222200000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xcccc0000
def s_3 : List Nat := [0x44440000, 0xc0c0000, 0xcc0000]
def g_3 : Nat := 0x44c0000
def ep_3 : Nat := 0x480000000000000408000000000000000000000000000004400000
theorem epk_3 : ep_3 = edgePack 0xcccc0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xcccc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x2222222222222222
def s_4 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_4 : Nat := 0x2022222222222
def ep_4 : Nat := 0x2220200000000220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x2222222222222222 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_4 : ∀ b ∈ bds_4, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := fun _ => []
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xa0a0a0a0a0a0a0a
def s_5 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_5 : Nat := 0x20202020a020a
def ep_5 : Nat := 0x208000800000200000000000002000000080008000000000000000000020202020002000000000000000000
theorem epk_5 : ep_5 = edgePack 0xa0a0a0a0a0a0a0a g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xaa00aa00aa00aa
def s_6 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_6 : Nat := 0x20022002a002a
def ep_6 : Nat := 0x28000800000020000000000000000000000000000200000008000800020022002000200000000000000000
theorem epk_6 : ep_6 = edgePack 0xaa00aa00aa00aa g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xaaaa0000aaaa
def s_7 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_7 : Nat := 0x2220000222a
def ep_7 : Nat := 0x200800000000000000000000002000000008000002000000000800000222000022200000000000000000
theorem epk_7 : ep_7 = edgePack 0xaaaa0000aaaa g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cc_7_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_7_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_7_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_7 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_7_2 (Nat.sub p 64)) (cc_7_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_7_0 p) (Nat.blt p 32)
def f_7 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 64 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_0 : treeBlockF 0 32 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_1 : treeBlockF 32 64 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
theorem nj_7_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_7_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_7_1 h1 h2)
theorem nc_7 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := nj_7_1
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaaaa0000aaaa0000
def s_8 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_8 : Nat := 0x20000222a0000
def ep_8 : Nat := 0x2228000000000000000000000002000000080000000200000008000000020000222000000000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaa0000aaaa0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xcccc0000cccc0000
def s_9 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_9 : Nat := 0x4440000044c0000
def ep_9 : Nat := 0x8000000000000000000000040000000480000040000000408000000000000000000000444000004400000
theorem epk_9 : ep_9 = edgePack 0xcccc0000cccc0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f00000f0f0000
def s_10 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_10 : Nat := 0x5070000070f0000
def ep_10 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000504000004000000
theorem epk_10 : ep_10 = edgePack 0xf0f00000f0f0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff000000ff0000
def s_11 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_11 : Nat := 0x570000007f0000
def ep_11 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000054000000400000
theorem epk_11 : ep_11 = edgePack 0xff000000ff0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaaaaaa00000000
def s_12 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_12 : Nat := 0x2022200000000
def ep_12 : Nat := 0x220000000000002002000000000000202000000000000020222000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaaaaaa00000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccccccc
def s_13 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_13 : Nat := 0x44c444c
def ep_13 : Nat := 0x40000000000000480008000000000408000800000000000000000000000004404440
theorem epk_13 : ep_13 = edgePack 0xcccccccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x3333333300000000
def s_14 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_14 : Nat := 0x1113133300000000
def ep_14 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_14 : ep_14 = edgePack 0x3333333300000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f0f0f000000000
def s_15 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_15 : Nat := 0x1050507000000000
def ep_15 : Nat := 0x4020000000000040002000000000000000000000000010000020000000001050504000000000
theorem epk_15 : ep_15 = edgePack 0xf0f0f0f000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xff00ff0000000000
def s_16 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_16 : Nat := 0x1500570000000000
def ep_16 : Nat := 0x4200000000000000000000000000040002000000000010000200000000001500540000000000
theorem epk_16 : ep_16 = edgePack 0xff00ff0000000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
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

def m_17 : Nat := 0xffff0000
def s_17 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_17 : Nat := 0x377f0000
def ep_17 : Nat := 0x480000000000000408000000000000322000000000000004400000
theorem epk_17 : ep_17 = edgePack 0xffff0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff000000000000
def s_18 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_18 : Nat := 0x1557000000000000
def ep_18 : Nat := 0x42000000000000040200000000000010020000000000001554000000000000
theorem epk_18 : ep_18 = edgePack 0xffff000000000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0xaaaaaaaaaaaaaaaa
def s_19 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_19 : Nat := 0x20222222a222a
def ep_19 : Nat := 0x2228200800000220000000000002002000080008000202000008000800020222222022200000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaaaaaaaaaaaaaa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_5, s_5, 5, g_5), (m_6, s_6, 5, g_6), (m_4, s_4, 5, g_4), (m_12, s_12, 5, g_12), (m_8, s_8, 5, g_8), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_5
  · exact lb_6
  · exact lb_4
  · exact lb_12
  · exact lb_8
  · exact lb_2
  · exact lb_0
  · exact lb_1
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x2200f8c7c03831c00e006f0b781b06d615b8225d1008803671b00d806a1277085c05e001 0x1e2d0ed360483423961188e5489082683d241c9a0d49062681d1dad3cd0a449cc2421d1e8e5489062682d24149a0949042681d2ca0164a09050d0242c9441149e6a4e25e1d2d0e95984a479523c95164a1009a503d1816920a5604a48213c0e8ed2c76863a4b1d219e8ccb27e59332c979648c709e384b1c238e10cd07e483334179208cb03e581d240d9605cd02a48131e2d1ad7876b43b5635a912d350482723919189a548d0bc4852242092074b2503b5a29a11a97874b43a5635291093864844a3d34a91a17890a44831240e8ed2cd6863a4b35219e8ccb29e694e1ca58e51cb28659422c9f964ccb25e592324278e12c708e4843241f920cc905e48231da5ccd0c749712435119a4508d09e384b1c239210cc07e483310179208c203a001f 13 8191 5 31 11 2047 17 131071
def f_19 : Nat → Nat × Nat := unpackForestF 0xa2390b43924e0a435c525b525a5e68245a5258250a3309423a413a39083f1b421a4e1a42082f081d001f 5 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 21 bds_19 (dagTraceF m_19 s_19 7 f_19) (cur_19 0) s_19 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19 : treeBlockF 0 21 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 21 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 21 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := fun _ h1 h2 => treeBlockF_at nb_19 h1 h2
theorem lb_19 : LowerBin m_19 s_19 g_19 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x3333333333333333
def s_20 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_20 : Nat := 0x1113133333333333
def ep_20 : Nat := 0x2220200000000220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_20 : ep_20 = edgePack 0x3333333333333333 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_4
  · exact lb_14
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccccccccccc
def s_21 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_21 : Nat := 0x4444444044c444c
def ep_21 : Nat := 0x8000800004000000040000040000000480008040000000408000800000000000000000444444404404440
theorem epk_21 : ep_21 = edgePack 0xcccccccccccccccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_13
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 5 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0f0f0f0f
def s_22 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_22 : Nat := 0x5070707070f070f
def ep_22 : Nat := 0x208000800000200000000000002000000080008000000000000000000020202020002000504040404000400
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0f0f0f0f g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_5
  · exact lb_10
  · exact lb_0
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f0f0f0f0f0
def s_23 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_23 : Nat := 0x1050507030707070
def ep_23 : Nat := 0x2020200000004020000040000040002000400000000000000000000010000020302020201050504000404040
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f0f0f0f0f0 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 6 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00ff00ff
def s_24 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_24 : Nat := 0x570077007f007f
def ep_24 : Nat := 0x28000800000020000000000000000000000000000200000008000800020022002000200054004400400040
theorem epk_24 : ep_24 = edgePack 0xff00ff00ff00ff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_11, s_11, 5, g_11), (m_1, s_1, 4, g_1)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_11
  · exact lb_1
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff00
def s_25 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_25 : Nat := 0x1500570037007700
def ep_25 : Nat := 0x2200200000004200000040000000000000000000040002000400000010000200320022001500540004004400
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff00 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 6 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000ffff
def s_26 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_26 : Nat := 0x57770000777f
def ep_26 : Nat := 0x200800000000000000000000002000000008000002000000000800000222000022200000544400004440
theorem epk_26 : ep_26 = edgePack 0xffff0000ffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 6 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff0000
def s_27 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_27 : Nat := 0x15570000377f0000
def ep_27 : Nat := 0x2228000000000000000000000042000000480000040200000408000010020000322000001554000004400000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_8, s_8, 5, g_8), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_9
  · exact lb_10
  · exact lb_11
  · exact lb_8
  · exact lb_0
  · exact lb_17
  · exact lb_1
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96832d02580cb0095832b02560465276d8e1319c9b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x124901d25001a05008b4a022d181e25a07095808a4e0229081b23e0688c80495e064568181560125480894a0225180692e01a4b40685601a13805c5f02316c08c5701714c05b5b016d4c08b4b022d2808b46022d0c05a5f01297806a5b01a96806a5709495805a5301294806a4f01a92c06a4a01a91c08a4601a90c0595f09056c2115701654c0894f02252c0894702250c2013f07c4cc0692f00e4b40692b05c4a40692700e4940692301a4840685601a13808b4a01697805a5202292808a460125780595a016558049520225280894601615805c5f01716c05c5701714c05b5a012d4808b4a0229280595f01656c0595701654c0894f02252c0894702250c0393d0544c40585602c5300813c0164e00593401a4c00a23c00e9b0122600445b0069600244f00624c01a4b00681400ed100524c01a0500392401b17806c5d022d7408b550209640d25100e5740794901e5040893a01e4d80385601a1180684401a0f8038160128d00a15001a0500b35a024d5808b4e022d0804a5e0209680725601294808a4a02291806a3e01a8f40894a022518061390144c40685601a13807c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f01a52c0694a01a51c0894601a50c0693f0104f80693b01a4dc0693301a4c80685601a1380382600e05807b5e01ed4808b4a022d1808a4a00e91803a3d00e8d40495e01e568079560125480894a0225180393e00e4f40685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4b02292803a4700e91803a4300e8fc03a3e00e8ec03a3700e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc0393301a1580382e00e07a5034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f35c128cb0472901186a03f09c0dc1602f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428005c4f7005c006b15a816a01984660194164057865c097005b056815a01641560d5804f1c9a926005cf11183c20f002070410004 0xf894034a806928864bd00948452508a466e474c88d824af3f15a7a2ac12549e09f2a1320d25c1a4b4342b06a34746a0e49701d2c06a54074a01a4901d2e372506c2b81a55168902d1200d6b0d0d4199280395c642a0c048178a62d1405e248b051160922d234092b8ac551811a2e15c0d2b01a55150a8291440d0281b17c262f06c5bca8b41b15c362b06c53098a422d7c45abe325fc44b77895ec92986a4f0d4961a924352386a43a0482228ec451bce15f9a2b72455e20a98694f0729a1a52c34a4869470728a1a50dd8a08893b1126ee04bda895b1127502461a158362f05c5d116ba22d542d2485a4111474168d81cae99159072aa985442c23068440d07c788e01d1a0693c322701e4d034981d138072688cd81113603a68074c81a980e094039240d4786c4e01c9a06824344700e8d01c9e06814 14 16383 6 63 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48e08c18c08a17897617607607037007006a36814714603873043003003002462402022001c208a061060060003000 0x1b1b30a306016cbe2c15c8c2b12055350ba4b812960352a04a50b84896c4a2d092068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520d47c1a8f5d09eb31350725b444a41c92aa1210d0ac0f1727a2c06c54078a00e53218a0068540f2b81a56034aa3f1500d8d80f1a01e324c460964d9289801c9e4213007299045001d2e40250902b81256034aa049508e289184f2289a068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a084b8408407a57a07a07437216c36a16a06a06816806806615682f42e02a22a028110c100084004000000000 0x8125a7f2567923e712320495e7e15a7d156049527c13e6d1320685603a487a24479148039440682477348761440681470130743486f1200683c03a34702380684c723487124803a446f2346e1546d1486c1440681c04b5ea13569f25f9e25b9a257952538e2398c15f8b15b87157821537b139039357812f7512b731276b123068560682e0681e69128039246713c08c5d08c5506b5606b5568239542310393d66139039353f13106856068546445806c54582400685405a5c06a5805a5454250 12 4095 5 31 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8311b16c0b02c0b02669826094650942506358054d0540100388771c0701c0700581004001 0x251a448a4805c880d0b24d1c4eb6c92471385b26cb00346c994a80992261224b928962480d0924ca84a35a926ac0997a452d4825604ca4ee4e5c89881d2d8f25207495b4908345603eb91ad501a2a40a4803c88fc5201ea20341c80270074d229b601f64894d910981fc9c01d34068d90c55012a44294484279064d01a0a40250 10 1023 4 15 10 1023 19 524287
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6274085621407f19ec47909dc27605d417501cc2700dc006f05b816e01b805d457405b096c05b016c05614d610f983810d0408b0200002 0x375908ea20fd3423a281d5d06ab40d5580eaa83d4a07a8c0f4f8229903d2eb7244071780e2e81c4e04884110e8221b5f82eb30440d0781a0e8475e08ea40fd3423a28355a06aac0f5281ea301d3d03a6a0f4bad8910445e068b40d15822290244e078940f118122101c360386b7a0baa81102e3407a680b492ec2e54054a7068074901a2a580440384807492bc2203454ae0895a11013a00244cb40680b490122e01c2c0382807052c526d424504a9c0f508169f58132af2540b498122702c420787d5c0cab41503c260383a07054160a0244cab0880dd62a5a80274ca86894e91017a6dd34505cbd72948132702642b84740b8d81eaf5b95204a9c0950ad89d03d3603a5a0749416925a85e068b40d15acc290244e0589a09130162502c46b208b5811012215503aa606c070b80e168464f06c960d91c23218263fca47a118ef251be223504c660b53c1aa582d47c2286094fc169d82d3704a660b4bf009582d2708a460f13c1a2583447be086090fc1e1d83c37048660f0bef01583c27088460f07c160d82c17a50260991012a248a59a34a207575f8ac81d55a22a20d1581a23034440685c0d07a81aa03454 14 16383 6 63 10 1023 19 524287
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa835502aa05540aa03405235340598080ef49de037526d06d905b00b6006b04d50592624f639c0586cae095032982500c5728ac00b2a160000b0000 0x3a34db04c04b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d03a3505a340495e0595a0595604952dc14ada1460393e0393d0585606a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d9123d804605b5a05b5605b4e08b4208a4a08a4605a3e06a3d05939d21310392dd612903925ce121058560684e058260482407a5a07a5607a4e08a4207a3ed12320395e0894a08946d413ece1320692e0692d068560684e03826068160481403a3403934068140681404844cf1440481405924d236003a6cd126005a34d016c0696806964ce1600495ccd1540681c0681406b5f08b5d06b5b06b5706b5506b5304b4f08b4d08b4b08b4708b4504b4305a5f06a5b06a5905a5706a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230485e0484e0683e068360682e058260681e0681604b4f08b4e04b4d08a4f06a4704a3704a3608a350594f0594b05947059430493f0493b04937049330592b059270784f0684b06847078430483f0483b04837048330782b078270581f0581b058170581306c5504a5e04a5d08a4e08a4204a3e04a3d04a3c04a3205959059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a34049340783407954079340483406b4708b4304a4f04a4e04a4d08a3f08a3e06a3708a320594fc814b05947c71430593f0693b05937089330592d0892b05927059250784fc604b07847c50430783f0683b06837088330782d0882b07827078250781f0581b05817ba01306b5908b5105b4d08b4506a5a05a5605a4a05a4605a3e08a32049420893a089360592e0692d05829b90210381dc301903815b301108b5e08b5205b4d08b4506a5a05a5605a4a05a460895e0695a06956089520494e0594a059460494205829b80210381dc101903815aa011 15 32767 6 63 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b180c213041c103001be0af80be02f80bd06f40bc06e82b222c80b106b44ad02ac271e90313820a1028006cd1b00546150018f0600006 0x7d0a23cc051fc468f91547e8a63c8051f4268fa1247d91a3e4511e6268f31247a11a3c8511fe688fc25402cb63e0591ee298f613c7a8963c4051de278ee344028a60684f00d048ec3440340e01717eae8b75245702e2981ed780b6b605b5303da9544d2e9c6954c346a51a180e97c0b4bc07a5b01d2b81694c0b4a403a4fa4925d109280748f402469f12180e8fc0747a03a359d11a01657c092bd3915b9a8ad4d055e5c2ac05953024a94a053e442971a14a890a3c04519e02860393f01c9f00e4f40b0bed905a6602ba94158d609e280470f81f8380bc0704eed01f0340ebac05c0d02a04b5f025ae812d6c096ae08b55025a9812d3c0969a04b4b025a3822d140968604a5f0252d81295c094a604a4f025258169240948e04a43025208168fc0b47605a3702d1981257c092b604957024a981253c0729a0494b03ca481251c0728a04943024a081e4fc0f2760793703c998164bc0b2560592702c918121580908cd80440262f012d580b48a05a3903ca281e4e40726a04856025af012d740969c04b4202d2c8169440b47a05a3501cae81e564072aa0795103c9e81e4d40908c0884402dad016d58094bc05a5a02d2b0129480b272de13101c96b984a40724adc12102c2b0129780b4ac05a3e7209480e4940b0ac07a5a03d2b00e9340748a07a3e6e9190125780f2b407956024a900e5180728ae213e6e09901e1580748a0495e03cab3804f80f25c07856 14 16383 6 63 11 2047 21 2097151
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a16ee6e06e06e06e06646606415485214c34c04c04c04444024003e13e03e03c13c03c03c03820b70a0005 0x41c512142880495e908ad480558092a51f146858a2c784fa3a27b1c12e8d896b70169540ac0681d0340ac5c9222c470fe1308a026450490076b11934801d2a4609222a4690b1487e0a044c1700d07803a500342e2a0110096a10e250868a829c1120e2790a12c8509441c4f2060a80684c0262f44516a208ac04c52879ad430d5a1669cf534d01d2480e90612473082318309cc144c5b40b4a60568202701a1340d09806845810211b80f45206afe24402cae3ec55200278f4014 12 4095 5 31 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95162ca8b021466c659476405900630531742290414004f433b08e421494500140050014004820b1c2c00a0424108041c102140800104001 0x7688f724c9f91e414551ea25004a4e025210165280b28d2b13d8b09ac5c4b65424a0584a02c23012938094851723a9e11b0161280b08c05b4f02da5816d1c0b68604a429e91d01653c0b2960594a02ca38165180b2872913f9309dc544ddfe2673b12d02c278161280b08e058463781f8c00dddc03eec01702da20169b2664c803a4c03ca60164f00925803a3403426012d78096a53834a02da3012978094a53724a03d2300e8f40746a05a3402cab4cc556422953614602c9f01e4f40b25c0592d02c2d0161580d03a0681501db001ed40074d805a5002d1a0125b2662b00595001c9e2c81500b468b105402d1a01e4d00b248039245782200e9415a0893345e02e2ecc8d76206aa05b4d989a2812978074b207a5201d2880e9400949c05a49025210169066047405a36024af00e574072aa05952024a701e52409284059419789d01e4d80725a0392502c9201a1740d0aa0584d02c250161199a08aac044959244a88e25a6b003b489612c00e91252469251588f8a249c4f1fa28907144850a2498d124a4b90b254920a648c4f1560880684c 14 16383 6 63 11 2047 21 2097151
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5f52461bd0a18504282102f697723a89d02e426472f95782bc049aa480e607013231618b005802c016006283001800c00030000 0x1717c0b8b605c5702e29816d4ace69403a5f02d2d816968074ae05a5602d2980e93eca49603a47b192180e8f4092bc05956b00a357c4b80b0be0585a02c2b816158ea09e350470781780e09c0d02a05b5a0252f0169680b4ac04a5202cad00e5580729a0394501c98cf44c00725a0392502c2d0161580d05a0682502e2f81716c0b8ae05c5302dad012d4aba69405a5a01caf80e56c0b2b40395701cab00e54c0729e0394b01ca380e50c0727a039219d09001617c0b0b40585702c2b1cc13c6208e0683d01c0f80e05c074680683c02daa56cd200f4a95a24801d220168d21e2a959148ac0a2012d10074690e14401c9a0129121a288bb044024a201a052ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c455218288ba0549191c00e8d2122a80393c7a89800e8d0096bc04b5202d2f01694a904954324601d1ed408ea9e46c03a3501d1a4e056a602ad2d14d8c8a280e4f40726ade05a5c02b01a0740d02a04c5202dad016d5a9669a05a5e02d2900e9368e4754223602cad01655a9a29a0585a02c2b01a0740d02a03a34a59a63d88e007469081547a89c00e4d0076a803b4c01da24909320c2a8f512003daf01ed4a90695473460252f0129480748c03a45a311ed148d66e2b52f156960a6c605140727c0393d6e82d2d81580d03a0681501e2f0131480f6b407b5601da74fcd340f4bc07a5201d2500e91a864754223603cad01e5580729d4114d01c9700e4b40f0b40785601c2700e1080d03a06815 13 8191 5 31 11 2047 21 2097151
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf11bb83ee03712dc03700db076c0db032d0b94a7da9f02646990250594025007e59f416d40db73600a8c2a00984260088422008801240012 0xe9b3004c17f16c024ae5f0552f027804a4401c9201a092ee4b37d25103d26df0914072ba0795901caa81e5440f2920794101c9a81a1740d0aa0784d03c2501e1181108a08844bc8a85e8d6af06ac04a5ebb92d5d8958094a5641397b898c704a5ea242e005a0442b0220f41106a0682d0341281e968074ac03a4501d1f4fc8c8092bc0795a03cab0125480728b1e13e7a89901e1680f0ac0882d01c1281a0740d02a07b5fc11addf8d5c0f6a603a5f03d2d80e95c0f4a603a4501d1fd8c8ec0746f3e233024af5ec55aea27d7412e03c2fb7c168110ae088560441f8220dc1105e038270340adb8d5296698f523801d185c84a0072496d35401d1e4788d2e0250039240262f01f1680f8ac04c5203dad01ed580769c03b4d03d2d01e959ea4931e241b711cdb48c40727a0393501c9480e4840f0b4078560342681a1140728807b5a03dab00e9680f4ad3f23e01d1e812578092a40394601ca280e49ad624a0785a03c2b00e0b40d04a05c5f03e2d81f15c0b8a605b5b03dad01ed580b6a77134bb79a180e97c094bc03a5b01d2d00e95c0f4ac03a5301d2900e93c0749603a4a01d23db09180748603a3faf91f00e8f4072be0395e01cad80e55c072a60595201ca780e52ed42940394701ca300e50c072720393301c9881617c0f0b40785703c2b1e013c7008e2003f01c1780e0b40704e0682501c0f80e05c096bc04b5202d2d0169580747a03a3502cab5a04da9625c0585a02c2b01a056c44a93f23cb30a63d44a0076a961254b20a6470490098bc05c5a02e2b0131480b6b405b5602cad016559ea2931c141b109cd844c40b0b4058560342681a1140b6a54b34a01d2f01694a7e49403a4601d1e8125780b2b405956024a93d452a3e28c0393d02c2d0161580d03a06815 14 16383 6 63 11 2047 21 2097151
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24b784dd07740dc07700dc03700dc03292c907240c417004c002fc1bf02ec484ddc927105c406a1da806a0188842801bc030c0c0000c000 0xd0a2f01f174076ba03b5503da6e80d172e4b39f25101cae80e5540f2920794101c9e80e4d40d0ba0685503c2501e11a8c48003a3cca0a4474500094699b150ce1ad668d5b32695983460252f65c96b2c4ac04a5201d2500e919ea47d1d23db309cc904c5c40b4bd0560341681a097202699424cb10aa64c4f1ea2580881401d265148c23c2998f130c809e4749331e48906154c709e01f17f6e8ae07b5fdb1adec8d5c0f6a7b134bd81a380e97c0f4b7af25a01d2bea49580f4a603a4d01d2380e9140747f6a23eb291d80e8de924674423203caf81257b4e2b7a415ad10abe785580f2a60495201ca380e5180728b9d13fca89f6484ef2226f8d1338d09901e17dc20b4088575e02b02211c1107e08837044178220b40704e088250440f81a0741102e0681503daf01ed4b14695873460252f01e9680f4ac04a527a92547c9180747c03a3d01c9e80e4d40f0b4078560341681a094072698a35001d2c3d4942862618912801c92022170078b91f450c392000e5730c2a1421200442e0221300d69e06b4b035a501ad1c0f68c06b4303d2781e91c0d47e06a3703ca781e52c0f28e079430349f81a4ec0d26e069330449582249c0709e0384b01c2380e10c0706e0383301c1580e09c0703e0381b01c0b80e04c078be03c5e01e2d81f168078ae03c5601e298131480f6be07b5a03dab81ed580769e03b4eba1a681e97c0f4b607a5703d2980e93c0749603a4901d2380e90f164838823bc291b80e57c072b60795a01cab80e558072a60393b01c9c80e4c40725e0392e01c9580e49c072474012203c2f81e1680f0ae0785601c2780e1380d09b8404c01c2380e11407084088370441782209c0703e0881d01c0b80e056f42997713c02c9a604910092b97913c 14 16383 6 63 11 2047 21 2097151
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x969683a65fc855944b94460b379d328a2e882e012e002e002b06280624871b921b011b001b00168916800e110e000b060b000b00040e03810086008000800001 0x12d3c0969604b47025a180e53c092960494a01ca3812518092860393f03c9d80e4dc0f2660484f0242501211c0908c8303f2281b81e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f024a580e51c092860393f03c9d80e4dc0f2660392f02c9580e49c0b2460384f0242381210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e038170340981317c098b604c5702629812d7c096b604b57025a9816d3c0b69605b4702da180e97c074ba04a5b0252d00e95c094ac03a5501d2781e92c0748e07a4301d1f8168f80b47603a3702d198168c8072be0395e01cae81253c0929bc514c024a58125280928fc4146024a2f00510092860493f02c9f0124f77e2780493b0249b8124d77c26804933024990124bc0f25c0492d0242f812168090ae048564102791011c0b07e0583703c1780e09c0903e0481d0240d01205c0902c06815de80a01ed780f6b407b5603da90129780f4b407a560252900e4f4072720393501c9880e4b40724a0785a03c2b0220f41106a0682d0341281e93c0f49607a4703d2180e53c072960394701ca180e4bc072560392701c9181e13c0f0940784703c230220bc1104e0381f01c0b8169180729e0394b01ca380e50c0b09e0584a02c238161180703e0381703e2b012d780f6ac07a5f03d2d81e95c0f4a7bb239dd11c6e48d0072be0395b01cab80e54c072920393501c9780e4ac0724e0392303c2f81e1680f0ae078560341a8220bc1104e0381f01c0b80e9b3504c00396c03cb400e590092c00495cd00aa00e510110a807a4c01d1e4dc8c3382999713c02c9c0164d2422619b23c01d366d49800f479b416cd98b06684f2904818e23801d1a66453007278f513001d2e64c9428e4600395c7a8a86604f0110b804a5e03d2ee8c954094a403a4601d2280e558072aa0794d03ca281e4fa6e2640492d0249281e1680f0ac0681d0340a8164935a47bac235024a70125080726c0393502c9301e1280f08c03c5e03e2e80e978074b203a52d7128eac940072bdaa15d024a70125080726c039350342e80e1540f0940784603d36684990074a807954d409e0124b00749a03a4503cab6845540f28c07945d309f4844c80f25da512d03c2d01e1580d03a0681501d2200e993464b00496cd08ac01e5400728803924 16 65535 7 127 11 2047 21 2097151
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88008604850285008481848084018106800280006c286b026b006a816a806a0166086600638563806380638063015f873e433414251e25002500240211260022 0xee11800e51358271de04ced922764093b6469d9234ee1a2012973b44a9c912801c927600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0784a03c2381e1191007e4a037eb017f5409c0703e03817e809c00e4d007249d0250e99b07489b0074d003a64e89300164e39e25003924e69a201297007469c912801c92724943986c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daff90d74076b603b5701daa80ed4c0969e07b4b03da3812d0c074be03a5ef192e00e96c074b203a5701d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1190e07e490371081781609c0703e038170252781292c0948e04a4301ca781252c0728e0494301c978164ac0724e05923024278121280908e0484602c1781609c0f03e0381701e2f00f148096bc04b5a025ab012d480969c04b4d02d248169040b47a05a3902d1a8168c4092b40495603ca481e5040727a0793901c9a81e4c40b25c059220242d0121580d09a068454301e91c0d407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b24605922024278121280908e04846e181ff040dc0b05e0582703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0484a024238121190807e4603702c1781609c0f03e03817 16 65535 7 127 11 2047 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe910e704e700e681e405cd2ec60ebc14ae9bad82a5119d8f9d8095908b1580166d264d404c814c804888488048804684273f27001f101514138302a201030002 0x7b0969cf256638929892465c88f923232012579eb15a7fc558049523d44b91b12d398168c105601a074068154708f14f14000e4b1fb1207f04b11b2387ec8d1091546645300393c01717e15457016d6e1435a838d5805b5301697c04a5e83096e0925a81c95e0325601694c04a5201657dea15b73855c059536c452d881475c44fd671395444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617ce505a02215cc005602211c0883f0220f4088350220bc0682d02209c0682502207c0881701697805a5264c929862460125780595a016558049523d45291f1460161680585601a07406815016d3c05b4b016d2805b47016d1805b4301693c05a4701a8fc06a3701613c0584b01611c0584301a0fc0683b01a0dc068330220ac0882701716804c52016d7c05b5a016d5c05b567ccd3405a5a01657c0595b01655c0595300e535f81416c04ed851375304840585f016168058570161580684d7dc130088370220b40881f02205c0494401a05005a5901694405a490169040395d7a0564039557d45440594d7285140685d01a1540584d0161280584602211408844016d6804a5e01696805a560129494b13100e4b51c12900e494f5121016168058560220f40682d01a095e925a7209597023e3d88c80495e7a0569f21560125491e13e3d44c8e405a0221580882d0220940681d01a05405b5b016d4c04a5e7d0959f323e01657de715b71c55c059535bc4fd4a1337c44a40392501617ce305a02215c088560220fc0682502207c0881701316404c5100ed7803b5d012d3804b4201696405a510168f405a3500e574039550125280394600e4f40393500e4b80592201a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed3403b4b00ed1def34500ed0c04a5f01296c04a5701294c03a4f00e92c05a4900e91c03a4300e90405a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4b80392b00e49c039230164880485f012168048570121580384f00e1340384a00e11c0384601a115ee0442300fc4e0370160bc0582700e07c0381701249005a487b08e003a344e05000793c7ac4e0079344844c1e923800e8d1e813801e4d004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f01e52da414a01e51c0794601e50c0793f01e4f80593b0164dc079334d44c80492f0124b80492d01217c0785a01e15c0785622c13c4d0470900fc0583701e0bc0382701e07c0681d01e05c0681501f16807c5601ed6807b5600ed1803b45794925d124100e5340394500e4f40393501e1680785601a1340684501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058462240bc4b02700e07c0381700e901cd23001a13004b5e016d6805b56012d4805b4e74cd2805b46730d0805a5a016959d124a78891803a3e00e8f40395e012549ae14a00e5180393d00e4e40593800e4d40393400e4c40392d00e4980392500e4900585a0161582303d0160d40682d01a095ad1480164e0039347404a003924 16 65535 7 127 11 2047 22 4194303
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x92bd0b69daf33de48fc8338f251b8b2e2456188c81180218643008600ec8181630005628ac015801d383a006440c80190032002ce028c04040020000 0x4b4b012d1c04b4301292c04a4a01291804a430168ec05a3301253c0494b01251c0494301e4fc0793b01e4dc079330164bc0592901648c0792101213c0484a01211c048468840fe1f0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494f01252c0494701e4fc0793b01e4dc079330164bc0592301213c0484a01211c0484625c0fc5b0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01292804a4601290c05a3b0168cc0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392900e48c0392101213c0484a01211c048462580fc5a0370160bc0381f00e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0693f01a4ec0693701a4cc0592f01648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f01608c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d2c05b4301293c04a4d88c93004a4b01292804a4788891804a4587891004a430128fc05a3e0128f40495f01256c0495701254c0794f01e52c0794701e50c0593f0164e40593301e4c40492f00e4b40492b0124a8079298744a00492701249803925870490049230124840485f012168048570121589504f16411c0583f0120bc0482d0120a8048270120980682586c0900781f01e05c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05b4600e93c03a4b00e91c03a4301613c0584a01611c0584600e0bc0382701715804b5e016d580595f01656c0595701654e191398604e00393585c4d00585f016168058570161580683502207c08817834d8005a6801298004a5c81495008854012d7805b5d820d5404b5201693405a450128f404a3500e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290a1113d8404d40392d01e4940584a01611805c5d84c97404a4e01290a1215183c5400392d00e4940685d01612805846016db2063640169520d24c0128f005a5681895405a4601691405a3e82c8f40392d8284a4039254844840585a0161580682d01a096083580129b2062580169420645e01717405b4d814d1405a490169040395d7ac564039558105440685d01a1540584a0161196e254628930f523c8044e003934022091fc1245409020123c46c8c003934 15 32767 6 63 11 2047 22 4194303
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8295b5688bc95f8aa0fe5dc4e2b755680a1311aa22c239327008de09bc035886908d201a0134006704c42984130804a5c58f074f00b801000200001 0x1293c04a4b01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484a01211c048460160bc0582701e07c07817012d1803a4f00e92c03a4700e90c0494f01252c0494701250c0392f00e4ac0392700e48c0484f012128048470121180382f00e09c0581f01605c04a4f01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484b01211c0484301a0bc0682b01a09c0682301607c0581b01605c0581301315804b5e01297c04a5b01295c04a530168e6402388fc8d00495f01256c0495701254c079398f84e0039358f44d00592f0164ac0592701648c0485f01216804857012158068358f00d00582f01609c0781f01e05c04c5901314404b4e012d0804a4a00e5740795900e5540795101e4f40793501e4840685d01a1540484a01211804b4f012d1c04b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782301317804b5f012d6c04b57012d4e3a3450129680495f01256c0495701254c0794900e5140793f01e4ec0793701e4cc0792101217c0485a01215c0485601a1163904427c0fc6303701e07c0781701317c05c5b01715c04c53012d7804b53012d4805b4b850d2805b46016d0c05a4f01692e0924a01691c05a4601690c04a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d0164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0585a01615c0585627813c620470160fc0582f01a0b4058270160941301f01e05c05c5a01715805b5a016d580394d8d8524039456cc5040585a0161580684d01a11403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90c04a3f0168ec05a370128cc0384f00e11c0483f0160e8058370160d89c02f18009d8113001a13004b52848d2804a5e01696805a5601294807a4e6d492807a4660090803a3d01e8f00395e0165680595600e549b314a8cc5180393d016168058560480b40782501a0740681584492007a3866c4f003a488408e22d1308bc1322c1448a80522c1348a84d22d2440125722b1545e44f2290140284f004b4f016d2c05b47012d0c04a4283c8e80494f01652c0594701250e3113f8c04ee2e1378a04cc0792d01213c0584a01611c0584626c0fc5f03789c07e260170171763535d012d3c05b4b016d1c04b4301290a0e23a00e5763415c8c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13301e4b40685d01213c0584a01611c058462680fc5e03704007c0781701292c04a4301253c0494b01251c049430164bc0592301213c0484a01211c048460160bc0781f01e05c04b5e012d6804b56012d4804b4e012d3404a5a01295805a4901690405a390168c40394d01e5240394501e5040793d01e4e40793501e4c40592901e4840485a0121580684d01a1149903d1700d620240 15 32767 6 63 11 2047 22 4194303
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x11e79cfbb5916b00c6418c02d124c3893151c2a3803d287418dc31b802bae1fe016a000b 0x12d1c04b4301293c04a4701a8fc06a3701253c0494b01251c049430164fc0593b0164dc059330164ac0592701213c0484b01211c0484301a0fc0683b01a0dc0683301e0ac0782701607c0581b01605c05813012d6804b57012d5804b47012d1a4f34501297c04a5b01295c04a5301293c04a4b01692404a4701290c04a410168ec05a3701257c0495b01255c0495301253c0394d01252c0794901251c0394501250c0494101e4ec079370164bc0592b01649c0592301217c0485d01216804857012158088553281500484f0121340484a01211c0484601a116510440220dc0582f01609c0781f01e05c04b5e012d3805a5901694405a3500e5740795900e5540795101e4d40685d01a1540484d0121280484602211408844016d6805b5601696805a560164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40682501e96807a5600e91407a3e5688c80395e01e5680795600e548039459304f95913201e168078560220b40782501a0740681501317a4f35601297c05a5b01695c04a530169164d23901257c0795b01e55c0495301e5164b13900e4d40792f0164ac0592755c48c0485f3a016808857022158068350220bc0582702207c07817016db20b36081495005a443201520b368016d9005b44012910c7054016d6805b56834d2805b4601292804a4601691404a440168fa0b23d0164e55613100e4b64712900e495531210161680585601a0b40682501e9b1a526000e591a015401e510c60546949a007a6401e9100396c012510c505401e96807a5600e935a824a01e91803a4501e8f95523200e5780395200e5340494a012518079450125124313e54c4c80792e6944b40785a01e1580681d01a05404b5f012d7804b5d012d3c04b4e012d0805a5f92496e0925901695e4825391894404a4f01692c05a4701290c05a3d8548ec05a370168d40795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0793d6dc4ec0793701e4d40792f0164ac0592754848c0885f01a1740885701a1540484f022134e704a02211cc9046022114c40440220dc0882f01609c0881f01e05c04a4f01292c04a4701290c0494f01252c0494701250c0592f0164ac0592701648c0484f012128048470121180582f01609c0781f01e05c04b4601253c0494b01251c0494301213c0484a01211c0484601e07c07817 15 32767 6 63 11 2047 22 4194303
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_18 (Nat.sub p 576)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 594 bds_27 (dagTraceF m_27 s_27 8 f_27) (cur_27 0) s_27 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 594 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 594 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := nj_27_18
theorem lb_27 : LowerBin m_27 s_27 g_27 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffffffff
def s_28 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_28 : Nat := 0x377f777f
def ep_28 : Nat := 0x40000000000000480008000000000408000800000000322022200000000004404440
theorem epk_28 : ep_28 = edgePack 0xffffffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_17
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffffffff00000000
def s_29 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_29 : Nat := 0x1557577700000000
def ep_29 : Nat := 0x4220000000000042002000000000040202000000000010020222000000001554544400000000
theorem epk_29 : ep_29 = edgePack 0xffffffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_16, s_16, 6, g_16), (m_18, s_18, 6, g_18), (m_14, s_14, 5, g_14), (m_12, s_12, 5, g_12), (m_2, s_2, 4, g_2)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_18
  · exact lb_14
  · exact lb_12
  · exact lb_2
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0dc0ad836c0b215902c815c2ae05702a07500a8054029834c0a605302981481a405202901480a20d10288114c6c794880a6001 0x7014078d40060140140501b24c01049018250040550162400548e00f13c0449000c24001c9001224a0409180f23e0388c80d14a02c5180a13e0244c80804a0181180503e0100c82835a098d582534e090d08222560809381f15a0745581c14e0685081912905c1581404e04c0f80302441517d0445b3f915cf84533c8d7cef3573b0d3ce734739097c04a5e38896cdd25a35c95cc32562f094c04a522e093ca824e28c92c03a4a28091c03a4627490c8a2422248ec8223a1fc8dc6e2361985585a14e1204d83b0560a413802036f20d3fc734beb8d1f8f343e2893f73247d448ff4c237d1c53f27147bf04fef713795c49e4b04f87811de503f7640dd0b02700405c0001f 13 8191 6 63 11 2047 22 4194303
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c83714d198130250ca0941282504a0941206404618c1182304608066ccc0961244404610c010420011801 0x1f92e3d250162a8dcd6639a8c625d4c4aa1257824a74514909285105041c9d03936862550849a082f400467c07cf0099c8a803a38604b8b0901591c0a13c748b4e1159b9ad363564a47ad48d424af0495207294d05241ca3331410726cc84a988932f0565c09cb40d950130d034180489cd4058120a0242c098240d118a81005436280844e0781e08124 11 2047 5 31 11 2047 19 524287
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0370ee092718620c027c2e89d03626c0c0d70ac150498530222440880278210400801002000200000000 0x74719516b1a2b6235ac26ad588f7011a8495e092a40e52af8a483946bc2820e4dae8955c1267c0acb813ad81b140262406844092c1a8100241e048b0130701a54150160a930502909c0a03c100481c05279a8060140a0293093020125935aae6ad58d3aa9a153256a249d4056a70ab4d14e96285284a5e02b2a04e9207c0c0901ca404a50 11 2047 5 31 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782f05e0bc1516a0540a8138e704c1943282504a0522985302604c098120a400620801000100000000000 0x1f5cfad43e25cf6573d05cf08d3b934ec0d02650078e0275efcd6bcb5609d4bab4e07d281f46e8d0b9a56e493b8a3ed055ae14ee04fa10566213b783e075202650c4d676b51d8976ba5509578254ed65242542d45041d3a074db492ad049b385e80119783e2e09b2150 11 2047 5 31 10 1023 18 262143
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4745d0331cc330cc2f4b4ad0b42d0b42b2a86a0a82a09ce70679635454150131485200fc300c003 0x9f14c8c35c9e3545e25c0393c3305c9c1449a3449924493144980444c2341b034933509225c782348f3448e2448d0449b45e974529634d953454b2360495e9415a91156049529014e8c14d8313a8b1361a036713444a244190447c1447814c7c25c782348835e87346692565d24e0495e8615a85156049528414e0394a039468314271135430563204e712388114c8004c 10 1023 4 15 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007086c26a16815c65825425405025004a34814804804804424404024003c21b11a01621601600a60a00a0005000 0x4b6cc13646a264c015cbf154be144bd13c44064a72388f2308e1308d140bb344a62588c25003a44ba144b904404b44af2449c35cae2349334cb523478234ac134aa0348f23caf24aae2468e23cac1288d24caa128b745ab645604b5eb435ab335604b52a434e8c34d7523db223ab1236b0235ad234ab1364d126a90361c026a73449f144a635c03b545f25ca5144a413c3405c9025c03a489e240a215ca105c 12 4095 5 31 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec18ab10620c4188310528a4130e12c207c4f81f03a2740e81d03a060ac01802c2580b014103304000400000 0x50236e1156d6155df14e0394a03946941428613ade1361f036dc46cdb460da36c04a6cd6258c1250d916cd806c9335cd125ccc25003b5cd025ccb250c915cc605c4f1261e026d125cd0250cc35ccb3507c25cc815cc505cc9250c8150c6250c5150d645ebd45dd535e03b5d03b5cb435903b55d4352d3351d2350cf25ece25dcd25c79255ca252c715e4e126c405e1d026c215c 11 2047 5 31 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b72ca584a1905189ecbd07a0e8dd03a066ecc181a79486900cd981300600c00f91e03c05289108a04c08001 0x81b6c8126c01e6801e6480a605b24c01e448016c3194c7f86c1c04c01e484d24049b4001d484c94001d484c1407eb4401e584ba500264c7e2487da44026407d1447c84401f4c7b3403e24c0265c7ba587aa5402650442387a154798542a234025341183478a6c432683ca647826039a342b9642993413064110342923401d341083401e584b2503aa4c7724876a4441a40392342b14c289341284c100343c24475a5c01e5801e547525001e484aa4043a387495c7405c71a680266070a5473154728546115471b6c6b36435a640253c2286401f5c49b503e25c70234 11 2047 4 15 10 1023 20 1048575
def cc_29_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc415146881440a00d002801400a0050027833c09e04f027813c09e04c0dca65e22e01700a845402a00d201940c0060000c000000 0x8f928018152326b3283510252f01293a4e49204a429312080e8e80746d2515e920a34884fa420ba1d055900169080963c02b1b2508a92e43c9021c4700503c8e22d46915a326b5183560252f012948074951724901d234589040746d14156898a74484d83807b11035880168c40961a02bd345fe922df3115f8c8a7c335f025af704d6f786b5b6357d11ab66cd4c096a59734fc39a7608d2c076957f34701da35f0d0ed668565256ad92755457ea42af4e14fa40a3d1c4fe7c27b3b1373709aca44963a0ad0c04e0100b00ed321249803a5c8512c420950074a003a484d92041c5520c0a8b725c01d2a2d09300b49005a444a120194570c42983a05c1b826190930072883904c 13 8191 6 63 11 2047 21 2097151
def cc_29_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fe709c2438c621809f1749c16c59260562581425014044d104402f0441004010040100040000000 0xa3356a2b4e0265ea225aa1a5602652a124e01e4a01e46a0a42a015e9f94638126900568804e9ea4c3813c9e04c09014088149cb5008014078148784c0701406814060149a35005814050149714c04814981500305497140969380283c9d35a9c3569bb4e9b3429aa5a99a569924e98a42979569614e9592e8f0568684e9503e0181401e4891a5c 10 1023 4 15 10 1023 20 1048575
def cc_29_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409409406f36e06e06836806805a75a05434293e238338022b2012002002002000e9083080080080061041040021001 0x2c88b562456b09ad580d58094bc04a5201d2557c9240748d5e24101d1b4dc4f6ba26b4512d39092c8815a2609d5c0361000b00ed72b26a07b15c025ae568d62b06a804b50ab92a5004f2ac0a93013402492060052a86d9443683c9b254cd82704c868134978920741902e0292e1340b00a4b44d0072481501401dac544d40ea69950348a79a2504d026e4985c134960920701302802877134a69ae00ed60076a94c35001da452cd02944b93f13ca482e1c051256268130143d8ae1dc4d0f62887714c 12 4095 5 31 11 2047 21 2097151
def cc_29_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81886c2d80ac3582b05609c9382704e09452064048090108e1026e482901202404800c41002000200000000 0x2fc4996d45cbea2a578d70074991605cbd9225e4d12e848978144bb8225d0d42e62b877134b81a25bc512dc0897a45ebb22901297aea4b572256025295c493ada49b5114da58a2cc44d68225b6c1251200b00e922c26b36a3510252f01293ad249204a42b412080e8e80746d6715d9c0aad184b4e624b6605e920234500f84402d63250 11 2047 5 31 11 2047 21 2097151
def cc_29_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008007086e16a26815c65825425405025004c24c04634414404404404024003c21b11a01621601600a60a00a0005 0x2636681192d06c99f25ccf12a6749333824926064b8118618922de4816e240c29ac5b4d40076899a244cc8a2660110096898c144bd9ae62c4d2e869994134b811e6404a32046877134c481a5bc933186958b346b71266240a32c8b595456025af64cd6b246ac04b52c21a75b4d372246c7513dc789d6384db1a26b8a13499092e200d84a02d7e244c30a2615170078a95f35cc212660c4922e0b97135c01da45f4d03024b98005c 12 4095 5 31 11 2047 21 2097151
def cc_29_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d8315620c4188310620a5148261c25840f89f03a2740e81b13606c0d81b036058ab016028206608000800 0xdf89a70095b6a4abbe24e01d2500e91aea48535135a2096ef44945002dbb46cdd230012db36a6b1a0350dc9366e05b36e0d97435cd70ae6a4540076b9b025cd68ae6a05434a0b9341251380b6c09434e2a1ae25cd69286a4d73506a1a725c3d8ae6901734a4a1a4050daa2f675177686bc03b5d01dae64cd64076abb3352d91a8ec4d435e4bdac15ed58aeea8570f22aba615299892e8c1784c02da125c 11 2047 5 31 11 2047 21 2097151
def cc_29_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03601ac1c44c08a0010007c13e01f00d885852c01486a405202900f167803a09b08c845c21c48e007002451008314006000 0x3b126780d70076b003b54ef9a800ed23bc681dd25cee0ae76c0f0078be03c5e01e2d817168078ae03c5601e29813148076be03b5b02dad00ed5c076ac03b5302d2f81695c0749fe324d01d2380e9140747e03a3702caf81655c0729fe114d01ca380e5140727e03937ed0938161580709c0383e01da675c530076b9d8358eb1aa00ed40076917a340ea92a7501532c6b803b54c99a6016d200b68975340b212e584932380b91904cb19a600e91236099d136c01db400ed93a06c19534c01da273c9b2c4499ce16ce6836468132e868003a48bc92000e922f048003a48bb92000ed62ec6a004b4ce59a4728d1009681c9244e40a271c113846d004b60e01aa714953880a9a1254e12366d5192d26c804a4c9383200ed72e86a07b15c 13 8191 6 63 11 2047 21 2097151
def cc_29_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8001d0c7305c817105a87670d981660198062117c35f017815e017805e017415d0144c4f093034c01300412c7641d003ce0f0004e0004000 0x1317a0445a80d15804c52808d6a013568009599124e7fc8f9fe14d7a0514350160c00500493400e951fc36c2d0da1f13647ecd81ed1347e81b02f0147b0511f50340b80508e2447dcd71f62342ac511f50342ac4f0038540b40500385c012d4004c5e7c9169f1456013149f035a7bcd59ee24d7a0915ed1562ac539ec13e4440990f0340b00510e03400e0902b01400ed61ea3501d4d31e93487a0d11e73404c89304d14c0c40d10d0240a805003c5f01716e1d45a00f15e1b45601714c05b5f012d7a1935b854d6a1335783cd5805b53012d4805a5f82c95e0a24f00e91e0623f61c8f6052377f48d40595f7e455df814f00e51df413f2a04f5f31377ac4d5e61270161780384600e0d90c0260a405805c5a00f15804b5e016d6805b56012d4805a5e00e91803a367804f5e41357744940585600e13805c5a00f15804b5e016d6805b56012d49e023d7888d40595e00e518039367704980585600e13876034 14 16383 6 63 11 2047 22 4194303
def cc_29_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc915442a010538203b19d80ec07602e356829874c026013005cf2c09504a0234714189044802400a2020c1000410200100002000 0x16d7c03b5d924d6e15359016d5c03b55920d4e45351012d3c05b4b016d1c04b4391097e4125d8f495da225501293e3a2478d08fc05a378cc57e3015d8b055cc315501253e2914788c4fc0593787c49c0485e012138058364740983b01601317805c5d85115404c5200ed5803b55012d359624d808914b714d7c05140485e00e118058364700983a01600f17805c5d00ed7a1c35d012d3804b4200e97803a526548f60123500e578039522d84f5ef13500e1780484e00e0d91a0260e005805c6c8491921a35c012d30038440160d005b56848d5405b4e860d359323d85c8d4b413d8584d40485e00e118058364640983701600e11214458012db212358016d400386c0161700383484917805c5d00ed7405b49016d061125d80c9561015d7c45540585e00e1700484e00e0d9180260d8059150240128d003a54838db19336880cd920d3608008d20c06c450091ff24481c0d1130245c0d120935c6449120813481c0d19123c00e1511202400e17004b50 13 8191 6 63 11 2047 22 4194303
def cc_29_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x880f99f03e0766e85c8b816e2d857bac3580b0115220422840db1b036060cb89612a2504988c718030049809 0x9011b005b6c8fcd81af25c8f85b23b06c8f09723b06c4900912302400e9700483400e91004a508e4db1933688e0d92373608d89b235034488090c71640121304101400ed363234900ed1626341888936312458ac558c71468944f9210263245722f46c016db22e3608b49b0c715c8a81b22b15c8a81b0400140fc0500395c0120d003a440129422836c2d0da227364898d822516c8900d03e01447c0d0048240f40522236c884da079364880d8133264138590420344780903c014 11 2047 4 15 11 2047 22 4194303
def cc_29_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa002800a00244f91024408e0db226c0180c600150c5401500510d4405101401491ca6029008c61d187401d0038f0b0c2c00b0004a0100001 0x12d7a2135a984d5804b52980d3803b4a00ed19e734297c95a5e24e97455a5c14e934179db0461bc0da5a24c9645306f03cbc517ef045bba915ee4453b84d7c04b5eb7cd6eda35ab50d5ec0356ae4d4c04b52ad4d3ea534ea80d2c03b4aa74d1c03b46a68d0e89342a0c95a7924e9c055a6314e93017e1f05779813dda0479880fe5b03d9600dc6e0354a40944801500ed7405b5900ed5405b5101297804a4e0168da5615d9405564f1250121180583e00ed7405b5900ed5405b51950976502550125780494e0164da4e1260121180583e00ed72513501e81707a244012d7252358940d5004b5093c9524e1549340f004b5f012d6c04b57012d4c04b4f00ed3404b4b016d2404b4700ed1404b43012d0404a5f01295c04a4f01293404a4795491405a3f0168dc0495f01255c0494f0125340494794c5140593f0164de4c127012158048460160f805c6c86118003b64928d500486c0160d21846801719003b6c0121b0058440120d005c5a01715803b5e016d3a1834d8dc8f6472358984f646135012178038460160d8048344a0098470166bc9900484c49409003b4d90cd2403b458dcd063c2566bc91a3623e88853642145118059b025c 14 16383 6 63 11 2047 22 4194303
def cc_29_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008008005b35815805805805805805615603513403403213203203203203203013003003000b3043021001000 0xa0916a804569fcd6a7e35601297804a5200e92a7d24900e91a7c24100e8da7215699853a7b1364c80f67a0359780b47202514405403a489cc9726c3599e0d4404a5e01293a7724901290a7624100e8e803a369d457a741469c84fa7105d1381565d02d1a00952f0159b89426825c9bd16a6d4569b0d6a6b35601297804a5200e92a6a24900e91a6924100e8da6715699853a651361340f6640359700b45c0254b00546f0444a8090490141e817076034 12 4095 5 31 11 2047 22 4194303
def cc_29_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc191720621b0b602b0d60ac1582724e09c138251481901202404238409b920a404809012003104008000800 0x28f35c00ed229b340a7c9729e15ca709328b45ca6d1527c35c00e9326915ca6491297344a4891296144a5411292350a4417076034a38d128d144a301129845ea5114804a5ea4c96a9025601294a8f24ea2c935ea04d7781153603579c0b68a02515405403a489fcd668835101297804a4ea1c92404a42a1890403a3a00e8da8515e9d051a6713ea101753305597c0b47302514c05681250 11 2047 5 31 11 2047 22 4194303
def cc_29_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d83b0760ec19a320e21bc549a714a294118a304227c4f81f03836c2d81b0360644444800c218030003000 0xafc97004c6caf919286364af4972bc254aec93276164ae80928e230a34902a4248a30902a3358a2cd4003b44ae0912b7144ad811004b44aa01129935ca9c0d29234cac80d28e23cab40a28d24cab00a2ad234ab04d076034a30932a834aa9cd1ab445aacd15804b5eac4d6ab0356012d4aa234ea2cd36af236ab84d87503daac0eaaa036aa40d6a60344dc09456015a70912a4044a8d17003c549f4d72a224c9a8572a1024 11 2047 5 31 11 2047 22 4194303
def cc_29_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec7d83a0f40c1580300600c0180284500947016003c2780e09c0342680d0181300600c018030060099409800 0xed72923501e8172dd034b7895ad3255b7093803a4a00e91a932424e80d62102db6c09459015b651b2d8460012db2d3358af8d42d726cb585b2d506ca48d72ca05cb1414003b5cb38972cc15cb24172c40504e409458015b38942c3050b30942c2050b28972c9250b14d72c4350b0c972c215c1e8172d345eaed176d235e00ed7403b5cac4d6403b55b44d4ad0351b3cd42cd25eb2c57ac805eb1c176c605c1e4156c10524e009457015 11 2047 5 31 11 2047 22 4194303
def cc_29_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xab027cc7b91ec06d39b405f38f623d00f403b08ec03b00cc82928a40260c98026009801b2c6c01a0460216085020b242c00b001850504005 0x30145ac0115804b5ebfcd6a27356012d4afe23d53c8d664126890159f504e2a40f803c5f01716f2645a00f15f2445601714c05b5f012d7b2235bc78d6b1c357c60d5805b53012d4805a5fc5095f1324f00e91f0f23fa948f70e237c188d40595e00e5180393698c4980585f88c15df804f00e11f0303f2a00f702037bf40d54e02716805405c5a00f15804b5e016d6805b56012d4805a5e00e91803a360165580394e5340f6fb03552809404c5e01716805c5601314805b5a00ed594d24dbe49140595600e4f80585e00e1180383652409803c5f00f17803c5b01716803c5700f15803c5301314803b5f00ed6c05b5a00ed5c03b5600ed4c05a5f01695c03a4fbe893403a4700e91403a3f00e8dc0595600e5380393e01617c0585700e13ef804d00e11c0384500e0fc0383752009c03b4cbd413003b5cbd8d62f435400ed4003b48a60d02f3254bc8552b435c00ed52b134c016d2005b44a4cd028225c9fc9326f15c9b05328134c00e9126e14cbbcdb003b6800ed92ee360accd3003b44bb49b28024cbb05b26d14cbac1b29234000e9229724000e9229624000e9229524000ed6294350012d32e9348ba0d1004b40b9c912e6144b94112e0368012d82de354b8c952e2154afc952e046cb4d1928736401293277164 14 16383 6 63 11 2047 22 4194303
def cc_29_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x85b045d3ba0740e815faa1522a050b9e33a2740e81942c6580a89502a0504a01401181c43803400600000000 0x5b56c6cd5405b4ec84d36b123dc808d40495e00e518059369b0498b403dc7c0d46201500e5131d458012db31b358016d400396c01657003934c6d17805c5d00ed7405b49016d071a25dc309540595e00e5700494e00e4da6b126c6417627055184056681240128d003a54c5cdb2b1368c30d9316360c248d31516c99c49308244c444d266124a38d131235cabc91311134c400d2af23c00e5526512400e57004b5001317b0d45ac3115804c52c2cd6b0a356c2495aaf24ec208fb0704d53c114600152341130535cc108d1ec1342a4110039442a40f05b014 11 2047 4 15 11 2047 22 4194303
def cc_29_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0752ba81d01e806e1b701b80d61ea07483a01ce0e606f8f703b805c02915480a20d10258ca6232819003261800030000000000 0x3b4dcfcd2403b45cccd0738256b3491b3223e5501373e0451b0056ce25ccf11b005b6ccecd82cd25ccdc5b33a06cce09733716c9d04927312400e9700493400e91004a50cd4db2b1368cd0d9333360cc89b3311349c84900495c3101906701400ed772e35900ed55fb3515509772d2559c4498c40568a8119fa03e3181732b46c016db32a360ca49b22b16c31017005b5f00ed774535bc78d6405b5700ed5744353d04d4404b4f016d2c05b47012d0f4025fcf497739257b0095404a4fcd891f3023f0168dc0495e012538059369c049b2f05fcb01772805730c1540484f8a411df903f0160dd5202719805404c5e0171771d45501314803b5600ed5404b4dad09370b245012578039460164da6f1262dc1370104519405403c5e01717403b5ec94d7404b4e012d0803a5e00e94ab323dc288d40395e012538039369b44980385e00e148b603dc000d4630150171b31b464c8cd7004b4c00e51005934 13 8191 6 63 11 2047 22 4194303
def cc_29_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd803600d80330ccb072c0c713103c403100c403100b832524940218e8601e0e56895804a312803e307a01e00606121848012000cf000c000 0xd7d16b5e456012d7b5d35acd0d5804b52cc455b1114eab84fb5c03d3b40d55d0255b81135a35c7fc8d35913462011003a446200f15c024d5916b55456012d7b5435a8e0d5804b52d4c4f4ed1359e84963505681c1398803e00f17c05c5bdc916803c57dc115805c53016d7c04b5edb8d6f6a35ada0d5f64356016d4c04b5201697803a4600e8d80595fcc055f1314f00e51f6113fa944f760137d6c4d67912501617e3405782813c03847d600fd8703dd5c0df5203556c094ec01701317805c5a01715804c52016d6803b5601695803a3e0165780394600e4d8eb04dd40114e901501317805c5a01715804c52016d6803b5601695803a3e3ac5374e1450161780384600e0d8e801600f17c03c5e00f16c05c5a00f15c03c5600f14c04c5200ed7c03b5b016d6803b5700ed5803b5301695803a4e00e8f80595f01655c0394fd3c5340394700e5140393f00e4dc0585f01615c0384fd341340384700e1140383f00e0dce701700ed7405b5900ed5405b5101297804a4e0168d8049460164fb4b05d5601555702500ed3405b4900ed1405b41d24935582450125580593e0121780484e0160d956026012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101297c04a5701293c04a4d01291f4a2450168fc05a37012558049460164f80485f01215c0484f01213404847d201140583f0160dd550270171b32146000ed93463540125b005934c851a005c6400edb00496c0165100493401716805c5600ed7805b4ec84d373323dd0c8d40495e00e518059360124d2781267ec0f7420351b4056cd26401253275124 14 16383 6 63 11 2047 22 4194303
def cc_29_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x91064408b1a20388022007e29f807d05f4077195624541140324cc802c18b002c00b001f34781171c5c017005c0083c1c107000c4000c000 0xb305737f46c016db37e360ce09b2cb15cdf41b004a5c68c1916602400ed777a35900ed560d3513c457779155a10495a30568ec11a0c03e6941737746c016db3763608f09b37516c68c17005b5f00ed778835bda8d6405b5700ed5787353e10d4404b4f016d2c05b47012d0c04a5e01293805a36e0c57f8015ddf055ec015501253f36147c504fc05937a0c4977b05fde0177740576881540484f8e811e0b03f0160dd650253bc05c04c5e0171776945501314803b5600ed5404b4d01297803a460168dab414dd7c516821256581375604559009403c5e01717403b5edc4d7404b4e012d0803a5e01293803a3600e57803952acc4f75e135a004940385e00e1499503dd540d5620250171b367464dbcd7004b4c00e91005a34016d5b67355016d3b6d34d01297803a460168dab113ddb04d67f12564c0f76b03558409403a44da516004b6cd9cd6005b5000e9b005a5c00e8d36745e01717403b5d016d2405b4101697803a5c01293803a36d98577341559f84976505d8e015560025a345136335cc208d2ae144d880d003a44ab84f27b124 14 16383 6 63 11 2047 22 4194303
def cc_29_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80b600d803582bd66f40bd02b8fae02b80ac0ab00ac02a829165831600150c540120c2880a0022187061c007000d3c2830a002800028000 0xed239f34000ed239c34000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e804bf9e12701213c048470160fc03837e740bf9b02772005c04c5a01315803b5e016d3b9923d7288d79813d3ec4d40485e0121580584e00e1180483e71c098f901600ed239534000ed239234000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e584bf9412701213c048470160fc03837e4c0bf91027b9405c03c5f00f17404c5b01316803c5701315803c5500ed7c03b5e00ed7404b4f016d3804b4d01297c04a5701693c03a470128fc04a3d0128e804a370128dbab235e908d00495f01255c0594f00e51c0493f0124f40493a0124dc04936e844d79a134b9049c0485f01215c0584f00e11c0483f0120f40483a0120dc04836e5c0d79003471809cf801700ed3405b4900ed1405b4101295805a3e0125780494e0164db8e04d3d4114f401500ed3405b4900ed1405b4101295805a3ee30534f51450121780484e0160d8f3016012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101295804a460168f80495f01255c0494f01253404947e345140593f0164dc0485f01215c0484f01213404847e2c1140583f0160dcf20170171b36d46000ed93893540129b005a34db51a005c6400edb004a6c01691004a3401716805c5600ed7805b4edb4d3404a5e00e91805a360128d31613de184d6881258340f7850355a809404a5cb2c5928512400ed778235900ed5716351b2c55b37146c544f8f105de0415567025 14 16383 6 63 11 2047 22 4194303
def cc_29_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xba02e80ad36b40ad02b40ad025979602580893624089022408901c973bdcec03b00b0f2c00b002a08a802a00a020f643c00f0000f0000000 0x1717403b5dbbc977be25500e5580494e0165180393e00e4daec126408177bd05540005405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfbb14fee851c0493f0164dc0392f00e49fb904fee011c0483f0160dc0382f00e09dce01701717403b5d744977b6255408577b515500e1580484e0161180383e00e0d9cd0263fc05805b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfb314fec851c0493f0164dc0392f00e49fb104fec011c0483f0160dc0382f00e09eeb01700f17c03c5e01717403b5f00ed7803b5d00ed3c03b4e00ed2c03b4900ed0c04b4200ed0403a5f00e97bc425defc97003a5700e95403a5201293c05a4700e8ff7023d00e8dc03a3500e57c0395eef0577b715c00e55c0395500e5480494f01651c0393fc904f40393700e4d6ea12700e17c0385eed0177af05c00e15c0385500e1480484f01611c0383f86c0f40383700e0d5cc0273f805c04c5a01315803b5e016d3804a5e01295805a4e00e91804a3eeb44f6e8135b9c497ac03d7280d5c902500ed23a934000ed23a634000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937ea84bfa812701213c048470160fc03837e9c0bfa50273f405c04c5a01315803b5e016d3ba323dba08d40495e0125580594e00e5180493eb9849ba203d3ec0d4fa015 14 16383 6 63 11 2047 22 4194303
def cc_29_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x2840a10250d940250087361c08701e8d52a092e240090017345c017005c01700017 0x4c5e012d6803b5600ed1404a5e00e93803a36f44536f4145bcc497d004d758115d502501317804b5a00ed5803b45f38936f42450125780394e00e4daf2126f341350804541c05404c5e012d6803b5600ed17cb24d758917ca14d4205140485e00e138038367500990601600f17c04c5e00f17403b5b012d6803b5900ed5c03b5600ed4c03b5100ed1c03b4600ed1404a5f01295c03a4f00e93403a47f3c91403a3f00e8dc0495f01255c0394f00e53403947f305140393f00e4def112701217c0485700e13c0384d00e11fc904500e0fc0383774c09d0501700f17c04c5e00f17403c5700f15404c5301314803b5700ed5803b55012d3c04b4e012d3404a5f01695c05a4fdc893403a4701691405a3fda88f405a370168d40495f01655c0594fc98534039470165140593fc784f4059370164d6f012701217c0585701613e1d04d00e11c058450160fe1503d0160dc0583574809d0401701717403b5d00e95804a4e01691803a3e00e8daef15df18556ed125744177c505573c09405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfc314ff0851c0493f0164dc0392f00e49fc104ff0011c0483f0160dc0382f00e09d03017 14 16383 6 63 11 2047 22 4194303
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_30 (Nat.sub p 960)) (cc_29_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_29_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_29_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_29_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_29_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_29_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_29_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_29_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_29_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_29_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_29_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_29_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_29_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_29_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_29_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_29_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_29_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_29_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_29_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_29_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_29_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_29_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_29_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x3d029be804df2522f9a937cd09be4945f2926f94537c908a00b4f005a5f8a557c50abd7a5df00a7f8051fc009fe0047ebd2e77a957bd0abd795dee0a7f7051fb809fdc047ebcae76a957b52abd785dec0a7f6051fb009fd8047ebc2e002d1fac27bd603de411af4a4bfa9681d2927e9417f4cd03a504fc8234e891ef440f79026bcd92fe7da073649f9b05fce340e6c13f204d39847bcc13de401af224bf95681c8927e4417f24d039104fc8034005a1f1c1378b28bc614de2c2280293f896a9ba35bdd1a9f0a4d78506bba351dd0aff02d67810abba15ddf6366fad837d0d9ba157dd02fef2d67792abba05ddd6366ead83752d9ba05700523ea516b716bba9456dbdae6a4d6f6b69bb5935dac1aea4d6b698b1a9357d962f6ca577650bba9356d89ae6c40d35227fa9137d722d6b915b5c6b5ae03dd489aeb2d7359269a903fd481bea716b538ada9b5ad4c9eea40d40147fa8045d34a6e9c5174d09a00a37d2c2ee909174949ba4045004a7e8cd53286b794353d091ae840d7286a39425fcf9a4e7c117284bb9d46cce9b06741b3284af9ba5ccdcb665091f316d998b64cc5b06629b3312699423fca02fe5ad672d4ab9405dca636652d83294d994057004a3dfb16b256bb7ec56c8dae5fad6f1f69b8fa35c7c1adfad6b1d8b17eb57c662f632977190bb7eb56c55b662ad83152d97ea57bf527e20d731026988034bf51fdfa8df078b583c56c1dad60ed5b074ad83a3ec1c26dfa8d7046b982234bf41fdfa0defe8b57f456bf9ad5fc8f6fd06a0093fbec1adf0936f948b7c04d0049bde4d62f509979354bc92a5e4552588bf2c45bbadb65d6d82eb4d97596cbac364b115ee569172b44b95225ca512e50892c453b892a5c4552586bf7046c961addb695add0696da4eb6c12cb0d6ad58d96ac60b55365aa5b2d50d92c357b062f582d7ac16a560b51b05a859c942c14bd66250b04af592972c94a16085eb042ed82172c26b961350b092e584572c10a52c356afd2e575192ba4b95d254ae926574092586a75b244ad8a256c1125869f5345aa9a2b5640d2a66b553356a991b54c4daac46956134a981d54c0daa606b53b4aa9da354c0d25869d52044a862e542932a10492c34ba792e53c5725868f4e24ca6e2a4b0d0e994894545ea55a252a5129508945452a292d522d42910b945256a2927518d128c28946044a2926d140965868542351a1124d08906842bd4205d9612b4f516a814a13d4569e9ad4f4d5a7a4933d2419e89b4f40d65849d38b519c524ce2906712bd389469cd2e4e24fa710bb2c1569922d4dc942648ad3235a991ab4c8926644833425c990ab4c853a6426d32035960a74b00fe5c6ad2e34e9712b4b893a5c2ad2e14e9601ecb2932592992c03700493cac5764c48b2a25d930a2c9ad62516a126b549352a49a5524d0792612700427c94d521f6b70fb539191ac8c4d61f6a30fa5f909a4c845161f4bb1f46c8f9b047c5b21f4af1da5c8ec3643e91e356d91ab648d5b046a9b2350690fa3f87cafc62d263148b0f95d8b63645ad822d4d90f9578a8ae4541b21f28f1236c891b2448d82242d91203487c9fc40db2206d11036087c9380211de68b50e35d79a2b434d71e66b70b34d8591ac2c4d5e66b50a458799abc2117a104bb0815d799ab418db20c6c10606c7992bbcc93e076b90393481c1a3cc8fde646eff45a7fa2b3fcd69fe6acff2567f91f3fc535e646afd36c7e9b03f41b1e62aef314f7d5ae3ea8d1f5068f313f7989bbd9169ec8acf635a7b1ab3d8935ec2acf613e7989abced41e7690f3b4479da03cc49c0107ef213576926bc48d5da29aedb5c76da83b6d01db4b8ed95c76c1e3b449c0106eea35875ca63a8d51d44a8ea0544322fa1916dcd6d8e6b607353639a5b1cd0d88645771da438ed11c7488e394471c2221914dc44a8e2054431afb851b10c6b6dea566fc9a37a939bd24a8635a6de3636f181b74d8db96c6dc36218d5da38bcd1b5e68da9346d45a36a0d825068d2f35a971ad4a0d195e68caeb46571a76b8d3b5069d2e346549a44a0d205068c2f218d59a14b8ce4646712e3389519c498ce124431a9b3091198288cc044431a7b11169888acca134621ad310d598846cc82346209d3104d98826ac5b4a62da33104d189050c4036431a730c511838b8c1a4c60c92218d2d804b8c005c431a3afc9317d8a8863435ed222d917977688bb9445dc222d91496c4b4b9b505ccae2d89596c49cb73445b8a22dc1116c49ab6125431a12ccd4566492b3241598aeacc1790c4acae45a58d282b91595c6b4ae35657124ab89055c26aae036431272acd61596a0ab3545592a2ac1510c2bea9b6c54db021855d4f6a0a7b4853da221853d496b8a4b50525a0292971490b8861474309fa7ed593f69c9fa5a4fd2b27e9393f4849f95e4fca32184f53c4989e04c4309ba54d69396a0953564a9a7254d092a4b49a3504a92b2549392a484981504a8ab25a5012d2709514e4a8972540f90c24a8f35147924a3c9051e2bc8f14648d2e23c4f91e0ba8f02d47d2823c0550c0ac86c5a46d2821b1590d6b486b5643524a1a905154b886956434a721a4d90d06a8682d4392021c8e10d02a8604e00413a0c9610949883254418aa20c150028be0145b3fdb61fe9b0ff4c07f96c3fc3600515cf96887ca483e5221f2510f9088014533cd2c1ecd00f34a8799543cc2a004d7cf04d878260009ab9da920ed4880134f3a12e1d0940e82b87405c009a39ca550e50a80125f38db600496cde2ac70234378a71bc4d8024b46c46c362301b0db0d82d86c06c0092b989178c46bc62352311a8988d40d04b8682503112f188974c44b865b5c32da8188948c84a064150310af18a940c52a06205e0092b184570bd6c85e95c2f4aa17a510bd278012532e5a2172510b90880124f2a62d153158b546854b5a2a5ab1528e8a946c54a352b92515c918a9468561282a49b1544a0a906c0124e29da2148d70a42885213c00925942570a10b80124727ca613cd50024864e14422e2f130d10984884c04422e29116d348b68a4595a249a81249708b2ac4594e235a211a9108d0884594d22c9b0049080247641b5e20da3106568832ac4194e20ca10048e8802984004c0091b8ded687a6a03d25c1e8ae0f41706f6ac3b2341d89a0ec0d06f69c37b421bd2b0de9386f47c3793e1bc1f0048d8676a233a5d19ca48ce504672543392619c2f0045585b8b43215016e2b0b6d685b6ac2da3516ca48b65045b2542d92616c1b004538496b42c350125ab092d38496842a1501252b0a44e04949c2495a13da80925584929c2624c124a10924a44907c011360f1a88789743c2921e1410f0950784983c0bc1e0460fd2e0780f83d4a01e0260082b055168392a0154560a9ad054d582a46a151490a8a08544a82a24c1825c0a82b0541382a06c15a400ad1c0540980209c01b5a09da8006d580369c01b4208ca80069582127001a4e00cad03cd40032ac0194e06d26006508032520c25000c2b02a900154700184e00c1f00892811480022460111f0088c80429406240010a30084f8042640204a01d200081180407c0203200c120040d80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 978 bds_29 (dagTraceF m_29 s_29 8 f_29) (cur_29 0) s_29 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 256 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_8 : treeBlockF 256 288 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_9 : treeBlockF 288 320 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_10 : treeBlockF 320 352 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_11 : treeBlockF 352 384 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_12 : treeBlockF 384 416 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_13 : treeBlockF 416 448 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_14 : treeBlockF 448 480 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_15 : treeBlockF 480 512 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_16 : treeBlockF 512 544 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_17 : treeBlockF 544 576 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_18 : treeBlockF 576 608 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_19 : treeBlockF 608 640 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_20 : treeBlockF 640 672 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_21 : treeBlockF 672 704 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_22 : treeBlockF 704 736 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_23 : treeBlockF 736 768 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_24 : treeBlockF 768 800 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_25 : treeBlockF 800 832 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_26 : treeBlockF 832 864 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_27 : treeBlockF 864 896 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_28 : treeBlockF 896 928 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_29 : treeBlockF 928 960 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_30 : treeBlockF 960 978 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nj_29_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_7 (fun _ h1 h2 => treeBlockF_at nb_29_8 h1 h2)
theorem nj_29_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_8 (fun _ h1 h2 => treeBlockF_at nb_29_9 h1 h2)
theorem nj_29_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_9 (fun _ h1 h2 => treeBlockF_at nb_29_10 h1 h2)
theorem nj_29_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_10 (fun _ h1 h2 => treeBlockF_at nb_29_11 h1 h2)
theorem nj_29_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_11 (fun _ h1 h2 => treeBlockF_at nb_29_12 h1 h2)
theorem nj_29_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_12 (fun _ h1 h2 => treeBlockF_at nb_29_13 h1 h2)
theorem nj_29_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_13 (fun _ h1 h2 => treeBlockF_at nb_29_14 h1 h2)
theorem nj_29_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_14 (fun _ h1 h2 => treeBlockF_at nb_29_15 h1 h2)
theorem nj_29_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_15 (fun _ h1 h2 => treeBlockF_at nb_29_16 h1 h2)
theorem nj_29_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_16 (fun _ h1 h2 => treeBlockF_at nb_29_17 h1 h2)
theorem nj_29_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_17 (fun _ h1 h2 => treeBlockF_at nb_29_18 h1 h2)
theorem nj_29_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_18 (fun _ h1 h2 => treeBlockF_at nb_29_19 h1 h2)
theorem nj_29_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_19 (fun _ h1 h2 => treeBlockF_at nb_29_20 h1 h2)
theorem nj_29_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_20 (fun _ h1 h2 => treeBlockF_at nb_29_21 h1 h2)
theorem nj_29_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_21 (fun _ h1 h2 => treeBlockF_at nb_29_22 h1 h2)
theorem nj_29_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_22 (fun _ h1 h2 => treeBlockF_at nb_29_23 h1 h2)
theorem nj_29_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_23 (fun _ h1 h2 => treeBlockF_at nb_29_24 h1 h2)
theorem nj_29_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_24 (fun _ h1 h2 => treeBlockF_at nb_29_25 h1 h2)
theorem nj_29_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_25 (fun _ h1 h2 => treeBlockF_at nb_29_26 h1 h2)
theorem nj_29_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_26 (fun _ h1 h2 => treeBlockF_at nb_29_27 h1 h2)
theorem nj_29_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_27 (fun _ h1 h2 => treeBlockF_at nb_29_28 h1 h2)
theorem nj_29_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_28 (fun _ h1 h2 => treeBlockF_at nb_29_29 h1 h2)
theorem nj_29_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := block_join nj_29_29 (fun _ h1 h2 => treeBlockF_at nb_29_30 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 978 (dagTraceF m_29 s_29 8 f_29) cur_29) i = true := nj_29_30
theorem lb_29 : LowerBin m_29 s_29 g_29 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def g_30 : Nat := 0x15575777377f777f
def ep_30 : Nat := 0x2228200800004220000040000042002000480008040202000408000810020222322022201554544404404440
theorem epk_30 : ep_30 = edgePack fullMask g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 9, g_27), (m_29, s_29, 9, g_29), (m_19, s_19, 8, g_19), (m_23, s_23, 7, g_23), (m_25, s_25, 7, g_25), (m_20, s_20, 6, g_20), (m_21, s_21, 6, g_21), (m_22, s_22, 6, g_22), (m_24, s_24, 6, g_24), (m_13, s_13, 5, g_13), (m_28, s_28, 6, g_28), (m_5, s_5, 5, g_5), (m_4, s_4, 5, g_4), (m_6, s_6, 5, g_6), (m_12, s_12, 5, g_12), (m_7, s_7, 6, g_7), (m_26, s_26, 7, g_26), (m_2, s_2, 4, g_2), (m_14, s_14, 5, g_14), (m_15, s_15, 6, g_15), (m_16, s_16, 6, g_16)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_29
  · exact lb_19
  · exact lb_23
  · exact lb_25
  · exact lb_20
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_13
  · exact lb_28
  · exact lb_5
  · exact lb_4
  · exact lb_6
  · exact lb_12
  · exact lb_7
  · exact lb_26
  · exact lb_2
  · exact lb_14
  · exact lb_15
  · exact lb_16
theorem sub_30 : ∀ b ∈ bds_30, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd107248c807047c006f43bc06d08b306b07ac02b00ac02b00a812a00a802904a402900a4029009f167c09f026c489499252ddc519014c001 0x484901e46c016d700ba6c00e9800d96c0125801012403e1b00f124016db01c35c00ed5003a380124e00d12403e0d00c12400edb011b6402c4900a1240615b003d6002e9b003a600365b0049600204900f86c01c4901636c00e8e00ba340124e00d9340144900f834048d700795c0445400f85c03c93003a440384a00f82402917003c5001e5700915003e1700725c0184a00792403e09003b4f05093c1324b04091c0d2430308fc0b23b0208dc0523302e52c0793f02e4ec0793702e4cc0792f02e4ac0792702e48c03c5f080d7c05b5d07cd6c1d357016d541b353068d3c1934b05cd1c1534300e96c03a4f00e92c03a4700e90c03a3f00e8ec03a3700e8cc0495b01253c0494b01251c049430124fc0493b0124dc0493300e4bc0392d00e4ac0392a00e49c039260124940412411d1bc4446b10519c3f4630c915403b6f00edac03b6700ed8c03b4f00ed2c03b4700ed0c04a6f0129ac04a6701298c04a4f01292c04a4701290c03a3f00e8f403a3b00e8e803a3700e8d804a350848d00396f03a5b80396b00e5a8039670265980396300e5880395500c5500394f0265380394b00e528039470325180394300e5080393f00e4f80393d00e4bc0492e00e4b40381603e050c535f30cd6cbd3572e0d4cac3452ac97ca525b29095ca32532708fc9b23b25c8dc9123324057c8a15b22455c881532044fc8013b1f04dc761331984bc5612b12049c021239f516e6a457994d6e53357904d3e3434b888d1e0a34380096dda25770093dab24b63c91d682435488fd3b23b47c8dcc62330041580003f 14 16383 6 63 11 2047 22 4194303
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x911a344861e0848201f847c09f00790de407901c8748a9182460110243050814104e873904dc2301cc003000b432d00b401f3811b0208002 0x272343a57099541653099443e0506a341a4d261243e0d0bb443691252341a533d1443e110f814e89b0ba5c165905934e89b0ba5c165905934d41b0f85c3b164ec51dc17a3124d41b058643e1734054260f05834f917bc452ecdb83b620ed343b45e49b84a62129344a450e8f43a3a0e8d84a35888d3816e0e5b7616c0e5a859660e59459640e588e95e0e56899560e548694e0e534994c0e52859460e51459440e508393e0e4f4492e0e4b7306e0e058f8149cd50c154c0d50b154284f0914428d72e46c1e9b2d260b05b0396020510f86c1851263444e9125454a88e07a34145503938a44d0f8341e8d261343e0d2734e94d08ba5e909487a3d1e8d4395d0e554393d0e4d4b92e0e4b6305e0e05b135fbcd6eb357a0d4e23451e97cba5b1e95cba531e8fcba3b1e8dcba330e57c395b0e55c39530e51441440e4fc393b0e4dc39330e4bcb92e0e4b4381616d91412416d913124 14 16383 6 63 11 2047 18 262143
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f993d0a780cdc59b03360268144e170e4d921b00b4086782cc0d825af83579eac0d4c32902508681809d9910a22003e186460b06138a16441e3800f 0x16d5901da407b44094903691074be099740d29812522f8a2049401f088165304ca2069340f6883691034a65c1441f088165104c1e05834ba8bd6d1485db75a3620f69a1ed14252684a450747c128f4251a83a32b22dc125a82cb3049621d2bc125684cab049520d29c125344ca60494a0b28c125142ca2049421726c124d41c970392db00dd951bf1a35e0467bc8c75d1543db783b6b0f6ce0ed8c3da783b4b0f68e0ed0c253784a6b094ce1298c252784a4b0948e1290c1d1f83a3e0947a128dc251a83a3307464125bc74b70496b092d41259c4cb304963092c41253c4ca70494b092941251c64a30494309284124dc5c9b049350725e0e4b81c96cd4640b6b826d603daa05b500b69026d01889030120a88c826de075b806b4c236901ed1035a02f1205c2400e8c1689804920a4af81edf02dbc05b74a26e01e9f01d380897c092e0ac4807c3e03a30542601248262b209b781d6e032d6035a806b4c9e6901ed1035a003a480f4881252044a2281201f08816d303da2271200d6981ed103d22089444a2403e11035262413013478168d118084d45e988a42edb82db505b66966c42ed784dad09b561d6a41ad383da689b4c0b69416d183da285b440d6841e9343d2284a3e0947a2253444a28393e0727a0e4b8249483922092428848250375546fa68d74119e7231c94550f6de2edb85db589b6a0f6ce26d985db18eb620f69e26d385da58cb4a0f68e2ed185da189b420f4de0e9ac3d3383a630f49e0e92c3d2383a430947e128f8251e8896f092d62259c24b18894f092962251c24a18393f0727c0e4f41c978392e09256124a41c91839220924284481f232312341d2f8265d0d0b20595c072b0265501ca80f81460469185b08cb20694c192883e0522a322f234072f00e5c0c8b20695c192a81a5301ca411944072803e051711a0995c0b2a86053064a20f814308d8169b02cb62c1241f0d90d5f05dbe03b701b4f8129c1591a4217c072f0165d01cb80e96c132c85c5504ca6059441f0f83e051ea2a03b60276a81a8d0349a291241f068f15901da40bb440949036911411a03978072e05459034a603948802880e5007c220f814 15 32767 6 63 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb33b3bae05cc0808100ff0df42b5a4506c9b1536025074a00920910521433c987708ec09c4538807004dc113610de416142c003c707800d080650003 0x171544da784b4b0b68e26d0c4d2785a4b0b48e2690c751f8ea3b1d46e3a8cc44a78994e092961250c4ca10893f09276264e8449b8d93609266224bc249588927092463a0d82e2f84b5b0b69e16d382da585b490b68e16d0c75a105b410b4be1696c2d2b85a532349e2692c4d2391a430b47e2e8f42d1d85a370b46a168cc2caf8595e092b61254c2ca90894f092962652844a38994609286164fc2c9f0993d1125e124ac4493849230b0bc171bc663709c6b138d4331a7fa3405c67138cc3318c76310cc61fc8c016dbc4db585b67136c616d57e9aa04b4f0969c12d348d3789a6b134ce4698c65278ba4d0b4960e9242d238ba45194860e9044d1f85a3b0b46e268cc44b78496b132d42259c4cb3049631129e265384ca68893f1327c124ec249c8493313264124c444978492b1124e1248c6cb6049601f0d846970252a06a4c092503e090262f86b5b1369e1ad2c4da386b43f64bfe896fc92bf82531349e2692c4d2389a430d47e268ec4d1b86a33092b61253c4ca70494b0928e1250c24a10493f0927a124ec249d049371326c124d424978492b0924e1248c4e3786c6b138ce1b18c4e2a89b6f136d626d9c4db186b4f1369626d1c35a184a6f134dc129ac253384a63094c41293c252684a4b094941291c4d2304a450947e128ec251b84a33092de265b824b58496a092ce2659824b184962092abdc55024a78994e0929a124fc1c9f0493b09274124dc5c9b0493307264124bc24970492dda8c8169701d2c09a54074a1d1190753e09a740d4980e9208d2203a400b4d81258392be0bb7c076e1c49f01d3c05a74074e0225f024b80f87cd88a81a8d0249c6b564076902ed10753e09a740d4980e923792203a4009290225107c2205a4c134881a8d05da206a4cd8488225107c2205a4413278164d36a2f6b4520769a0ed17513703a6a0b4cc0e988752f03a5a134ac0e948352703a4d134980e9282d2303a450b4880e9081d1f03a3d1b2dda458844a68894507274124e41c9b039310724c2e49740377546fe68d7c119f7231e7455076de0edac1db383b630769e0ed2c1da383b43074de3a9b81d3583a6a074ce269981d3183a620749e269381d2583a4a0748e329181d2183a420747e0e8f81d1e8896f092d62259c24b18894f092962251c24a18393b07274124e41c9b83936072660e4c41c93839261724b751902cae04958132a81254322320e97c132e81a53024a411944092800e9802cb66257c0f6f80edc06d3e04a70c22f8125e02cba049701f0f9711501d1c06934 15 32767 6 63 11 2047 19 524287
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xde69d5e2c837bab6b459ad1da26b9439940094009343920589247bb66eb46e806e806e026d8264a456b849363b38390838433705344b2a2921a213f706760019 0x6c5f09b5fa235e09b5d09b4f09b4e06b4b09b4706b4309b4203a5b05a5703a5307a4f09a4e03a4b07a4703a4309a4205a3705a3605a35a115f0595b05957a01530994f0994b09947099430693f0993d0993b099370d935069330392f0792b07927039239f05e06c5f03b5b09b4f06b4b09b4706b4307a5707a4f09a4e03a4b07a4703a4309a4203a3b09a3a07a3709a3603a330b95f0b95b0b9570b9530994f0994b09947099430693f0993b09937069330392f0792b079270392309c6f06c6b09c6706c6309c559e45409b6f09b6e06b6b09b6a09b6709b6606b6309b6209b559d35403b4f03b4e03b4d07a6f09a6e03a6b07a6703a6309a6203a4b09a4a03a4907a4709a4603a4303a4107a3709a360ba350996f0996b09967099630694f0994b09947069430693f0993d0993b04939099370d93506933049310392f0792b079270392305c6f09c6b05c6709c6305c5503b6f03b6b03b6a03b6709b6603b6303b4f09b4e03b4d03b4703b4503b4303b4203a6f0ea6e03a6b03a6a03a6709a6603a6303a6203a470ba4603a4503a3f03a3e03a3d1196f0996b09967119630994f0594b05947099430393f0393b03937039330392f0392d0392b04929039270d9250392303921038260f82405c5509b5509b4f03b4b05b4709b4307a4f03a4b03a4307a3f03a3b07a3703a330994f0594b05947099430993f0993b09937099330392f0792b079270392305c5509b4f03b4b05b4709b4307a4f09a4e03a4b03a4309a4207a3f03a3b09a3a07a370ba3603a330994f0594b05947099430e93f0e93b0e9370e9330392f0792b07927039230e83605c5f03b5b05b4f05b4e05b4b05b4905b4705b430eb4205b4105a5f05a5e03a5b03a5305a5207a4f03a4b09a4a07a4709a4603a4305a3f05a3e09a3d0595f0595b05957059531194f0994b09947119430593f0d93d0593b0593705935059330392f0792b07927039230585e05c6f0bc6e09c6b09c6a0bc699a46805c6709c660bc630ec620bc619946005b6f09b6b05b6709b6305b559835403b4f03b4e03b4d07a6f03a6b09a6a07a6709a6603a6307a4f09a4e09a4d07a3f09a3e03a3b03a3903a3309a3203a311196f0996b09967119630b94f0d94d0594b04949059470b9450b943049410993f0593b05937099330392f0792b07927039230ba6c03a600f86c1195c039540694c0393c0f81403c5f06b5b09b4f06b4b09b4706b4303a5b03a4f09a4e03a4b03a4703a4303a4203a3f03a3d03a3b03a3a03a3709a3603a359615f9515b94157931530994f0994b09947099430693f0993b09937069330392f0392b039270392309c6f06c6b09c6706c6309c5503b6f09b6e03b6b03b6703b6303b6203b4f03b4d03b4b03b4a03b4709b4603b4503a6f09a6e03a6b03a6a03a6709a6603a6303a6203a559225403a4f09a4e03a4d03a3f03a3e03a3d0996f0996b09967099630694f0994b09947069430393f0393b03937039330392f0392d0392b04929039270d925039230392104c6f04c6e04c6d09b6f09b6b09b6709b6311b5508b4f0cb4d09b4b09b490db470cb4508b4309b410ea6f09a6b09a670ea6308a4f0ba4d0da4b03a490da470ba4508a4303a4109a3f11a3b11a3709a330496b0996a04969089670996604963049610894709946099450893f0993e0493b0893704933099320892f0492b08927049230d96c0f86c049280f82409b5f05b5d09b5b09b5705b5509b5309b4f09b4b09b4709b438f25f8e25b8d2578c25309a4f09a4b09a4709a4309a3f09a3b09a3709a330494f0994e04943049420493f0493b0493a0493709936049330492f0492b049270492309c6f09c6b09c6909c6709c6309c6109c5509b6f09b6b09b6709b6309b4f09b4b09b4709b4304a6f09a6e04a6d04a6704a6504a6304a6204a4f04a4b04a4a04a4709a4604a4304a3f04a3b04a3704a33049670996604965049558b1540494f0994e0494b0494a049470994604943049420493f0393e0493b0493a049370b93604933039320492f0492e0492d04d6f04d6e04d6d09c6e14c6c09b6f09b6d08b6b09b6908b6709b6509b6309b6109b5f09b5b09b5709b5309b4509a6f0ba6d08a6b03a6908a6709a6509a6303a6109a5f09a5b09a5709a5309a3f09a3b09a3709a330896f0996e0d96d0895f0995e0495b049590495309952049510893f0493b0993a0893709936049330892f0492b089270492309c6f09c6b11c6909c6709c630ec6111c550eb6f09b6b09b670eb6309b4f11b4b11b4709b4304a6f04a6d04a6b04a6a04a6709a6604a6504a4f09a4e04a4b04a4704a4304a4204a3f04a3b04a3704a330496f0d96e0496d0494f0994e0494b0494a049470c94604943049420493f0393e0493b0493a049370b93604933039320492f0492e0492d048160f81409b4e09b4207a3d07a35059550994e099420585e07b5c06b5007a340bb4406a4c0ba44049280892405a5e09a5d0fa4e09a3e09a320992d0b9250983e09832058260582506c5f09b5f8735e09b5d09b4f09b4e06b4b09b4706b4309b428625f05a5b05a578525309a4f09a4b09a4709a4306a3f09a3d09a3b09a370ba3506a330495b05957049530894f0994e0494b0894704943099420593705936059350892f0492b08927049238405e06c5f04b5b09b4f06b4b09b4706b430da5f0da5b0da570da5309a4f09a4b09a4709a4306a3f09a3b09a3706a33089570894f0994e0494b0894704943099420493b0993a0893709936049330892f0492b089270492309c6f06c6b09c6706c6309c558345409b6f09b6e06b6b09b6a09b6709b6606b6309b6209b558235404b4f04b4e04b4d09a6f09a6b09a6709a6306a4f09a4b09a4706a4306a3f09a3d09a3b03a3909a370ba3506a3303a310896f0996e0496b0896704963099620494b0994a049490894709946049430494108937099360c9350892f0492b089270492305c6f09c6b05c6709c6305c5511b6f09b6b09b6711b6309b4f05b4b05b4709b4304a6f04a6b04a6a04a6709a6604a6304a4f09a4e04a4d04a4704a4504a4304a4204a3f04a3b04a3704a330496f0e96e0496b0496a04967099660496304962049470c946049450493f0393e0493b0493a049370b93604933039320492f0492e0492d048160f81405c5509b5509b4f04b4b05b4709b4309a4f05a4b05a4709a4309a3f09a3b09a3709a330894f0494b049430893f0493b08937049330892f0492b0892704923 16 65535 6 63 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80ce46f70b31781bb60c57a6e7c832b26900b45459fa60ed206e50b7201b704cba05d90a88c91d4e74b43a401d200e70472823052112e0536c0db804c40200c0b0a000b 0x5b5f09b5b09b5909b5309b5109a5f09a5b09a5709a5309a3f05a3b05a3709a330495f0495b04957049530493f0493b04937049330492f0492b049270492309d6f09d6e09d6d09c6ec246c05b6f09b6e09b6d05b5f09b5e09b5b09b5909b5309b5209b5109a6f09a6e0ba6dc126c05a6b03a6905a6709a6509a6309a6203a61c026009a5f09a5b09a5709a5309a3f05a3b05a3709a330996f0996e0d96dbf16c0596b049690596709965099630996204961be1600995f0995b09957099530993f0593b05937099337012f6012b50127411230986e0f86c09b5f06b5b09b5709b4503a5f03a5b03a5703a5303a3f03a3b03a3703a330995f0995b09957099530693f0993b09937069330392f0392b039270392309b5f06b5b09b5709b45b634407a5f09a5b09a5907a5709a530ba5106a3f09a3b07a3706a330995f0995b09957099530693f0993b09937069330b92f0792b079270b92309b5f06b5b09b5709b4509a5f09a5b09a5709a5306a3f09a3b09a3706a330495f0495b04957049530493f0493b04937049330492f0492b049270492309b5f06b5b09b5709b45b534408a5f09a5b09a5908a5709a530da5106a3f09a3b08a3706a330995f0995b09957099530693f0993b09937069330d92f0892b089270d92309c6f09c6d06c6b09c6a09c6709c6609c6509c55b445409b6f09b6e09b6d06b4f09b4e09b4d09a6f09a6b09a6909a6709a630ea6106a4f09a4b09a4706a4306a3f09a3d09a3b09a3a03a39bc23809a3709a360ba35bb23406a3303a310996f0996b0996909967099630e9610694f0994b09947069430693f0993d0993b0993a04939ba13809937099360d935b913406933049316e12f5e12b4e1273f123098360f83405c5f05c5e05b4f09b4e05b4d05a5f05a5b05a5705a5309a4f09a4b09a4709a4305a3f05a3d05a3b05a3709a3505a330595f0595b05957059530994f0994b09947099430593f0593d0593b0593709935059336d12f5d12b4d1273e1230585e06b4f07a4f05a4b05a470ba4305a3f09a3b07a3709a331194f0594b05947119430993f0993b09937099330b92f0792b079270b9231184e06b4f08a4f05a4b05a470da4305a3f09a3b08a3709a331194f0594b05947119430993f0993b09937099330d92f0892b089270d9231184e06c5f09b5f11b5e09b5d05b4f05b4e05b4d11a5f05a5b05a5711a5309a4f09a4b09a4709a4306a3f09a3d09a3b09a3a09a3709a360ba35b623406a331195f0595b05957119530994f0994b09947099430693f0993d0993b0993a09937099360d935b5134069336b12f5b12b4c1273c1231185e098360f83403d6e03d6d06c5d0ec5909c550bc5103b5905b4e11b4205a6a03a6905a6603a6105a5605a550ba4e11a4205a3a05a3605a3505a34b016d059650b95d049590d955049518613d059350b9293b1210586e05c5e11c5203b6d03b6a05b6603b6511b5e03b5203b4d03b4a05b4603b4505b4405a6e03a6d0ea5e03a5a09a5603a5205a4e03a4d09a4c03a3e03a3d8514d059455a139039310392d049290d925039210586eb15643a12004d6e04d6d06c5d0ec5909c550dc5104b5905b4e11b42b026d05a650ba5d03a590ba5503a51a123d05a350596a04969059660496105956059550d94e119420593a0593605935059340d92e391220586e05c5e11c52a034d05b4504a6d04a6a05a6604a6511a5e04a5204a4d04a4a05a4604a4505a446923e04a320596e0496d0e95e0495a09956049520594e0494d0994c0393e0493a0b936039320492e0492d0586e05b5f09b4f0fb4b09b470fb4305a3f05a3e05a3b05a3311a320595f0595b05957059530f94f0f94b0f9470f9431193f0993b09937119330592f9f12d0592b0592705925059230585f0585b05857058530f84f0f84b0f8470f8431183f0983b09837118330582f8402d0582b0582705825058236801f5801b4a0173301309c5f05b4fb734e09b4b09b43b4342b325f05a5b05a57b225311a4f09a4b09a4711a4309a3f9e23d05a3b05a379823509a33af15f0595b05957ae1531194f0994b09947119430993f8313d0593b059377d135099336712f5712b4912732123ad05e03c6f03c6e03c6d09b6f09b6b09b6709b6311b5507b4f0bb4d09b4b09b490bb470cb4507b4309b4103a6b09a6a03a6907a6709a6603a6303a6107a4709a4609a4507a3f09a3e03a3b07a3703a3309a320e96f0996b099670e9630794f0b94d0b94b049490b9470d94507943049410993f1193b11937099330392f0792b07927039230ba6c0f86c0393c0f81409b5f05b5d09b5b09b5705b5509b5309b4f09b4b09b4709b4303a4f09a4e03a4303a4203a3f03a3b03a3a03a3709a3603a33aa15fa915ba8157a71530994f0994b09947099430993f0993b09937099330392f0392b039270392309c6f09c6b09c6909c6709c6309c6109c5503b6f09b6e03b6d03b6703b6503b6303b6203b4f03b4b03b4a03b4709b4603b4303a6709a6603a6503a55a625403a4f09a4e03a4b03a4a03a4709a4603a4303a4203a3f03a3e03a3d0996f0996b09967099630994f0994b09947099430393f0393b03937039330392f0392d0392b04929039270d925039230392103d6f03d6e03d6d09c6e13c6c09b6f09b6d07b6b09b6907b6709b6509b6309b6109b5f09b5b09b5709b5309b4507a6f09a6e0ba6d07a5f09a5e03a5b03a5903a5309a5203a5107a3f03a3b09a3a07a3709a3603a330996f0d96d0796b04969079670996509963049610995f0995b09957099530993f0993b09937099330392f0792b079270392309c6f09c6b11c6909c6709c630ec6111c5503b6f03b6d03b6b03b6a03b6709b6603b6503b4f09b4e03b4b03b4703b4303b4203a6f0ba6e03a6d03a4f09a4e03a4b03a4a03a470ca4603a4303a4203a3f03a3e03a3d0e96f0996b099670e9630994f1194b11947099430393f0393b03937039330392f0392d0392b04929039270d9250392303921038260f82409b4e09b4205a5509a4e09a420893d089350585e08b5c06b50089340da440694c0d9440393c0793405a5e09a5d0fa4e09a3e09a320993e0993205926059250982d0d825 17 131071 7 127 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8842880187c18781860685c185818406840083c183c083c0810b7d8e7561750174c1714e71016d8e61ef5a5e4e31479a3ceb303327e119f811e00c1705d90017 0x37cd50260a81203c08822048d71ba8d807a6c6e13003e5b1b60d8100440702204e911aa8a803b546c91c03e4d01a0a8d803407c9a00f164078a2d634e6a9a102e978174b2d425205d2881e8f40f46ad315e01e2f380d7dbc6b6da3576b9a9b48d14174b60ba5905d2481e8fc1747607a3705d1981011007adcf146f02e36bb91ac0d8d2eb46702e32b9d18c0d8c2e145501db580eda4076b203b4f01da580ed1c0768604a6b025348129640949e04a4b0252381290c0747e03a3d01d1d80e8e80746e03a360251ab448d0060a80985404c2201b5b99e8dc06c6d0362c80eda4076c203b4d01da28129a4094c204a4d02522b385b8130a809844036b700f1a40d8b203b6d01db480ed94076c204a6d02534812994094c2cc16e07cb60261500dad606d6a036b3b355980d8d606c6a03633b2d198078be03c5e01e2e80edac076ce03b5f01dad80ed64076ae03b5301da880ed3c0769a03b4b01da480ed1c0768a03b4301da08129ac094ce04a5f0252d812964094ae04a530252881293c0949a04a4b0252481291c0948a04a430252080e8fc0747603a3704c3302716c138b409c570662b016d6c0b6ae03b4f01d2d80e95c0749e03a4b01d2380e90c0747e03a3b01d1b80e8cc092b604957024a781252c0928e049430249f8124ec0926e0493301c9780e4ac0724e05d6b066b501759c0bacc05c6b0663501719c0b8cc03c5f01e2f00f174076d603b6701daf80ed74076b603b5901dab80ed54076a603b5101da780ed2c0769203b4701da180ed04094d604a670252f812974094b604a590252b812954094a604a510252781292c0949204a47025218129040747e03a3b01d1b8321980b0bcc905c07e2d83f15c076b603b5701da780ed2c0768e03b430252d81295c0949e04a4b0252381290c0747e03a3b01d1b83e56c1f2ae0f94f07ca583e51c1f2860393f0249783e15a3cad70b56701e3580f19c078be03c5b01e2b80f14c096d604b67025af812d6c096ae04b5301da780ed340769603b4a01da380ed180968af234401d3580e9a8074ced026601d2fb28978074b603a5a01d2bb20958074a603a5201d2780e9380749a03a3f0251f00e8f40724cc7124010330271bc138dc09c6d04db5826da8136d205b6704db3026d8c136c205b555b9aa016d1c1368c09b4504d378269ac134ce09a6302d2782e9341349603a4904d238269140b48603a4104d1f8168ec0b46e09a3304cb78265ac132ce0996302ca7832534132960494904ca38265140b2860494104c9f8164ec0b26e099333a8979944acaa24e4712304da7826d380d68609b4208d2f84696c234ae11a5304d2782692c1348e09a430351f8268ec1346e06a3308caf84656c232ae1195304ca782652c1328e099430349f8264ec1326e069333a0979904aca824e4512308c2f0271bc138dc09c6d04e338271940d8c609c6204e2a826d9c136cc09b6504daab10d500d69e09b4e04da68269bc134d609a6904d3382698c234c206a4f04d2582691c0d48606a3f04d1e8268ec0747209a3705d1a81a8cc074620996f04cb58265a4132ce0996308cb081a53c1329609947034a181a4fc1327a0993b0249c8264dc1b26a06933024989cc4bcc6256531272209181717c138bc09c5304e2902697c134b609a5704d2982693c0b49605a4704d218328fc194760ca370651982657c132b60995704ca982653c0b2960594704ca18324fc192760c937064999c84bcc4256521272189181f17c138b609c5703e2981697c134b605a5703d2981693c1349609a4303caf82e56c172ae0795304ca782652c1328e0994304c978164ac0b24e0992302daf826d6c136b209b5304da880e97c074b603a5701d2980e8fc0747603a3701d1982657c132b60995704ca98264fc0b2760593704c9980e4bc072560392701c9182317c138b609c570462981697c134b605a570452981693c1349609a43044af83656c1b2ae0895304ca782652c1328e0994304c978164ac0b24e09923 16 65535 6 63 11 2047 21 2097151
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x930bed9f40f817c03e01f00f237903c81e02cf152aa59d2829214332088fc466c3301904c044ab24091088424011e101ec006000 0x7f8a201f175fc8b407c5603e2a82eda8176cc07b5e03dae81ed39fc69a03a6a05d3300e974074aa07a4e01d2680e8f40747203a3501d1880e498170ccfc1447d1263e4491f0048f524c05e2d82f15c0f6b607b5703da781ed2c0f68e07b4305d2d82e968174ae0ba567d927bdc92dec48ef424305c2b42916e068ae0bb5b03dab81ed3e0069607b477e9a180e96c074b403a576892b00e93c0749603a4701d2180e8fde647c03a3d01c930841580daf803d687823c0171d1cc8c8e0234100323a9151be468f057c036b80171d1de8c8de2340f8323748d03c0981e46c6d89201b9f1daaf805c6c74a3002edf0076e00da7c025383688d01f2f8ec07c0e82a3a91b0276a8d8124036bc3a55d1caac805c7c01e3200ed2009490d723407ca206c191d0088d62346a91a03e510174b80ba5c01e3034c4900dadc03d6901eb100f58407ac0e645e0362cb951480d8a2e436e01db480ed88076c203b4d01da2b8c9b8094d204a62025308129340948a03a3d01d1d00e8d80946ad2234710b700f161ac6a814054 13 8191 5 31 11 2047 21 2097151
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x895b0c1a0453d8c7a04ea29bc636456c02cc3194132026382c7018e03085599eb3013ca993a29a253009e2120724004410802099a12821a2c00d0000 0x4759d63aaea03c6d01e3280f174078b203c5501e28812db4096ca04b5d025ac812d54096a203b4d01da500ed180968b0a3440353700e9b40d4d803a6a02d3300e994194c803a620352f00e9740d4b803a5a01d2c80e960194ac03a550652a00e948074a203a5001d2700e9340947c03a3d01c9303e4921268806a6c02d3201a970194a80f92401f3e468df0096e00bb6c01d3c0169d1c84a805a448a0be0ec1500f6dc04b6d03db6012d94096c407a6601d3280e9280b48c04a3e01d1e80e49807ac03a0440273e468df0076e00bb6c01d3c0169d1c64a805a44898be0e4150116dc03b6d03db600ed94076c408a6601d3280e9280b48c03a3e01d1e80e49807cf806d6c890be03e5b0700a83704401e3480edb4076d203b6501db08129b4094d204a6502530c585b81f2d83605405d2e444590174b9101641a822444970074a11015c024a80d0112286f803b708993e0129c20a4691217c01cbc0165d0072e00f96c878b23885519c298059441982a00e8f40747403a360251ac108d01f2dc0396d07cb600e5a81f2cc03965868b200e5880d29c0394a02ca300e5080727c0393d0249700e4b63acfd1d5698e23f00f1f6368f803c7901e3a80f1c8078e203c7001e2e80f156326fc04b7d8c1be012de4096ea04b72025b8812dc0096ba04b5501da680ed280768c04b45819a245c9f8074fb1527c01d3d00e9e4074f005a7601d3a8169d0074e403a7101d3800e995c24c806a5e01d2eb34970074b405a5601d2a816950074a403a4e01d268128f80747b0e17e860be00e4981f2483206484ab2c251940f6ba07b5503da682ed240f68a0bb4101d2e80e9540749a03a4901d2280e9041747c03a3d01c9301edb1a84a90616c1202a01ed34074aa03a4d01d2280e8f40746a0392605d36418981a62882304401cae80e5541725c0392d84ab7425164176dc07b6d03db602eda40f6cb0836205db0c1cd800f69a07b4501d3680e9a4074ca03a6101d2ab489500749a03a4505d1f00e8f60a2dd0416c01c93088151fe4980bb5a03dab01ed39fe6840395a05cab01e4f80727a0392d01c9282e158178d407c6603e2f01f1740f8aafe45205db502ed980f6ac07b5503da73f8d34074d40ba6601d2e80e9540f49c03a4d01d1e80e8e40746a03a318109b4044d00724c0b866 15 32767 6 63 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc2fbff1b5e8ab6aa0ab9fc39e8599d399819788935187ee815a7a5c71a370846b9460ac53f34dd8442743c142c4386a38013392286d211d19dd129d0b5d002d 0x1b5ac0dad406d67a02b301b1ac0d8d406c679fa3301317c098bc04c5d01db581ed9c0d6be06b5d01dad81ad5c0f6aa03b53035a781ad340769603b49035a381ed140768603b410253581299c094be04a5b0252c81295c094a604a51025278129340949603a49025238129140748603a4101d1f8128dc074660986602eb58335a80bace05d6602e358331a80b8ce05c660262f813178098ba03b6b03db3816d7c0f6ba03b5b01dac816d5c0b6aa03b5301da8816d3c0f69a03b4b02da3816d140768604a6b0253501299c194cc04a5f0252e80e96c074b204a570252a81294c074a204a4f025258129240948e04a430252080e8fc0946e03a330643302f5ac17ace07c6b05e3501f19c0f8cc07c5f0362f01f16c0b8b407c5702e2b01f14c0d8a403b6b01db500ed9c0f6cc03b5f01dad80ed5c076a604a6b0253501299c114cc04a5f0252d81295c094a603a4f01d2700e9340747e03a3e01d1980e8c80746203a3005c335455ae90ace03c6b03e3381f17c078b607c5701e29812dac096d404b67a19b3012d7c096b604b57025a980ed3c0769c04b4d025a3812d140768603b42025358129a8094cf422660252fcf8978094b604a5a0252bcf4958094a604a5202523cf09180948a03a3f01d1f00e8f4ac0cd396759caba81b1b80f8da06c6c02e350171980f8ca0bc640363101b1780f8ba06c5c0662d02f164198b00bc5603e2a81f1500d8a40bc510362801edb40f6ca07b5d01dac81ed54076a204b4e025a68229b4114ca08a5d0252c822954094a203a4e01d2680e8f80947203a3202518c288c00d8d805c648491801edf00d6b9082409b0be12c1900f8ba07c55035af01ed740769c04b4a025a300ed08114ba08a5501d270129240748404a418392000e8f40947203a3502518c184c0176f805b7802dba4d8dc01769805b4482890128150176dc0fb6a05db303ed880d69c05b4a02da301ad080947c04a3d01c9f00e4f40725c0492901c91012486082413967e9cab482f1f80f8fa07c7c02e3d02f1e40b8f005c7603e3a8171d2708e40bc719ba3801b1780f8ba0bc5c02e2d0171580f8aa05c540362901edf4076f207b7501db881ed740f6aa04b4e025a68229f4094f208a7502538822974114aa03a4e01d2680e8f80947203a3202518c0c8c26a2fd3417c2483201f1940f8be03c5b03e2b80f14c0f6ca0bb5f035af02ed6c0b6b40bb5702dab02ed4c0d6a404b4b025a5022994114be04a5b0452b81294c0749e04a4b01d2180e8fc0747a07d6e03e378171b40f8d606c6903e338171940f8c606c6103db781edb80f6da07b4f01da581ed1c0768607a6f03d370229b41149e04a4b0452381290c0747e04a3b01d1981e5b81f2d806d6b036b501b59c17acc06c6b0363501b19c178cc06c5f0362f01b174076d607b67035af80ed6c0d6ae03b53035a381ad180f68a04a6b0453381a97c094b606a570252981a91c0d48c08a4501d1f8128ec074660694607ca20261980fad805d649492e408500178d407c6603e2f01715a528a40bb6a03db3012d380969a0fa4d05cb50225980729c0394d01c9f0124e407264049318089802e19817af407d7603eb701f5b40fad805d6603eb281759250ac40bc7a03e3b01f1b40f8ca04c5e0262e82ede8176ec07b6603db281ed7a506ba06b5c01da7012d280968c03b4205d3d0229d8114da08a6501d2f00e9740749c04a4901d210129060048003a3d0251c80e8d4094632f1369709a02e1d80bad605d6701e358331a80f8ce0cc6602e2f81f174078b605c5702e2a80f14c0b6d605b6a02db3832d980b6ae05b5602daa80ed3c0769c04b4b025a5016d1c0968c03b4301da10129ac194d408a670653301697c114ba04a5b02d2b816954094a603a4f0252580e90c0747e03a3d0251d8128e40b46e03a35025198128c40b26c0f9340643302716c138b409c5705e2b016d6c0b6ae05b4f01d2d81e95c0f49e05a3f01d1d8168dc074660495b044ab82253c0b27e0493b02c9b8124cc0725e0492b01c918175ac17ad405d6702eb30171ac178d405c6702e3301717c0b8bc05c5d01db582eda80f6ce07b6602daf816d780f6ba05b4f01da5816d1c0768604a6b05d3502299c114cc05a5f02d2f0229740b49e04a4b02d2381290c0747e04a3b01d1982e1980b0bd2b05c7f8a001f1900f6d8fe250948a202f5e80faec06d6e03eb681b5b250ad407d6603eb281f590178f407c7603e3681f194098bc04c5d05dbd02edd80f6dc07b6d03daf4a0d740b6b803b4e025a5012d18076840ba7a0453b0229b4114ca03a5e01d2e80e9380949203a4202520bf49000747a04a3901d1a8128c4170ec09844036b701b1a40d8b207b6d01db481ed94076c206b4d03da28229b4094d208a650253081a9341148b2616e07cb60261500dad606d6701e3581f19c0d8be06c5d01e2d81b15c0f8aa03c53035b581ada80d6cf25366035af81ad780d6ba03b4f01da7012d2c0969406b47025a300ed0c0768404a6b0453381a97c0d4ba04a5b0352b822954094a603a4f0252580e90c0747e03a3d0251d8128e40d46e03a35025198128c4130cc07c5f05e2d8331680f8ae0bc5605e2980ed94076be03b5b01dab80ed4c0769e0bb4e01da682297c094b608a570252980e93c0749c03a4d01d1f80e8f80747604a3901d1980e8c80746203a3001eb701f1bc0f8d607c6703e31812dac096d207b5903da781ed2c1969407b4703da301ed0c0f4de07a6e025358129a4094c607a62025308129801149e04a4b0452381290c0747e03a3e01d1e81f17c178b60cc5a03e2b82f158178a607b5f01dad81ed5c076a604b4f025a7012d34094ca04a5f0252d81295c094a604a4f05d270129340747e03a3e0251d8128e40746603a320251880e8c009adc08c6f0463582319c118c603b6b01db4822d640f69e08b4b065a501ed1c1168c08b4303d378229b8074d603a6901d31822988074c203a6003d2780e92c0f48e03a430251f8128f80947b3a56b99ab382f1ae648d407c6798a3301f17e608bd2d45b9622d01f15e548ad274539222900edae466d407b67911b301ed7c076b607b5701da9812d3c0969c04b4d02535c849a8114cf202660452f81296c114ae04a5301d2780e9380749a03a3f01d1f0128ec0947203a3301d190128c5e446048066 16 65535 6 63 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xef63db0faa374c2e68db36b2ee6581c49b7a3e977c6b17854c6a98812f865d86ae355c02b8052929540c9898432d8c5908a630e5a0eb81c041e6800f 0x5999faccad203c7d01e3c80f1d4078e203c5d01e2ad94df8076fb6437c01dbd00ede4076f005b7601dba816dd0076e403b7101db801ad78076bb5635c01dad016d58076aa05b5401da900ed380769a0da7e0453e8229f0094f208a75b19390129c4094e008a5d0452a80e9280949203a4601d2080e8d81746b6017eaf8be19c1900b6b803b5002da256cdf0196a803b48065a20129201148803b540451a00f5b80f6d35b36102da6816d140f4ca03d6eaea3781f1ac0f8cf5c46301db7d68db8076da03b4f01da580ed280768e0cb4601da18129ac094d207a67025318129841149e04a4b0452381290c0746e03a3603d1a80f5b81b8de05c6d06e3581b1a41b8ce05c6506e3181b184076d603b6901dac80ed3c0769603b4701da182299c0f4ca08a550452781292c1148e04a4301d1d80e8e80746e03a3601d198261100dadc0dc6e0363680eda4076c203b4d01da28229b4114ca06a4d04522d5c5b8130a806d6e01e3481b164076da03b6901db280ed84076aa08a6d02534822994094c206a4d045228261500dad606d6a036b3d595980d8d606c6a03633d55198078be03c5e01e2e80edac076ce03b5f01dad80ed64076ae03b5301da880ed3c0769a03b4b01da480ed1c0768a03b4301da08129ac114ce06a5f0352e81296c0d4ae08a550252981a93c0d49a04a4b0252481a91c1148a04a430252080e8ec0746e03a3304c330175ac19ad405d6702eb30171ac198d405c6702e3300f17c078bc03c5d01db580eda8076ce0cb6601daf80ed74076b603b5901dab80ed54076a603b5101da780ed2c0769203b4701da180ed04094d608a6702d2f822974094b604a5902d2b816954094a604a5102d278229340949605a4702d2281290c0747603a3701d1983219acead75e56701e3580f1a8078cf5946601e2f80f16c078ae03c5301db580eda8076cf5836601dafd50d78076b603b5a01dabd4cd58076a603b5201da780ed380769a04a6b0453382297c094b608a570252980e92c0749404a4901d2380e9180748603a4101d1b80e8da7846a66066a833ad415d40f8da07c6503e2e80f1640f8aa03c51025b6812d94096ba04b59025aa812d440769c04b4d025a280ed080d4dc04a6d035360129a80b4cc04a65065320129880d4bc04a5d0352e012968094b204a580652b012954194a804a52025288129401748c04a4501d1f00e8f40d4d805a6403e3e0129e00b4e805a54a60be16819009cf94b17c2c82a0131a40f6da03b6903db280ed840f69a07b450253680e9a4094ca03a6101d1f00e8c8176f94c370a58be0125e00b2e804970a08a6016510b00a803a3e0251e8128d4074640f96e024b503e598092c40694e024a5016518092840b9360249a80e4b80725b5067ea82b482f1f80f8fa07c7c01e3c81f1d69e8e403c7101e3801f1740f8aa04b7d025bc812dd4096e204b5d025aa80ed380969a04b4501da15389f8094fb4d27c0253d0129e4094f005a760253a8169d0094e404a710253801a978094bb4025c0252d016958094aa05a540252902e9180948a03a3e01d1ed285fa922f85706402d2e0129400b48803b4803da25149f0194a804a4806522012d500f46804d6e045b4d14d840b69a05b4503d328135ba8e8de08c6b04633d1918c076d603b6903db380ed8c076c207b4f01da581ed1c0768604a6fa21370129b40949e04a4b0252501291c1948c04a430251b8228d80946a04d6e05e378171b4178d606c6905e33817194178c606c6103db381ed940f6aa07b4f01da581ed1c0768603a6b01d348129640949e04a4b0252381290c0747e04a3d0251b8128d40746609844036b702f1b80d8da07b6d03db281ad340f68a04a69025308129340948b4116e04c2a01b5b8098d206c5903db680eda40f6ca03b61035a681ed14094da04a6902532812984094aa09854 15 32767 6 63 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb301640ac805900a9a32f925234a019401231646046c88d81190a1e543c087030e01eebb5e0594a83bcb740c6a17842c0c3e686460c8019002048010 0x2fc248098240662d83315c0b6b605b57025a7812d0c194b60ca57bf927df492ef848f7b24302d1f8168ec0b46e05a3304c2b0175ac0bace05c6b0363501719c0b8cc04c5f0262f013174196d60cb6702daf816d6c0b6ae05b5302da7816d2c0b68e05b43025358129a8094ce0ca660252f816978094bb7a25c025278169380949a04a3f0251d8128dc094660986602c2f00f5f009ad17737803dba5bcd90f60c972354bba3e00f1c00f6e9763643d03200f9f2e8af807b6cb89b00369f0094e00f97c3c82a5c8db01f26803c78b8a3a5b91900f6f804b64035ae0128e01f2687806404c1a03e4d007adc04d6901eb101358407ac006c6903630dbcd78076b36e35201da8832d281968d6d26e02534812988094c204a4d025250329180948a04a3d0251a8135b80d8d606c690362cde0dbc0f6db7536b01db4dccd9c0f6cb7036301db0db0d540d69e0cb4b065a381ad0c094d604a690252c81293c0949a04a4b0252501291c1948c04a450251f8128ec0946e04a333b82a01b5ac0dad405d6706eb301b1ac0d8d406c6706e33036dac1b6ce06b5f02dad816d5c0d6a606b4f035a681ad2c0769206b4703da281ad0c0768204a6b0253381296c094b404a590252b8169580948e05a46025228128fc0947604a37025198261980dad60bd6703e3582f1a80f8ce07c660362f81b178078b603c5a03e2b80f1580d8a606c5201db582eda80f6ce07b66035af81ad78076b607b5701da981ad480969e04b4e025a68129ac094ce04a5f0252d81295c0749e03a4d025258129240948e03a45025218129040747e04a3b0251c8128dc0746604a3105c3301b5af18acf8b46bc323381b17f068b78145703629812dac096ce04b5f025ae812d6c096b404b57bc9ab012d540969e04b4b025a3812d0c094d604a6a02533dac998094bf6a25e0252e81293c0749c04a4b0252501291ed248c04a4301d210128fc0947c04a3d3b0335999d6ccaea03c6d01e3280f174078b203c5501e2881adb8076da06b6c01db5016d98076ca0cb6401db101ad78076ba06b5c01dad00ed64076b00cb5601daa832d50076a403b5101da800ed380769a08a6d04532822974094b208a550252880e9280949203a4601d2080e8d81746a06b6c02db200f9f2c42f86a05401e3480edb4076d203b6501db081e9b4094d207a65025308229341148a04a3901d1880ede00b6e805b540453e5845f0d20c96227c01d3c0169d0074e15724c02d220365f2c22e06805407d3700e9a81f4cc03a620352700e9280b48c03a4201d1f00e8f4072740493901c9b00e4c40724c0b925 15 32767 6 63 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7ebb313a9a6a4559ae6939d8c5d84607e1978d56b76669361945c9455db4a6e48c6458d3ddf336a320530082f822d4921701c9318120f2409d5006600400001 0x19cf405e76066bd0175d809adc04d6d01e3680f1a8078d203c6802e3300f1940b8c803c5a02e2b00ede8196ec05b6e01db681edb00b6bc03b5a025ab00ed480769c03b4d0653d0229d80b4dc08a6d02d2f0129640b4a404a5101d268229140747a04a390451a80e8c4190ec0586eca8360171680b8ac0cb6a065b3012d68076a403b4e025a5012d18076840ca6a065330169780b4a403a3d0251c80e8d409462098660673d0179d80daf405d76026b70135b40d8f40cc7602e3701b1b73a8d803c5e01e2e81edb4076d205b6501db0816d68076b205b5601da8816d180b68a0ca7a0653b0169b80d4da05a5e0252c816948094a206a4d02524822914094820987602c370261b00dad405d6606635033198098b403c5201dad016d580769a03b4901da280ed04194d40ca6602d2f0169480d49a03a4901d2280e904130cc0ce7a02f3b01b5e80baec04d6e026b680f1b4078d203c6501e3080f174078b405c5601e2a80ede8196ec05b6e01db6e6cdb00b6bc03b5d01da700ed34194f40ca7602d3701a9b40b4bc04a5902d290129440747a04a390451a80e8c4130ec0586e04c3601317c098bc04c5d065af82ed740b6b605b5705daa832d4c1969e05b4b02da3832d0c094ca04a5f0652f0129740949e06a4e025258129240948604a42025208128fc0947604a370251983217809adc08c6b036348231640b6de08b6e045b581ada4116c608b62035b0812d3c0969c04b4d045378229ac114ce08a630452782e9340b49605a470452282290c1947e05a3b02d1b8328cc1109c05d6b02eb38171ac0d8d405c6702e3301317c098bc04c5d035b581ada80d6ce0cb66025a7812d380969a0ca6b0653381697c0b4b605a5702d2981693c0b49605a4702d2181a8fc0d47606a37035198261980b0bc0cd6a066b30331a80b8cc0cb6a065b300ed780769c04b4a025a3016d08234b411a5602d250169180b46c05a35064b50225980d27a039390449a8124c41125a08925066b5033598076b411b5601da5016d18074d40ca6604d2f0169380749404a4601d2100e8f80747a0393d0449a80e4b4092520892501c908175ac19ad405d6702eb30271ac198d40cc6706633016dac196d405b6702db3012d7c096bc04b5d025a78329ac194ce05a5fcb12e81696c0b4b205a5702d2a81694f2a4a209a4f08d2584691c1348605a3f02d1d8168dc0b4660496b064b502259c112cc0595f02caf0225741129e0894e02c9f8164f80927604939024998164c8092620892f0249582249c0924609c5e02daf84697c234b611a5708d298268fc0b47605a3704d1982257c1127e0493b024998224bc092560892702491846178076ca03b5a08dab00ed280b68c03a6504d2f00e968234ac03a520352700e9280b48c03a4201c9e8224d40725a049290449280e48407adc11c6d04e34847194138c205b6d035b4816d940d6c203a5908d250469180b47405a36044b68125a4112ca0496104496822494138b67f45a08e2be4d158136b605b57025a7e4896f224ae09a4f08d2584691c1348609a3f02d1d8168dc134660495b044ab82253c1127e0493b024998224bc0925608927024918335af54ad405d67d3ab30331af4c8d405c67d2a3301317c098bc04c5dd21b5e84d9f406bf9f35d02dad80ed640b6af2a355cf1a980ed473869e05b4b02da3e68d0c094d79926a04533e60998114bf9725eb512e82293f2e49c04a4b0252481290ef248404a410451f8128ec1146e04a333e03365017b200b807a7c01d3c0369d0094e003a4c03d220129340949405a46025228365b80b29c0494d01c9f0124e81726c03932024970124b40bcfc05d69c723e80f1e40b8ea03c710362e817154096fa04b79025ba812d74096b405b56025aa816d500b4fc04a7d06d3e016978094ba0da5c01d270129281748c03a420251f0128f40b2fd8d17c04c3200f5d407ad40cd6601e3a81b1b8078d405c6601e31012db4096d40cb66025b280ed74096aa03b4d025a4812d14076820da6e0253680e978074ba03a5c01d2d00e958094aa0ba5401d2900e9380749a03a4c01d250129240949003a460252282e9100748403a4101d200128f80947a04e7c0253c01e9d2da4a807a3402e36817194114cc04a65045270129340947407a360273e00f5b00b8da06c6902e3281b184076d204a6d02534812994094c203e7e02ebe81b5e40baea06d7101e34833168198ad8a37e025bee24df0096f204b75025b9012dc4096e004b5d025ad032d58096aa04b4d025a2e209f8094fb8727c0253d0129e4094f007a760253a81e9d0094e404a7102538012996d84c80da5e0252e80e9380949a03a4c0252501e9180948a07a4401d210128f80947a03c6a06633017178078a40cb6a065b3012d78076ac03b4e01da500ed180768404a5a02d2b00e8f40947203a3501d18826198078d40cc660252e8129680b4ac04a55024b50325980b2bc0495d01ca700e5280728c0394207c9b0124b80925a0986601ebd0335d80badc03d6d01eb280f588078f40cc7602e3300f194078bc03c5d025b6812da80b6cc04b6501da6812d240968a03b410253d0329d80b4dc04a6d01d2f00e968074ac03a5201d230129170a48804a3e0251e80e51b0828809876066b50335980d8d405c6601e2e813144196d40cb66035ae80ed64096aa03b5102da7016d08094ba03a590252a80e9440949405a4604c330339e80bcec06d7a02ebb00f5b807ada0cc7a0663b0171b80d8da05c5e01e2c817148078a204b6d025b4812d94096c204b5d025ad016d58096aa04a7a0653b0169b8094db8226c02d2f0129740749c04a4a03d2300e9080947c04a3d04c3b0161b8130d980134 16 65535 6 63 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcbc1c88dbdacb426ab24aa04aa00a7c9a742a5c69edc96628f5c89197ee972b16d946912621c572c501c4d4b491140a2395d319f26ac26022210172c0c6b0031 0x273e0171b40d8d205c650363080eda40b69405b46025368129a4094ca04a610652701290807cfc05d7d036bc8175d40dae203c6902e2d017158096fa04b79025ba812dc4196bc04b5d025aa812d480969a04b45df13f0129f77a4f804a7a0253c8129e00f4ec04a7503d3a0129c8094e204a700652b0129540749c04a4d01d260129280f48c04a4503d2200e9080947c04a3d0249303e4900dcf405e76036bd0335d807adc03d6d02e3500f1a40b8cc03c6102e2b017154096f40cb7602db7012db4096ca04b62025ae812d64096aa04b510253d0329d80b4cc04a650352b012957364a803a4e0252501e9180748404a3e0251e81249b5c2480987601eb680f5a80bacc03d6501e3d0331d80b8dc03c6d01e2f00f174096f40cb7602db7012db4096ca04b6201da6812d240968a03b410253d0329d80b4cc04a6501d2f00e968074ac03a5201d230129173a48804a3e0251e81249b5a2480987603d2e0129400f4680f9240463a6e0d700b6a9b627c05d220128e0174680f93407c9201ed50094a804d6e02db28229a76c4c207a4d03d228135b8118d606c6902e3383318c0d8c3b936f045b5822d9f6e6c60cb4f02da5816d1c1968604a6fda9370129b40948e08a46025228128fc0947604a3a0251b82e8d8094660492607c920175ac0bace06c6b0363501b19c198cc04c5f0262f013174196d60cb6702daf816d6c0b6ae05b53035a781ad2c0d68e06b430253581299c094ae05a560252a81291c0d48c04a45bd1220128fc0947604a3702519812498130cc04d6e02e338171940b8aa0cb6f03db6832dac076d20cb6703db2832d8c076c20cb4f02da5816d1c1968604a6b025348129640949e04a4d025238129140948604a3f0251d8128dc0946609c5b04e2d02715c198ac05b5b02dab83296c194ae09a4f04d2582691c1348605a3f02d1d8168dc0b4660495b024ab81253c0927e04933024978124ac0924e0492302eb58335a80bace05d6602e358331a80b8ce05c66065b5832d9c0b6be07b5d02dad80ed640b6ae05b5502da980ed440b69e05b4b02da3816d0c094d604a6a02533822998094be05a5e0252e81293c0b49c04a43025210129040947e04a3b0251b8128cc190cc0585ed882e02f5ac0bace07c6b05e3501f19c0f8cc07c5f01e2f01716c0b8b405c5702e2b00f14c078a403b6b05db501ed9c0f6cc07b5f01dad816d680b6ae05b5601da9812d3c0969c04b4d025358129a8094ce0ba660252f81295c094a603a4f01d2681292c0949204a4701d2281290c0948203a3f0251d8128e40946e03a330251882e1980dad405d6603635033198078bc03c5d02dad00ed640b6ac03b5102da3016d14094d40ca66025268129240948a04a4107ca2826198078ba03c5a02e2b00f154076d40cb6602daf00ed740769c03b4d025350329980747a04a390251a80e8c41f26a098660662d81715c1f6b60fb57d71a7816d2c0b68fad3430252d812968094ae0fa560252781291c0948604a3f0251d8128dc094660f95b07cab81651c1f27e0f93b07c9b83e4cc0925e0f856066b581759f7e8d7bc467dda2f81716c0b8afba453025b5812da8096cfb4366025afeccd78096ba04b57025aa812d4c096a404b4f025a5812d1c0968604a6b0253501299f644cc04a57d812b0129540949e03a4e025258129280948faf2460252180e9080947e04a3e0251e81249b582488006602eb2817194098b604c5a065af816d6c0b6ae0cb53065a781ed341969603b49065a381ed141968603b410453282297c094b604a530452781a9341147e04a3b0451b8128cc1909c7f04c02daf816d6c0b6ae05b5303d2f81296c0f4ae04a5302d1f8128ec0946605b5f04d2f82696c134ae09a5302d1f8168ec0b46e05a33044af8164fc0927604933044978124ac1124e0492302eb70171bc0b8dc05c6d02db7816db80f6dba936c02db580eda40b6ce05b6502db1816d88076c203b6002da7816d2c0b68e05b4302d378169b8114da05a4f0252581290c1147e04a3b0451b8128cc0b2dc0f96c02c376a01b00b8ca0cc5f0662f033174196be0bb5d02dad816d5c176aa0cb53035a7832d2c1968e06b430352f81a9780d4ba06a4f0352701292c0949204a43035210129041147e04a3b0451b8128cc190bc05d6e026358131a40b8b205b6f02db5816d9c0b6c605b4f05da6816d2c0b68e05b4502da18169bc0b4dc04a6b0253481298c0b4c404a6102d278169381b49a08a3f0251d8228dc094660596e3e82a01613809adc04d6d01e3a80f1b4078d403c6901e34017198078ca0bc6401e3080f1680b8ac03b75065b700edb4176d803b6a01db480eda00b6cc03b6502db200ed88076c203b60035af00ed680b6ac03b52065370369b4194bc04a59065290129440749a08a4501d1e8128e41146a03a31064376481b00b8f803b480362f013168098ac06c5202dad016d580b69403b490652f0329480d49a04a49035228129041147a08a3501f3f0335f80bafa05d7c03ebd0335e40faf007d7602eba8175d346ae40cd71d12b80171f40d8f205c7503638813178098ba03b6903dae816d68076b203b5802dab01ed540f6a803b5102da5016d18114fa04a790453a8129c4194bc0da5d065270129241948404a410451e8228d4190bd9105c0673d0179d819af405d76026b70135b4198f40cc7601e3700f1b4078d803c5e0262d0131580b8a405b6a01db4816da00b6cc05b6502db200ed840b6b405b5602da3016d14194f408a7602d370229b40b4bc04a5902d290129440d49a03a49045228129041147a08a350643b0161bb2c0d80bd6b05eb501759c17acc07c6b03e3501f19c178cc03c5f01e2f01316c098b405c570262b01f14c078a403b6b03db381ed7c076b605b5a02dab816d58076a605b4702da3016d14094d60ba6a0453382e998114be04a5b0252981e93c0d49a03a4b01d2481e91c1148a04a4301d2080e8fc1147a04a3b03d1b81e8d4074660b866 16 65535 6 63 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb00bac1b517a930a0a2999c970a96c19546920d89a288068704858682cb7bdc74dc6d9d632a62c1600b5f0453ae4e9445263ba636d32c2b21e915b10b2a002c 0x7c9200f5b809ad203d6201eb080f5800d8b206c51ef9af00ed64076a403b5101da680ed281968c03b45ef1370129a7ba4c404a61065250329180747403a360273f0175f40daf205d75036b8f8d1f8078fbe247c01e3c80f1d4078e403c7101e3800f174078b40cc5601e2af84df8076fbe037c01dbd00ede4076f008b7601dba822dd0076e403b7101db800ed97b86c80bb5e01dae80ed380769a04a690652d0329580749403a4601d1e80e8e80947204a3801d1b0228d41146803a31026b77fd1bffc8da08c6be723482319f4e8cbfd463fe230fd4dbfe86da08b6b01db4822d9e626cbef36301db0facd3fd0697e4347ed9a18129641149e04a4bda12502291f3048c04a430451f8128ee8647408a379011b0128cc0daca06c650262d8131680d6be06b5d035ad81ad5c176aa06b53035a781ad2c0d68e06b430352b81a958194aa04a4b035250129240d48e06a46025218129041147e04a3b0451b8128cc0b8d207b5d01dac81ed54076a204a5902d250169180b48a0986407cb601f1f0078f1d74740363800ed200f6880fb6e025a7012d340d47a03a3905d1a80e8c40b2940494902ca30125040b26c0593502f3f0175a40dad005c7e0363ef611f0098bc04c5deb1be80ede40b6ea03b71035ae816d640b6aa06b51035a680ed241768a03b410253c8169d4094e205a5a0252c8169580b4aa05a54025288169180b48a0597eea8be0261900badc07b4d03da28169940b2dc8705403e3601b1800f6888605405e2a01ad70176a804a380451a2141900b8dc05b6e06db683ed781747a0ba35024b48125840b26c059354202201b5b81b8dfd346e06e36f48dbc0b6d605b67e89b181ad3c1769a0db4b06da382ed140d68604a6b0253481699c094c604a6102d238169180b48a08a3f0251d8228dc09467d016e4182a01b1940d8be06c5e0362e81ad7c0d6b606b57035a981ad3c0d69a06b4b01da481ad1c0f68a06b4301da081296c0d4b406a570352b01294c0d48e06a46045228228fc0947608a370251981b5b8098d604c690362c836dbc0f6da0db6b01db4836d9c0f6ca0db6301db081ad3c196960cb47035a182299c0b4ca08a55025258329281148e0ca46025218228fc0947608a3702519a0815009adc04d6d01e3a80f1a8198cc03c5d01e2d00f164078b00dc5601e2a82f150078a203b75035b700eda80b6cc03b62035af00ed740d6b803b5a01dac80ed601b6ac03b5505daa00ed48076a203b50065350129a4194cc04a610652b0329540749a08a4501d1e8128e41146a03a31036be017174098b205c550262880ed640b4ba04a5902d2a8129441147a08a3503e3c01f1d00f68808a7c01f3f0175f40daf205d75036b8f2d1f81b8fbca47c03e3d01b1e40d8f007c7606e3a81f1d01b8e406c7103638013178098ba03b69065ad032d580f69a0db4a01da480ed201b68c07b4503da200ed041b4fc08a7d0453e0129e4114ebc9272025388129c0194b404a590652b0129441948c0ca450451e8228d40dad405d6603635033198098bc04c5d01db5032d980769a03b4901da280ed041f48a0595a024ac816558092a20594602ca28261980dcf405e76036bd0335d809adc04d6d01e3d0331d80b8dc03c6d01e3280f188078ba03c5901e2a80f144076f40cb7602db300ed940d6ac03b55c11aa00ed380769a05a6a02534816998094c205a5602d2a80e8f40947208a3501d1880e4db8e268098760673d0179d80daf405d7601eb700f5b40d8f40cc7602e3701b1b70a8d804c5e0262e832de8196ec05b6e035b6816d78076b205b5201da881ad340769207b4501da08229b4094d205a6502530816968094b205a56025288169180b48a0987602c370261b00dad40dd6603635037198098bc04c5d01db5036d980769a03b4501da083e9140d2b404959034ab0125440d28c0894504c3301b9e81bcec06d7a06ebb0135b809ada03c7a06e3b01b1b8078c406c5e01e2e81b170078aa03c5201e2880f140076f40db76025b700eda80b6cc03b62035ab00ed540f6a803b4e01da681a9a8094d206a660253081a958114aa03a4d0452280e8f40947208a3501d1880e4db882680987606f3d0379d80daf40dd7601eb68135a40baca04d610363d0371d8078dc03c6d01e36013178098ba0db7a06dbb01adb80d6da06b5e035a901ad380d69a06b4c01da481ad080768206b40045368129a40b4ca03a610352d0129640d4ac04a51035230229141147a08a3504c3b01f5ac17ad407d6703eb301b1ac178d40bc6705e3300f17c078ba04c5b0262c81f15c078aa06c530262880edac176d407b6703db301ad7c0d6bc06b5d035a781ad380769607b4701da181ad08094d608a6703d2f822974094b603a5903d2b816954074a603a510252582291c0948603a3f0451e8128ec0f46e07a3501d1982e1980dad7d956aea2b3f3d5980d8d7ce46a06e33f35198098be04c5e0262ef30daf906ce06b5fe31adf14d5c0d6a606b4f981a6f0cd2c07693c2347e09a281ad0c0768204a6b0453381296f664b404a590452be5c958094a604a5104523e5c91b6048a08a3f0251d8228dc094668106601eba80f5a80bacc03c750363700f1a80b8cc03c62065b7012db4096ca04b6201dae812d540769a04b49025a280ed04194cc04a6501d2f00e974074b803a5a01d2b012954174a803a5201d2700e9340749803a4a025248129200748c04a4505d2200e9080748203a400251f0128f40924c0f924 16 65535 6 63 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xdab59582f0edc08b4116802d0059c1af133f7e46e464a87950f020c4b8a47082d62da42292e51829634d561a022c20445031604c5059009080048000 0x1715c0b8ac05c5502daf816d740b6b603b5902dab81ed540b6a603b5102da7816d2c0b68e05b430252d8129640b49e08a4d02d238169140948608a3f0251d8228dc0946604e7e066be8235e80daf206d78046bb0235d411ae808c7e0663e8171f0118bc08c5dfd1be822de4116ebf237105da680ed241768a03b4102534822974194b408a560452a8229501949404a49025245188e81146c06c5f0362f01b1740d6be06b5b035ab81ad4c0d69e06b4d035a580ed240d68e07b45035a180ed040d4be06a5d0252d81a9680d4ae06a560452a81292c0d49404a490451f8128ec1146e04a33036b600f5a3f0ac805d60fca34017190076b007b54036b40335900b8d803c680663201b1800769007b4401eb07e55f00dae1f847c0363c0171d0078e1f746401d2402291009cfc03d7e01ebe80f5f3f68fa08c790463afe91c4178bbf64590662a82f144116f403b79045bc022dd80f6ea07b7401db8822d58116aa0bb4ef19a10129a4074b3b924a045230228f40f46c08a350451a01f17c0b8ba07c5b0362c81f15c0b8aa07c530362881ed5c0f6ac07b5503da781ed380769607b4701da1f88d08074b603a590452781292c1148e04a4301d1f8228f40f46e07a3501d1980f1a0178c805b6c01db402ed90076c1f135c02daa0229101f26803c5805e2a01adb0196c806b5c01dac02ed50076a008a4407c9a7c55f00dae00bc7c0363c0171d00d8e1b82580252402291009cfdf357d046bc8235d7e4ae203c7d01e3d00f1e4078f008c7601e3a8231d3d88bc03c52045bf00edf40f6f9f035e01dad032d58076a403b4e01da68129a76e4b408a5601d2680e9280748c08a450452200e8e80947204a3801c9b03e4d00daf805c5d01e2c817154078a205b5d01dac816d54076a204a5903d1d01e8d8118f008c7403dbe02291009cfc05d7d036bc8175d40dae3ee47e05e3efb51f0118f406c790363c0231d8178ea08c7405e3901b1c40d8e003c5e01e2e82edf80f6fa07b7c01dbc81edd7d86e403b7101db8032d68076b20bb5601da882ed181768a04a690652d0329581149a0ba4a025248129201748c08a45045220129040f47407a3601ebe0171740d8b205c550362880ed74076b203b5501da8832d380768403a5902d2501691809cfc05d7d036bc8175d40dae203c7d01e3c80f1d4078e20cc5e01e2e80f154078a5ea37e01dbefa4df0076f403b7901dbc022dd8076ea08b7401db900edc4076e00bb5601daa80ed380769a04a6902d2d0169580749403a4601d1e80e8e80947204a3801d1b0228d41146803a3101c9b03e4d00b8f804a480362f00f168078ac06c5205daf032d480d69a03b49035a280ed040b4b405a5602d250129240f47407a36026b70471b4138d211c6504e30816db40d6d205b65035b081e9b4074d207a6501d30812564232941194602c9d0164d80f254079260273f02f5f80bafa05d7c046bd02f5e411af008d7602eba8175d3ceae40bd71f32b80171f40d8f205c750363880f178078ba07b7d01dbc81edd4076e20bb5e05dae82ed38076920cb4201da08129a4114ba05a5a0252c8129600b4ac08a550452a0129440b49405a4603d1d01e8d8170bde505c01ebe00ede0116e9df3640451a0171740b8aa07b5601daa81ed380769a03a3d0451a80f5f009ad005c5d0362c8171540d8a203b5d01dac80ed54076a203a59 15 32767 6 63 11 2047 21 2097151
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x96809641964095c295c095c0919188a4870686c186c085858580838883808302808a78a06f6563af59a84f2a442c3f14342c29aa225d1d54165c0fda0762001d 0x8785121c1240260900cc5b03315c05b5b016d5c03b4f00ed0c0ca5b03295e1d24f86c92e1a24786490c05a3f0168ec05a370168cc098560175ac05d670171ac06c6a01719c05c6600f17c03c5e00f17403b6b00eda803b67032d9803b5f016d7803b5d860d7003b4f016d3803b4d0329ac0ca6701697c05a5b01695c05a5301693c05a4b01691c05a4300e8fc03a3b00e8dc03a330261980585e0139f003d6c8549e008a74778950960548409921537c012dc008a74850990950640139f21257c02edf003b700229b20f26003e5f0940548409b00f924012de20f374774d9008a7c00e99006a5c00e9300f92424c1900982400f5b806c6b01b1a406c5900edac03b6900ed6403b4f00ed3403b4b00ed2803b47032d1803b458589bc08a6d84c9ac04a6984499c08a6583898c04a6177095406a4f03292c0ca4701a90c03a3f00e8ec03a3700e8cc9205401b5ac06d6a01759c0bd6601b1ac06c6a01b19c0bc6600edac03b6700ed6c03b5a00ed6403b57016d5803b47016d1803b4502e9ac0ba6701a97c05a5b01695c06a5301a93c06a4d01a92c04a4901a91c08a4501a90c04a4100e8fc03a3b00e8dc03a3302619806d6b03759c03c6b00f19c03c5f00f16c03c57022dac0db6a022d9c08b6601ad7c06b5e012d6c04b5a022d5c04b5601ad4c06b5200ed3c03b4e00ed2c03b4a00ed1c03b4600ed0c03b420129ac0da6a02299c08a6601a97c06a5e01296c08a5701294c06a5200e93c03a4e00e92c03a4700e90c03a4200e8fc03a3e00e8f40d86601b5ae1f56700f1ac03c6700f17c03c5d00f16c03c5a00f15e1745600f15403b6b00eda803b67834d9803b5f830d7803b5d00ed3c03b4e00ed360526b76c99c06a5f6e896d9a25701a94c03a4f00e92c03a4700e90c03a3f00e8f403a3b0128e403a3782c8d403a3300e8c49106600f5b803d6d0331a803c6902f19803c6102f1580bc55012dd404b6a032d9804b5d012d6804b59012d600bb56012d540db54012d4404b4a01ed1804a7501a9b804a6a01699804a6201a97804a5d01a97004a5a01296404a5802e95804a5503695004a5201294404a5000e93804a4a01e91803a420335b803d6d00f59403d6202f19803c6500f17803c5d012dd404b6a016d9803b5a00ed5803b4d00ed2804b49012d2003b46012d140db4400ed0404a7501a9b804a6a01699804a6200e97803a5a00e95803a5200e93803a4d00e93003a4a01292404a4800e91804a4503691003a4200e90403a4000e5180f94401299404a5a04695804a4a01691804a3a01e8d8049650265780495a0465580495201a5380494a0165180494200e4f80493a01e4d80393200f5b803d6d02f1b80bc6d02f17803c5903314803c51012dd404b6d012da804b69012da005b66012d940bb64012d8404b5a016d5804b4a01ed1804a7502e9b804a6d0369b004a6a0129a404a6801699804a6501699004a6201298404a6001a97804a5a01695804a5200e93804a4a01e91803a4202e1ba0706c00f5b403d6a03359803d6502f1b803c6d00f17803c5d012dd404b6a032d9803b5a00ed5803b4d00ed2804b49012d2003b46012d140db4400ed0404a7501a9b804a6a01699804a6200e97803a5a00e95803a5200e93803a4d00e93003a4a01292404a4800e91804a4503691003a4200e90403a4001317c04c5e01317406b5f01ad6c06b5701ad4c06b4f01ad3406b4b00ed2406b4701ed1406b4300ed0404a5b01296804a5901295c06a5601294c04a5101291c06a4601291404a3f0128ec04a370128cc04b4f02693c09a4b02691c09a430168fc05a3b0168dc05a3301253c0494b01251c049430124fc0493b0124cc0492f0124ac0492701248c04c5f01317804c5d016d7c07b5d016d6c03b59016d5c05b55016d4c03b51016d3c05b4b016d1c05b4301297c04a5d01293c04a4b01292404a4301290404a3f0128ec04a370128cc0585e80c17007c5f01b17807c5b01716807c5701715807c5301b14807b5f00ed6c07b5700ed4c04b4f012d3804b4d01297c04a5b01295c04a5300e93c03a4d00e8fc04a3b0128e403a330128c60945f82116e0645781514c04b65012d7c04b5b012d6804b57664d5804b53012d3c04b4b012d2804b47484d1804b4301299404a5f81097804a5b01296804a5780895804a5301294804a4f00e93804a4b01292804a4780491804a4300e90804e7e0235f80cd7d01b5f008c7a0231e408c780231d805c750171d00cc7102315808c557ecdf408b79022dd5f337102ed7403b5902ed5403b510129a404a5902293405a4602291408a4451c8e808a36 16 65535 6 63 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1c2e1c0df89d89cd022c91cc2d9b8a9ac71a55c9a6c935c908b8c5183e27c9d74df6d9d665d5e6053ab47713cab3659311523b61ed3181b0cae0b0607cd001f 0x8b5400e9523e47c01edd00db448f497005a5400e9300da4403e5100f92400f5b807c6b01b1a405c6703318c06c6100edbe4036e00edb403b4701ed1803b458fc9bc07a6b01e99e3c26303293c05a4b01691c0ca4300e8fc03a3d00e8ec03a370368d403a3300e4d80f9340175ac05d6701b1ac06c6a01b19c0cc6600f17c03c5e00f17403b6b00ed9c03b57016d5803b5500ed1c06b4600ed16183440329ac0ca6701697c05a5b01695c05a5301a93c06a4b01a91c06a4300e8fc03a3b00e8dc03a3300e4d80986600f5b805c6701719405c5500edac03b6900ed6403b4f00ed3403b4700ed1403b430329bc08a6d0329ac04a6903299c08a6503298c04a6103293c05a4b01691c0ca4300e8fc03a3b00e8dc03a3302716c09c5a02715c0bc56016d6c05b5700e96c03a5700e93c03a3f00e8cc0b95b02e55c0994f02652c0994702650c0593f0164ec059370164cc0392f00e4ac0392700e48c05d6b02f5a805d6701759805c6b02f1a805c6701719803b6b00eda803b6701ed9803b5f016d7803b5d00ed3c05b4e00ed0c03b4200ed040ba6b02e99c05a5f02297405a5b01296405a5701695405a5301294405a4f01692c05a4701690c03a3f00e8ec03a3700e8cc0b86601617a3805c0335ac05d6700f1ac03c6a00f19c0dc6600f17c03c5700f14c08b6b036da808b67022d9808b5f012d7805b5b016d6805b57016d5804b53012d4803b4f00ed3803b4b00ed2803b4700ed1803b4300ed0804a6b0369a808a6702299808a5f01296c05a5a01695c05a5601294c03a4f00e93803a4b00e91c03a4300e90803a3f00e8f803a3d0361980cc5b01715c03b5b00ed6803b5703ed5803b4f00ed1c03b4303e96c0fa5701691c03a3f03e56c0f95771c53c0594b01651d8414300e4fc0393b00e4dc0393303e4bc0f92b03e49c0f92303e1580cd6b01759c03c6b00f1a803c678ed19803c5f8e917803c5d00f15c03c5500f14c03c5200edac03b6a00ed9e3936600ed5e3735600ed5403b4f00ed3803b4d8209ade826771897c05a5b01695d8325300e93c03a4b00e91c03a4300e8fc03a3d00e8ec04a3900e8de3623500e8cc03a3100e4da3513426c19805d6501719403c5b00f16807b6501ed7c03b5b00ed4c07b4f01ad340ca5f01696c05a5703294c0ba4f0229340ba4b0129240ba470229140ba4301290403a3f01e8ec07a3700e8cc0b84e26813005b5f016d6c05b57016d4c07a5f00e96c07a5700e94c05a3f00e8ec03a33016d7c07a5f0168fc03a3b00e8cc0995f02656c0995702654c0593f0164ec059370164cc0392f01e4ac0792700e48c05d6e0171bc05c6e0171b405b6f016db807b6d016d3c03b4b00ed0c05a6f0169b808a6d8c89b005a6b0129a405a6701699405a6301698804a6101298005a4f01692c05a4701690c03a3f01e8ec07a3700e8cc0596e03e5b00586e8c41b005c6502f17c0bc5e03317406b5f01ad7806b5d01ad3c06b4e00ed2c03b4900ed0c06b4200ed040ba5f03697405a5b01695c0ba5502e94c06a4f03292c0ca4701a90c03a3f01e8ec07a3700e8cc0b85e0175b803c6b00f1a405c59016dbc05b6e00edac03b6900ed8c05b6200ed8405b4f016d380bb4d0169bc05a6b01699c05a6301693c0da4d01692c05a4701691405a4300e8fc07a3b01e8dc03a330165b89805401613803c5f00f17803c5d00ed9403b5f02ed7803b5d00ed3c06b4e00ed2c03b4900ed0c03b4200ed040ba5f03697405a5b01695c0ba5502e94c0ca4f01692c05a4703290c03a3f00e8ec03a3700e8cc0b85e00f5b807c6b01b1a407c59016dbc07b6e01edac06b6901ed8c07b6201ad8403b4f00ed3803b4d01e9bc07a6b01e99c07a6301e93c0da4d01692c05a4701e91407a430328fc05a3b0168dc0ca3301e13805d6b01759c05c6b01b1a805c6701719803c5f00f17803c5d01adac06b6a01ad9c0bb6600ed3c03b4e00ed340ba6b02e99c05a5f01696c05a5701694c05a4f01692c05a4701690c06a3f01a8ec06a3701a8cc098660161780be7a0179d80bd7a02f5d804d6e0135b404d6c02f1e805c7600f1b803c6d00f17404c5900f15405c5102ede807b76016db807b6d01ad7403b5901ed5403b51016d3803b49016d0803b410169a804a690169a005a6601699405a6401298405a5601695405a4a01691807a3a01e8d80b8760161ba2706c0235ac08d6a02359c0dd660331ac0dc6a01719c0dc6600f17c03c5d01316c04c5901715c03c5502314c04c5100edac0db6a01ed9c0db6601ed7c06b5d00ed6c03b5901ed5c07b5500ed4c03b5101ed3c03b4b00ed0c04a6b02299c05a5701695805a5502293c04a4b01692805a4701691804a4300e8fc04a3b01e8e807a3701e8d803a330361980be7a0179d80bd7a0175d803d6e00f5b40bc7a01f1d805c6e01f1b405c5e00f16405c5200f14404b6d012da804b69012da005b66012d9405b64012d6805b56012d2807b460129e80ba760169b804a6d0229b005a5e00e96803a5601294803a4e01292807a4600e90804a3e0128f40b8760161ba2606c02f5a80bd6602f1a80bc660131780bb6a016d9803b4d012d2403b45016d040ba6a01e99806a4d00e92407a4500e9041195a046558059460165140593a0164d80792a01e4980bd6a02f59804a5a04695804a4a01691804a3a01e8d80496a02e5980995e0165380394a00e5180494200e4f80493a01e4d8039320124b80492d0175ac0bd6a01759c05d660271ac0bc6a02f19c0bc66016dac0bb6a016d9c05b6600ed7c03b5e00ed7403b4f00e9ac0ba6a01e99c07a6601697c05a5e01e97407a4f01e93805a3f0168f803a3b00e8e403a330168c803a3102e5ac0b96701657e2715d01656c0595901655c0595501654e2615102653c1194b04651c099430164fc0593b0164dc0593300e4bc0792b01e49c0392302717805b5f01e97c07a3f00e8ec03a3304657c1195b04655c119530264fc0593b0164dc0993300e4bc0792b01e49c0392304617809c5b26916811c5789115809b5b016d5c03b4f00e96c07a5701e93c07a3f00e8ec03a3381c56de515702653c1194b04651c099430264fc0593b0164dc0993300e4bc0792b01e49c0392302f5ae3356a01759e305660331ae2f46a01719e2e46600f17c03c5e00f17403b6b8b4da807b678b0d9807b5f8acd7a0c35d01ed3e2b34e00ed2c03b4900ed0e1734200ed060626b79099e2a25f8a497405a5b01296405a574a895628253012945c524f01692c05a4760490c03a3f01e8ec07a3700e8cc9706689417a2305c022df003b7802edd003b700128e008a3400ed3403b4a016d1803b4502e9b805a4e00e93403a3e00e8f40392d0124a40d92500e48405e7e0175a403c7d00f1e403c7500f17403c5a01715803c5501715005b7e00edf40bb7c016d7803b5d02ed7003b4e00ed362127d0129e405a750129c406a5d01695403a3d0128e40da3500e8c40597e8805f009864 16 65535 6 63 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x900090008fc18d8985df7edc7c4a79ca79c077896ea466225f1c5c8a5c415ac6578d4f224d864c844b06484b415c3a5c331d2e5323ab19690d3102aa01060004 0xf5825e57c01b5c25d47c01b1e005c740131c25c46400ed2007b440139f804e7d0139f003d7e9811f407c7901f1d65f4710331b65b4690331940dc6100eda403b598fcd2807b4601e9e804a7901e9e007a7601e9d407a740129c407a6601e9940da4e62890807a3a01e8d807a3501e8d008c6f0171b408c6b01b1a408c6701719408c6301b18403b6b00eda407b4f00ed2c07b4700ed0c07a6701e99807a6502293c08a4e01292c08a4701290d892420128ec07a3a01e8dc07a3600e8cc04b68036d9007b440169b004a6803699004a6095897005a5403e49004b58036d5007b4401a9b00ca6401a97004a5803295004a5003e4925657c01b5c00dc7c01b1e005c7401b1c23d35800ed2007b4400f9fa5857d01f5e407d7595d5c403c698f116807c56012df404b7a012de404b7801edd804b7501edd1c935e012d4804b4d012d2807b46012d1407b4401e9f804a7d0229f25525e0129680ca5601294803a4e01293403a4c0128f804a3d0124980f92400f5ba6446f98d1b407c6b91d1a407c678c11966246398518403b5901ed3c03b4b8ecd2807b478b0d1803b439689be5926d01e9ac04a6901e99d3126595098c04a6172093dbc24b68491d8624300e8fd5923d01e8ec07a374888d403a3301b59406c6500f16c03c5a01ad5c06b5602ed5403b4b01ad2803b4901ad1c06b4600ed0c03b4101a97c06a5d01a96c06a5703695406a5301a93c06a4b01a91c06a4300e8fc07a3b01e8dc03a330171a403b59016d2805b46016d1408a5d01296408a550129440986403e5b008c7c0131e25047401b1c004a480229100fb6e00ed3803b4d01692803a4901691803a410168d805a3501a4f4049390364d4049310179f805d6901b5a005c7e01b1f65147c00f17803c5d00ede405b7500edc405b5a00ed6405b56016d5405b5400ed4405b46016d164f27d0129e405a750129c406a5d01696405a5501a94406a4d0129240da450129040597e9385f0098640175b805b6502293408a450165b8a20540231b006c60022910a1054036d5006a5c03695003a4c01e910a00640171b805b6e02edb40fb5e00e9a403a610168d805a3502e4f40d93527c11006d6e02f1be4c46e02f1b403b6b00eda405b6700ed8c03b61016d1c05b46016d164b26f0169ac05a6792898c06a4f02e9340ba4b02e91c0da4501a90c03a3f01e8ec07a3700e8ce4916e27815006c6501b17c06c5e01b17403b5b01ad6806b5701ad5803b5301ad1c06b4601ed1406a5f01a96c06a5701a94c06a4f01a93406a4b01292406a4702291406a4301290403a3f01e8ec07a3700e8cc06d6e00f1ac03c6901b16407b67016d9407b5500ed2c0cb4a01ed1c0bb4600ed0c0ba6f0229b40ba6b0129a40ba670229940ba6301298406a4f03292c0ca4701a90c03a3f01e8ec07a3700e8cc9d05401b5a80bd6601b1a80bc6600f17803c5d01ad6803b5901ad5803b5101ad1807b450129a80ba6601293404a450129040f94502619806e7a02f9d806d7a02f5d803d6e00f5b406c6a00f1a406c6600f18406c5601f15404b7a02edd806b6e012d8806b5e012d7406b5c012d5404b52012d4404b50012d2807b460129e80ba7600e9b804a6a01699803a6201a95804a5502295003a4e01292807a4600e90804a3e0128f4049269144900987601b9e80be7602f5e80bd7600f5b804d6a01759803d6201b1e80bc7600f1b803c6d01317804c5d01317006b6a00eda406b6600ed8407b5d00ed6405b5500ed4406b4601ed140ba7a02e9d806a6e01a98806a5e01a97406a4e01a93406a4c01292406a4201290406a4001e8e807a360261d806d6b0375a80dd6703759808c6b0371a808c6702319803c5f00f17804c5b01316808c5701315806c5300f14803b6b01ed9c03b5b01ed5c03b5301ed3c07b4d00ed2c03b4901ed1c05b4500ed0c03b410129ac0da6a02299c08a6601a97c06a5e01296c08a5701294c06a5201a93c06a4e01a93403a3f0128ec07a3a01e8dc07a3600e8cc0d86601b5ae5256a93559e4856601b1ae4746a02f19e4646600f17c03c5e00f17403b6b01ed9c03b5b8e8d6803b5901ed5e2b35600ed4c03b5101ed1e2b3468dcd160926b7ac99c06a5f6ec96d9c25701a94c06a4f4c09364424b0129264324790891406a4301290403a3f01e8ec07a3700e8cc9c06600f5b805b6501e9a63e26102293408a45022db003b600228d00f934 16 65535 6 63 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7dcaf62a7219ea2979c8e658dc28b4a890980a2799c774975096be5684e6411608e5c5151ab4c9443653c1d3714301c299a212219dd135a0b60041d02080008 0x4c5b01316806b5f032d6c0cb5701ad4c08b4f01ed3408b4b00ed2408b4701ed1408b4300ed0406a5f01a97804a5b01294c06a5201a93c06a4e01a93408a3f0128ec08a370128cc0884e9fc1327c5659f119406b5f948d740cb5b032d5e2f35501ad4c06b4f91cd340cb4b00ed240cb47a00d1406b4300ed0406a5f7649740ca5b03295da625501a94c06a4f7389340ca4b0129240ca479f891406a430129056723f5448ed3a2374788cc05b6f016dac05b67016d8c05b5f01ad7405b5b016d5c05b55016d4c06b4f01ad2c06b4701ad0c05a6f0169ac05a6701698c05a5f01a97405a5b01695c05a5501694c06a4f01a92c06a4701a90d6623f5408ed392374748cc0596e00f9f803e7d00f9f005d7e00f1a405c59016de803b79016de005b76016dd405b7400edc405b66016d9405b4a016d1805b45016d127727d0169e405a759cc9c40ba6d0129a40da65012985d224d0169140ba394708c40597e9c05f0b305400f1ac03c69016d9c05b66016d9403b4b016d2805b47016d1803b4301e9bc07a6d01e9ac04a6901e99c08a6501e98c04a6175893c05a4b01691d8e24300e8fc07a3b01e8e407a3700e8cd1b2310179f805d6900f1f403c7a00f1e403c780171d803c750171d003c5d00f16805c5600f15405c54016df803b7d01edf005b5e00ed740bb5c00ed3803b4d9d89f405a790169d67227174497405a5553c92403a4100e8f404a390368d403a310165fa6f17c2c81900f96c2c415003e7c0139e27867401f9c003b7801edd004a680229911a2302c015003c7802f1d007b7c00ede00bb7400edc003a400128e008a340139f804e7d0139f005d7e0131a405c599dcdf405b79016dd67637102edb403b6902ed9403b6192cd3405b450169e804a790169e005a760169d405a740129c405a6601699405a4a01691805a450169100da3e4648c80597e9b85f0af0540131ac04c69022dbc07b6d022dac03b69022d9c07b65022d8c03b6193cd3c05b4b016d1e2134301699c05a6601699404a4b01692805a4701691804a430228fc08a3e0128ec08a370128cd18232012de00db74012d0007a7c00e9e00da740129c003a4c01e91003b50012d200db4400e9700ba5400e93004a4802e91003a400179f805d699cd1f405c790171d67247192917405c55012df404b7a012de404b78016dd804b75016dd004b5d012d6805b56012d5405b5458cd3804b420169f804a7d0229f005a5e0129740da5c00e93804a4a02e91803a420128f804a3d0165fa6d17c2b819003d6e00ed640fa6a02e99805a5601695405a3a0168d80b95d0125640d9550125440b92945048403b6a03ed9803b4d00ed2805b4600ed140ba6e01693803a4d00e8f803a3d5304e40393100e4b404929036494039210135b804b5902e97403a5902e95403a5103e5a80d966016558059550164e8059360364b9131220129a80fa6601293404a4a01691804a455848f804a320365b80594e0125340393e0124e80b93600e4c80492e0124b405c6e016d2405a6f9c09b405a6b0169a405a6701699405a639bc9840fa5f03e96c0fa5703e94c05a3f9248f405a3b0168dc05a350168cc0596f9b85b40596b0165a405967016594059639b45840f95f03e56c0f95703e54c0593f7404f40593b0164dc059350164cd6012f5284ad3512743848cad04403e97c0fa5b03e95c0fa539388fc05a3b0168de2023303e57c0f95b03e55c0f9537544fc0593b0164dd8d13357c4bd4912b4d049d0c1239f15ba7c4599ecdbe7a36d016dac03b69016d9e303659e4d8c03b61934d3e4834d016d2c05b478b8d161f3439d49be7426d0169ac04a6901699da72659c498c04a6175093dcf24d01692c05a476949158c2435788fd4823b4cc8dd0b2339b05ba6b16c2b015003c5f00f17803c5d00ed6c03b5a00ed6403b5701ad5803b5300ed4403b4701ad1803b4501a97c06a5b01a95c06a5301a93c06a4d01a92c04a4901a91c08a4501a90c04a4100e8fc03a3b00e8dc03a3300ed3c03a4f00e92c03a4700e90c03a3f00e8ec03a3302653c0994b02651c099430164fc0593b0164dc0593300e4bc0392b00e49c0392300f17c03c5e00f17403b5f00ed7403b4f00ed2c03b4900ed0c03b4101697c08a5d01696c04a5901695c05a5501694c04a5101693c05a4b01691c05a4300e8fc03a3b00e8dc03a3301617a6805c00f17c03c5b00f15c03c53022d7c06b5e022d6c05b5a022d5c05b56022d4c06b5200ed2c03b4a02297c04a5b02295c04a5300e93c03a4e00e92c03a4300e90803a3f00e8f803a3d00f19403c5f00f16c03c5a00f15e2d45600f14c03b6500ed7e6935e00ed6c03b5a00ed5e6735600ed4c03b5273097dbf25b69095d8b25300e93c03a4d00e92c03a4748c91403a4300e8fc03a3d00e8ec04a3900e8de6623500e8cc03a3100f9f807d7e0335f406d7c01f1e807c7901f1e007c760171d405c740331c407c5601f15403b6900ed6407b4d016d1807b4501ed126027d01e9e407a759609c40ca5d0129640da550129455d23d01e8d405c5701715805c5500ed6c03b59016d3c07b4d016d1c05b4500ed0c05a5f01697405a5b01296405a5702295405a5301294405a4f01692c05a4701690c03a3f01e8ec07a3700e8cc03e7e0335f407d7a01b5e406d7801f5d807d7501f5d007c7e0331f405c7c01f17807c5d00eda407b5d032d6807b5601ed5407b54032d2803b4900ed225f27d01e9e407a7595c9c40da4d0129240da450129055c23d01e8d406c5f01b17806c5d01ad7c06b5d00ed6c06b5a01ad5c06b5601ed5403b4b01ad2803b4901a97c06a5b01a95c06a5301a93c06a4d01a92c04a4901a91c08a4501a90c04a4100e8fc07a3b01e8dc03a3301b5f004d789755d005d709791e005c7401296008a5401b5e00cd740171f004c780331d006c7001292008a44 16 65535 6 63 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x18514e014 0x1ad3c03b4b026d1c06b4301a93c03a4b00e90c06a3f01a53c0994b02651c069430264fc0993b0264dc0993300e4bc0792b01e49c0392300f16c03c5a01ad7c06b5e00ed6c03b5301ad4806b4f01ad3806b4d01a97c0ca5b03295c06a5301e93c08a4d01e92c04a4901e91c07a4501e90c04a4100e8fc07a3b01e8dc03a3301e13a8104c01ad3c04b4b026d1c06b4301a93c09a4b02691c06a430268fc09a3b0268dc09a3301a53c0494b01250c0693f0224bc0492b02249c04923 11 2047 5 31 11 2047 22 4194303
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_20 (Nat.sub p 640)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x2810993f3459fc264fc914018b735c599adb7cd6db66b6c73c6749d9bececdc66b4df35a6d9ca3ece51c66b4c736a6d9b530cda5b66d2c33596e9acb600315e666bd3405c999ab4cc8d4016b72a46f95236ca918e548c32dc7d96e38cb95f25c8f92e46496e34ca89be544db2ad7d956b8cad5f2554bd2a263005abc855aa4e8f9284749393ec9c5f242acf24c6e92537c9298e492dd2156690a3548519a452492124b90923c849140169f1e36e8f137c7b1f23d4b91e2638d63346b17a356cd1c05c8d5ab46a8d63526800b4b88eb54629b2310d911d6688e3544719a236d511b6688da744697e234bb11a53898aec4c546230bd1245688c2e002d1e204fb1017c82eb3c3c5121949f0e12486525c3291e194870c35c82e2b41c9be146f90a26483935c255f20e4cf0826c83dba41c98e0b6cd05b5e82d1a802d0e018bf00c5b81c3640315e018a700a5e80c2e40295a0148c00a5b76e37bb71b5db8c6edc617da3ebed1c5f7af8fbc7c7de323ed165db6deedb6d7c2bebe15c5f1af8f835e76db1bd91f9ec8f8f637276da7bd2df9e96f8edb4b796b93cb5c1e50b8edb477723f3b91f1dc6fcee37c775af3ba9b9dd4c4ee36476da180295dc1ad4eac7c75e3a3aadf5d52f8e0d67742373a0dbdd06c6e816e706b33831a9c18cce0b6b7263f3931f1c94e4e0b6771c9a382d6dc16aee2134705a5b82d1dc168a00a4f6b235b7a9f9bd4f8d64676b22fb5914db56dedc35c6d5b1b6c985b54dcd63666b1af358999b10b8d62566b12335ad3dad686d612400525b215a9a86d8d406c642b33211a9908ccc836b68ab93455c1906cec835f641aeb20d4d9d8d8c834f66db6320d0d904d4c82666412732a975954a2c805e6462b32296d914aec805c00523b1b1f58d2f8b4d675a635b0edf9876f8c3a7e61d3e2d319d84488c21445a62db049b1698aec01345ed27afc4917b496bda475ed21af4971696acb636f5da3e2ecd916c6d6ba57c5b1b3ae4db1718e8b63635b5af2dad496d4dcb63555a5332d29796948c00a4354eb5abf5a55f6fcafb7c57d392c29f1612e0af97e57cbe2a759d5a8dead46356db0ab4db9538cca9b6655cb72ab599558cca9b5e54dab0028fd3cad6a4d69526392929f9494f8a5b7052cbe2925f9492f89e56751237a8918d456c2a226e4f1b3278999412dc9fd664fe332789793c4ac9e2460051da415ad34ad29a4724d23826cdc1342fc9a17c482b3a411a9208cc9045e4b89b25c4d1208b69045a4ac2e241159292889435d48229a4c5b9256cc90452481b5240d99204d4902660051b98f5ad0cad28647e4323e234df10c6fc8637c4313f22c5b90c4f887b7c43d3e21e5f1104b88815c43cb22185f90d2c88617c31eb39e716d048b282362411b020c981042dc8216c3ce2ba024d90126879b4b3fca21fcd34f36867e1443d1279f0930f82487c0243d1259e891cf54987a2433cd1f18ed10d18de77d7c3be321a31acecaf87607c346339d51b0e8ae874044346319c5178e28a47136e389371c45b8d18aa6935f37daa1a4d6cdb8d86da6036c361a4d5cd84706c034349a99a6d38d368469a5234caf1a4d14d146863a6633a3719c5b8cbacc6616e32e3318e978c90b863a5631c920028cc026be62354009ad97d1b0be4d85f2602f8b617c580026ae5ca382e51a1724e0b9268013532b5a716a8d0b526856b422b52f95a94cb1ac85826d2b4af95a54cad0bc013450092f94e57ca72b65395729ca994c950024b6012570092993ed789f2be4f95327c2f13b1509d6a80123f0091d9311a0988c04c3540091b92657c932b64995724ca9924950024660115f2312f91896c8c4ae4625322caa00456c022ae01153211af10897c844a64205e20a2a104d500227e0113b1f6340fb1807d6a8011371e12f8f096c784ae3c2531dcaa0044cc678de3a46419e358e35f0714f833c671bd220cf18c688bc362441a2290d09b8682c43406e19e2a8044bc578de3246415e358c35f0612f82bc6717ca20af18c588bc2e144162290b0d88582dc2c06e15e2a8044ac498de2a464126358a35f0516e024c6713da409318c4a8bc25452129b10941b8498aa0112700e3788c5b0458c801c6b10abe0845f0038ce2014400e318671783d28819c520cdb70749b0334dc1996e0dc2f0665b0340d81a0540cc37007154226be18354089ad8591b02c4c01616c089ab8528e0292681135308da704c4d02368411a5208c2f044d14034680235f011ad83d1b0046ae0e35c011a9808d3c046960c56c011a382cdb00468602a4f01525822d70112a002a470392601c4a00548602a3f0151d813170092a002a370192e00c4a0054660212400caa00448c010ac0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 fullMask g_30 ep_30 642 bds_30 (dagTraceF fullMask rootStock 10 f_30) (cur_30 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 642 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 642 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 642 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 642 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := nj_30_20
theorem lb_30 : LowerBin fullMask rootStock g_30 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def wg : List Gate := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3936921736 * 2 ^ 32 + 3363866752) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3936921736 * 2 ^ 32 + 3363866752)) (12 - 1) := by
  rw [show canon fullMask (3936921736 * 2 ^ 32 + 3363866752) = g_30 by decide]
  exact lb_30

end PEqualNP.Outside.L_meta_91612

theorem PEqualNP.Outside.L_meta_91612 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921736 * 2 ^ 32 + 3363866752) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921736 * 2 ^ 32 + 3363866752) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_91612.table2_from_lowerBin (3936921736 * 2 ^ 32 + 3363866752) 12 PEqualNP.Outside.L_meta_91612.root_lb PEqualNP.Outside.L_meta_91612.wg 17 rfl PEqualNP.Outside.L_meta_91612.wfits PEqualNP.Outside.L_meta_91612.weval
