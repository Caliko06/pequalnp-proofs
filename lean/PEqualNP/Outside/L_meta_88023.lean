import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88023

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

def m_1 : Nat := 0xc0c00000c0c0
def s_1 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_1 : Nat := 0x40000040c0
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0xf000f0000000000
def s_3 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_3 : Nat := 0x100070000000000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_3 : ep_3 = edgePack 0xf000f0000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaaaa0000
def s_4 : List Nat := [0x22220000, 0xa0a0000, 0xaa0000]
def g_4 : Nat := 0x22a0000
def ep_4 : Nat := 0x280000000000000208000000000000022000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xaaaa0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaaaa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc00000000
def s_5 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_5 : Nat := 0x44c00000000
def ep_5 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_5 : ep_5 = edgePack 0xcccc00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff0000000000
def s_6 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_6 : Nat := 0x170000000000
def ep_6 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_6 : ep_6 = edgePack 0xff0000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x2222222222222222
def s_7 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_7 : Nat := 0x2020202220222
def ep_7 : Nat := 0x220002000000200000000000002000000200020000202020200020000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x2222222222222222 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x4444444444444444
def s_8 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_8 : Nat := 0x4044400044444
def ep_8 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x4444444444444444 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xc0c0c0c0c0c0c0c0
def s_9 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_9 : Nat := 0x40000040c0
def ep_9 : Nat := 0x408000000040000040c00000004000000080000000000000000000000000000000000000004000004000
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c0c0c0c0c0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf000f000f000f00
def s_10 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_10 : Nat := 0x100070003000700
def ep_10 : Nat := 0x200000000000600000004000000000000000000000000000000000001000200030002000100040000000400
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa0000
def s_11 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_11 : Nat := 0xa0000022a0000
def ep_11 : Nat := 0x22000000000000000000000000a000000280000000a00000208000000000000022000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccc0000cccc
def s_12 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_12 : Nat := 0x44c000044cc
def ep_12 : Nat := 0x408000000000000000000000004800000088000004080000000000000000000000000000044000004400
theorem epk_12 : ep_12 = edgePack 0xcccc0000cccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_5
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x3333000033330000
def s_13 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_13 : Nat := 0x1113000013330000
def ep_13 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000001110000010000000
theorem epk_13 : ep_13 = edgePack 0x3333000033330000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f00000f0f0
def s_14 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_14 : Nat := 0x1050000050f0
def ep_14 : Nat := 0x40a0000000000000000000000040000000a0000000000000000000001000000000000000105000005000
theorem epk_14 : ep_14 = edgePack 0xf0f00000f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x170000005700
def ep_15 : Nat := 0x400000000000000000000000000000000000000006000000020000001200000002000000140000005400
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0x22a02aa
def ep_16 : Nat := 0x8000000000002800a8000000000208020000000000022002000000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555555500000000
def s_17 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_17 : Nat := 0x1115155500000000
def ep_17 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555555500000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc00000000
def s_18 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_18 : Nat := 0xc044c00000000
def ep_18 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_18 : ep_18 = edgePack 0xcccccccc00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f00000000
def s_19 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_19 : Nat := 0x10f070f00000000
def ep_19 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff0000000000
def s_20 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_20 : Nat := 0x1100170000000000
def ep_20 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_20 : ep_20 = edgePack 0xff00ff0000000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff0000
def s_21 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_21 : Nat := 0x133f0000
def ep_21 : Nat := 0x2c000000000000020c000000000000133000000000000010000000
theorem epk_21 : ep_21 = edgePack 0xffff0000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff00000000
def s_22 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_22 : Nat := 0x175f00000000
def ep_22 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_22 : ep_22 = edgePack 0xffff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x5555555555555555
def s_23 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_23 : Nat := 0x1115155511155555
def ep_23 : Nat := 0x400000000440000044400004004000040000000404000004000011101000111000000000000000000000
theorem epk_23 : ep_23 = edgePack 0x5555555555555555 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_17
  · exact lb_2
theorem sub_23 : ∀ b ∈ bds_23, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xaaaaaaaaaaaaaaaa
def s_24 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_24 : Nat := 0xa020a022a02aa
def ep_24 : Nat := 0x22000a00000020000000080000a0008002800a8000a020a0208020000000200022002000000000000000000
theorem epk_24 : ep_24 = edgePack 0xaaaaaaaaaaaaaaaa g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_11
  · exact lb_16
  · exact lb_4
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8818618608226306206206206205e25e05a25a05a05a05a05435405405405405404e34e04e04e048348046128f033001 0x1f0240301c1c03a030222a34e293422814a021322705e250522404e2104a200461e0420382d0382a038261d0251b0240201d171341612414124090141104c100440f0240b4500a14c090400705c060240501c031241934e1834215152131420213a0392a1205e0e0520d04e0c04a08046040420382a038260201dde34fd6343ce24fc4243be23fb123b922376b2330494f6713f621375912f4d127410433703b2b0331a02b010230381b0001f 12 4095 5 31 11 2047 20 1048575
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b46d0b42a3a81dd741d0741d068da064581589605447e1c07014850140410c4300c00300000 0x3d049da5ce8920a0a3f2a56142a09d074abe0bde052e41f420eb806c60320e150709ac03ba83cd01a660909061681cb41d2808ad049614a4c996c17b20a5883e781d600d840641c2d0e150709af04b7024b00eb849050293024141c461722048481c 10 1023 4 15 10 1023 17 131071
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf45e83d0743e436b2d05a0b41682d0543a8140a804e19c0db191301600c0170ae0582b01602c04880c410001 0x17d142a8a65d25ca0249700a2a89a04a5e094a58493b01255e246b64841257ad0a74e1369c24c0e0a41c10d6450aa29950102809252028a048012d7825a95834eae6954cd1a89a14f1469c27d384b81c1c838310703324152201243024926a05c08221a0c324d800745808a6228cb35d7e294544ca50273c04a9008cc810a381f2503a8c06c380c81c168382a0704d14096101240024 11 2047 5 31 11 2047 19 524287
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209208858808808048008008008008008007847807807807807806e539b3803803421cc1c01c018218000c000000000 0x7d25c04a545012474028038247b15c7a154730186d0147625c7525474128731246f15c6e1540512c038186d0149145e904528034d7e34a8d3468a3458925e8825d8725c86255822528124e8024d7f23e7e23d5b12d7c12a79126781257712429039180317202a71029700286c026040215514c6904004b5e04b525823d6a239682355b23163146631365a12e0383903831038196525c5012404c5e04c526624d6024953245642410495e6314e6313e4f1260384903841 12 4095 5 31 11 2047 20 1048575
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1983305c5b81702e05c0a4b482904e242e80100200400708e01c0304600821000ca1803006000600000000 0x9e4589d4500934c9c04c038409a458994509424c9814c971409423e8e232ae45eac459ab452aa451a9450a634e7f34da824e8124da823ea62398d2328a231a314ea214da114c531459f1429b04e210499604295041930408f24c8e0408c4508b24c7d1287b124760286f0248525c049287a124750286e0248525c8412483028 11 2047 5 31 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21a0340661c8390320621b8758eb0560a82d41a03405c6b8122a4034a588a0940242480900a414028050005 0xc235ec1352b534e8034dbb24aba249a824680241a8236b62355813dc0135bf0391e0312a029190218f2348b244b8124ad4505514c090408525c5012405028b3024bd45ebc452bb34eba34da63457e342b925eb7252b6246a6245b523e7e23d6012db4125b20290c021ad45cb0144af048ad35ca515c049509e05c9a050a745ca415ca01509d05c99050a72498c24194040a7450a5458a44509c04c9804004c58a04505514c0384c97040 11 2047 5 31 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xee1d83a0f40e81d0371ee0a1f402614c098118e3046059aa0930a60482885102203c47801702000200000000 0xdc45ddc351d425dae24de3249e2245b7241bd239912310494d0494ae114604945e0144df0493c041dd154ad350da13cd9030dc45ddc35dcd251bc24990241c123ddb239d8235822310495d0493d049354c051d70393203185454d51448535cd3134d2038cc45dd435dae34dd1349d0345c1341cc2510495d0494d049454b051cf04925041ad244c8124c7124ad450c715cc8341c724dcd451cc35dcc25dcb24eb724aca246822420492d0492ac912604925c6124c50290e021c3144 11 2047 5 31 11 2047 20 1048575
def cc_24_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc920 0x854b9bad737520ea94d 4 15 2 3 10 1023 19 524287
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_7 (Nat.sub p 224)) (cc_24_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0xdf493be9177ca36f944df09202d3f74aa6bb5dd7473b24f364186ba35d707202d0f54a267b5dd2269a40e33da4e7b45cf0920293f1628e2a5dc549d8a91b149363b41c749b8a493141480a43c32897ed7afda95f935bf072028feca2f59452b269d64d36c92f5c124b24a56491ac91f59125b3049640a4051dd7944af0912717ab5ae49c59938a5271464e2849a3ea78a1268e6922c524509329d265364ca650450932853916272284e04c9309d2f1625e284b94c972812610a4c20ca23e93080028ddb22f364528e4991c101b1a345c508b498d8d15b12f3625d6c4b8d89560d2e4192483050d8949b1273624d6c47cd88f5f52e3612a7a2b8f4551b093361256c248e6971cd2a3992873248d80a9b014b60286d2b8da551b40a3602601466d08e5a420342350127ec6935952e31a416327c024dd69272d24a5f8a0b4919712e2e0285a484b45380497a734e4e694a914150a62a0404e68ca40a139a1282404e28c9c4b80493a1451426ba8413925a8210464207c840d90812a1b414349a840900421a0024382a470178f4121c0523a4b874490e01f1c0360107658178cc1e198343304858148b01f160362c04a58090b4121601d0106636d386da10d94a1b0bc4c0906c290d84e220b8440906c250d8461f048361086c128e03a1b048020ac09a701342162682c49008a90a12402284041783c26078440f0480414808270104a098a012530242001046050b80a090140e01042032480407404118001f 8 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 228 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 224 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_7 : treeBlockF 224 228 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nj_24_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_6 (fun _ h1 h2 => treeBlockF_at nb_24_7 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := nj_24_7
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x3333333333333333
def s_25 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_25 : Nat := 0x1113131313331333
def ep_25 : Nat := 0x220002000000200000000000002000000200020000202020200020000000000000000001110101010001000
theorem epk_25 : ep_25 = edgePack 0x3333333333333333 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0xc044c000c44cc
def ep_26 : Nat := 0x408000000440000044c0000c0048000c0088000c0408000c000000000000000000000000044000004400
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_12
  · exact lb_18
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x1eff5f9fc61f 4 15 3 7 6 63 9 511
def f_26 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f
def s_27 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_27 : Nat := 0x10f070f030f070f
def ep_27 : Nat := 0x20000000000060000000400000e0008000c0008000000000000000001000200030002000100040000000400
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_19
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f0
def s_28 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_28 : Nat := 0x10101050103050f0
def ep_28 : Nat := 0x2040a000000040000040c000000040002000a0000000000000000010101000103000001010105010005000
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f0 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_14
  · exact lb_1
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff00
def s_29 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_29 : Nat := 0x1100170013005700
def ep_29 : Nat := 0x200400000000600000044000000000000000000000006000200020011001200130002001100140010005400
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff00 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20), (m_6, s_6, 4, g_6), (m_3, s_3, 4, g_3)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_15
  · exact lb_20
  · exact lb_6
  · exact lb_3
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d2500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0482e19138040341a35d14359073551835104a5904a5103959039511705e1704e030360381e131500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360381e0a250091500805c0623804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0482edf34fd634bbb3479a3439424b8c2437d23b6b2336314b591434d13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4198a57481885009f0be07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x1f9427c4ea62528292a595e9256a39568654a113e4c4ca092d070741c1a800581c157a051201456511181468551101442051b01468501914c6251180145a0515a305257141544e051224a468c91142424e9db5a74d09ca5270929b95e6a56999565e549714e5852951464c5081c1d070692816070550014 11 2047 5 31 10 1023 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42e3b82e0b45ef781c2701c064d9064163581605809d1c8701c0611805114050140230801100400 0x5f2409028178132d81262459c28a36896a612139232c029d3c52ae8a343142b827cbc4cad0968382d0703a0e056289258014ac49114522a8225313c9025948052b92d41242704655057a88ad501569e2a5384f960994112d0705a0e0741c0ac81247e0292805240a84613c8a25910051f00a3e02c 10 1023 4 15 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05642c0580b0150aa0540a81502a04e39c1382704839011863028f500a0130a604c09050101000000000000 0x7f24a6e2328b45e8a4528935a6d3428825e8525a84256822526d23d811292c1210482d0482a80026048257e024762347a03476250751507405c7223c71128700246e0347c45e7b452793526d34a7825e7725a732566f2526d23d3a1316c129261210483d0482d04825451385b02c5b1425813a6a459694515a2525724a6814e5114a67146491426613e351325a12d0381d0381a650160381564014 11 2047 5 31 11 2047 20 1048575
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408c48c08c057b56056050350050036d3603413213203013002c210e1001000c20a10a00a0043040040021020001000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d8a2497b241b023aaf239ae238ad2366f2316915961151aa13aa9139a8138a5136431310f03da203a9d0369c0359b034722389913898034913528934a9724e8524a96246772429123d3b13195129351210483d0482d04825762408e0248e13c8e24a7a2329135a793429324e8224a922466f2429123d901292f1210482d0482a8f026048258d024722347f034722487623c8712886024830246e13c 12 4095 5 31 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e85259d2252d1251cf250cc15e51159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9250b735cb6150ac138a7134a4038a10347223cab128a612404828a0024ac238ab234a30389f0344523ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1706e05c07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735476250481500805c722384513804034da024de45edd45dd4455b1452dc356d4355db34eb134dd9239772316a15962151d8139491311403dd7035d0250c71507645cce15ccb150c505c04850d035ccd15cca150c405cbe050d034eb93424845cce15ccd150c305c03850c745ccb25cca250c205cbd050c7349b6341c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208820180010 0xe2014db45eb345dde35add359d5356b3351d5346dc345e3249822418b2397c231e11494f1410c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_7 (Nat.sub p 224)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xe0493c405380a4f00450169faf17b5e2eebb56d769db40935d1ceb939d706a02d2ef1a75e349bc4bd7894af128e834ebc4a19a57334a85e15eca4b994942f0a95e151c76937854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e5284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e609c4c0349549d2a91a549480a4b8d49d1a91a351ec69298d04d1c92a341200a437e8bcfd149f9ad3f25e862510c091f92d3f25683048fc949f894bf0267f494fc090051db645e6c8a4f40d1b1a93625e6c4b4e8941d0a83a05c6c4ace08f1c094380246c4a4dc0d1b11eb612901466c91659228b214e6428cc84f9900b3201401296b51656a28ad14e5e480bc13168a32d13e5b048b44b404a1ac0144e4b4aa92154222715e52278a405138ad271564e2a49c4f8049d9ea523d2bc94050f4ad241503d2ac884f11096220143d2a47a4f8f4969e8163e2847c4e8f40a00933206b440d0881291024a202bc6c05080ad1a140202ac60530c0a218014202a440538b40a1014a2b460405189cae139542702840508800b10a4a2146442508849d100140124638d2475280e3450109e2ed74649c0bb511709c0211c39af0735a132a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c8e00a2902350020ac040f8041b8001f 8 11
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

def m_30 : Nat := 0xffff0000ffff
def s_30 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_30 : Nat := 0x175f000057ff
def ep_30 : Nat := 0x40a0000000000000000000000048000000a80000060a0000020000001200000002000000145000005400
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_22, s_22, 5, g_22)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_15
  · exact lb_22
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_30 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 1 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 1 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff0000ffff0000
def s_31 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_31 : Nat := 0x111f0000133f0000
def ep_31 : Nat := 0x22000000000000000000000000e0000002c0000000e0000020c000011100000133000001110000010000000
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff0000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_21, s_21, 5, g_21)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_21
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff
def s_32 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_32 : Nat := 0x133f57ff
def ep_32 : Nat := 0x44c000000000002c00a800000000020c020000000000133002000000000010005400
theorem epk_32 : ep_32 = edgePack 0xffffffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_21
  · exact lb_4
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x111f175f00000000
def ep_33 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_22
  · exact lb_3
  · exact lb_2
  · exact lb_5
  · exact lb_6
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 14 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 14 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x111f175f133f57ff
def ep_34 : Nat := 0x22040a000000640000044c0000e0048002c00a8000e060a020c020011101200133002001110145010005400
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 8, g_24), (m_29, s_29, 8, g_29), (m_33, s_33, 8, g_33), (m_30, s_30, 7, g_30), (m_26, s_26, 7, g_26), (m_28, s_28, 6, g_28), (m_25, s_25, 6, g_25), (m_31, s_31, 6, g_31), (m_27, s_27, 6, g_27), (m_23, s_23, 6, g_23), (m_32, s_32, 6, g_32), (m_21, s_21, 5, g_21), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_19, s_19, 5, g_19), (m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_12, s_12, 5, g_12), (m_6, s_6, 4, g_6), (m_1, s_1, 4, g_1), (m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_18, s_18, 5, g_18), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_29
  · exact lb_33
  · exact lb_30
  · exact lb_26
  · exact lb_28
  · exact lb_25
  · exact lb_31
  · exact lb_27
  · exact lb_23
  · exact lb_32
  · exact lb_21
  · exact lb_8
  · exact lb_9
  · exact lb_19
  · exact lb_10
  · exact lb_13
  · exact lb_7
  · exact lb_14
  · exact lb_11
  · exact lb_16
  · exact lb_12
  · exact lb_6
  · exact lb_1
  · exact lb_17
  · exact lb_0
  · exact lb_22
  · exact lb_3
  · exact lb_2
  · exact lb_18
  · exact lb_15
  · exact lb_20
  · exact lb_5
  · exact lb_4
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd40662132e07908dbe93dde2ec5555e09a3d6d023a545b238d8813c3811ef5ae02f6457b22018616ba91505a282013d0888ac41069a8c0b048510e1625044d801420001 0x3a7c0789e003a740249c008b48016d00069300135a406a5a00e9580395e0165380894a022518059420244e81c13600e4b81484600e0b804e7e0135a40ec7d0431e40ec7504b1c41d37d042dd403a7e00e9f403a7c01a9e803a7901a9e003a7600e9d403a740429c803a7106c9c003a5e01a96803a5601294803a4e05e92803a460369080823a00e8d80397d00e5e40397500e5c40695a00e5581484600e0b80381e05e96803a560125780695a01a5580495200e5381b93a06e4d80392e0221180ee7e0435f404d7903b5d404d7103b1a412c5a03b1581bb7d03add418b6500e9f803a7d00e9f008a7a00e9e408a7800e9d803a7500e9d00ea7200e9c41927000e97811a5a00e95804a5200e93808a4a00e91805a4206e8e803a3600e5f40397900e5d40397105e568039560221180382e00e0780495e01a568069560125480594e022528089460165080392e0435f404d790435d404d7103b1f412c7903b1d412c7106319419b5600e9f803a7d00e9f009a7a00e9e409a7800e9d803a7500e9d018a7200e9c41727000e97811a5a00e95804a5200e9380fa4a00e9180c24200e5f80397d00e5f00397900e5d41897200e5c40b970072568039560521f80a87c0521180382e00e07803a5d01a96803a5600e9540996a0265980395e0165380894a0225180594200e4b81784600e0b818e7a0439d80ec6d0431a40ec6504b18415c5d04315419b76012db804b5e0329e803a7600e9b803a6d00e9b006a6a00e9a406a6800e99803a6500e99010a6200e9841526000e97806a5a00e95804a5200e9380fa4a00e9180da4200e5b40396900e5940396100e5740695a00e5580395500e5501784600e0b80381e03ad3817a5a00e9580996a0265980495e01a568069560125480394e00e4b80884600e0b818d7a03b5d804d6e0435a80ed660135880eb5e03ad381127a00e9d803a6e05e9a803a6601298803a5e00e97403a5c02296803a5902296003a5600e95403a5403a94803a5104c94003a4e02292803a460169081796a00e5980395d00e5640395500e5440884600e0b80381e05257008958022550099500275a40cc5f03316c0cc5703314c0cb5f032d5c12b4f044d1c03a6500e97c03a5b03296803a5700e95803a5300e93c03a4b00e91c03a4300e8ec03a3700e5940995f0125780995b01a5680995701a558099530125480994f0165380994b02252809947022518099430165080993b0264e8099370524d81484600e0b804d6b01b59c11c6b04719c04c5f01b16c06c5701314c11b67012d7c06b5704ad3c17b4700e9ac03a6700e97c03a5d00e95c03a5500e94c03a4f00e92c03a4700e90c03a3b00e8dc0696b01a5a8069670265980395700e5580395501a53c0594e01a52c0694a01a51c0894601a50c0594201a4ec0693a01a4dc1593600e4bc0392e0575ac17d670231ac08c6702317c08c5b02315c08c5303ed9c0fb5f03ed5c08b4f022d1c03a6b00e99c03a5f00e96c03a5700e94c03a4f00e93403a4700e91403a4300e8ec03a370225ac0896a02259c0996602257c0495e02256c0695a02255c0695602254c0495200e51c0394600e5140893b0224e80893703e4d80392f00e4b80ec7c0171c003a7c02e9c00d17c0165e0099740165c00996402a1f013814026da809b66012d7806b5a01ad5804b5200ed380da5601693805a3e0365680395600e4f40393900e4d4039310161180dd6b03759c05c6b01719c05c5f01716c05c5701714c0c367036d7c0db57016d3c05b4700e9ac03a6700e97c03a5b03696803a5700e95803a5300e93c03a4d00e92c03a4700e91403a3b00e8dc0596b0165a8059670265980595f0125780595b0165680595701a558059530125480394f00e5380394d0164ec0593a0164dc0b13600e4bc0392e016118058160100501697c01a5e0069740245c015d6b02159c12c6b06f19c15c5f04b16c17c5704b14c12b4e00e9ac03a6700e97c03a5b01896803a5700e95803a5300e93c03a4b00e91c03a4300e8d41696b0265a8169670265981595f0125781695b01a5681695701a558159530125481294f0165381694b02252816947022518129430165080393500c11812b4e0269a809a6601297804a5201693805a4200e8d40395600e5540b93502e4b40b8460135ac06d6704b1ac17c6701317c06c5b01b15c04c53072d9c04b5f01ad5c12b4f05ed1c03a6b0329a803a6700e99803a5f00e97803a5700e94c04a5200e93c03a4e00e92c03a4700e90c0da4200e8ec0623a00e8dc03a3601a5ac0b96700e55c0395600e5540b94f01a52c0b94701a50c0693b02e4dc0392f00e4b80b92d02e1180382e03716c0dc57016d6c05b57016d3c05b4b016d1c05b4304e95c0da4f03691c05a3f0168dc0395b00e55c0394f00e52c0794a00e51c0394600e50c0393f00e4ec0393700e4ac0392702a16c0a85702a13c0a84b02a11c0a84300e0fc0a82b02a09c0381f02a9380fa3e02e5680395600e4940986a0261980485e0121480a84e02a1080583e0160c8038250535ac14d6702b1ac08c6702317c0ac5b02315c0ac5304adac08b67022d7c12b5b022d5c12b5305299c15a5f05e95c0aa4f02291c0fa3f0228dc0396b0525a80396700e5980395f00e5780395b00e55c039530125480394f00e5380394b00e5240394700e50c0a94200e5040414000e4fc0393e00e4ec0393900e4dc039330164c80393100e4ac0312a00e49c0392600e1ac0386700e17c0385b02e1680385700e1580385300e13c0384e00e12c0384900e11c0384302a1080384100e0fc0383b00e0dc0383300e0ac038270575ac1a56704b1ac1846705717c12c5b05f15c12c53058d9c15b5f050d5c12b4f048d1c03a6b0409a803a6700e99803a5f00e97803a5b03c96803a5700e95803a5301294803a4f00e93803a4b03892803a4700e91803a4302890803a3b01c8e803a3700e8d80396b00e59c0395f00e56c0515a00e55c0395600e54c0394f00e52c0394700e50c0393b00e4dc0204600e0b80381ecdd16f17457c2cd6f02357be8d3ed634bb30d1ebe343a9095e9c24fa0c91e7823f9108de1e15b85055e0614f7ac52dc21476c450d9513f6184ed701374f44cd2912b46c49cdc05734813cb70472a00fc6303711009c1f01f00405c0003f 17 131071 7 127 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb156d20f36678036bec2df602f7097b01b9c7d74b6905545859698c4ad5f462e13264193023d4f6490ae484023220ed586e9036c11b600d708640f2e870feec37900037 0xc6bd0ed7609adc435a876b304d621d6bc3ad39e93516a66074ba1e9641d2a87a51702f45a5d824b73316a2d2cc1258874af1695d2d2b8225683cac87958112ac3a55444aa0e9520f2a21e5402ca70894a1128c16509203b1786e1d0bc2a1701c13038162d4b81e940542e04d6b0dace4f1ac9e3384c5f0d8b61b15c262993b67096be1ad5cbda7bd3470f4d61e9a83d338ca66094be129783d2e86a570f4aa1294c252907a4f1b49c1e92c3d2387a430f4841e8ec3d1d07a374146c1a5ac3cb383957072ac0e5543ca78694b0f28e1a50c349d879370925e124b45c330485e0704c1e0581eb583d6907ace0f584263586c67078be0f1783e2e92b6b336ce0ed7c1dad83b57076a612d3c35a586b47096865a99c1d2f83a570949e5a934352390a452547e5a8dc3cb58c96a212ce325981caf8395e212ba1253c24a70694b0928612508849f8d93e0f276424dc3c998d9320f256424a8849396926330cc0e1782427038160b2981e5207ca2059406e268e45703cac089540f2a01e8e025af06b5a0d6ac12d482da708b4a1168c16d08652b3724e0f47c1e56864ab079390f2523317c662d8cc57198a632d7c65abba34f7068e0e97c3d2d87a5a074ae329583d2983a4f0f4960e91c3d2187a3b0746e1e5943caf8495e0f2b61a5683cab869560f2a6125483ca78594e0f2961e5283ca3889460f286165083c9d8793a0f26ed84d83c978792e0f25a1e0583eb709c6f0d8da271ac263489c670d8ca2718c263089b6f116da26dac2db489b67116ca26d8c2db08cb4f1969632d1c65a189a6f274da2699c4d328ca4f1948e5a8fcb51b879590729e1e52c64a5039471928c1e50c1c9f8793b0726e1e4cc3c9583927412b81a56044aa06950150b8135ac36b391c6b238ce1317c362d86c57098a646d9c25af86b572f69eccd1c3d3583a67074be0e95c252983a4f0f4960e91c3d2187a3b0746e1a5ac34b506967132cc1a55c34ab069550d29e1653834a58694a0d28e2251834a1859420d2761a4e8349ba09360d25e1e4b834968a866090bc1a05836b589d6a0dace1b598263586c670d8be1b178362e91b6b236ce1ad7c45ae86b5b0b6b21ad5c35aa86b530b6a212d3c35a586b47096864699c352f96a5d0d4ae1a954252796a4d0d48e1a914b51f96a370f2d60e59c1caf8395d0729e1a52c34a4849430f2820e4fc3c9d839370f2661e4ac1c93918660d0bc0e17024270dd6b1bace171ac2e3385c5f0b8b61715c2e2985b6b0b6d416d9c4db305b5f096bc16d6c2dad05b570d6ac16d4c25a905b4f0b69c16d34b5338da5f1b4ae1693c2d2385a3f0b47a168dcb51a8796b072ce0e57c3cad8d95a072ae365583ca98594b0f2920e51c2ca1859410726e0e4d43c958392721ad64359c463588c67118be2316c462b88c531f6ce3ed7c7dab88b4f1168e1e9ac1d3383a5f0f4b60e95c3d2983a4f0748e1e90c3d1d83a370f2d61e5a83cb3899660f2be125783cad8695a0f2ae1a5583ca9849520f28e225183ca28793b0f2741e4dc7c9b0792f0f25c1e4b454330a85e0704c1e058beb590d67118d6271a8463388c66118be13178462d86c5a118ae1b158462984c52116d622d9c45af88b5b116ae22d4c3da787b4e0f69a3e99c7d2f8fa571149e3e934452388a451147e228dc3cb583967072be1e56c1cab879530729e0e5341c9f8793b0f2721e4cc3c988792b0724e8c198bc2f03816136d426d9825af06b5a0d6ac12d482da713a661b4ac169382d1f0795a1b2ac1e4e43c948dd6b1bace171ac2e3385c5f0b8b61715c2e2993b671b6be36d5c2da785b470f4d60e99c1d2f87a5b0f4b40e95c6d2b07a530749e1692c1d2387a3b0746e165ac2cb505967132cc1657c24af0595b0b2b41655c34ab05953092a41653c2ca70594d0b276164e82c9bad1360b25e1e4b82c968581608028435ac86b393c6b278ce4317c862d90c57218a61e9ac1d3383a5f0f4b61e9681d2b90a560f4a60e93c3d2583a470f4861e5ac3cb507967132cc1e57c24af0795b0d2b41e55c34ab07953092a41e53c2ca70794b0f2941e51c44a3079430b2841e4d43c978792e0f25a2a1983c0b08b580b6a016d3151a416b440b6801e5201ca219d6b21acea51acde339bc5f218b64315d062996b6b136d45ad9c4db316b5f096bc42d6c35ad10b570d6ac5ad4c25a916b4f0b69c5ad2c45a516b471168c5ad0c2da110a560f47c1e5ac1cb38395f0f2b6825681cab969560f2a60e53c3ca5839470f2861e4a5103309a5e1948c265b84cb10995e132a42e52864a30986e150da261944c310a84a1908c2a0e87c1b078381f068271e12a380784811088131a4263088b6e156c41ad2835a307a3e0f47a3e5547c9e88935070da0e1943c1487821154dc2a988b52a86a4a0d48c228e8451b109460f25c2a1b854310b84a2d08c1e064563789c6b098d22719c563184c61156de26dac4db38ab631969e42d2c85a38cb43154de2699d392a8ca4f2148e988fd211b8396f152dc0e5b41cb3839650f2c62a5881ca78794b172940e51ccca3079430727e1e4ec1c9b879330f2560e49c1c3383865150aa2a13c3c258a84a1508e461183c218a83f0f0762a0e8541ba30360f0661e0ac54150a8274404c135ac26b384c6b098d41319ca6330cb6b196ce12d7c25ad84b57096a612d3c25a584b47096863299c252f84a570949e1291c6d1f97a370f2d60e59c1caf8495b092b40e55c24ab049530729e0e53424a58494a0728e125181ca2849430727e1e4ec1c9b879330f2560e49c3c358a867090be12174242d8485a090ae12158542a848530709e0e13424258484a0908e121181c2283844090862a0fc3c1d8a83a1506e5e0d83c198782b1504e675ac86b3c246b828ce8317c862d90c57418a700d9d05af90b577e69ef8d1c3d3583a67074be1e96de12d03a57764ac1e94c1d2787a4b0748e1e90c3d1d83a370f2d6d45a89cb3b4166212be125783cadb215a212aec45583ca9849522d29ec05383ca5af14a2d28eb85183ca1ac1420f276ac4e8b49ba8136420cc801781c1303816 17 131071 7 127 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8a7d841d783cc2ecc00c88ebd2eb3a6a9a89f2a942c892c88048800880086867bac76d36af05fec54ec54c053c45189462e38382c302ac51fad152a0a2c0028 0xed7539ad46f598763a84c6e318d473198263104b6e236d446d9825b105b5e116b422d582da905b4e1569a16d30c5a514b492d69052d1855a28ab440b68452d042da00394d172920e5145ca08393d272720e4d49c988f8562908c2a110b5a605a3c37470168c0e6bd1bd7609adc3b5b476b284d62318f4631d876330ec65098bc1317465bd0cb76096dc1ada835b304b620b6bc22d6845ab05b520b69c2ad342da61bb4a2d6925ad22e9a30ab451568816d08b5a085b400729a2e5241ca28b9410727a424e41c9a90931900ec3e15ae0230a844098ba3b15465350ca66094bc129482d2705a420947c0e4b41c928c8661f08d680f826b684d6a09acc3b594263d18c76098dc131b4de2f04c5d196f432dd825b704b6a096cc12d882daf08b5a116ac16d4825a704b4d0969812d28b5a496b480968c2ad1455a204b420968212d002523592440729a2e5241ca2849410727a424e41c9a90931190ec3e15824230a844198be3316c662b8cc53134ca2697c252f09a5b0d4b42695c352b09a53094a42693c2d2709a4b114942691c452309a430b4843257c5cad8c957172a65a53c5ca59694717286264bc1c968992b0f2522649c1c92899230f242521184eb709c6f0d8da271ac263489c670d8ca2718c263089b6f116da26dac2db489b67116ca26d8c2db08cb4f1969632d1c65a189a6e132de0e5b44cb587969132ce0e5944cb1879611729e2e52c5ca38b9431727e2e4ec5c9b8b933130dc2a0d826b586d67238d64719c262f86c5b0d8ae1314c353586a6a0d4ce26998352b86a560d4aa1a93c2d2706a4b0d4941a91c452306a430b4842e5ac84b38495f0d2b61a55c24a99094f172964251c5ca18692f0725a1a4ac3c94869270724a1a48c3490918660dad6275a836b386d66098d61b19c362f86c5e0d8ba46dac8db386b5f116ba1ad6c2dac86b570d6aa1ad4c2da884b4f0d6961ad1c25a186a5e172d62e59c34af8395d0d2b61a56434ab839550d2a61e54424a78694b0d28e1250c5c9f8b93b1726e2e4cc54330685e1bad63759c2e3585c670b8be1716c2e2b85c530b6d616da82db389b660b6be12d782dad85b5a0b6ae1ad582da984b520b69e16d382da685a36172d62e59c5caf8b95b172ae2e54c2ca78594b0b28e1650c2c9f8393d0b2761e4e42c9b839350b266164c42c2305836094b8229608d2a04a50118f9451c2813e06a780d4e8229c292b5cf567118d62319c462f88c5b118ae2314c453588a6a114ce26998452f84a5e114b61a968452b86a56114a612948452388a461148a2e5acb4b39695f172b65a55c5ca98894f112962252444a38894317282224bc1c968892b0f2522249c1c92889230f2431c198862d90c57116b622d5c45a788b4b1168e22d0c3cad879570f29e1e52c3ca3879430f27e1e4ec3c9b87933150ac535aca6b388c6b138d42319c463308c5f098bc2316c362d08c570d8ac2314c262908b6b116ce22d7c45ad88b57116a622d3c45a708b4d1149c2e5ac5cb38b95f172b62e55c5ca98894f1129c0e5341ca60894b0f2922251c1ca288943112841e50668a00893f11276224dc44998a8661109c375ac6eb385c6b0b8ce1717c2e2d85c570b8a6169ac2d3505a67134cc1697c252f05a5b0b4b41695c352b05a53094a41693c2d2705a4d172d64a59c6caf8b95b1b2ae2e54c2ca78594b172921651c2ca1859410b25e0e4b42c95879290b24e0e4942c91859210b08c435ac86b393c6b278ce4317c862d90c57218a61e9ac1d3383a5f0f4b60e95c3d2983a4f2d49c1e92c1d2387a430f4841e5ac3cb507967132cc1e57c24af0795b0d2b41e55c34ab07953092a41e53c2ca70794b0f2941e51c44a3079430b2841e4bc3c970792d170cd24df04dba16a38154682a5b834a5069461126c224d4441c8b8310f0321e044563789c6b138ce2b18c55b78fb6d136d626d9c55b28ab631969f20d2cdda38cb43154b22a93c552591a4a1548e2a91855218aa3f154771c8e8551b8aa36154662a5b854378986b130ce2a18c5c278b84b1708e2e10c5c1f8b83b1706e2e0cc54178a82b150522a09c54118b82129ad65359c563594c6a118ce2b198462f8ac5b118ae2b14c7db588b67116be3ed6c45ab8fb53154d6529a855338aa66154be12978552d8aa57154a612948552785a4e1547e168f8451d8aa3915466168c855188a94e170d62e19c5c2f8b85b170ae2e14c54278884b1108e2a10c5c1f8883b1106e2e0cc54178382d150562a09c1c128a823c2ad77d59ef2359bc67378bf6d16cde2bd8453296d75cda855b3d6366156be12d78b5add535a156af50d58b5a984b521569f4cd38b5a5ce34a1568f30d18b5a1cb342172d65a59cb4af8b95b2d2ae2e54cb4a78b94b2d28e2e50c5c9f8393d15276ac4e4549b8393517267284c63033450462d2981e520b4a207940150983b5d486b510d661d8ea131b8863510c66098c44ad3619a293a6a254cc0e934952507a490f4904a9181d2283a440f482125b88cb511966092c41657844ad089560b2a41653894a68594c252941e5243ca4129462728a5a5102ca1079410b2804e4e9489b0c86e0704c0e058773f10d7d09af23b5d426b88ec69218b43b158ddbe8eb75316ca0e9f43d3c83a750f4e24e968cd2b0e97e272fa5a5f044bd079790f2f0225d874ba889741d2e41e5c43cb80495e232b44655824a90594e11294225182ca11393a3726c321781c130381621afa135e486ba84d711d8fa4b1e4763a92c71318ca42d58b53f03a7d074f81e9e41d3a93a720f4e21e9c09d2d16a562d2fc4e5f4b4be0997a0f2f21e5e04cbb13975132e84e5c83cb887970092bc465688cab049522d29c3e5287ca3139424e0c8321781c1303816258f4631d8263710c6a218cc1318875ab0eb462f4d44a9981d2687a490748a1e905d0bd16976092dc5e5a8b4b3049620b2bc2256844ab059520b29c4a5342ca60f94a0f2921e5207ca3169451f288165083ca0859404c0ec361b81c1303816 16 65535 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcecbe20aede656514adc9cef0264271736868a3d8b9d926d62d6b00350119e14c90c6440b20058712c3806180af4313d7a8da24347187288a7229b7138285490230e0023 0xfb5e08b5d08b558035208b4d08b4509a6a09a6604a5e08a5d04a5c08a5504a5204a4e0fa4d0fa4504a420b9590b9511694d169456a0667f05e8456b815670fc6b08c6708c5f0fc5b08c570fc530fb6b09b6a0fb6709b660fb5f04b5e0fb5b06b5a0fb5706b560fb5304b527e25608a4608a360b96b169671695f0b95b169570b9530f94f0894b089470b9430f93f0393d0b93b079390f937039350b933079310b9296906603d7a18d7604d6e03d6d0cc7a0bc7604c6e04c6a04c6604c6203c5e03c5d03c5c03c5a0bc5910c5803c5608c5508c5403c5203c5103c5003b5d05b5908b5503b5104a6d16a6503a5d16a5516a4d0ba450496a03969039660396103956039550394d0394903945039410b8760486e0385e0385c0b84e0b83e0b8260381604c6e06c6a06c6604c6209c5e11c5a0bc5609c5216a4d0ba450394d0394903945039410486e0985e0b84e0b83e0b8260381609b6a09b6604b5e06b5a06b5604b5203b4e16a3d16a350393d0393903935039310b8660485e0b84e0b83e0b8260381618e7a03e797b67803e7603e7103d6e0bd6d0cc7a0bc7603c6e08c6d08c6c03c6a03c6903c6803c6603c6503c6403c620bc617a46004c5e06c5a06c5604c5208b6d03b6903b6505b6116a6d03a6516a5d16a5516a4d0ba450b97a039760396e0396d0395e0395904952039510394e0394d0394c03949039450b94203941109400393e0b9320b92a039260b8760386e0a86c0485e0b84e0b83e0b826038160381409b6a09b6604b5e06b5a06b5604b5203b4e08b4a08b4603b4213a6607a3e0795a109560794a0894607939079290b86610d6b10d6712c6b08c6708c5f10c5b08c5710c5313b6710b5f10b570fb4f08b4707a6b03a6703a5f07a5b07a5a03a5710a5607a5303a4f07a4b07a4a03a4708a4607a3b03a370796b0796a07967099660795f0495e0795b0695a079570695607953049520394f0394e0793b0793a07937781360792f0792e0792d0b8660b85e0382607816040140ba5a03a5605a4a03a460996a099660495e0695a06956049520f93a0f9360392e0b8660b85e0584e0b83603826038160381421d7a08d7604d6e0dd6a08d6604d6205c7a08c7608c6e05c6203b7a18b7604b6e03b6a0db6603b6208b5e03b5d7635c05b4e03b4d0fa5d08a5505a4d08a4503a3d0fa350b96a039660395903955039510594a03949039460394103936039350b8760b86e0585e0584e0383e0383c0b8260381609a6a09a6604a5e06a5a06a5604a5203a4e0b95a039560894a0394603939039290b8660b85e0b84e03826038240381621d7a0bd7604d6e10d6a0bd6604d6218b7a03b7603b6e17b6a03b6604b6203b5e03b5d03b5c08b5a03b5908b5803b5603b5503b540bb5203b517435003b4e08b4a03b4605b4203a3e0b96a039660395d0395903955039510894a03946039290b8760b86e0b85e0b84e03836038340381604d707227c09a741ca4c04c5904c510ab5905a5905a51099560a93e0f92e0385d0385509b6e09b6909b620ab610cb4a0ab4609a5e09a520995e0c9460a8390b8316b13c04c6009d786e57004c7006b5806b5408a5c6d2500c9646a13c6b4600aa6e0aa620fa5906a4a06a460a96e6a146089360892607829078210b8190ac6f09c6b04c6909c670ac6304c6109b6b05b690ab5908b4f0ab4b11b4a08b470ab460ab4308a6f0aa6e09a6b05a690aa630aa6205a6108a4f7124b08a470ca430a96f7016d099670a9656f1550c94f6c1470a93f6913d089370a9350f92f089270a86f0386d0986b09867038650a8630b84f0b84b0b8470b8430a83f0883b0a839088370a8330b8310b82f0882b088270b8230b81b0b81704c5b04c5705b5b05b5704b4f04b4704b430aa5b0aa5704a4704a3f0c9570494f049470593f059370a92f0a9270b85b0b8570484f0484b04847048430583f0583b05837058330a82f0a82b0a8270a8230b81b0b81709d6a09d660ab590ab5105a5905a510c9660495e0494e0a93e0d92e0385d038550b81504d6b04d6704c6b04c6a04c6714c660ab6b08b6704b5f04b5b04b5a0ab5904b5704b5604b5304b5104b4f04b4b04b4a0ab496734804b4704b4604b4304b410ca6b08a6704a5f04a5b04a5704a5304a4f04a4b04a4a05a4904a4704a4604a4304a410c9670495f049570494f0494d04947661450a93f089370d92f089270b86b0b8670485f0485b04857048530484f0384d0484b0484703845048430a83f0883b0a839088370a8330b8310b82f0882b088270b8230b81b0b8170dd6b0dd6708c6b08c6708c5f08c5b08c5708c5305b6b05b6705b5f05b5b05b5705b5305a6b05a6a05a670ea6605a5f04a5e05a5b05a5705a5304a520f9670d95f0d9570894f089470593f059370592f0592d059270e9250b86b0b8670b85f0b85b0b8570b8530884f0884b08847088430583f0583b05837058330582f0382d0582b0582703825058230b81b0b817a556ba056714c6b9f46a08c679b46608c5f04c5e9a45b9845a08c57974569645304c529436b08b6708b5f9335b08b57913538f2678d25f862570fa4f7d24d08a474c2450fa3f08a370b96b219677c15f0b95b791570b9530b94f0394d0894b2f14908947039450b943771417513f0893b089370b9330b92b73127680666505e6404e6403e450260201605b4c16b480ab4405b400a84404e7504d7504c5d624590ec5504c5104b6e04b6a04b6604b6204b5e04b5d04b5c04b5a14b5911b5804b560ab550ab5404b5204b5104b500db4e5234a14b460db420b9790395d0b95903955049510393d109390393510931148465135805b5005b4c16b480ab4405b400a84404e7e04d690ec7d18c790ec756047114b7e0ab7d0ab7c06b7a14b7906b7806b760ab7506b7418b7214b7116b7004b5e06b5a06b5604b520db4e4f34a14b460db420397d0b979039750b9710393d10939039351093114846 17 131071 7 127 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa652a0979c128e3884288010737367315d28594f506445ea41523768335028ab2451192d1882160a14c511cc11811006033402c1018501800141000500000000 0x6b4f06b4b06b4706b4306a4f06a4708a3f08a370694f0694b06947069430893f0893b08937089330b92b0b9270cb5f0cb5b0cb570cb5308a5f08a5708a5308a3f08a3b08a3708a330b95f0b95b0b9570b9530b93f0b93b0b9370b9330892f0892b089270892308b4f08b4b08b4708b430ca4f0ca4708a3f08a370794f0794b07947079430793f0793b07937079330792b0792708d6e08c6f08c6e06c6d9e46c08c6b04c6908c6706c6508c6308c6204c6104c6008b6f08b6e08b6d08b4f08b4b08b4708b4308a6f08a6e0fa6d9d26c08a6708a6508a6209a550ca4f0ca4708a3f08a370896f0896e0396d0396c0896b0796908967039650896308962079619c1600b94f0b94b0b9470b9430893f0893b08937089330b92b0b9270886e0a82614d7a08d7604d6e08d6d08d6c06d6608d6506d6404d6208c6d08c6514b7a14b7608b6608b6504b5e04b5d04b5c04b4e0fa5d08a550fa3d0fa350b95d08959089550b9510393d0b939039350b9310a8760486e0a86c0885e0884e0a8360a8340a8260a81608c5d06c5509b6a09b6606b5604b4e08b4a08b4604b4206a5606a3e0393d0793903935079311186604d6b06d670dc6b08c6704c5f08c5d06c5706c5504c5306b6b06b6a06b6709b6606b5706b5606b5504b4f04b4e11a6704a5f06a570da4f08a4706a3f06a3d06a37992350b96b109670495f0695b06957049530d94f0894b089470b9430693f0393d0693b07939069370393506933069310b92b10927118660485e068366703406d6b09d6a06d6706d6604c6b06c6706c5f06c5e06c5d08b6b08b6706b5f06b5e08b5d04b4f06b4b04b430fa6706a5f0fa5d06a5706a5504a4f06a4708a3f08a370b96b0b9670695f0395d0695b06959069570395506953079510494f0694b06947049430893f0893b08937089330b92b0b9270a8660685e0484e0cd7a08d7604d6e04d6d04d6c04d6a04d6608d6508d6404c6d08c6504b7a14b7604b6e04b6d08b5e04b5d06b5c05b4e0fa5d08a5504a3d0fa350b95d08959089550b9510393d0b93903935049310a8760486e0486c0885e0884e0483e0483c0a8260a81605c6504b5e06b5a06b5604b520fa3d0fa350393d0793903935079310c85e0584e0f8261281604d6e0dd6a08d6604d6205c7505c6a08c6605b7504b6e05b6a0db6604b6208b5e05b5d9535c0fa5d08a5505a3d0fa350395d0895903955129510594d089450393d0b93903935059310c86e0585e0584e0583e0583c0f826128160cd7a08d7604d6e06d6604d6205c7a08c7604c6e05c6d05c6504c6205b7a18b7608b6605b6508b5e05b5d1cb5c04b4e04b4d0fa5d08a5505a4d08a4505a3d0fa350395d0895903955109510393d0b9390393505931710760486e0585e0584e058360a8340f8261281604c5d05c5509b6a09b6604b560fa3d0fa350393d0793903935079310c8660485e0584e04836048340f826128160cd7a08d7604d6e04d6a04d6604c6d04c6a04c6605c6504b7a18b7604b6e04b6d08b5e04b5d9235c05b4e04b4d0fa5d08a5504a3d0fa350395d0895903955109510594d089450393d0b93903935049310c8760486e0585e0584e0483e0483c0f8261281608c6504b5e06b5a06b5604b5205b4e1ca560393d0793903935079310c85e0f84e1483605834148161cd7d04d7918d7504d710fc7e08c7d08c7c09c7a0fc7909c7809c7608c7508c7418c720fc719047008c6509c6404c5e11c5a0fc5604c5208b7d05b7908b7505b7108b651ca560397d0b979039750b9710394d0f9490394513941098760a8746f0640c85e0f84e0f83e1481604c5d08c5509b6a09b6604b5604b4e04a560393d0793903935079310c8660485e0d84e04836048341581604d7a18d760cc7a0cc7604c6e04c6a04c6604c6204c5e04c5d04c5c04c5a0fc598e45804c5608c5508c5404c5204c5104c5004b6d08b6504b5d05b5908b5504b5104a6604a560496d169650395d0b95903955049510394d0f94903945109410c8760486e0485e0485c0d84e0d83e1581608b6c04a3c08c5d08c5509b6a09b6604b5e05b4e0393d07939039350793106c6806c6408b6c8024c8806c06c5a06c5605b5d0fb4e05b4d0f949109416d0660485e0584e0583e1281605b5806b6806b6406b580fa6c882607f13c18e7a18e760cc7a0cc760fc6e08c6d08c6c06c6a0fc6906c6806c6608c6506c648c4620fc618b46004c5e06c5a06c5604c520fb6e08b6d08b6c05b6908b658a36205b618936008b5d08b551ca7604a6e04a5e0fa4e7e24c0396d0b969039650b9611695d169550394d0f94903945109416c0768706e0a86c0485e0d84e0d83e1781604a4c04b5c11b580fb5404b508525406a640fb7c06b7806b74833708227c 16 65535 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xca47c611b9f1b942b940b844aab79db49c8493a4908c85ac7b2a784b6c706031562849f149c048c43ea9327125b325802388192a18431648160114860a690029 0x3a5c07a50bf15c0795808954079500a85c09b6a09b6603b5e06b5a06b5603b5205b4e08b4a08b4605b4213a6607a3e0695a0695606939079290b86604d6b06d6713c6b13c6704c5f06c5b06c5704c5313b6704b5f06b5717b4fbe34707a6b03a6703a5f06a5b06a5a03a5706a5603a4f07a4b03a4707a4307a3b03a370796b0796a07967099660395f0395e0794f0594e0794b0794a079470894607943059420793b0793a07937bd1360692f0692e0692d0b8660485e0fa5c06a5409b78ba37008b5c06b5404c6b04c690ac5906b6f0ab6e04b6b04b6904b630ab6204b610aa6f09a6b09a670aa630aa4f1ca4d06a4b06a470aa450aa4304a3f06a3b06a3704a330a96f099670c9550a94f1c94d069470a9450493f06937bb12fb91270a86f0986b098670a8630a84f0684b0a849068470a8430b8410483f0683b06837048330b82f0b82b0b8270b8230b81b0b81711d6bd156a06d67ce56604c6b06c671cb6b1cb671cb5fcd35d06b5bb035906b57973551cb53cb35104b4f06b4b06b4704b431ca671ca5fca25d06a575425504a4f06a47c523fc02370b96b199670b95f0395d0695b3215906957039550b953bc1510494f0694b06947049432093f0b93b209370b9330b92b20927b80660485e0484e0eb7c05b780eb7405b7004e7e04d6908c7d05c7908c7505c7118b7e0db7d0eb7c06b7a05b7905b7806b760db7506b740db7205b7105b7004b5e06b5a06b5604b52b627d18a750da3dab2350397d0b979039750b9710393d10939039350d9310d8460d83604b5e06b5a06b5604b5205b4e05a4e05a3e0393d0793903935079310584605c5f05c5b05c5705c5305b6505b5f04b5e05b5b05b5a05b5706b5605b5304b5205b4f05b4e05b4d0ca5f0ca5705a4f05a4705a3f05a3d05a37b42350b95f0b95b0b9570b9530594f0594b05947059430593f0393d0593b07939059370393505933059310b92b0b927058460583605d6e09c6f06c6d09c6b04c6909c6706c6509c6304c6105b590cb4f05b4b0cb4705b4309a6f14a6d09a6709a6509a550ca4f0ca4705a3f0ea370996f0396d0996b07969099670396509963079610c94f0b94b0c9470b9430593f0b93b0e937059330b92b129270e83609b6a09b6606b5605b4e06a5605a4e05a3e0393d07939039350793104d6b06d6705c6b05c6704c5f05c5704c5305b6b05b6a05b6709b6605b5706b5605b5505b4f05b4e05b4d11a6704a5f06a5705a4f05a4705a3f05a3d05a37b12350b96b0b9670495f0695b06957049530594f0594b05947059430593f0393d0593b07939059370393505933059310b92b0b927058366703406d6b09d6a06d6706d6604c6b06c6705c5f05c5e05c5d05b6b0db6704b5f04b5d04b4f05b4b05b4904b4305b4111a6706a5f0da5d06a5706a5504a4f0da4d06a4706a4505a3f0da370b96b109670695f0395d0695b06959069570395506953079510494f0694b06947049430593f0b93b0d937059330b92b109271cd7d04d7918d7504d7108c7d05c7908c7505c710ec6518b7e0eb7d0eb7c09b7a05b7905b7809b760eb7509b7414b7205b7105b700eb6509b6404b5e11b5a11b5604b521ca560397d0b979039750b9710393d1393903935139311487e0a87c0f8460f83618e7a18e761bc6e08c6d0ec6c05c6908c650dc6205c6105c600dc5d0dc550cb7a0cb761bb6e0db6d0eb6c06b6a05b6905b6806b660db6506b640db6205b6105b6004b5e0db5d04b5c06b5a06b560db5506b5404b521ca7604a6e04a5e0396d0b969039650b9610d95d129550393d10939039350d9310d8460d8360ec7c06c7806c74ac4700dd6bab5670ec6b09c6a0ec6709c660dc5f04c5e0ec5b06c5a0ec5706c560dc5304c5205b6b0eb670db5f05b5b0db5705b5305a4e05a3e0b96b129670d95f0b95b129570b9530e94f0394d0b94b079490e947039450b943079410593f0b93b0e937059330e8360dd6b10d6705c6b0ec670dc5f05c5b0dc5705c5313b670db5f10b5705b4f0eb4707a6b03a6703a5f07a5b03a5707a5303a4f05a4e03a4705a4305a4207a3b07a3a03a3712a360796b0796a07967099660795f0495e0795b0695a0795706956079530495203947039460793b0793a07937129360592f0592e0592d0dd6bb556705c6b0ec670dc5f05c5b0dc5705c5305b6bb336a0eb67b23660db5f04b5e05b5bb035a0db57af35605b5304b52ae2670da5fad25705a4f0ea4705a3f5323d0ea37aa2350b96b129670d95f0b95b129570b9530594f0b94b0e947059430593f0393d0b93ba91390b93703935059332c1310b92b12927640466403608c5c11c5808c54a745008b5c05b508524c0a85c04e7504d7504c6e04c6a04c6604c6204c5e04c5d04c5c04c5a14c5911c5804c5608c5508c5404c5204c5104c5004b5d05b5908b5504b5104a5da62558424d14a450b9790395d0b95903955049510394d1094903945109410486e0485e0485c0d84e0d83e148261481605b400393c0793004b5e05b4e8323da42350393d0793903935079310583408c7ca247808c74834708224c0a87c04e7e04d6914c7e08c7d08c7c06c7a14c7906c7806c7608c7506c7418c7214c71a347004c5e06c5a06c5604c5208b7d05b7908b7505b71a127d18a758124d14a450397d0b979039750b9710394d1094903945109411487e0a87c0485e0d84e0d83e148261481608c6508c5f0cc5b08c570cc5308b6509b5f04b5e09b5b06b5a09b5706b5609b5304b520ca5f0ca570fa4f08a4709a3f09a3d09a3714a350c95f0b95b0c9570b9532194f0894b089470b9430993f0393d0993b07939099370393509933079310b92b2192714826 16 65535 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf0bc36fb6b3abeba80f9b348ef183ec82c47fcc766669355bf551a94e8c4a123e6f32312ecd232f18e917c41781178015c70ca50b450b400b4009c600270000 0xed78096a403b4e6f9a100e8f80d2b40695603ca50225180727c0793d086be8135e417aea04d7107e3e82f1e4178ea12c7101dbf00edf4076f809b7a01dbc826de0076ec03b7501dba02edc8076e2e237001daf046d68076ac04b5201da703ad280768ce034201d1f00e5f8072fa0397c01cbc80e5d4172e4039716f0b802e568072ac0b94a01ca300e4a4170ac0b84601c1f02a0f00703c0cc6f8d2368271ac098d209c676723283318c098c31936f8c1b6826dad666d209b674d9b2c58d8e286c20cb4f879a5c38d1c196870b26f8113682699cac4cb0125506527bf491dee47ef323705cb780e5b4132d63516904cb380e594172c6ee161064a782e52dd028e0b9437289f82e4edc626e0b93305c95b7449d7008c680362301308407809adc04c5904db7822db4136d605b6904db3822d94136c605b61025a7812d2c0968e04b4304d378529b4134ce09a650252781291c1b47ed623704cb780e5b4132d60796904cb380e594132c607961024a781252c0928e0494306c9f82e4ec2b26e0b93305c9585649c0908c148360a40f026da8136cc04b5e025ad012d58096a404b4e0252b0169380b47c0393d03c9c80e4d40f26205846026b581359c0b8d605c6a02e33833198098be04c5e0262b81314c098a405b6b02db5016d9c136cc04b57025ab012d3c0969c04b4d0653381297c094ae05a4f02d238168fc0b47a05a376d11a82e5ac192ce0495f024ad81255c092a60594f02ca581651c0b2860593f01c9e8164ec0f2720593701c9a8164cc0b2620b92b094938161180b06c67034046b58275a811ace08d660263581319c098be04c5d045b5832da8116ce08b66025af812d78096ba04b4f025a7012d2c0968604b420653382297c1b4ba08a570452a81293c0948e08a3f0451b82e5ac192ce0895f01cae82256c0f2b20895701caa82254c0f2a20494f024a581251c092860893f0449d8224dc112660b92b07c938335ac13ad40cd6704eb30131ac098ce0cb6b065b386ed7c116ba0db5b02dac86ed5c116aa0db5302da8812d3c0969604b47025a1832998094bc04a4e06d1f02e5ac192ce1595f01cae82e56c0f2b21595701caa82e54c0f2a20494f024a581251c092860d93f05c9d8564dc17266159253301b0231f0138f008c740a638026da8136cc04b56025a70369380727a0793901c9a81e4c4090ac088460bc0f0135e9acaec0cc7a0663b0131b8098d404c6602631013178098ba04c5c0262d03b165aa8b004c560462a823150098a404c5102628012d740b6b208b55025a88369381b47c0395d0bcac80e554092a20394d05ca480e51417282048660242b0220d82f03c04d6b026b38331ac198ce04c5f0262d81315c098a60cb67025af812d5c1b69e17b4703d3581e9a8074ce0ca6601d2f812978074ae04a530252900e93c1b49c07a4b01d2381e90c0f48407a3b03d1d00e8dc2b46c0796b03cb501e59c132cc0395701cab01e53c0b29c0794b03ca501e51c1128c0794302ca101e4ec0f274079370ac9b0124bc0925c0492d026b581359c098d604c6a02633b6d198196d60cb67025af812d6c096ae04b53025a7812d3409696d9349025a3b60d140968604b410653381297c094ae04a4f0252681291dae48a0da3f6a11b82e5ac192ce0495f024ad81255c092a60494f01ca681252da62920494701ca281250c092820d93f05c9d8564dc172660b92b0ac938121580908c650361000f01b5940d8ca04b5f035ad81ad5c096a609b4f045a6826d2c0b69209b47045a2826d0c0b68204a5f0352b82693c1349a09a4708d22b248fd8846e09969024af81a56c0d2ae0495304ca780e534132960794904ca380e51413286079410cc9f82e4ec3326e0b93305c9586649c0d8da08b6d02db4822d940b6c206a66035233208f8072da0796901cb281e5840969e06b4b035a3812d0c0949e06a476391fb088dc0929e0694b034a381250c0f27e0793b03c9b81e4cc0f25607927036b701b1bc0d8dc06c6d035b7822db40d6d605b69035b381ad940d6c605b61025a781ad2c0d68e04b4303537b409b40d4ce06a650252781a91d8c47ec1237034b781a5b8072da0396c034b581a5a40d2ce03965034b181a5880f2c2cf160024a781a52c0d28e0494305c9f82e4ec1726e0b93305c9582e49c0d0dc04d6b036b38231ac118d408c6704e3301317c098bc08b6b045b381ad6c0d6b406b57035ab012d4c0d68e06b46035a283e99c094be06a57045278229341148e0fa450451f8228dc172d617967024af81a56c0d2ae04953044a780e5341129607949044a380e51411286079410449f8224ec1126e0893305c9583e49c390cc0485e04db5026d98096bc06b5a035ab012d480b69c05a4e02d1f00e4f40f2720393503c988135ac0dace05c6b02e3381317c0b8b605c5a02e2b81b1580b6d605b6a02db3826d98096be04b5e02da7816d380b69a1ca670252f81a95c0b49e05a4702d1f8168f40b46ecc23505cb584a59c092be0695b034ab81254c0b29e0594b02ca381650c0b27e0393d02c9d81e4e40b26e0393502c998164c41725612927026b581b59c398d609c6a0e633827198396d61bb67025af81ad6c0d6ae04b530dda7822d343969605b490dda3822d143968605b410352b01a918172d616967024af81a56c0d2ae049530b4a780e53417296079490b4a380e51417286079410b49f82e4ec2d26e0b9330e433026d700b6b00fb5402da801a9901f6f805b78035ba016dc1904f80397c638b83259e98ccec08c6d02e348231940b8c20cb7a065bb06edb81b6da0fb6c035b5016da40b6d006b6606db281ad901b6c405b6102db0012d780d6b406b56025a90369181b46c0396d0bcb480e5942f2c20393d05c9c80e4d417262bb07602437012178138f008c5c08e2c023150138a008c7c0363c01b1d1868e00397c610b83119e982cec0cc7a0663b03b1b8118da08c6c0363503b1a40d8d006c660463281b190398c40ec610e6300131780d8b406c5602629022db40b6d208b6502db08369381b47c0396d198b480e5957c2c20394d05ca480e51417282b9076024370121781d09c0a84c 16 65535 6 63 11 2047 21 2097151
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x824b767074c674817384738070cb66a9650664c1618d57e755c855c053c8510b456f3d213d003b083b0039c52afc26d023cc16371153053102c902c000890002 0x36be0135c01f8f805c707f9be016de0136e805b7004db21b4110150680cd7e036be81b5f013af40cd7904ebc0275d80daea06d74066b90475c600ae00cc7e0363e81b1f0098f206c75066390131c4098e00fb7d065bc832dd41b6e20eb5d08dac83ad55fc6a20cb4d08da2832990094bc04a4e01cbe8325e4072ea1097101cae82e564072aa0b951064a68465140d0ac0a854034231b00d82103c06b6c02db4032d900b6c006b58025a803edf0134f009a7404d2a02a090116baf935a0ddab022d54114ba09a5a04d2b022954114a80f83607c133f15f409af2c6575026b88231f40b8f208c7502e3886edf81f6fa0fb7c04dbd016de40b6f009b7607dba826dd1f66e405b7102db8012d78236b411b56025a93e89f9f04f80ea460751b00e5f4742f203975790b880e4f4172720393505c98aec1581f08c0f8360541a0980780d8d80cc680463201b1800d8b004c50045be012d780d6b406b56025a9016d381d49c0393d03c9c80e4d40f262ba05604423094079ecafa04d7960aba8135c41d8fc08c7d0463e0271e81d8f209c7804e3b0231d4118e8f547207638bd11c0098bc11c5a0762b013148116fa05b79045ba816dc41d49c0ea3e01cbe8e05e4072eaf017101ca682e5240728a0b9415c82b02211815088088361200f00e9300f4800595c044aa0165300f2900f94402ca000e9700f4a0f115c03cac0225500f2a00594c044a2012d780d6b406b56025a9016d381169408b4602da101e8f80f272079290662f84316c218ae0cc53065af842d5de469ef034701d2f8329780f4b603a5703d2981e9480749ee624e03d2580e91c0f48607a4203d1d81e8e80746ede23603caf8125780f2b60695a03cab81a5580f2a60495203ca78165380f2960794a03ca38225180f2860594203c9d81e4e80f26eef13603c9781e4b80f25a04c5e0362d01b158098a408b4d02da4822d140b6820ca650652e8469542d49a16a4501caf00e564092a40395101ca6826528072920394601ca280e510072820393e05c9902e4a80724c0685605c1b02e0980703c1981c04ebc00f5b1d8ad003d64046b001e5a0072c80a85c751be016de0136e805b700541a00f5f807afa03d7c04ebd00f5e413af003d7601eba80f5d017ae403d7176ab800f5a413ad006c7d0263c81b1d4098e203c5e05e2ebacdf4176f20bb7506db883ad74076b203b55749a885a9f4174ea0ca650b52e80e9541949a11a4501cbe8265e8072f20c97801cbb00e5d4072e80397101caf00e5740729c03949024a100e5040727c0b93205c9500e498070bc0a85c0342302e0d81704c0381e0cc0e01b174098b206c5502628822d740b6b208b5502da885a9942d4ba16a5501cae80e564072aa0395105c13012d78076a407b4e01da680e8f42d46a0695a034ab01e5281128c0393603c9a8435f409af20bd75026b88231f40b8f208c7502e3882edf8076fae737c01dbd00ede4076f009b7601dba826dd0076e403b7101db800ed94136c804b5e01dad046d58076a40bb4e01da685a9f4174ea16a6501d1e85a8d4072fc0397d01cbe00e5e4072ea0b97201cb8b985c0172b40395605ca500e5240728c0394101c9b00e4d4170ac0b84601c1b02a0d01704c0381e025af01ad680d6ac04b5202da701ed280f68c05b420b51e85a8d40729c0b94201c9e80e4e40726a0393105c9500e4981108c10d7d026bc82f5d409ae203c7e01e3e80f1f0138f403c7904e3c00f1d8078ea03c7405e3900f1c5c88e003c5e08e2d00f158098a408b7d02dbc822dd40b6e203b4e05da685a9f4174ea16a650b52680e914072fa0397901cba80e5c40729c0394d01c9f00e4e4172640393105c9500e498170ac0384e054260220d81704c0381e0252f01a9680d4ac04a5202d270229281148c05a4201c9483f1f00b8e0e127c02d3c0269d00b4e00397c6f8b802a0901f2480a824 16 65535 6 63 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa37198ab8d6d7fb773ef6a665fab5ec35566520d47aa478042d342c0410734732831270425c51da11c841bc31a071a0019041900190017c50e27032c000c0000 0x9ad606d670963585f19c098be06c5b0362b81314c076d60cb6a01db380ed98076be03b5e01dab80ed4c096a403b4f01da700ed2c0768e03b4306da100e8f80d2d61196701cab80e558072aa1294f034a583e5282b28e0f946034a180e4fc0727c1593d05c3381217c0d0ae0b84f05c2380e0fc1707a0383701c1a81a07c1702e15d6b086b383f1ac118ce08c5f07e2d82315c1f8a603b6b01db380ed7c076b603b5701da980ed3c0769c03b4701da1816d080747c0796b07cb383e57c0f2b60f95a07cab84a5580f2a60394701ca300e5140727e0393e07c9e82e19c170be0b85705c2782211c0707e0383703c0f82e05c29ad614d670963585319c2b8be12c5b0be2b84b14c156d609b6a055b3826d98156be04b5e055ad81ad68156ae06b56055a9812d481569e05b4e055a5822d281568e08b46055a1816d08072d60396701caf80e56c172b40395701cab00e54c0729e0394b01ca380e50c150cc0a85e0542700e0d80702c15d6b93ab384b1ae4a8ce15c5f0962d85f15c258a603b6b921b500ed9c076cc03b5f01daf00ed6e466b403b5701dab00ed4c096a403b4f01da700ed2e4469403b4701da300ed0e3e68403a3e01cb580e59c072be0395b8f0ad00e55c072ac0395301ca780e52e3a2940394701ca300e50c07252dd0670ac2f88215c2509e7304701c1fc700f40706e0383501c0f80e05c0d8ae06c560362a81ad7c0d6ba06b5b02dac81ad5c116aa06b5302da8812d3c0d69606b49035a3812d0c1968206a5f0352e81a95c194aa04a4f0652681a91c0d48afc23f7b11b81a57c072ba0695b03cac81a55c072aa06953034a881253c0d29606949034a381250c172821093f05c9d8424dc172660b92b084938275f81dafa05d7c0663e8271e4138ea0cc710662e813164198aa04c5104dbd026de4136f009b76045ba822dd01d6e209b5604daa86e9f4134ea09a650752e86e954172fa0997904cba82e5c4072ba0b95901caa82e5441508c088360541a02a0981503c08c5f0362e82316c098b208c570362a82314c098a208b57045ab022d541169e08b4b045a3822d0c1f4ca08a5f0452e82295c1f4aa0ca4f07d238228fc1146e0895f01cae82256c0f2b20895701caa82254c0f2a20c94f05ca5bac51c172860893f0449d8224dc112660b92b07c9383e098116f90727c0541a0335f413af209d75066b883b1f4138f405c7902e3c0271d8138ea09c7404dbf03adf4116f804b5e065ad032d58096a409b4e04da6c349f4134ea09a657d91ec5c8d4172fa0997904cba82e5c40727a0b93901c9a82e4c4150ac0a8460542202a0981503c04b5e035ad01ad58096a405b4e06d2b0169380b47c0393d03c9c80e4d40f2620584602e2f81716c0b8ae05c5302daf812d780b6b605b5a02dab81ad580b6a604b5202da7816d380b69a0ca5f06d2b81693c0b48e05a3f02d1e8168de2a46a0c95f05cad83655c172a60594f02ca581651c0b2860593f01c9e8164ec0f2720593701c9a8164cc0b2620b92b094938161180d8ba04c590362a813144116ba04b59045aa812d44194cb0525d8992a80e5740f2b20395503ca881a118e406c490260840f01b5f009ae10537c04dbc026dd2226e00a834066bf01b5f40daf804d79036ba8335c809ae204d700463e8171e4118ea05c710262f0331741d8aa04c52065bf046df6246f809b7a02dbc816de0136ec0cb7504dba032dc80b6e205b70065ab03ad540969c04b4d8193e8329d4194ca11a3d8811a80e5f4192f203975084b880e4f4172720393505c9881a158e208c118360541a1200982103c0cd7e036be81b5f013af40cd7904ebc0275d80daea06d74066b90375c41bae006c7d0263c81b1d4098e20ec5e0662e822df40b6f208b7502db8812d78096ba04b4e075a4812d08196821ba7d0653a832994374ba0ea5506526846914072fa0c97901cba8425c4072ba0b95901caa82e5440d0ac0a854034230220d83704c1081e02e3403b190116d9072340de3e0171c0116e809b640541a0331f4138f209c7506638833174098b20cc550262886edf4136f209b75869b883ad76186b20eb557d9a88269d8134e809a6404d2b3e88f8172fa0997904cba82e5c4072ba0b95901caa82e5441508c0a8360541202a07809ad80cc680363203295009af806c5c0662806f1b00b8c009b74045b23e4930134780a83402e3406f190116d907234829b6016da2086c805b600541a42917c0d8ba0cc5b0262cc2515c0d8aa0cc530262886ed7c116bb0835b02dac86ed5c116ab0635302da8832d3e066961bb47065a1826959f047c1695f01cae82e56c0f2b21695701caa82e54c0f2a20c94f05ca585a51c172861693f05c9d85a4dc172667003604e378271ac138ce09c6304e2f82716c138ae09c5304db7826dac136ce09b6304daf83ed74136b609b5704daa826d4c1969e0cb4b065a3832d0c134bc0ca4604cb78265ac132ce0996304caf82656c132ae09953064a782e52c1928e0b9430b49f82e4ec2d26e0b93304c37032118de06c2701e0262f022d340b69208b4502da080e5340f2920394503ca081a158dc06c1081e 16 65535 6 63 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa88a680c39a6ba54aa8eeca22b2824cdedb775cb5c1ab6d4659d30620a96fb1560bd3e3449abd0f2f3fe7ce4b633ab0b3372b23498a824a307bae198ac4eaf0d4cc2e0e07684003b 0xdc5b0862b816d6e906ae0db4f02da5836d1c0b6874625706d2784291c0b47f4323703cad80e55c0729e0794ba10a500e51e8228c0794301c9f81e4ec0726e0593303c9580e49c290b60a8570542784212c1508e0d84301c1f82a0dc0b0673f02b0541381e07c0702e0781306eb584359c0b8d76e46706e2f81716c1b8ae05c53b51b3836d7c216ae05b4fb41a381e9ac074ce03a5f03d2dd9c968074af6625603d2980e93c0749a07a4ba812500e91ec848c03a4503d1d80e8dc0b2d76116a09cb3d7c5981b2be0495e02cadd705681b2af5b15602ca98125480729e0394e01ca68164ee562755a137a909b01e4bea225d5012d05c3382e17c170ae0584f05c2382e0dc0f05e0382702c0f8b00769c0340b817a600b5240567c0280fd75086b50435981f8ea04c6e08635043198098c413a6a0953303e9681f4ac03a4d0952501e9240f49012a4601d2280e9100f48203a35024b70465a8232cc0496202caf022568112ac0595202ca704a5340b2981294a03ca481e5202528c139450b4a20165080f2820594001c9a82e1341708a1381d0a40a83f9f821afa04d7907eba8135c41f8d210c5a07e2b00e9f40f4f203a7503d3884e968334ac08a4a0452300e8d41f2fc1397d0b4be0225e80f2f207978044bb03e5d4112e80f97203cb881e5c0092bc1195a08cab0125480b29c0894a044a30165080726a0b87d05c3a84e0742902a04d7a0cebb0135b809ada04c6a07e34813198098c204c5607e2a8129a8094cc03a5d0252d01e9640f4b004a5601d2a80e950094a208a4a0452300e8d4192f40c976024b70125a8092cc04962024af012574092b80495a03cac81e560092ac109550b4aa012548092a20495002ca70225281128c0594201c9a812174170aa1081d0dc0a8135b409ad404d6607eb28131e8338ec04c6e02636843178098ba04a6a0253303e9681f4ac03a4d0252501e9240f49004a4601d2280e9100948203a35064bd0325d8092dc0496a024b30125880b2bc0895a044ab0165480929c0494d024a60125280f29207948024a30425142d28804942024a08125000726a0484d05c228420744102a04d6b036b384f1ac278ce04c5f0362d81b15c098a607a6b03d3501e99c194cc04a5f0252f01e9740d4ae07a55025298129480f49e0da4e03d2581e91c0f48607a4201d1a81a5ac0f2ce0395701cab00e5540f29e0694b03ca501e51c1f28c0694303c9a8124bc0925a0b8670242f81a15c1709e0b84703c1781e0b40f04e0b8250340f81e05c07ad603d6901eb380f584098d606c6701e2f80f1780f8ba12b6b0cdb380ed7c1f6ba03b5b01dab80ed54076a604b4f035a581ad1c096860796b064b504259c192cc0395f01caf0425740929e0494e034a581e524092860494203ca08424fc1b27c0793b0849b81e4cc1b2640392505c3380e17c070bc0385701c2901213c0d08e0b83f05c1b81e07c2103a0b8170b40a8435ac21ace0fc6b0463382317c1f8b608c5707e2981e9ac0f4ce07a5f03d2d81e95c0f4a607a4f02d2701e9340f48e07a4503d218169080746a0796b03cb381e57c0f2b60795a03cab8425580f2a60394701ca300e5140f26a0792f02c9682e19c170be0b85705c2782211c0f05e0782703c0f81e05c2bad610d6701e3580f19c078be03c5b0862d00f15c078ac03c5307db5822d9c116be0fb5b045ab83ed4c0769e03b4e03da681e5ac272ce1095f03cad84255c0f2a60394f01ca705a5341f27e0593e03c9d81e4cc0b2640392505c3382e17c170ae0384f01c2382e0fc1106e0781f05c0b832d3c196960cb47065a180e53c0f2960794a01ca38325180f2860393f03c9d80e4dc0f2660a84f0542582a11c150860a83f0541d82a0dc150660781f01c0b81e04c198be0cc5b0662b83314c074be07a5b03d2d00e95c194ac07a5301d2781e92c0748e07a4303cb281e57c092bc0795b034ad01e55c0d2ac07953024a901e53c0b29c0794b03ca501e51c1128c0794302ca101e4d40f25e0792e03c9682e17c170ae0b84f05c2381e0bc0704e0781f03c0e81e0680f02e078160540acd00500fadc09c6f036368271ac098d209c670363282718c098c209b6f045b6826dac0b6d209b67045b2826d8c0b6c20cb4f065a5832d1c196860795901ca781e52c1929403947064a301e50c0727e0793b01c9b81e4cc130de0a86d04c338261941709e0b84705c1f82e0dc0f03e03817026b581b59c238d611c670262f81b16c0d8ae04c5303d3580e99c074be03a5d01d2b80e954094a603a4f03d2580e91c0f4860696b034b501a59c132cc06957034ab01a5540d29e0594e034a581a5280d28e08946034a18165080d26a0692f03c9701a4b4170ce0485f0342b82e13c1708e0782f01c1381a07c0d03a068170540a81b5ac13ad406d67036b30131ac0d8ce06c5f0362f01b174236d611b67035af822d740d6b605b59035ab81ad540d6a605b51025a781ad2c0d68e04b4303cb580e59c072be0395d01ca781a52c0d2920494303ca080e4fc0f2760393703c9982e19c0d0be0a85d0342b81a1540909e0684705c1f82e0dc0f03e0381706eb583759c0b8d605c6702e2f81716c0b8ae05c5302db5816da80b6ce09b6602daf812d780b6b605b5a02dab81ad580b6a604b5202da7816d380b69a0796b01cb380e57c0f2b60d95a01cab8365580f2a60594b02ca501e5240728e0594602ca18165040726e0593601c9a82e19c170be0b85702c2781611c0b07e0583d02c1b82a0d40f03e03817086b584359c118d608c670462f82316c118ae08c5303d3580e99c074be07a5b01d2b81e94c0749e03a4703d2181e5ac0f2d40796704cb301e57c092bc0795b034ad01e55c0d2ac07953024a901e51c1128c0794503c9a81e4bc0f25c0792d05c3382e17c170ae0884f0442381e0bc0704e0781f03c0e81e05c1502a17d6b086b38231ac138d408c670463302317c098bc08c5b0362d02315c0d8ac08c5302629022dac116ce08b5f045ad822d5c116a607b4f03da701ed340f2d60396701caf81e56c072ae0795301ca780e5340727e0793b03c9c81e4cc0f2620b86705c2f82e15c1109e0a84d044238221141107e0883703c0f80e05c1b8b60dc5702dad816d5c0b69e05b4b02da3816d0c0f2b60395701ca781e52c0f2940394706ca301e50c0727e0593b01c9b82a16c150ae0a84f0542582a11c150860583f02c1b8160cc0f03e0381703c098375ac1bace05c6b02e3381717c0b8b605c5702e2981e9ac074ce03a5f03d2d81e968074ae0da5603d2980e93c0b49605a4a01d238169180b2d60596a02cb38265980b2be0495e02cad8165680b2ae0695602ca98125480b29e0594e02ca68164d40b25e0792e02c9682e19c170be0b85702c2781611c0f05e0382702c0f8160740b0340581702c0b02a0565802814d6b086b38531ac298ce1bc5f0862d84315c418a607a6b01d3380e97c0f4b60ba5a01d2b85a9580f4a603a4f03d2580e91c0f4860a96b04cb502a59c132cc0a95f024af02a56c0d2b40a957034ab02a54c092a40a94f02ca702a52c112940a947044a302a50c0b2840a8560542301e0b80f03c19d6b086b3cf11ae768cf3a45f0862d84315e728a607a6b01d3380e97c0f4b73825a01d2bcdc9580f4a603a4f03d25cd89280748f3524603d2180e8d40f2d73316a09cb3cc8598212be0495e03cadcc4568212af3015603ca98125482d29f2f14e03ca5cb85282d28f2d14603ca1cac5080726a0b86705c2f82e15c1709e0b84703c1780e09c0f03e2b01d05c0bca805409ad203a5e02d270229281148c05a42034ad00e558212940394601c9482a0b41504a04e7e026b483f1f4218f20fc750963880edf8076fa03b7c035bd00ede40d6f003b7601dba80edd0216e403b71941b800ed780d6b403b56025a900ed382f69403b4606da100e8f8072fa0397901cba80e5c40d2b403956084a500e518072520b87d05c3a8520f40706a04a5e0352d01a958094a403a4e0bcad00e558112940394601c9482a0b41504a0fe7e086be8135e41faea04d7107e3484b1681f8ac03b7e01dbe80edf0116f403b79045bc00edd8076ea03b7407db900edc64c6e003b5e08dad00ed58096a403b4e045a500ed241169003b4602da100ed064268003a3e01cbe80e5e4072ea039710bcad00e558112940394601c9482e1f4170ea1483d01c1a8275a4198be0cc5b0662b83314c074ca09a5f0252f02696c0d4b409a570352b02694c094a409a4f02d2702692c1149409a470452302690c0b4840396501caf80e56c192b40395701cab00e54c0729e0394b01ca380e50c190be0c8570942786211c1305e0982d04c1382a0940703e03817026b581b59c238d611c670262f81b16c0d8ae04c530353581a9a80d4ce09a6601d2b80e958074aa06a4f02d2701a92c0d49406a470452301a90c0b4840396b01cb380e57c072ba0395701caa80e54c0729e0394b01ca380e50c072560392908c3381217c0d0ae1284f0bc2381a0bc0d05a068270541280e07c0702e15d6b0beb38231ac258d408c670463302317c118bc08c5b0462b82314c258a408a6b0453502299c134cc08a5f0252f02296c0d4b408a570352b02294c094a403a4701d2300e914072d60396701caf80e56c072ae0395301ca780e5340728e0394501ca180e4ac072520e8670742f83a15c1109e08847044178220b41104e0a82501c0f80e05c0badc04c690263083e9b80b4da05a4a0352300e5b4072ca0d94a01ca30164a80b0540582606e2d83715c0b6b605b5702da7816d2c0b68e05b43054ad82a55c1529e0a94b054a382a50c0727e0393701c9980e4c4070b60385701c2780e12c170940384701c2300e10c0707e0383b01c1b80e07c070360381701c098375ac1bace05c6b02e3501719e428cc05c5f06e2f01716c0b8ae05c5302e290169ac0b4d405a6704d3301697c094bc05a5b02d2d01695c0d4ac05a530252900e93c0749c03a4d01cb580e59c072be0395b06cad00e55c072ac0395301ca780e534072960594a01ca380e5180728a0392b02c9500e4a5c00ce0d85f06c2b81613c0b08e0582f02c168160a80b04e0582605412c800900703e03817 18 262143 7 127 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6466669afa735948a29450e0e83094180a0c04e24a5f252496851aba9019f6ac711561b2885102847597378694edc922a48811e0c8f000780033120f54822b011000011 0x9b6a04db301ad580b69c11a660352b0169380b47c0793903c9482a0f41506a04c5b0362b816d6c0b6ae04b4f02da5816d1c0968611a570252781a91c0b47e05a3703cad80e55c0729e0694b01ca381250c0727e0593b01c9b8164cc0f256039270542d82a15c0909e0684b034238160fc0b06e058330541582a09c0f03e0381703c098135ac0dace05c6b02e3381317c0b8b605c5702629846d9c096be06b5702da7816d1c0f4d603a6701d2f81a96c074ae04a5301d2781692c0748e05a4303d1d80e8dc0b2d60596a02cb38265980b2ae0695602caa81653c0b29c0594d02c9d8164e80b26f5e13602c9781e4b80b25a0b8670242f81a15c0b09e0584705c1b81e0bc0704e0581f02c0e8160680b02e058160540ad740500dad609d6a036b381b598098d60dc6a0363381b1980b8be05c5e02e2e816dac1b6ce04b5f025ae80ed6c076b206b57025aa816d4c076a204b4f02da5816d240d68e04b4302da084699c0d4be0da5d0352b81a9540949e0da4d0352381a9140b47e0da3703cb580e59c072be0395d034ad81a564072ae03955034a981e5440729e0694b034a480e51c092860794101c9f81e4ec0726e0593303c9580e49c170ce0685f0542e81a15c0d0aa0484f034238160fc1706e0b82703c0f80e05c278f413c76026370371a81b8cc04c6201e2f04edd81b6cc05b5e02da701e9a81b4cc03a5d02d2d016958074aa07a4903d1c8165e8272ec0d96e02cb50365980b2c40395e01cae8164e40b2700792e02c9683e4b01709a0b84502c0e81606a9e0300581605c0ad34050138e95737402d1c026da0274f80397c03cb80431b4218ca05b6902db083ed540b4d3572590352501a91aac2dc0796909cb101e584272941994607c9d03e4d8170aa09b6a04db3012d78096a403b4e09d3301a9580b49c05a3e01cab00e5540f2940894603c9e81e4d40d2520a83d0541a80f5a407ac203c5e03e2e822d74076aa09a6a04d3300e9780949c04a4201d1f066598072bc06946084a20164f80b25c0385e01c2902a0b41504a0dd6b086b38171ac1f8ce0dc5f02e2d83715c0b8a75936b04db5560d9c136cc0db5f025af042d6c0d6b410b57035ab036d4c096a403b4f01da7554998214ac05a4e02d1f01e5ac072ce0395f03cadd50568072af5315603ca980e53c0f2960f94a01ca383e5180f2760793903c9482e19c170be0b85702c2782e11c1707e0a83d05c1b82a0d40f03e0381706eb584359c0b8d608c670462f81716c118ae05c5307db3836d7c1f6ae05b4f045a380e9ac074ce03a5f01d2d80e95c074a603a4f01d2700e9340748e03a4501d218169080747607a3a01d1b80e8d80f2d60796a03cb38265980f2be0495e03cad81a5680f2ae0695603ca98125480728e0394601ca281e4ec0f2740793707c9b00e4bc0725c0592d05c3382e17c170ae0584f0442382e0dc0705e0382703c0f81e0740f02e0a81506eb583759c0b8d605c6702e2f81716c0b8ae05c5307db3836d7c1b6ae05b4f02da381e9ac0f4ce07a5f03d2d81e9680f4ae0da5603d2980e91c0748c03a4503d1d81e8dc0b2d60596702caf81656c0b2ae0595301ca780e5380729a0593b02c9d0164dc1f26c0392701c9302e19c170be0b85702c2781611c1706e0782f03c1381607c0b0340581702c0b04eda8276cc04b5e06dad036d58096a403b4e09d330369580b49c05a3e03cad0365580b2940594603c9c81e4a41bad60dd6702e3581719c0b8be05c5b02e2b81714c276ce0db5f06dab816d3c0b68e07a6b01d3380e97c0f4b607a5a01d2b8369580f4a603a4f01d2681692c0b49403a4702d2300e9140f47603a3702cb58165a80b2ce1396602caf8365780b2b60595a02cab8365580b2a60595201ca780e5380729a0593b02c9d0164de9e26c0592f03c970164b40b02c0401409db504ed98096bc0db5a06dab012d480769c13a6606d2b0169380b47c0795a06cab00e5340b2940594601ca281e4e40f2520b82906eb583759c0b8d605c6702e2f81716c0b8ae05c5309db3836d7c1b6ae05b4f02da381e9ac074ce03a5f03d2d81e968074ae0da5603d2980e93c0749a05a4b02d2500e91c0b48c03a4503d1d80e8dc172d60b96705caf82e56c172ae0b95301ca781651c0b2860b93b05c9b81e4bc0724e0792302c358161a80b0ce1386602c2f8361780b0b60585a02c2b8361580b0a60585201c2780e1380709a0583b02c1d0160de9a06c0582f03c170160b407ad203d6101e2f01f1741b49a10a4504cb5026598072bc0494e024a100e4f82d2540a9260543300e178070ac0484e034230160f80706c0a82602c0f02e9682d4ac0996a04cb30125780d2b406956024a90165381526a0792e0543302a1181bad610d6702e3583b19c1b8be05c5b06e2b81714c296ce0db5f085ab816d3c1d68e07a6b01d3380e97c0f4b60ba5a01d2bd2c9580f4a603a4f03d2580e91c0f47603a37054b58265a8152ce09966054af812578152b60695a054ab81a558152a60495201ca780e538152774a13a0549b82a4d80f25e0792e0543302a178150ac0584e0542302a0d80f05c0382602c0f0175b81b8da04c69046328131840b6b205b4a045a303e9b4114ca0fa5501cb681e5a4072ca0d94a06ca300e4f40726a0a86d044328521840fad810c6d02634843194098c208b6d02db4822d940b6c20fb550852351c5b8072da0396c03cb480e594272c40796103cb004e5283328c0a86d0a43482a194290c20a855a2a35023198098bc0dc5a0462b0131480b49c05a3e06cad0365580729a0794901ca280e4f40726a0a84d04422d10104098b606c5702dad836d5c0969e05b4b035a3812d0c274ae04a4f035238168fc1b46e0695b03cab80e51c0728c0394502c9f81e4f40d2760793703c9a8164cc0d2560792705c2d82a15c0909e0684b0342381210c0707e0a83702c1982e0ac1504e0681f03c0d81e05c0d02603c5b01e2c80f15c078a204b5b035ab80ed3c0769c07b4d02d2d83695c0749e03a4b01d2380e90c0947e05a3b0351b8128cc332ae0394f01ca38124fc1b27a069370849a8164bc1b24e1485b0542b80e13c0709c0384701c2180e1080907e0683b0341b8120cc0705e0382701c11d0006c1502e0ba5aa012b0525a8152cc0a9460549a8521a8290cc0485e0842d042158090a40584e02c2102a0d40f05c07822 17 131071 7 127 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf645752c36191b001d3c8e44b70c2d6cb3b6405b006d30b638ca598ccac625810b0f7b943d019e702ec0f681c33a0d784a98c73ba199a84966e440e1a4f86ad033040033 0x23194096bc06b5a035ab012d481169409a3e01c9e82a0f41506a09d690463282317c198b608c570662980ed94136be04b5e04dad81ad68136ae06b5604da9812d481169607b4a0652f83295c1f49e08a4704d1f8268f41346f7e23501cb280e57c072b60395701ca980e53c072960394301c9f80e4f407256039270642f83215c1d09e0884704c1f8260f41306e0a8350b41380e07c0702e04d6b036b38371ac118ce04c5f0462e81b16c0d8ae06c550262981adac0d6d406b6704db300ed5c076ac03b55025a7812d380d69606b4a035a3822d180d68604b4208d3381297c0d4ae0da4f0452381a8fc0d47a06a370ad1a80e5ac072ce0395f01cae80e56c072ae0395501ca980e53c0729c0394b01ca380e50c1b2840393f01c9e80e4ec072720393701c9a80e4cc072620392b0849500e49c0724c118670242f81a15c1b09e088470341f81a0f40d06e0a8350b41380e07c0702e03b7c04632812d780d6b406b56025a9016d380f69407b4602da100e5381f2840393d01c9c80e4d4072620a83d0541a8435f409af210d75026b880f1f8078fa03c7c04e3d00f1e4138f003c7601e3a80f1d2f68e403c71bd23800f178238b403c5602629022df40b6f208b7502db8822d940769c0fb4d0cd2b00e93ae64980397d01cbc80e5d4072e20394e01ca680e4f8072720f93201c9882e1f4170ea168650a42680e114118ba08c5504db5026d98076bc03b5d02da701ed280f68c05b420cd33012978072ba0395501ca480e5040727a0393901c9a80e4c41507a0a8350cf3d0439d8198f403c7601e3700f1b4078d806c6a01e3481b1a0078cc03c6501e32043188078c37846001e2f00f174078b806c5a01e2b00f154078a804c52045b6816da4116ca05b61045ae822d540769c0fb4d0cd3b0129b8094bc0396d01cb480e594072c20395d01caa80e5380729a0393e01c9c8364c8072620b86d05c3285a1340708a03a6407dbe01ade00d6e976370ba93e0131a4098c208b6d045b2822d54074ca0fa550352501a918072da039650b42a8575aee8ace0fc6b0463382317c1f8b608c5707e2983edac136d40fb6704db303ed7c096bc0fb5b035ad03ed5c0d6ac0fb53025a9022d2c0f695732660ad2f0229180746c0396b01cb380e57c072b60395701ca980e53c072960394301c9f80e4f40724a168670ac2f85a15c1d09e0884707c1f82a0f41f06e0a83501c0f80e05c29ad614d67056358271a8158ce09c660562f813178158b606c5a0562b81b158158a604c52075b5822d9c116be0eb5b045ab83ad4c1169e07b4d0a53385697c2d4ae0aa4f0552682a91c1d48a0ea3f0451b80e5ac072ce0395f01cad80e55c072a60394f01ca680e4fc072760393301c9580e49c150cc0a85e01c230220d80702c15d6bbfab380f1aefa8d403c6701e3300f17c078bc03c5bbe22d00f15c078ac03c530262904adac116ce08b5f095ad822d5c256a603b4f01da7544d36f24ce15a5fbb92b80e93ee449a03a4701d2283e8fc1146e0396b01cb380e57c072b60395701ca980e53c0729c0394d01c9f80e4f8072760393901c99d904c8072620392b9a89500e49c0724ce30670ac2f88215c0709f7104d01c2380e1141d07e088370b41380e07c0702e06c6d0263481b194098c205b5907d3683e9941f4aa0396506ca50365180b274059360543682a1940bcfc0dd7d026bc8235d409ae205c6902e2d0231581f6fa08b7507db280e9f40f4f203a7506d2d0369580749a05a4a02d2300e914112fc0597db78be0125780b2b40d956024a900e5380729a0593a07c9b0224b80b25a0b87d0443a8160740b034058160740ad200500fcf80997804cba026552ac2494701402f3e01b1b4098d206c6502630822db4076d208b6501db0842918072da0796901cb281e584150da0a865086be8135e421aea04d710463e8171e4118ea05c7107e32842d5ada4fc03a7d01d3e01e9e4074ea13a7203d3881e9c0274b419a5601d2683e9281f48c03a45b60bf04e5f6d62f80997a02cbc8165e0132ec1397504cba04e5c80b2e20597009cb2826590092bc1195a08cab0125480729c0394d09c9ad544d01f25c0f92d05c3e82e1d4170ca1381d09c0d04e0582902b4601404cba0265328a0296957a046bb0135b81bad408d66026b1016d780b69c0da6a06d3300e9740f4b203a5501d268169280b48c03a4502cbd5805d8092dc0596a06cb3012588112bc0595d0b4ae00e5380729a0892e02c9682e174110aa0581d02c0d0160581d02b43014026b581b59c0b8d60dc670262f81716c0d8ae04c5309db3812d7c0d6ae05b4f06da381a9ac0f4ce03a5701d2b00e9540b49e07a4d0352581e9280f48e08a4603d2281690c0d47607a3702cb581e5a80f2ce0c966024af8125780f2ba0595b034ab81e554092a60495201ca780e5380729a0593b03c9d01e4dea826c0692f03c968124ac09254079270249301e494092480592305c3381217c0d0ae0584f05c2382e0dc0d05e0782702c0f81e0740f0340781703c0b02e0568402803d6b01eb480f59c07ac204c6b0363380f17c078bc07c5d02db5836d9c076be08b5d01dad80ed5c076aa03b53025a7816d2c0d68e04b430cd3380e97c074ae04a4f06d2681a91c2148a05a3f06d1b8165ac192d40d967064b300e57c072bc0d95d024a78125380b29606947024a18125080727e0393e01c9e8164ac1b2540d927a989302e19c070be0385e01c2b80e1480909e0684702c1f82e0dc1704e0581f06c0e8360681702e0d816a580ad040501b8b60dc57095ad84ad5c1b69e0db4b06da3836d0c0b4b605a5702d2781692c0b48e05a4301d1f80e8ec0746e03a3307cab83653c1b28e0f93f07c9b8164bc0b24e0b85705c2782e11c1707e0b83702c1781609c1702e0dd6b06eb380f1ac078ce03c5f01e2d837168078ae03c5601e29816dac0b6ce05b5f02dad816d5c0b6a603b4f01da7016d341f4ce0da5f06d2b80e93c0748e05a3f02d1b8165ac0b2ce0595f02cad81655c0b2a60394f01ca7016536ca2980393f01c9f00e4f40b2560592a02c9383e498170ce0b85f05c2b80e13c0708e0583f02c1b82e09c0b03e0581a02c0b816058096bc06b5a035ab012d480b69c0ca5602d270168f80f2b40c95603c9c81e4a41507a0a83502da7816d2c0b68e05b430652783291c0b47e05a3701ca781e52c0f29403947064a301e50c0727e0593b01c9b81e4ac0724e0a84f0542582a11c150860583f02c1b8160cc150560a82703c0f80e05c0f02605c5f02e2d81715c0b8a60cb5f065ab816d3c0b68e03a5f03d2d81e968074ae0ca5603d2980e93c0b49603a4703d1d80e8dc0b2ca0595f024af01656c0b2b405957034ab01654c092a40594f02ca70165340b2760593a02c9bd8c4d80b25e0792e02c9682e17c170ae0584f02c2382e0dc0f05e0382702c0f8160740b0340581702c0b02a056c402809c7804e340175b8138de06c6d04e358131a4138ce06c6504e31813184138aa03b6b01db4816d641969e05b4b065a3816d0c134de13a6d04d33826994134aa0ca4f065238168fec046e0796b03cb481e5640729e0794b064a500e51c1928c0794301c9f81e4ec0726e0792b01c938261bc150da0986704c3282e13c1708e0583f05c1b82e09c0f03e03817 17 131071 7 127 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x80641eea67ba01ec8474ccdd0857243dac3a648d172405c6055c2b506d53598470cd04af39ee8de9232aa0a34f22ebc83111870c4a2f0a90028830863821010761c1d800602c0030 0x171a8118cc05b4e04d35026998094bc06a5a0352b0129481b2b40395602ca500e518072520a82d05412e815e811aec04d6e06eb502359809ac405c7a0463b00edeb3e6ec04b6e01db5036d98076c408b5e01daee78d700b69c03b4d02d2f0169381b2d40396601cac80e554072a20594a01ca480e518072820393601c9a82e174110aa0584d0442280e0f41d06b9c47c0363c01b1d02d8e00dd6bcdab385b1ac138d416c6704e3303717c098bc16c5b0362d05b15c0d8ac0dc5302629016dac1f6ce0db5f02dad836d5c0b6a605b4b02da480e9380b47c0396b01cb380e57c072b79815a01cab80e558072a60394701ca280e4ec1f2740393701c9b00e4cc0724a1686706c2f85a15c2d09e0a84d0b42382a1140b07e0f83701c0f80e05c076f009b7404db20565f00d2e009c6a04e33013178098a405b4901d270168f8072ac039550aca28224e81126c159250542682a11409ad606d6702e3583719c098be05c5b0362b81314c076d603b6a01db3832d98076be04b5e01dad80ed5c076a603b5201da781ed380769b992670252f81a95c0b49e0da4701d1f80e8f40746f98235034b584659c072ae0395601caa81653c0d2960894a06ca38225180b2860393701c9b0564d40d2561592705c3381217c0d0ae0584f05c2380e0fc0707a0383705c1a82e09c0d03e0b81706eb585359c0b8d60ec6706e2f81716c1b8ae05c53055b5826da8156ce09b66055af812d78156b606b5a055ab81ad58156a604b5202da7816d38294ce0da5f0b52b81693c1d48e0aa3f0b51e82a8dc1546a0396b01cb380e57c072b60b95a01cab80e558072a60394b01ca380e50c0726e0393501c9580e49c150cc0a85e02c2700e0f81504c0381606eb5eb159c0b8d7ab46706e2f81716c1b8ae05c5301db580eda8076cfa936601daf812d78076b603b5a01dabea0d58076a603b5201da7e20d380769ba326706d2fe8495c0b49f9d24701d1f80e8f40746f9a23501cb580e59c072be0395bcb8ad00e55c072ac0395301ca5e48528072920394701ca300e50c072820393701c9b00e4d407256039277283383617c410ae0584f3a82380e0fc0707a03837cb01a85a09c0703e0381703f3e0435f409af210d75026b88231f40b8f208c7502e38823194216ac03a7d03d3c80e9d40f4e20fa4e01d2680e9141f4859417e07cbe84a5f0132f40797903cbc0265d81f2ea0997407cb901e5c40f2e00495e07cad046558092a40394601ca284e4b81f25a0b87d05c3a82e1941f03a1481506eb583759c0b8d605c6702e2f81716c0b8ae05c5301db580ed9c076be03b5b01dab80ed4c0769e05b4e01da683e99c1b4be0da5702d2781691c0747e03a3d01d1b83e8d40f2d608967044af81e56c112b40895706cab01e54c0728e0394601ca280e4dc0726c08935b289a01e4ac1124e0b86705c2f82e15c0b09e0584701c1f80e0dc1704e0781f0440b81ad3c0d69606b47035a181a93c0d48e08a3f0451b80e53c0d29603947034a180e4fc0726e0793303c9580e49c0d09e068470441f8220dc1704e0781f01c0b82317c118b608c5704629832d7c196ae08b4f045a380e97c0f4b603a5703d2980e93c0748e07a4303d1d80e8dc0f2ca0795f024af01e574092b80795b034ad01e55c0d2ac07955c88aa01e54c092a407947044a301e5140f2760793a03c9b83e4d80f25e0792e03c9682e17c170ae0884f0442382e0dc0f05e0382703c0f81e0740f02e0a81503eb70271bc0d8da09c6b0263482719c0d8ca09c630263080ed9c076ca08b55045a7832d2c1168e0cb4304d3784e9b4134ce09a650652783291c1f47e08a3703cb58165a40f2b20394f03ca580e51c0f2860393f01c9b81e4cc0f2560392704c3782a1b4130ce0986505c2782e11c1707e0883705c1381e07c0702e04d6b036b38231ac118ce04c5f0362d81b15c098a60fb67025af81ad5c1169e08b4703d3580e99c074be06a5b01d2b81294c0749e08a4e03d2580e91c0f48607a4203d1d81e8e80746e0fa36034b581a5a80d2ce09966034ab81a5580d2aa06947044a301a5140d2760693a0349b83e4d80d25e0792e0349682e19c090be068570442782211c1706e0782f01c1381a07c0d03a068170540a8271a8138cc06c5a045ae81ad541169a04b49045a2812d040d4ac06a4606d1f00e5340f2920394503ca082a1341508a0ac5b0562b812d6c0d6ae06b4f035a3812d0c1b4b608a570452782a92c1148e04a430251f81a8ec0d46e04a3308cab82a53c1528e0493f0349b8364bc1124e0785b01c2b80e13c0f0960384703c2180e0fc0d076038370241980e0bc0f0560382703c1181e06c0702e06d6b04eb501b59c0dacc04c6b0363381b17c0d8bc06c5d06db5822d9c0d6be03b5d035ad812d64076ae03b55025a9812d440969e08b4d035a581ad1c0d68a04b4308d3381a97f1a4ba06a570352a81293c2f49a06a47035228368fc1146e0796b01cb380e57c072ba0695b02cac80e55c072aa0695303ca880e53c0d2960694901ca381250c0f2820393f06c9f01e4ec0726e0793306c9901e4ac21254039270949302e19c0d0be0685e0542ee301700d0ae068550342901213c1709a068470342282e0fc1106e0b82703c0f80e05c2fad610d6707e3582319c118be0fc5b0462b83f14c1f6d609b6a07db3826d981f6be04b5e07dad81ad681f6ae06b5607da9812d480768e03b460452301e8f80f2d60396701caf81e56c072ae0795301ca780e51c0f2860793b02c9c81e4a4170ce0b85f05c2b82e13c1108e0b83f0541e82e0dc1506a0781f01c0b826da8136cc04b5e035ad01ad58096a403b4e09d330369580b49c05a3e03cad00e5580728c039290541e82a0d41bad60dd6702e3581719c0b8be05c5b02e2b81714c276ce0db5f06dab816d3c0b68e03a6b01d3380e97c074b607a5a01d2b80e958074a603a4f01d2680e92c0b49403a4701d2300e9140747603a3702cb58165a80b2ce0996602caf8125780b2b60595a02cab81a5580b2a60495201ca780e5380729a0593b02c9d0164df1226c0392f01c970164b4170ce0b85f05c2b81613c0b08e0b83701c1780e09c0b03e0581d02c0d01605c0b02c0a8150200a0535ac21ace0ec6b0463382317c1d8b608c5707629852d9c2f6be10b57075a7822d1c0f4d603a6701d2f81e96c074ae07a5301d2780e91c0f48607a3b01d1b82a5ac132d40a96704cb302a57c092bc0a95b034ad02a55c0d2ac0a953024a900e51c0728c0a93b0749d02a4dc1526c0792f02c970221180f05c0781e0beb584359c258d608c670462f84316c118ae12c53c99b385ed7c216ae0fb4f045a381e9ac074ce03a5f03d2d80e95c0f4a603a4fc912700e9340748e03a4503d21d409080f4773623a01d1bc748d80f2d79016a094b3e3c598212be0495e03cade38568212af8b15603ca98125480728e0394601ca281e4ee5c2740f937c509b01e4bf1025d5012d05c3382e17c170ae0b84f0442382e0dc0f05e0382703c0f8bc0741702f8701502da001a4c01507804d6901daf016d380f69407b4602da15d88f70a46a0393d01c9c80e4d4072620a83d0541a80e4d0078f98347801e3a5d91c2ea4980397c03cb80135a40d8b403c5601da701ed340729c0794d02c9f0164c80f255811260273f0135a4078fc03c7d01e3e01b1e8078f206c7801e3b00f1d4078e810c7201e38e111c0078bc06c5a01e2b013148116fa05b79045ba816dc40769c10b4dc113e8429d6e849a03a4501cbf00e5f4072f80397901cba8425c8072e38017001ca700e5340727c0393906c9900e4c4212540392605c3e82e1d42909a03845 18 262143 7 127 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc4267ecb2e237348a8235361697094b80a109c9ed6098d02057459b26f99104bf925fc02f6114f58932946861ccd0a08c4f81240791810801826b30e89808d802040002 0x8c7c04e3c0231d0278e004d6e01e3580f1a4098b209b6f045b6826dac0b6d209b67045b2826d8c0b6c209b55025a7812d2c0968e04b4304d3784e9b4134ce09a650252781291c1b47fbe23703cb581a5a40f2b20394f024a58125280728e0494601c9f81e4ec0726e0793303c9580e49c130de0a86d04c338261940909e0484705c1f82e0dc1704e0781f01c0b8271a8138cc04c5e0262d013158098a404b4902d270168f8092b40495601ca681e5240728a079410542682a11409ad604d6702e358171a80b8ce0cc660262f813178098b604c57026298131480b6d605b6a02db3826d98096be03b5e025ad812d68096ae04b5601da980ed480969e04b4e025a683299c094be04a5702d2781691c0b47e05a3d02d1bef08d40f2d60396701caf81256c092b403957024ab01254c0729e0594b03ca480e51c0b2860594101c9f80e4f40b2760793901c9b80e4d40b2660593103c9580e49c170ce0485f0242b81613c0b08e0583f02c1e8160dc1506a0b82703c0f80e05c09ad604d67046358271a8118ce08c6601e2f80f178098b604c5a0262b813158098a603c52045b5832da8116ce08b66025af812d78096b604b57025a9812d480969e04b4e025a683299c094be04a57045278369341148e08a450451f8228dc0f2d60396701caf81256c072ae0495301ca780e5340f2960694901ca380e5140f2860794101c9f81e4ec0f2720393703c9981e4c40f2560392705c3381217c090ae0884f0542682211c1108a0883f0441b82e09c0f03e0381706e2e0231536e6a805a4c0251c016d70116900db4006d2e0331a8198cc04c5e026290169380949204a42025208129000b47db723902d190368c4072ba0495a024ab00e5540f29207941026b581359c198d60cc670262f81316c098ae04c53065b5826da8196ce09b6601daf80ed781b69e05b4edc9a5822d2b7068e08b4606da1816d08194cc04a5edb1230128f80f2d60396701caf80e574092b60495a01cab812558072aa0394f03ca580e51c0f2860793b0349c81e4a4170ce0485f0242b82e13c1708e0b83f0541e82e0dc1506a0781f01c0b8135ac09ace0cc6b0663381317c098b604c5702629832d9c096be04b5706da785ed1c074d607a6a01d3380e998074be03a5e01d2e80e95c074aa03a530252900e93c0749c03a4b01d2380e90c0f48403a3b03d1d00e8dc0746c0696b034b501a59c132cc0395701cab00e5540d29e0594e034a581a5280d28e08946034a18165080d2760693a0349b8564d80725e0392e0249682e19c090be0485705c2782e11c1706e0382f03c1680e09c0704a0681f0340e81a05c1502a0a95c044ac022550392a00a85c026b581359c198d60cc670262f81316c098ae04c53065b3812d7c096ae0db4fd99a381e9ac074ce03a5f0252d812968074ae04a5601d2781e92c0748e07a4303d1d80e8dc152d60996a054b3826598072be0395e054a7816538152960894a054a382251815286059420549d8724e81526e0a93603c9781a4b8150cc0485e0542301e0b80903c04d6b026b38331ac198ce04c5f0262d81315c098a60cb67025af812d5c1b69fbf34703d3580e99c074be03a5d0252d812968074ae04a5601d2a80e93c0f49603a4703d2181e8ec0746e0496b024b501259f7a2cc0395f01caf00e5740929fbb14e024a58125280928fba146024a1812508092760493a0249bed44d80925fb412e0249682e19c090be0485705c2782e11c1706e0782f01c1381207c0903a04817d900a81adb00d2c003c690262c81adb40b6d206b6502db0e709b7604ca0396d01cb480e594072c20694a01ca30364e80726c0a86d05432e70df0076f1ae37401db80139f809ad208c7d02e3c8231d40b8e210b7e01dbeebcdf0076f403b7901dbc01add8076ea06b7401db900edc4076e004b5e01dad01ad58076a40db4e01da6eb49f4214ea03a3dcd91a80e5f4072f20397501cb881a568072ac0d94a01ca480e518072820393601c9a82e1f4170ea0383d0a41a8179f81bafa04d79046ba8135c40b8d205c5a0462b022df8076fa13b7c025af00ed681b6ac03b5202da700ed341f4fa08a7507d328169341148a03a3d07d1a80e5e4072ea0397106cad00e5580b2940394901ca300e5040726c0393505c3e8221d40b09a0884501c1e83a0d40d8da04c69036328131840b6d209a6601cb28325280728c0a86d0543282615407adc09c6f036368271ac098d209c670363282718c098c209c5902db5816da40b6b20cb4f02da5832d1c0b68609a6fd513682699c134ca09a550652783291c0b47f9f23701cb380e594072aa0394f01ca58325280728e0394601ca180e4ec0726e0393301c9580e49c130de0a86d04c33826194130aa0c84f064238160fc3106e1682701c0f80e05c0dad609d6a036b381b598098d606c6701e2f80f178078ba05b6b06db3812d7c096ba05b5b02dac81ad5c096aa05b5302da8812d3c0b69605b49035a3812d0c0b68211a670352f8369740d4ae06a55025278369340d48e06a4502d1f8368dc072d60396701caf80e574072b60395901cab80e554072a60395101ca780e534072960394701ca280e50c0727e0393b01c9b80e4cc072560392708c3381a17c150ba068570342a81213c0d08e0583f06c1b85a09c0703e0381701ebe01b174098b206c5502628822d740b6b208b5502da880e574072b20395501ca885a194150ba0a85501dbc026dd0136c80397c025af00ed480f69c03b4d034ad01a5580f2940894601c9b01e4d40707a0b835086be8135e421aea04d710463e8171e4118ea05c7107e32e9cdf8076fba637c01dbd00ede4076f009b7601dba826dd0076e403b7101db800ed94136c804b5e01dad046d58076a413b4e01da6866958072fc0397d01cbe00e5e4072eba517201cb8e905c3322b40395607ca500e5240728c0394101c9b00e4d4170fa0b8750b43280e0f42906a09c6a04e3300f1780d69a05b49035a2816d04072ba0695a01cab00e5540729a0394901ca280e50407272039310542682a11433cf410e76046368171a4118ca05c6106e2e837154076f40cb76085b700edb7446d803b6a01db480eda00d6cc03b65035b200ed88076c203b60025af00ed74096b803b5a035ab00ed540d6a803b5206da700ed34334ec04a6e0252f00e5b4072d20396501cb080e5740d2b40395601caa80e5501b2940394901ca300e5040726c0393505c3682e1940707a1683504e3a026d20138f009c68 17 131071 7 127 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xab0055802ac0152089adccd6026a0332068d183faddc570df866bc835a099f1cce03589d2c4016004a90e475a9d0d4e8006a9335401844cb22045a70f67076082c1e002c 0xef23e0171c3ba6f805b7804dba016dc0136c9dc23401ebf00f5f407af809d7a01ebc8275e007aec03d7501eba0335c807ae3e157001eb48275a00d8fa04c790363a8131c4078bc0cc5def9be832de4196ea0db71065b283ed74076b203b55ed9a881a918234880397d04cbd00e5e4192f00397601cba80e5d0072e20395e01cae80e538072920494201ca080e4f8332640b87d05c3a832194070bc1485de282e00e154070a41681d01c0a80ed902d8f808c780463a7651c0138d1d827c026b581b59c2d8d609c6a0b6338271980d8b606c5a095b5f5cd9c096be06b5b035ab812d4c2d69e08b4d095a5816d242d68e08b45095a1816d040d4ac03a460951f00e5ac072ce0395f01cad80e54c0729e0394d01c9f80e4ec0726e0393301c9285a19c090be068570b42782a1342d08e0a8450941f85a0dc0703e0381701eb580f5a407ace03d610263581319c078be03c5e0262e832dac196ce03b5f07dae80ed6c076ae03b5501da9812d3c0969604b47025a1812918072d60c96a01cb380e598072be0395e01cae80e53c0729c0394b01ca480e50c092840394101c9f80e4f8072760393701c998364c8190ce0385f01c2f00e15c070a40484f024238360fc2d06e0381f0b40e80e05c0702a06d6b036b380f1ac078d203c6701e3080f16c078b211b6b08db381ad7c0d6b606b57035a980ed3c1f69a03b4b01da380ed140768611a660252f00e938072d61096a01cb380e598072be0395e01cad80e564072a60695201ca880e53c0729c0394d01c9f80e4f8072760393701c998424c8230ce0685f0342b80e13c0709c0384701c2104a0fc2d06e0381f0840e80e05c0702a09c7804e3a023170238b008c5404e280131b80d8d406c6602631027178238b411c5604e290369381b47c0394d01ca480e514072820b84d05c2280ed701b4b809b6a04db3012d780d6b406b56025a900ed381b49c0393d01c9c80e4d4072620a83d0541a8231b0078c80394ce9b3d00f9e7a4cf003e7601f3880f5b82fada0cc7a0663b00f1b8118da08c6c01e3500f1a4078d003c6601e3280f190078c5d1461e82300131780d8b406c5602629022db4076d203b6502db08369381b47dcc17a01cbb00e5b8072da0395e01cac812548072a20394e01ca680e5300729203945e78a100e504212800393e06c9900e1b82d0dbc406c01c3280e1881709a0b8450b40e80e0579a2980794001eb480f1780f8ba03a5e025270129080b47c05a3201caf01e4b8070bc038520541682a09407ad204c6901e2f80f1780f8ba03b5f01dad80ed5c076a604b4f035a581ad1c0968603a5f01d2b81293c1949a06a470852284a8ff9846e0396501caf80e578192ba0494f024a701a52c09286049420649f8364f80f2760c93703c998324c80f2560c92a06493f2c498070be0385e01c2b80e1480909e0684705c1f82e0dc1704e0781f0640e82e05c3902a0ad6b04eb502b59c13acc04c6b0363381b17c0d8ba12b6b0a5b382ad7c116ba0ab5b02dac82ad5c116aa0ab5302da8812d3c0d69606b47025a185299c154be0aa5d0552b85a9540949e06a470951f85a8dc072d60396701caf80e5740729e0394b01ca180e4fc072760393701c9980e4ac0724e0a86601c2b0121380d08c0a83e0541b02a0980703c03816066b70531b4158d20cc650563081adb4096d206b65025b08329640d47406a36e40b6832594192aa0386d01c3480e194070c214c6d05634833194158c20ac59035b6812da40d6ca04b61e31368329a4194ca0da610652a81a4d8070da0386901c3280e184196d40cb66055af05ad682d6ac0ab52025a701ad280d68c04b4206c9f0364b80707a0383901c1a80e0c4158b614c57025ad81ad5c0d69e06b47025a184a96f8e4ae0aa4f0952585a91c1548604a3f0351d81a8dc09467c5157054a785a51c0927e0693709497f1049c070b60385701c2780e11c070860383f01c1d80e0dc070660382f01c1580e09c070460381b01c0b80f5afd4ad403d69f4ab400f59c07acc03d610263581b19c078be03c5eda22e84adafca6ce03b5ff21ae80ed6c076b203b5701daa80ed4fc46a204b4f035a581ad1c09687da26701d2ff58974074ae03a5502527f549340d48fd42450951ff388dc072d7ca16a01cb380e598072be0395e01cae80e53c0729c0394b01ca480e50c092840394101c9f80e4f8072760393701c99d984c8072573712a01c9380e499d00ce0385f01c2f724177860b80385701c2a80e1480909e068470941f9e40dc2d04e0381f1d80e80e05c0702a04c5c02d260271a8138cc03c5e0262d013158078a404b49024ad0125580729a0694901ca281a5041509a0a845066bd0335d809adc04d6a026b30135881b6bc0db4e01d368129a8094cc03a6501d2e81e964074aa07a51024bd6f85d8072dc0396de08af012577802b80495a024ac812560112ac04955044aa012548092a20495002ca70125281128c049420249aed84d02f25c0492d05c2e82e1540903bb3015 17 131071 7 127 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xef007740bb015bf32d3d7e9e034b09a00bc4185c2bee1017080b683d9442848d1bcd8198bf431ca60c24653daa509d2408891241c598b08789a34100922014680a00000a 0x7f857007950012d7804b52016d3805b4201e8f80395600e5540793d02a0f40a8350135a404c5f01b16c06c5701314c04b5f01ad5c17b4f7f4d1c07a6500e95c03a5600e95407a4f01a92c07a4701a90c06a3b01e8dc0396501257c0495e01e5740695701e554049530125480794f0365380794b01e51c0794301e5080793b01e4e8079377f04d80492b0124a80485f01a15c0b84f02e11c0b83701a0bc0782701e07c0781d01e05c0b81500f5b803c6b00f1a403c6700f18c04c6100edbc03b6b00eda403b6700ed8c0db61012d3c06b4b01ad1c04b4300e9bc13a6d00e99c03a6501293c06a4704a8fc17a3700e5bc0396e0465b40394700e518039450464fc0693b0464dc0693301a4ac1192700e1bc0b86d00e19c0386501213c0684702e0fc0b83702e09c0681f02e05df915c01a5600895401a54006b56016d3808b4a022d1805b4201a95806a3e01e4e40792902a0f40a8350135a404c5f01b16c06c5701314c04b5f01ad5c17b4f7e0d1c03a5f00e95c04a5300e93c07a4b00e91c07a4301e8ec03a3701a5940695701a5580695501a53c0594e01a52c0694a01a51c0894601a50c0594201a4ec0693a01a4ddf713601a4bc0792e01a4b40485f01a15c0b84f02e11c0b83701e0bc0382701a07c0681d01a05c0a81501b5b803c6700f19406c55026dbc08b6d026dac05b69026d9c08b65026d8c05b61012d3c06b4b01ad1c04b430269bc11a6d02699c09a6501293c06a4705e8fc17a370125ac0496901e5640394f00e51c0494300e4fc0793b00e4dc0793301e4ac039270261bc0a86d02619c0986501213c0684702e0fc0b83702e09c0781f00e05df447c0171c1f337c016de009b74016dc009b640271a809c6601317806c5a01b15804c52016d2405a4e0168f80394d01e5240394501e5040392502a1340a8450135ac06d670171ac05c6701317c05c5b01716805c5701b15804c53016dac05b6a016d9c09b66012d7c04b5e00ed6c03b5a016d5c03b56012d4c04b52016d3c05b4e016d35f226701297c06a5701693c05a470168fc05a3d0168ddf123501e5ac0396700e57c0695b00e55c0495300e53c0594b01e5240394701650c0594100e4fc0393d0164ec0493900e4dc039350124cc0493101e4ac0392702e19c0485f01a15c0584f0161340584702e1140583f0160f40583702a0d40b82701e07c038170135ac06d670231ac09c6a02319c08c6601317c04c5e01b16c03c5a00f15c03c5601314c04c52022dac08b67012d7c06b5b01ad6806b5701ad5804b5301ad3c06b4e01ad340fa6701297c06a5702293c0fa4d02291c08a450228fc08a3701e5ac0396700e57c0695b00e55c0495300e53c0894e00e5340494b0125240394700e51407943022508049410125000393f0224f80793b01e4e40393701e4cc0893201e4c40792b03e4a80392703e4980b86701217c0685702213c0a84d02211c088450220fc0b83d0220dc0883502e09c0781f00e05c04d6b01b59c17c6b05f19c04c5f01b16c06c5701314c15b6b026da815b67026d9803b5700ed5815b4f016d3815b4b022d2815b47022d1815b43016d0806a5601a8f80796b00e59c0395f00e5740395700e5540495300e53c0794b00e51c079430124ec0493901e4a40b86701217c0685702e13c0b84702e0fc0a83d02e0dc0a83501e07c0381705ed3803a350265a80996601a5580594e022528089460165080a93501e4b80a8460135ac06d670531ac14c6701317c06c5b01b15c04c53052d9c04b5f01ad5c17b4f05ed1c07a6b00e99c03a5f00e95c04a5300e93c07a4b00e91c07a4301e8ec03a3702a5ac0996a02a59c0996600e55c0395602a53c0594e02a52c0894a02a51c0894602a50c0594202a4eded13a02a4dc0a9360124bc0492e01a1580a84601e0b80681e0135ac06d6705f1ae0446701317c06c5b01b15c04c53808d9c04b5f01ad5c17b4f7fcd1c07a6b7ec9a803a677e899803a5f01297803a5d00e95c03a5501294c04a5200e93d9724e01e92c03a4701e90d6724201e8ed3823a00e8dd1e23601a5adf616a04659df516600e55c0395600e5541594f7c05380694b638528159477bc518069435705080693b4c44e8159377b84d80492f0124b80492d02e19c0485f01a15c0b84f02e11c0b83701e0bc3c02d00e09c0502501a07c3201d02e05dec0150135a406d6500f19406c5b01b16809b69026d9404b5f01ad6c06b57012d4c09b4f022d3409b4b016d2409b47022d1409b43016d0409a6501297c06a5702693c09a4d02691c11a4504a8fdd323700e5a40396500e57c0395b00e54c0394f00e5340393f00e4ec0393700e4cc0392b00e49c0986501217c0685702613c0984d02611c0a84504a0fc1883705a09c0381f00e05c06c5b01b15c04c53012d7c06b5b01ad5c04b53026d3c11b4b046d1c09b4301297c06a5702693c11a4704a8fdd223700e57c0395b00e55c0395300e53c0394700e50c0393f00e4ec0393700e4cc0392b00e49c0485f01a15c0984f04611c1283f1ec0dc1682700e07c0381701314003b4001e5000a84c0331a404c5e01b16806c560131480cb6901ad6806b5600ed240ca65764935e824500e5340394900e5140394102a1340a84500f5f00fd7800f5d1d95700275a006c7c0131c1d825c00e5f0079707201700ce7e00f5f803d7d00f5f008d7a00f5e408d7800f5d803d7500f5d00cd7200f5c5e757000f5a409d680331f806c7d01b1f004c7901b1d40cc720131c404c7000f1780cc5d032da408b5d00ed6403b55016d4406b4a01ad19e627d0329d40ca6575c97403a5503293411a4500e5f80397d00e5f00397900e5d40c97200e5c41097000e5780395d00e538039490125080394100e4f80d9320664a80392602e1f40b87500e1781485d71c1700385500e1481981d00e05404d6b01b59c08c6b0231a808c6702719804c5f01317806c5b01b16806c5701b15804c5301314808b6b022d9c04b5f01ad6c06b5a01ad5c06b56012d4c03b4700ed1803b4503e99c04a5f03e97406a5703e95408a4f02293408a4703e91408a3f0228dc0396b00e59c0395f00e56c0395700e54c0394f00e5340394b0225280394900e51c0394600e5140394400e50c0394100e4fc0393e00e4f40393b00e4dc0393500e4cc0893200e4ac0f92a00e49c0392603a19c0485f01a15c0884f0221340884702a1140883f0220dc0e82700e07c03817026da809b66012d7806b5a01ad5804b5200ed39dc26601693805a3e00e4f40393900e4d40393102a0f40a8350135ac06d670171ac05c6701317c05c5b01716805c5701b15804c53016dac05b6a016d9c09b66012d7c04b5e016d6c05b5a016d5c06b56012d4c04b5200ed3c03b4e00ed35db26701297c06a5701693c05a470168fc05a3d0168dde323500e5ac0396700e57c0395b00e55c0395300e53c0394d00e52c0394700e5140394300e4fc0393d00e4ec0393900e4dc0393500e4cc0393100e4ac039273a419c0485f01a15c0584f01611c0583f0160f40583702a0d41682700e07c0381701317806c5a01b15804c52032d9408b4d016d2408b45016d0406a5600e5780495200e5340994a00e5240394600e5140394400e5040393e0664c80c86502a1340a84505a074038150275e003d6c7815a003d6402358008b5c778d400796800e591c605c 17 131071 7 127 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x85cd9ffaf7a0bde01074081b634684a9a08163699782b576d5580b4fec53692486a8fc4b36120c22c2a4c8a90029c10a681246a878b21630055860e8dc3608072cc1a84068040034 0x90d5a40cc5f04316c10c5703314c0cb5f042d5e4134f8f0d1c03a6500e97c07a5b7ec96803a5772895807a5300e93c07a4b00e91c07a4301e8ec03a3700e5940c95f0125780795b7d85680c9578e85580795301254a3814f8d85380794b64052a341478cc518079435845080793b4cc4ea2c1378884d80b85f02e15c0b84f02e11c0b83701e0bc0382701e07c3501d02e05e1f01500f15c03c5600f15406b5f01ad7406b5b016d6406b57022d5406b53016d4404b4f01ad2c06b47012d0c06a5f01a97406a5703295404a4f01a91c12a3f05e8dc0395b00e5640394f00e5340394700e5140394300e4fc0393b00e4dc0393300e4ac0392701a17c0685d01a15c0a85501213c0684704a0fc1783705a09c0381f00e05c08c5f01b17408c5b01316408c5701b15408c5301314403b5700ed5803b55022d3c08b4b022d1c08b4302297c08a5d02295c0fa5503293c0fa470228fc08a3700e56c0395900e53c0394b00e51c0394300e4fc0393d00e4dc0393500e4cc0392b00e49c0885f0221740885702a1540c84f03a11c0883f0220dc0e82700e07c03817012d7806b5a01ad5804b5200ed380da5601693805a3e0365680395600e4f40393900e4d40393102a0f40a835016d3c05b4b016d1c05b4302a93c0aa4b02a91c0aa4300e8fc03a3700e8cc0c94f03651c0593f0164dc0a92f02a49c0384f00e12c0b84a00e11c0384600e10c0383f00e0ec0383700e0bc0382b00e09c0382300e06c0381701717c05c5b01715c05c53016d7c04b5e016d6c05b5a016d5c06b56016d4c04b5200ed3c03b4e00ed340ca5f03695c05a4f01691c05a3f0168f405a3786c8d40395f00e56c0d95a00e55c0395600e54c0394f00e5340394b00e51c0394500e4ec0393900e4ac0392703217c0d85701613c058470160fc0583d0160e8058370160d80a8358680d01682700e07c0381704f17c06c5d03316c04c5904f15c06c5503314c04c5104ed7c08b5d04ad6c05b5904ed5c08b5504ad4c05b51032d3c12b4b05ed1c0cb4300e9580394f00e52c1394a00e51c0394600e50c0393f00e4ec0393700e4cc0392504e17c0a85d04e15c0a85503213c1684704a0fc1683700e07c0381700ed7003e7e05f5f403d7900f5d404d7100f1f808c7d0231f003c7a00f1e403c7800f1d803c7500f1d003c7285d1c413c7001317810c5a04315804c52022df403b7900edd405b7104a93812a3e00e5a41795a00e5580394d00e5240394500e5041687d00e1d40b84d02e1140ac6f01b1b40ac6b0131a40ac6701b1940ac630131840ab6f022db40ab6b016da40ab67022d940ab63016d840cb4f04ad2c17b47032d0c0aa6f02a9b40aa6705a9940ca4f05a91c12a3f05a8dc0394f00e52c0b94a00e51c0394600e50c0393f00e4ec0393700e4cc0392b00e49c0386602a1380381600f5b803c6f8751b403c6b00f1a403c6700f19403c6301318403b6f870db403b6b00eda403b6700ed9403b63864d840cb4f04ad2c17b47032d0c03a6f8609b403a6700e9940ca4f06691c12a3f8588dc0395900e53c0394b7e85280394700e5180394300e4fc0393b00e4dc0393300e4ac0392700e1be1506d00e19c0386503213c1984704a0fc2183705a09c0381f00e05c04c69022db405b69022d9405b61026998039650125280394602a1b40a86500f5b804c6b0131a404c59026dbc08b6d026dac05b69026d9c08b65026d8c05b61012d3c04b4b012d1c04b430269be1326d02699c09a6501293c04a470368fe0a23700e59c0396500e5540394b0125280394700e5180394300e4fc0393b00e4dc0393300e4ac039270261bc0a86d02619c0986501213c048470360fc1883705a09c0381f00e05c09b6a026d9804b5e012d6804b56012d4803b4e01295805a4e0168f80495a00e5580393d00e4e40393500e4c40a83d02a0d404c5b01315c05b5b016d5c04b4f012d2c04b47012d0c0aa5b02a95c04a4f01292c04a4701290c03a3f00e8dc03a3303255c0494f01251c0593f0164dc0a92f02a49c0385b00e15c0384f00e12c0484a00e11c0384600e10c0383f00e0ec0383700e0cc0382f00e0ac0382700e08c0381b00e05c04d6b01359c05c6b0171a805c6703319804c5f01317804c5b01315c04c5301314805b6b016da805b67026d9804b5f012d7804b5b012d6804b57012d5804b53012d4803b4f00ed3803b4d03299c04a5f01295c05a4f01691c05a3f0168f405a378448d40396b00e59c0395f00e56c0495a00e55c0395600e54c0394f00e5340394b00e51c0394500e50c0393f00e4f40393b00e4e40393700e4d40393300e4c40392b00e49c0c86701217c0485701613c058470160fc0583d0160e8058370160d80a8358400d01682700e07c038170235ac09d6a02359c08d660131ac04c6701317c04c5d01316c04c5901315c04c5501314c04c51022dac0cb6a022d9c08b6600ed7c03b5e00ed7404b4f012d3804b4b012d1c04b43012d080ca6702297c0da5d02295c08a5501293c04a4d01291c0fa450228fc08a3700e5ac0396700e57c0395d00e56c0395900e55c0395500e54c0395100e53c0394b00e51c0394300e4fc0393d00e4ec0393700e4d40393300e4ac0392703219c0885f02a174088570221540484f01211c0883f0220dc0e82700e07c038170335ac06d6700f1ac03c6700f17c10c5e00f1740cb6b032d9c10b5f01ad6c06b57036d4c03b4f00ed3403b4b00ed1c0fb4500ed0c0ca660129780396b00e59c0395b00e5640395700e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0c86704217c0685700e13c038470360fc1683700e07c038170335ac09d6a03359c09d660131ac04c6701316c04c59032dac0cb67042d7c08b5d036d6c05b59042d5c08b55036d4c05b51012d3c04b4b012d1c04b4303299803a5e0129380396b00e59c0395700e5540394b0125280394700e5180394300e4fc0393b00e4dc0393300e4940c86704217c0a85d04215c0a85501213c048470360fc1683700e07c038170231f009c780231d20b47000ed7003d7a8295d804d6e00f5b40cc7a0331d804c6e0131a804c6601318803c5e00f17403c5c00f16a0945904316003c5602315408c5400f14803c5100f14003b5d016d6408b5500ed440da4e0368f80496a00e5a40396600e5840395600e5540394d00e5240394500e5040385d05a1540b84d02e11404d6b01359c0ac6b0271a80ac6702719804c5f0131780cb6b032d9c04b5f012d6c04b57012d4c0ab4f022d340ab4b016d240ab47022d140ab43016d040ca6701297c04a5702a93c16a4d02a91c0aa450368fc16a3700e5ac0396700e56c0495a00e55c0395600e54c0394700e5140393f00e4ec0393700e4cc0392b00e49c0a8660121780384e00e05804d6b01359c03c6b00f1a803c6784919803c5f01317803c5d032dac0cb67012d7c04b5b012d5c04b5300ed3c03b4d00ed2e0f34900ed1e0e34500ed0c03b4103299c04a5f01297404a5783495403a4f00e93403a478309140da3f8208dc0396b00e59c0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392b00e49c0c86701217c0485700e13c0384d00e11e070450360fc7c03705a09c0381f00e05c03a7c01e9c01597c01a5e00f97401a5c00ce7e01b5f404d7901b5d404d710331a406c5a01b15a0537d032dd40cb650329f803a7d00e9f007a7900e9d40ca7201e9c407a7001297803a5d00e95404a520369380da4204e8e817a360325f81197d0565f00897a01a5e4069780225d80c9750225d00c97201a5c40697000e558039550165380894a022518059420464e8179360124b80492d02e1f40b87504e0b4178250460741481501e9a003a640225b006968056590069607d05300894401b5f404d7901b5d404d7180d1f40cc790331d40dc7103319406b5600e9f409a7a01e9e407a780269d803a7500e9d007a7101297803a5d00e95404a5266493813a420325f81197d0565f00997a01a5e4069780265d80c9750265d00c97201a5c40697000e558039557c85380f94a03e518119420124b80492d02e1f40b87502e1941382d0720941181d05205407a580229500395c0124901595c0335e80cd760135b806d6a01b59804d62036d780db4e7f49e817a760129b803a6d00e99404a6205e97803a5d00e97007a5900e9560125201e94407a500369380da427e05e81797600e5980396505e5781595d0565700895a01a56406958022558159550225520015201a544069500165380894a022518059420124b80492d02e1740b8550f40b4178250cc07417815 18 262143 7 127 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xde95bc072b3e387ac6d560a652489078e2ef09972272f4c869901300a6004a089010e6e9c8137086d04d419a8033086600ca097c61ad43014562802b 0x4c5e01b16806c5601314805b497f8569cd15600e5140a84d02a1163115c05f9e404d6e0435a810d6601358812b5e04ad3803a757f49a9cc26600e97407a5900e95407a5100e5d40496e7e05aa3b16601258a4015e8fc5763e15c0225680795901e560089568c0554089548f45480795101e5400594e022528089460165080b85d02e1543801d88005403e780231b006c6801b1900cc6001b16004c5001b5a403d680131a406c5f01b17806c5d01ad7c08b5d01ad6c05b5901ad5c06b5501ad4c05b51012d3c06b4b01ad2406b47012d0c0cb4101a97c0ca5d01a95c06a5501293c0ca4d01a91c06a4505e8fe3b23700e57c0395d00e53c0694b01a5240494301e5040393f01e4ec0393701e4cc0792b00e49c0685f02a1740685701a1540484f01a11c0b83f02e0dc0b82701e07c038170225522b1340279e404c6e0331a80cc6601318807c5e01f17412b4d8e4d1403a7501e9a80ca6601e96407a5100e914039750325b80796a0325980796201e5680795901e56012956016548079510165401294601e5140894401e4ea2e13602e1340b84501e0740b81501317806c5a01b15804c52016d2405a4e0168f80d95a0365580394d01e5240394501e5040392502a1340a84501717c05c5b01715c05c53016d7c04b5e016d6c05b5a016d5c06b56016d4c04b52016d3c05b4e016d340ca5f03695c05a4f01691c05a3f0168f405a378dc8d40395f01e56c0d95a00e55c0d95601e54c0594b01e5240394701650c0594100e4dc0393501e4ac0392702e17c0b85701613c058470160fc0583d0160dc0a83502e09c0781f00e05c0594c89c4d009e790135b80cd6a03359804d6201f17807c5d8d4d763035500e9d407a6a03299803a5d01e92407a4100e5d40c96e01e5a80c96601e5881295e01e5740595c04a5380794a01e5240794801e5080794101e5000793a8b44d80b85d02e1540781d02e05408c5f01317808c5b01b16808c5701b15808c5301314808b5f022d6c08b57022d4c07b4f01ed3807b4d03297c0fa5702293c0fa4d02291c08a450228fc08a3700e57c0795b00e55c0795300e53c0394d00e4fc0793b01e4e40793301e4c40792b00e49c0b85f02e15c0884f02a134088470221140883f0220dc0b82701e07c038178bc570089540164e23115c8bcd6005b50022d122b244016d7008b4804ad022725c0279e404c6e0331a80cc6601318812c5e8c916a3045604b14807b4e00e9d407a6a03299807a3900e5d40c96e01e5a80c96601e58a2e15e01e56a2d15601e5480793901e4e00b84d02e1140781d02e05405a308a4d6005b50022d122b2448949122945c02315005a4c016d7008b48890d022725c89493005c5c89115009a740229300792802e0900cc5f04316c10c5703314c0cb5f012d7810b5b01ad6810b5701ad580cb53012d4a2a34f016d3a2834b022d2a26347022d1a23343016d0807a3e00e57c0795b7f05680395772c5580795300e53c0794b00e51c0794301e4a40b85f02e15c0b84f02e11c0b83f02a0f40b83702a0d40781f00e05c0594c03e5200a9440165000a84402a570089580225501895002a1700cc5f04316c10c5703314c0cb5f042d5e2134f880d1c03a5f01e96c0ba5a00e95c1ca5601e94c03a4f01e92c03a4701e90c07a3b00e8dc0a95f0125780a95b01a5680a95701a5580a9530125480a94f0165380a94b0225280a9470225180a9430165080a93b0624e80a93702a4d80a84601e0b80781e 15 32767 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa910ceabe465f220288d0c2e31f83efb027a073d001da1cd9a76c4134a318540aa3155002a0114e0495a349c224a091f0c7e2332d8942a86e6615440a408049c01020001 0x26357a0235d804d6e0235b408d6c01b59808d6501b59004d620231b408c65984dea60376022d9808b65012d7804b5d012d7004b4e02297808a4e05e574089590225541095100e4f65f13900e4d60013103a1740885503a0f40e8350135ac06d670371ac08c6701317c08c5d01b15c06c5501314c06b6b01ada806b67026d9806b5701ad5806b55012d3c04b4e0425ac1096701257c0695b01a55c0495303653c0894b02251c0d94301a4fc0393d01a4ec0793901a4dc0393501a4cc0693104619c0485f01a15c0d84f02211c0683f01a0f40683702a0d41081f04205c06d6b0275a806d6701b59804c6b01b19c06c5f01b17806c5d022dac08b6701ad7c06b5e022d7404b4f01ad2c04b4301a9781096b04259c0695f00e5740695b01a5640695700e5540695301e5440494f01a52c0694701250c0893f0224ec089370224cc0e86701a17c0a85d01a15c0685501213c068470220fc0883703a07c0e81701b1e009c680335e808d760135b804d6d0135b004d6a01359808d6502359004c6d02319404b7a96cdd804b6e012db408b5e012d7406b5c016d3808a5e0229381595d0225640895505e5440393d05e4e4039350124c40e85d0221540483d03a0d405c65012d7806b5a01ad5804b520169380393d01e4e40393501e4c40a83d02a0d404d6e0375a808d6601358805c750171a808c66016dd404b6e016da80db66012d8808b5e016d765935c01697805a4e00e5740895900e554129510165340894500e4f41293900e4d40593103a174088550160f40e8350271e009c6801717405c55026da809b66012d7805a4e00e4f40793900e4d4079310161340884502a0f40a8350331a808c6601317806c560131480aa4d022916552410165380593e00e1340884900e1140b8410335e808d760135b806d6601358805c7a0231d804c6e0171b405c6501318805b7a95cdd808b66016d9408b5e016d765635c012d3804b4d01697805a4e00e5740895900e5541095100e4f41293900e4d40593103a17408855016134088450160f40583a0160d80e8359500d009c780271a004c5d01715409b6a026d9804b560169380393d01e4e40393501e4c40a83d02a0d40cd7a0235d804d6e0135a804d660131b404c6a01319805c65012dea52376012db804b6d022d7804b5d944d7005b4e012d3405a5e0169380395d022564039550425440393d04a4e4039350124c40e85d0221540483d03a0d40dd6b03759c08c6b02319c08c5f02316c08c5702314c05b6b016d9c05b5f016d6c05b57016d4c05a6b01699c05a5f01696c05a5701694c1296b04a59c0d95f03656c0d95703654c0894f02252c0894702250c0593f0164ec059370164cc0592f0164ac0592701648c0e86703617c0d85702213c088470160fc058370160bc0582703a07c0e8170275d007b589384e00393401f1e009c689355e808d760235b817d6a02359815d6200f1ea4c4760131b803c6a05f19803c6202317803c5d01f17005b4902297808a3e05e5a803966022568039590225600395600e5540395400e5440394600e5140893a00e4d80e85d0221540384d03a11407a4800e9100997400e53003c780271a004c6c00f1a006c6404b18006c5805f1424a57a0235d808d6e0435a808d6605f58808b5e022d3a0126a73c99803a5d02296807a5901e96008a5600e95408a5402292808a468f45ea491760125ba0016a9205980496200e5780395d00e5700394e0224b80892d02e1740885503a0740e8150435ac10d6704b1ac08c6702317c10c5b02315c10c5301e9ac03a6700e97c07a5b01e96803a5704295807a5300e93c07a4b01e92803a470229180796b01e5a8079670265980795f0125780795b01a5680795701a558079530125480394f00e5380792f01e4b80792d02e19c0b85f02e15c0b84f02211c0782f00e09c0781f01e0740781702a05414d6b05359c0ac6b0271a80ac670271980ac5f0131780ac5b01b1680ac5701b1580ac530131480eb6b022d9c08b5f03ad6c08b5703ad4c0b96b02e59c0b95f02e56c0b95702e54c0a94f00e5340a94b01e5240a94700e5140a94301e5040b93f0224ec0893702e4cc0a8560221180883602a07a7556b9b159e6946b9a11a808c6799119808c5f01317a5e45b97516808c5797115a5a45301314a5836b022d9c08b5f94cd6c08b57940d4e4f24e93c8fa3c16b85859e0815f7fc56dce1576fc54e4b14f00e5340894b4b85240894700e516471439185059d13f0224ec089375a04ccf306735017cc005703a13e4504d02211c4c04503a0fc088370f807c120170131bc04c6b01319c04c6301317c04c5b01315c04c53012dbc04b67012d7c04b57036d3c17b4700e9bc04a6b0129a803a6701299804a6300e97c03a5d01296c04a5a00e95c04a5600e95404a5300e93c07a4b00e91c07a4301e8ec03a370125bc0496d0125ac0496a01259c049660265940496300e57c0395d01256c0495a01255c0495600e5540395401254c0994f01e52c0994701e50c0793b0264dc0486f01219c0485f01215c0b84f02e11c0b83701e0bc0382701e07c098170165300de790131b810c6a04319804c6204ad5812b4600e9d417a6a04a99803a4d01e92403a4501e904039750125b81796a05e598049620165780895a022558059520165381294d0165300f94a01e5240794803e51a4214503e5100594201e5040594002e1340b8450e80762101501f17008954 17 131071 7 127 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f68881d7b346f6f63af58eb4c334bc14a854165410140c140813e883e803e413c873b4532643183304529da1fe81b5216d2111703b602840280024101c20007 0x5d6e0271bc06c6d0271ac04c6902719c06c6502718c04c61016d640cb4f016d2c0cb47016d0c0996f00e5b40996b01e5a40996700e5940996301e5840c94f03252c0c94703250c0593f03e4ec0f9370164cc0986f02a1b4098670261940c84f03211c0583f03e0dc1881f04a05c04c5b01b15c05b5b016d5c04b4f016d1c04b4302a96c0aa5701293c06a4b01a91c05a3f0168dc05a3302e16c0b85701213c0684b01a11c048430160fc0583b0160dc0583302a0bc0a82b02a09c0a8230135ac06d670171ac05c6701317c05c5d01715c05c5501314c05b6b016da805b67026d9805b5701ad5805b55016d3c05b4e016d3405a360425ac1096701257c0695b01a55c0495301653c0594b01651c059430164fc0393d0164ec079390164dc039350164cc0593104619c0485f01a15c0584f01611c0583f0160f40583a0160dc0583602a0d67d03404207c1081701b5ac09d6a01b59c06d660131ac06c6701717c05c5e01717405b6b036d9c04b5f012d7404b4f016d2c05b49012d0c05b410425ac1096701a57c0395d01a56c0695901a55c0395501a54c0795101253c0694b01a51c049430164fc0d93b0364dc0593304619c0685f02a1740685701a1540484f01a11c0583f0360dc1081f04205c0dd6b04359c05c6b03f19c0dc5f01716c0dc5701714c07a6b00e99c03a5f01e96c03a5701e94c03a4f01693803a4701690c05a4201e5ac0796a01e59c0996601e57c0495e01e56c0695a01e55c0695601e54c0495200e51c039460164bc0592e0164b40b86702e17c0b85701613c0b84701e0bc0382701e07c0781d01e05c0a8150375ac14d670171ac0ec6703717c05c5b03715c05c5302adac09b6a02ad9c09b6602ad7c04b5e02ad6c06b5a02ad5c06b5602ad4c04b5202e5ac0b96702e57c0b95b02e55c0b95301653c0b94b02e51c0594302a4fc0393d02a4ec0793902a4dc0393502a4cc0793102a1980a85e0161380583e02a0580dd6ba0159c05c6b03f19c0dc5f01716c0dc5701714c05b6b9fcda80fb679f8d980db5f012d7805b5b9f0d680db579ecd5805b53012d4a4f24693c8da4116b04a59c0d95f05e56c1295703654c0594f03e52c0f94701650c0593f00e4f40f93b9e84e40f93700e4d4059334ac4c4f706703617cc505701613c0f8470160fc5303d03e0de790350fc07c12817012d7008c5c02b16008c540631400a84c0139d404d750131b804c6a01319804c6201317804c5d01317004c5a9dd16411c5801315808c5502315004c5201314404c50012d7405b59022d5404b510369380da3e05e5e40395d05e564039550125440394d042524039450425040485d9d81541484d0521166267c022df006b5c012d7805b4e00e4f40793900e4d40793102a0f40a83501690003a5c01e9427015c01e5600895401e5426f1340231f018c780231d00ac7002a13004e7e0135a67447e0231f408c7c01b1ea6147901b1e006c760231d406c749cd1ca724719c51c004c5e01b16806c5601314808b7d016de408b75016dc40da4e0368f80397d7e05e4039759b85c40394d042524039450425066d07d3041d41484d05211404c6c01b1600cc5093897007a5000e5500894404a4d008d750235d008d6e98d5a808d6603358808c75022dd404b6e984daa6b366012d8808a5e02293a4d15d022564089559285440393d9a84e4039358f44c40e85d0221540e83d03a0d408c6502317c0cc5b02315c0cc53022d9409b5f012d7809b5b01ad6809b5701ad5809b53012d480c95f03256c0c95703254da014f02252c089475a450c0993f00e4f40993b01e4e40993700e4d40993301e4c40c85f03215c0e84f02211c0983f0260f40983702a0d41881f06205c06b4f01ad2c06b4701ad0c0694f01a52c0694701a50c0893f0224ec089370224cc0684f01a11c0883f0220dc0e81f03a05c08b4f022d2c08b47022d0c0794f01e52c0794701e50c0793f01e4ec0793701e4cc0b84f02e11c0883f0220dc0781f01e05c0ab5f02ad6c0ab5702ad4c08a5f02295c08a530228fc08a3b0228dc08a3302a17c0a85b02a15c0a85302e0fc0b83b02e0dc0b8330220bc0882b02209c088230235b808c6f0231b806c6d99d1b008c6b0131a408c6701b19408c6302318804c6101318008b6f022db808b6d022d3c08b4b022d1c08b430229b80896f0225b80396d00e5b00896b01e5a40896700e59408963022588079619985800c94f03252c0c94703250c0893f0224ec089370224cc0886f0221b80a86d9941b0088670221940886203213c0c8470220fc0883703a07c0e8170271d004b6c01ad9004b48988d7004c780271a017a5c01e9400d95c01e5600395401254012934 16 65535 6 63 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x815c3dfadd46edfe96da935b49a4a4cc975f9b2f22961deacd050f625da9156689c33f569c4d8df8a695a2ed7946c0886c37b21b228b884475415b80aa0850141648002c 0x135ac04d670331ac0cc6701317c04c5b01315c04c5301e9ac07a6a00e99c0ca6600e97c04a5e00e97403a5700e95404a5301294803a4f03693807a4b00e91c07a4301e9080796b01e5a8079670265980395700e5580395501e53c0594e01e52c0794a01e51c0894601e50c059420124bc0492e0124b40b86701217c0485702e13c0b84701e0bc0782d00e09c0b82501e07c0781d01e05c0a8150135ac04d6702b1ac09c6a02b19c09c66032dac0cb67012d7c04b5b012d5c04b5302ad3c08b4d02ad2c05b4902ad1c08b4502ad0c05b4102e5ac0b96701257c0495b01255c0495302a53c0394d02a52c0794902a51c0394502a50c0794102e4fc0b93b02e4dc0b93302a1980485e0121380a83e02a05804d6b01359c04c6b0131a804c67a8d1980cb6b032d9c04b5f012d7404b5b012d5ea2355012d4c04b4f012d3404b4ba80d2404b47a7cd1404b43012d0404a560129180c96b03259c0495f0125740495b01255dd515501254c0494f00e5340494ba785240494700e514049430125040d93f05e4ec159370364cc0c86701217c0485701213c0484d01211e9d0450360fc8d03708207c1581701b59406c65012d7c06b5b01ad5c04b53026d3c08b4d026d2c05b49026d1c08b45026d0c05b410265a40495f01a56c0695701254c0994f00e5340994b01e5240994700e5140994301e5041993f0424ec199370424cc0485f01a15c0984f0261340984702a1141883f0620dc1081f06205c06b5f012d6c06b57012d4c0895f02256c0895702254c0493f01a4ec069370124cc0885f02215c0483f01a0dc0e81f03a05c04b4f016d2c05b47012d0c0494f01a52c0694701250c0593f0164ec059370164cc0484f01a11c0583f0160dc1081f04205c04b4f01ad2c06b47012d0c0494f01a52c0694701250c0793f01e4ec0793701e4cc0484f01a11c0b83f02e0dc0781f01e05c06b5f01ad5c04b5302a97c0aa5b02a95c0aa530128fc06a3b01a8dc04a3302a17c0a85b02a15c0a8530120fc0683b01a0dc0483302e0bc0b82b02e09c0b82301b5b806c6f01b1b806c6d01adbc06b6e022db69a36c01adac05b6901ad9c06b6501ad8c06b62016d8699360012d3c06b4b01ad1c04b4301a9b80696f01a5b80396d00e5b00696b01a5a40696700e5940696301a58807961a605800494f01a52c0694701250c1093f0424ec109370424cc0686f01a1b80a86da5c1b00686701a1940686201213c068470620fc1883704207c1081701317806b5a01ad5806b4500e5340794900e5140794102a1340a8450331d408c6d0171a408c650171840cc5d01b16806c5603715411c54032dd411b6e032db69536c01ada805b69016da006b66032d9406b64032d8805b61016d8004b5e032d7404b5c01ad6806b56032d5406b54012d4804a6e0129780396d0465a40396504e5840c95d0465540393d0424e4039350324c41486d0461940c83d0720d404c5e022d7406b5a01ad5808b5503ed5005b490329900c95d0465540394d01e5240394501e5040a84d02a1140ce7e0335f806d7d01b5f008d7a0335e408d780235d806d7501b5d00cd720475c69357001b1f404c7901b1d404c71032da408b5d016d6408b55016d4408b4d01ad2806b46022d140fb4403299004a5e0129380397d0325e4039750425c40395d0465640395504e5440c94d0465141b87d0321d41485d04615411e7a01b9d80cc7a0331d806c6e0371b405c6c01317806b6a01ada406b6801ad9806b6501ad900db6101ad6806b5601ad5406b5401ad1806b450469d804a6e0129781096d01a5a4069650425841095d01a5540394d0425240394503e5040f9390424c41b86d01a1940f84d06e1141b83d03e0d404d6b01b59c08c6b0231a808c6702719804c5f01317808b6b022d9c06b5b01ad6806b5701ad5804b5301ad1c06b4601ad141096b05e59c0495f01a56c0695701254c0894f00e5340894b01e5240894700e5140894301e5040893f0224ec089390224dc089330424c40e86701217c0685702213c0884d02211c0a8450220fc0e83d0220dc0883503a07c0e817022db01ca3c02a1b011e7a01b9d80dc6d01b1a805c690171a006c6601b19406c6403717406c5a01b15806c5501b1500cb7a032dd806b6e036db408b6c012d780db5d012d7006b4e01ad3411a760129b804a5e0425b40696901a59410961036574069550425240d94100e4f41093900e4d40d931a181b4068650361348a0450360f68f0350135ac06d670171ac05c6701317c05c5d01716c05c5a01715c06c5601715405b6b016da805b67026d9804b5f012d7805b5d016d3c05b4e016d341096b04a59c0495f01a56c0695701254c0594f01652c1094901651c059430165040593f00e4f40593b01e4e40593700e4d4059330164c4fe06701217c0685701613c0584d01611c890450160fc0583d0160dc0a83504207c1281701b1540ca660129780393d00e4d40cc5b01b15c03b5b00ed5c03b4f00ed2c03b4700ed0c0ca5b02295c06a4b01a91c0da4300e8fc03a3b00e8dc03a330325580494e03215c1684f01a11c0383f00e0dc0d82f02209c0cd6b01b59c04c6b01319c04c5fa3117804c5d032dac08b6701ad6c05b5901ad5c0db53016d4404b47012d1806b4503299804a5e0325ac0c96704257c0695b01a55c1095301253c0394d01252c0494a01251c0494600e5168b14401250c0d93f0224ec089370364cc0c86706e17c0685701213c048470360fc0883704207c1581701b5ac06d6701b1ac06c6701b17c05c5e036dac11b6a022d9c0fb66012d7c04b5e012d7406b4f01ad3806b4b016d2406b4301ad0805b4104699806a5e0129381096b04259c0695f00e5740695b01a55c0395501a54c0694f01a52c0694701a50c0d93f0224ec089370364cc1186701a17c0685701a13c068470360fc0883704207c108170131ac04c6903316406b6f032db804b6b012da404b63032d8804b610329bc09a6b02699c0ca6303295411a4f01a92c06a4704690c04a3f0328f406a3b01a8dc11a350128cc0c96f0265ac0996703258c1094f01a52c0694704250c0493f0324f40693b01a4dc119350124cc1992f0424ac1992704248c0c86f02619c0c85504613c068470120fc068370720bc1c82704207c198170135ac06d6704f1ac13c6701317c06c5b01b15c04c5301e9ac03a6700e97c03a5d01a96c06a5a00e95c06a5600e95403a4f01e92c03a4701e90c0796b01e5a8079670265980395f00e5780395d01e53c0594e01e52c0794a01e51c0894601e50c0594201a4bc0692e01a4b40b86701217c0685702e13c0b84701e0bc0382701e07c0781d01e05c0a8150171a00fc64022db08804402a0d011e7a01b9d80cd7a0335d81bb6d01ada406b65a18d840fb5d036d640fb55036d441bb4d01ad1411a760129b804a4e0425b40696901a5940b96100e5741095900e554109510425340694501a1980686401a1580684621c0d81081e02b5ac09d6a02b59c09d660131ac06c67052dac14b6702ad7c08b5d02ad6c05b5902ad5c08b5502ad4c05b51012d3c06b4b01ad1c04b4302e5ac0b96702a57c0395d02a56c0795902a55c0395502a54c0795101253c0694b01a51c0494302e4fc0b93b02e4dc0b93301a1580684602a0d80a81e0475ae9b56a01b59e965660131ac06c67a50dae92367a44d7e9035d01ad6e7c35901ad5e5c355a38d4e8d351012d3e8a34d01ad2c06b47a24d1404b43a2099804a5e0129381096b06659c1095f00e5740695b4c45640695700e55410953a1c5440494f8345340694b01a51dd414501250da113f0424ed771370424ccfd067a1417e8405d01a15c5405501213c068472b40fc8603704207c140170179f00ab7c016de00fb74016dc00a8340139f804d690231f405c790231d405c71a08df80db7d03edf006b7a016de405b7801add80db7501add00db72016dc405b70012d7806b5a01ad5804b520369180da3600e5f41797900e5d41797100e4f41093900e4d40d931a041f4c60750360f41483501719405c5f01716c05c5701714c05b65016d7c04b5e016d6c05b5a016d5c06b56016d4c04b52016d3c05b4e016d3405a3603257c0c95b03255c0c95301653c0594b01651c059430164fc0393d0164ec079390164dc039350164cc0593103217c0c85701613c058470160fc0583d0160dc0a83504a07c12817 17 131071 6 63 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xe67edbabd226c76bc644c211b7e9b217a66f993594d1901382f577ad75887580758073886969674865096500634759294d6f436837312ce921ad1a1e0c770031 0x4d6b01359c05c6b03319c04c5f01317404c5b01316804c5701315aca455012dac04b6a012d9ec8366012d7c04b5e012d7404b4fb18d3804b4d03299c04a5f01295c05a4f94091c04a3f0128f404a37b048d40c96b03259c0495f01256c0495701254c0594f04a52c1294701650c0493f00e4f40493bb004e40493700e4d4049330124c53912b04a49c0c86701217c0485701613c910470120fc0483d0120debf03516009c2081f04a05c06c5701b15806c5501ad7c06b5d01ad6c05b5901ad5c08b5501ad4c05b51012d3c06b4b01ad2406b47012d0c0cb4101a57c0395d01a56c0795901a55c0395501a54c0695101253c0694b01a51c049430424fc1093b0424dc1093301a17c0685d01a15c0a85501213c068470720fc1c83704207c108170275f80fd7d0175f00cc7d0271e409c750331c40cc5d0131640cc5501314409b7a026de409b78026dd808b75022dd00fb71022d9409b64026d5809b55032d380cb4203291ab017d0265e409975aac5c40395d04e5640395503e5441887d0261d40986503e1741485502317c06c5d02316c04c5902315c06c5502314c04c51022d5c08b56022d5408b4f022d3808b4b022d1c08b43032d080895f00e5740895b01e5640895700e5540895301e5440c94f80c52ddf14703250c0893f0224ec089370224cc0885f0221740885702a1540c84f03a11c0883f0220dc0e81f03a05c05c780271d009c6403e9f00cc6d0271a409c650331840fb6d016da409b65026d540aa6d02699414a610269540c94604a1b4098690261940b8610335f409d790275d40cd7103f1f409c7a0171e405c780271d809c750271d009c650271900cc5e03314809b7e03edf408b7c012d780cb5a032d5804b52026d3809b4d0329581297d0265e409975aa85c40393d04e4e40393504e4c41887d0261d4098650520f41883aae80d814835ae40d005b4f016d2c05b47016d0c0aa4f02a92c0aa4702a90c05a3f0168dc05a3302e13c0b84b02e11c0b8430160fc0583b0160dc0583302a0bc0a82b02a09c0a82301719405c5f03317805c5b01715c05c5301714805b5f012d7805b5b016d6805b5701ad5805b53012d4805b4f016d3805b4d03257c0d95b03655c0c95301653c0594b01651c059430164fc0393d0164ec079390164dc039350164cc0593103217c0d85701613c058470160fc0583d0160e8058370160d80a835adc0d01281f04a05c09d6f0175b809c6f0231ac08c6702718c09c5f02716c09c5702714c08b5f026d7809b5b016d6409b53026d4805b51022d3c0cb4b032d2808b47032d180cb430269b80ca460265bc0896b02259c0996302657c0995b02655c0995303253c0c94b03251c0c94303e4fc0893b0224dc0f9330261bc1886d02219c0986502617c0985703213c0c84703a0fc0883706207c1881701b17404c5901b15404c51022d7404b59022d5404b51012d3804b4201a9180395d01e5640395501e5440a85d02a15406c6d0131a406c6501318408b6d016da408b65016d840cb5502a9b40ca6902a99414a6102a9540694600e1b40b86900e1940b8610335f806d7d01b5f004d7901b5d40cd720135c404d700231f405c790231d405c710331940cc640131780cc5d03f15404c52032df811b7dad0df009b7a016de405b78026dd80cb75026dd00cb72016dc405b70032d9409b64032d580fb55012d3804b4d01a9580397d0325e4039750425c40393d04e4e4039350464c41c87d0321d40c8650460f41183a0460d814835acc0d00cd7e01b5f406d7c0275e80cd790275e009d7601b5d406d740335c80dd710375c006c7d0131e406c750131c40fc5e03317408b7d016de408b75016dc408b65032d9004b5e012d7404b4e03ed2404b42032d0406a460469100397d0325e4039750425c40395d03e5640395504e5441b87d0321d40c8650521740f85500f5f007d7804f5d003d70abcde008b7404e56003954abd1f005c7004edf005b78022dd005b70026d92ae2340279f803e7d01f9f00cc7d0271e409c750331c403c6d0131a40cc6500f186b037d026de409b7504adc403b6dab4da40fb6500ed8409b550329180997a00e5e40997800e5d80397500e5d00397100e5980396500e5380c94200e4f96d13205a1f40987500e1b4148650261541681d00e05407a6800e9900396c0165a01696401e582a914c02251007a4800e9100595c03e5500394c01e5200f9440165000b844aa51f005c7005adf005b78022dd003b70026d900cd7d0275e409d750335c6ab47d0271e409c75aa91c409c65032d5803a7d0269e807a7901e9e009a7600e9d409a740329780ca5269493813a4200e5f80397d00e5f00495e0325680c95601254aa814e03e5280f94604e5080992e0264b40b87d0261d40986504e0b41882504e0741481503317c10c5b04315c0cc5300e97c0ca5e01e96c03a5701e94c07a5200e93da424e01e92c03a4701e90c07a4201e57c0495e01e56c0695a01e55c0695601e54c0495201e53c0594e01e52c0794a01e51c0894601e50c0594201e4bc0792e01e4b40b85f02e15c0b84f02e11c0782f01e0b40382702e0940781f01e0740781702a0540ac6f01b1b40ac6b0131a40ac6701b1940ac630131840ab6f022db40ab6b016da40ab67022d940ab63016d840cb4f072d2c1bb47032d0c0a96f00e5b40a96b01e5a40a96700e5940a96301e5840b94f02e52c0b94702e50c0b93f02e4ec0b93702e4cc0986602a1380a83e02a0580cc6faf51b409c6b0131a409c67a591940cc63013186bc36faecdb409b6b9fcda409b67990d96b8363ad8d86b5355032d3eb234bac4d1c0cb43a2091aac16f00e5b40996b4cc5a40996700e596a7163a985840c94f80852dda14703250da313f64c4ed791375a84cc1886fa941b4098671581950105503213c1c8472b80fc8f03710007c160170135b804c59026dbc08b6d026dac05b69026d9c08b65026d8c05b61012d3c04b4b012d1c04b430129180996f00e5b40996b01e5a40996700e5940996301e5840494f01252c0494701250c0d93f05e4ec159370364cc0986f02a1b4098670261940484f01211c0d83f0620dc1881f05605c0cd6b01b59c04c6b01319c04c5f03717804c5d032dac0cb6a022d9c0cb66012d7c04b5e012d7404b4f012d2c05b49012d0c04b410129180c96b03259c0d95f00e5740695b01a55c0395503654c0494f01252c0494701250c0d93f0224ec089370364cc0c86703617c0685701213c048470360fc0883704207c1581701316c04c57016d6c05b57012d3c04b47012d0c0aa5b02a95c04a4f01292c04a4701290c04a3f0128dc04a3302e16c0b85701213c0484b01211c048430160fc0583b0160dc0583302a0bc0a82b02a09c0a8230135ac04d670171ac05c6a01719c0cc6601317c04c5e01317404c5701715404c5301314805b6b016da805b67026d9804b57012d5805b55012d3c04b4e012d340c96b03259c0495f01256c0495701254c0594f01652c0594701650c0593f00e4f40593b01e4e40593700e4d4059330164c40c86701217c0485701613c058470160fc0583d0160e8058370160d80a835a840d01281f04a05c08d6b0275a808d6702359804c6b01319c04c5f01317408b6b032da808b67022d9804b5f012d7804b5d012d3c04b4e012d2c04b43012d080c96b03259c0895f00e5740895b01e5640895700e5540895301e5440494f01252c0494701250c0893f0224ec089370224cc0c86702217c0a85d02215c0885501213c048470220fc0883703a07c0e817 16 65535 6 63 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x948024b0e8a90a248b828d600937e43de5a77110dac30652bd7f2b5a0b94e344d8c12c1442910f23034508c0a129ccca20a220d0810e17f0c5d8416a185903160083e34065280032 0x1717405c55032da80cb6601ad5804b4e01a5580594e0164fade12e00e0f40b83900e0d40b8310135ac06d670171ac05c6a01719c11c6601317c04c5e01717405c5701715404c5301314811b6b046d9c04b5f01ad6c06b57012d3c05b47016d0c05a6b0169a805a6704699805a5701a95805a5501293c04a4e0129341196701257c0695701653c05947b804fedf1370164bc0592d01649edd1250421ac1086701217c0685b01a15c0485301613c0584b01611c058430420fc1083b0420dc108330160bc0582d0160ac0b82901609c1082501608c0582104206c10817026da809b6601ad5805b4e02a8d80393d01e4e40393501e4c40a86602a11804d6b01b59c05c6b03b19c04c5f01b15c04c5302adac09b6a02ad9c09b6601ad5c06b56012d3c04b4e05299c04a5f01a95c05a4f03a91c0aa3fb6c8f40aa3702a8d40b96b02e59c0495f01a56c0695701254c0594f02e52c0b94701650c0a93f00e4f40a93b01e4e40a93700e4d40a93301e4c40b92b02e49c0a866012178068560161380a8460160f80a82602a0780a8160175b804c6901b19404c61016d6406b4602a9b408a6505298405a3103e5b4089650325540386d0221a40386502e1840583d0220d414b6a02ad980ab460329a80ca6601a96806a5601693805a4202a4d80a92600e0b40b82900e0940b82101316c06c57016d6ed9357012d3c05b4b01ad1c04b4305296c0aa5701293c06a4b01a91c04a3f02a8dc05a33acc55c0494f01a51c0593f9504ded812f02a49c0b85b04a15c0484f01a12c0684701210c0583f02e0ec128370160cc0b82f02a0ac0a82702e08c0b81b04a05c04d6b01b59c05c6bbe51aaf7467bd919804c5f01317af545d01b15ed145501314c04c52016daef136a046d9ef036601ad5eef356b44d5404b4f012d3804b4dac899c04a5f01a95c05a4f94c91c05a3f9f08f6ed237ba08d41096b04a59c0495f01a56c0695701254c0594f04252c1294701650c0593f00e4f41093bb9c4e41093700e4d4059335704c41092b04a49d0f06701217c0685701613c930470160fcb003db940eae1037b700dada035b5c0d05b02704207c1281701b59406c6501b16c05c5a022d9404b5f01ad6c04b53012d3c04b4d01297c06a5702693c09a4d02691c11a450368fc08a370265a40495f01a56c0695701254c0994f00e5340994b01e5240994700e5140994301e5040d93f0224ec089370364cc1092b05e49c0485f01a15c0984f0261340984702a1140d83f0220dc1882704207c1781701b5b806c6f01b1b806c6d01adbc06b6e022db404b4f01ad2c04b4301a9bc0fa6d01a99c06a6501293c06a470228fc08a3701a5bc0396d01a5ac0696901a59c0396501a58c0796101253c0694b01a51c049430224fc0893b0224dc0893303e4ac0f92701a1bc0a86d01a19c0686501213c068470220fc0883703a09c0e81f03a05c05c5f01717805c5d022d940cb5f036d780cb5d012d3c04b4e016d2c04b43012d080da5f01a95c04a4f03293406a4704691405a3f0328dc0d95f01a56c0695703654c0494f01a52c0694701250c0593f0324ec0c9370164cc1092b04a49c0d85f01a15c0484f01a11c0583f0320dc1b82704207c128170235b804c6b0131a408c5901adbc08b6e012dac04b69012d8c08b62012d8406b4f022d380cb4d0229bc08a6703295408a4f01a91c04a3f0328f406a3703e8d40896f0225ac0896702258c0894f01a52c0694702250c0493f01a4ec069370124cc0f92b03e49c0886f02219c0884f01a11c0483f01a0dc0e82703a07c0e81701b5ac06d670171ac05c6a01719c08c6601317c04c5e01317405b6b016d9c04b5f012d3c04b4e012d340fa6701a97c06a5701693c05a470168fc05a3d0168dc0fa350425ac1096701a57c0695b01a55c0695301653c0594b01651c059430164fc0593b0164dc0593303e4ac0f92703a19c0685f01a15c0584f01611c0583f0160e8058370160d80e82703a07c0e8170375ac09d6a03759c09d660131ac06c6701b17c05c5d036dac08b67012d7c04b5d012d3c06b4b012d0c06a5601a91808a360425ac1796703657c0395d03656c0795903655c0395503654c0795101253c0694b01a51c049430364fc0893b0224dc0d9330424a41b86703617c0a85d03615c0a85501213c068470360fc0883704207c17817026da809b6600ed7806b5a01ad5803b5200ed3808b4a022d1803b4204e99807a3e01a5680695601e5280894601a4e40792902a0f40a8350135ac06d670371ac08c6701317c06c5b01b15c04c5304ed9c04b5f01ad5c0db4f022d1c07a6b00e99c03a5f01a96c06a5a00e95c06a5601294c03a4f01e92c07a4a00e91c08a4601e90c07a3b00e8dc0796b01e5a8079670265980395f00e5780695b0165680695701a5580495300e5480394f00e5380494b012528079470125180794300e5080793b01e4e807937b3c4d80692f01a4b80692d02e19c0485f01a15c0b84f02211c0b83701e0bc0382701e07c0781d01e05c0a81502b5ac09d6a02b59c09d660131ac06c6701b17c05c5d036dac08b67012d7c04b5d012d3c06b4b012d0c14a6702a97c0aa5d02a95c0ea5501293c06a470368fc08a3702e5ac0b96702a57c0395d02a56c0795902a55c0395502a54c0795101253c0694b01a51c0494302e4fc0893b0224dc0b93302e4ac0b92701a158068460220d80a81e0375aed556a01b59ed45660131ac06c6701b17ed145eb191740db6bb4cda808b67b48d9804b5f012d7804b5d012d3c04b4e01ad2ed1349012d0c04b42b28d06b126703697ed025d01a95e5c25501293ea224d01a91e892450368fc08a370425ac1796703657c0395d01a56d8e15901a55c0395503654ece15101253c0694b01a51c049430364fc0893b0224dc0d9330424ac1792743819c0d85fb341740685725c1540484f01a11c0d83f0220dc1b82704207c1781703316c0cc57016d6c05b57012d3c04b4b012d1c04b4303295c0da4f03691c05a3f0168dc0c95b03255c0d94f03652c0d94703650c0593f0164ec059370164cc0f92b03e49c0c85703613c0d8470160fc0583703a09c0e81f03a05c08d6b01b59c05c6b01719c04c5f01317804c5d012dac04b67012d7c08b5e012d76cb35c012d3c05b4e012d340ca6702297c06a5701693c05a470128fc04a3d0128dc0fa350325ac0c96702257c0695b01a55c0895301653c0594b01651c059430124fc0493b0124dc0493303e4ac0f92703219c0885f01a15c0584f01611c0483f0120dc0e82703a07c0e8170131a405b690269980396d01e5a40396501e5840a86d02a194098550135b804c6b0131a404c59016dac05b69016d6404b4f012d2c04b4a012d1c04b460269bec926d02699c09a6502695404a4f01291c05a3f9488dc0996f00e5b40996b01e5a40996700e5940996301e5840995501253c0494b01251c049430164fc1293b04a4dc059330664ac129270261bc0a86d02619c098650261540484f01211c0583f0620dc1882706207c1281701317405c55026da809b66012d5804a5601693805a3e00e4f40793900e4d40793102a0f40a8350135ac04d670171ac05c6a01719c0cc6601317c04c5e01317404c5701715404c5301314805b6b016da805b67026d9804b57012d5805b55012d3c04b4e012d340ca6701297c04a5701693c05a470168fc05a3d0168dec72350325ac0c96701257c0495b01255c0495301653c0594b01651c059430164fc0393d0164ec079390164dc039350164cc059310424ac1092703219c0485f01215c0584f01611c0583f0160f40583a0160dc0583602a0d46703406e09c1081f04205c12a4c01e9000394404a4d007a4804a91012a340125b00394c0124d004a3c02a1105a0240729300a83c0135ac04d670171ac0cc6701317c04c5d01316c04c5703f1540cb6b026da80cb67026d9804b5f012d7805b4f016d380ca6601297805a4e0128f80c96b03259c0495f01256c0495701254c0594f03e52c0f94701650c1293f00e4f6c513b01e4e41293700e4d6c413301e4c41292503219c0485f01215c0584f03e11ec303f02a0f6c203702a0d45902508207c128170135ac04d670171ac0cc6701317c04c5b01315c04c53032d9c04b5f012d5c05b4f04ad1c07a6b01e9a803a6703299803a5f01297804a5b00e95c04a5301294803a4f01693807a4b00e91c05a4301690807a3b01e8e803a3704a8d80796b01e5a8079670265980495f0125780495b00e5680395700e558049530125480594f0165380794b00e5280394700e518059430165080793b01e4e80793704a4d80492f0124b80492d02e19c0485f01215c0584f02e11c0b83701e0bc0782d00e09c0b82501e07c0781d01e05c0a8150135ac04d670171ac0cc6701317c04c5b01315c0ab6b026da80ab67026d9804b5f012d7805b4f016d380ca6701297c04a5701693c0ea4702a8fc1ca3d02a8dc0aa3502e5ac0b96701257c0495b01255c0495301653c0b94b02e51c0594302a4fc0393d02a4ec0793902a4dc0393502a4cc0793102e4ac0b92702a1980485e0161380483e02a0980a816 18 262143 7 127 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e76c4873f4787b0b2e253cb6901d30af8d563fcddf316ed986f8eb10d957628ac245009dc98ed0274843a009cc08b56237c61886858d82b0215800a410049c01020001 0x4d6b01359c0cc6b02319c04c5f01316c04c5701314c0cb67012d7c04b57036d3c08b4701e9ac07a6a00e99c0ca6600e97c04a5e01296c04a5a00e95c04a5601294c04a5200e93c0da4e01e92c07a4a00e91c08a4601e90c07a4201e8ec07a3a00e8dc15a3601e5ac0796a01e59c0996601257c0495e01256c0395a00e55c0395601254c0495200e53c0394e01e52c0694a01e51c0894601e50c0394201e4ec0793a01e4dc159360124bc0492e0124b40b86701217c0485702e13c0884702e0dc0782f01e0b40382702e0940781f01e0740781702a05404c5b01315c0cb5b022d5c04b4f012d2c04b47012d0c0ca5701293c04a470368fc08a3701e56c0c95701253c0494b01251c049430364fc0793b0224dc0793301e4ac1592702e15c0484f01211c0b83f0220dc0b82701e07c0b81701316c04c5700ed6c03b5700ed3c03b4b00ed1c03b4303296c08a5701293c04a4b01291c04a4300e8fc03a3b00e8dc03a3303255c0494f01253404947a2c5140393f00e4dc0d92f02249c0c85701213c0484700e0fc038370360bc0882705a05c04d6b01359c0ac6b0271a80ac6702719804c5f0131780cb6b022d9c04b5b012d5c04b53022d1c06b4503299c04a5f01295c0aa4f03a9340aa4702a9140da3f0228dc0b96b02e59c0495f01256c0495701254c0a94f00e5340a94b01e5240a94700e5140a94301e5040b93f0224ec0893702e4cc0b92b02e49c0a8660121780484e0220d804d6b01359c04c6b0131a804c67c0119804c5f01317804c5d032dac08b67012d6c04b5abd4d6404b57012d5804b53012d4404b47012d1aef34503299c04a5f01297404a57a2895404a4f01293404a47bfc9140da3f0228dc0c96b03259c0495f01256c0495701254c0494f00e5340494b01252afe149bf45200494701251803945bf0510049430125040d93f0224ec089370364cd3a12b05649c0c86701217c0485701213c0484d01211efb0450360fc0883706e09c2081f05605c05c6501715c0cc5601715405b65012d7c04b5e016d7405b57016d5404b53012d4804b4b012d2804a5f01a95c05a4f01691c05a3f0168dc0495f01a56c0695701254c0594f01652c0594701650c0593f0164ec059370164cc1092b04a49c0485f01a15c0584f016128058470161180583f0160dc1c82704207c1281701316405b69016d3406b46016d140ca6503e9740fa5500e5740795900e5540795102a1740a8550179f804d7901b5d404d710171a405c6801317805c5d01b15805c5502315004c52022df805b7dbe0df008b56016d5404b4e012d340fa7d0229d40ca6501693408a450168f40fa3500e5f40897900e5d410971016534089490225140594100e4f41293900e4d40593103a1f408875016134088450160f40583a0160d80e835b640d005d6e0131ac04c6901b19c04c630131840cb6f032db811b6d01ad1c08b46022d140ca6f02299c0ca5501293c06a470168fc11a370325bc0896b02259c0c96301253c0694b01a51c049430164fc1093b0424dc059330424ac129270321bc0886701213c068470160fc1183a0460dc1183606e09c1081f04a05c04d6b01359c05c6b01719c04c5701315805c55016dac05b67012d5c04b56016d56cb354012d3c04b4e012d340ca6701297c04a5701693c05a470168fc05a3d0168dc0fa350325ac0c96701257c0495b012568049570125580495301653c0594b01651c059430164fc0593b0164dc0593303e4ac0f92703219c0485f01215c0584f01611c0583f0160e8058370160d80e82703a07c0e81701ad5805b4e01a95805a4e0168f80393d01e4e40393501e4c40a83d02a0d404b4f016d1c04b4301293c06a470168fc05a3701253c0694b01a51c049430164fc0593b0164dc0593301e4ac0792701213c068470160fc0583702e09c0781f01e05c04b4f016d1c04b4301293c06a4b01a91c05a3f0168dc05a3301253c069470164fc0593702a4bc0a92701213c0684b01a11c048430160fc0583b0160dc0583302a0bc0a82b02a09c0a82302e06c0b81701317c05c5701314c05b65016d5c06b56016d5405b4f016d3805b4d01297c06a5701693c05a470168fc05a3d0168def423501257c0695b01a55c0495301653c0594b01651c059430164fc0393d0164ec0593a01e4e6f31380164dc0593600e4d4039340164cc059310424ac1092701217c0685701613c058470160fc0583d0160e8058370160d80a835bc80d01882704207c108170175b806c6701b19406c55012dac04b69016d6404b4f01ad1c04b430269bc11a6d02699c09a6502695404a4f01a91c05a3f95c8dc0996f00e5b40996b01e5a40996700e5940996301e5840995901253c0694b01a51c049430164fc1093b04a4dc059330424ac129270261bc0a86d02619c0986501213c068470160fc1883706209c1081f04a05c06d6b0275a806d6701b59804c6b01319c04c5f01717804c5d016dac0cb6a022d9c08b66012d7c04b5e012d7404b4f012d3804b4b016d2404b43012d0804b4103299c06a5f03697406a5701a95404a4f01293404a4701a91405a3f0228dc0c96b03259c0695f00e5740695b01a5640695700e5540695301e5440494f01252c0494701250c0593f0224ec089370164cc0f92b03e49c0c86701a17c0a85d01a15c0685501213c048470160fc0883703a09c0e81f03a05c0a8340175e811d760135b805d6d01759404d620331e80cc7601b19804c5e016de811b7601ad9805b6503ed9004b5e012d7406a6601697805a4e0168f805a3c00e5341094900e514109410164f4109390424d405931bb81345d0450160f40583ab980e005836b880d6dd0340271d006d7c0135c009b680469f00a844b8c9300a83c0135ac06d670171ac0fc6701317c0fc5d01b15c0fc5501314eec36b026daaeb367026d9806b5701ad5804b4f012d3806a5601693805a3e0425ac1296701257c0695b01a55c0495301653c0f94b03e51c0594304a4fc0393d0424ec0793904a4dc039350424cc0793144019c0485f01a15c0584f03e11eea03f02a0f6e903702a0d41081f04a05c04d6b01b59c05c6b04b19c04c5f01716c06c5701314c13b67012d7c06b57016d3c12b4701e9ac03a6700e97c06a5b01a96803a5701a95804a5300e93c05a4e01e92c03a4701690c05a4201e8ec07a3a00e8dc12a3601e5ac0796a01e59c0996600e57c0395e01a56c0695a01a55c0695601254c0395201653c0494e01e52c0394a00e51c0394601250c0494201e4ec0793a01e4dc129360164bc0592e0164b40b86701217c0685701613c0b84702e0dc0782f00e09c0781f01e0740781702a05405c5d0171540cb6a032d9806b56012d3806a5601693805a3e00e4f41093900e4d4109310135ac06d670171ac05c6a01719c11c6601317c04c5e01717405c5701715404c5301314805b6b016da805b67046d9805b5701ad5805b55012d3c04b4e012d3411a6701297c06a5701693c05a470168fc05a3d0168dee62350425ac1096701257c0695b01a55c0495301653c0594b01651c059430164fc0593d0164ec109390164dc109350164cc059310424ac109270160d867034b8c912e323c02a13005d7a0475d804d6e0175b405d650135880cc7a0331d806c6601317805b7a046dd806b66016d9404b5e012d76e424d17491405a3db888d40394d042524039450425040593d02e4e4109350164c4118760121b806866016178058560161380583e0160f05c02604207810816b784d01ba4c 17 131071 7 127 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf403f382f341e968e4d2d872cdeac133b4f1ad9dacc3abc4aac4aa03a9c1a9429f2991f5872b79f56db1607556684ce643663ed232b128691af6184a0c310030 0x7e7c00e5b0109600629900a87402a1b32936f022db72536b016da724367022d9720363016d8404b4f01ad2c06b47012d0c06a6601a91b1f16f00e5b41096b01e5a71e16700e5941096301e5840494f01a52c0694701250dad13f0424ed821370424cf1d06f02a1b71c06702a1940484f01a11cb603f2840dc1081f07405c03b5e01ad6806b5600ed4805b4e022d2808b46016d0a6f24601e8f80695a01a5580794a6045180693901e4a40a83d02a0d404d6901317c06c5b01b15c04c53012d7c06b5705ed3e6e34700e97c06a5b01a96803a5701a95803a4f01e92c07a4a00e91d8024601e90c07a3b00e8dc0395f00e5780794f0165380794b01e52807947022518079430165080793b01e4e807937c684d80692f01a4b80692d01217c0685702e13c0b84702e0dc0782f00e09c0781f01e0740781702a0540ab6f022db40ab6b016da40ab67022d940ab63016d8404b4f01ad2c06b47012d0c0aa6f02a9b40aa6706299404a4f01a91e8123f9b48dc0a96f00e5b40a96b01e5a40a96700e5940a96301e5840494f01a52c0694701250c0b93f02e4ec0b93702e4cc0b92b02e49c0686601a1180a83602a07804d6e0131673536fcd0db406b6bbc4da406b67b50d9732363cc0d8404b4f01ad2c06b47012d0f2b26fc6c9b406a67a5899404a4f01a91e8023f9b08dc1096f00e5b40696b7d85a40696700e59410963c645840494f01a52c0694701250dac13f0424ed7f1370424cc1092b49c49c1886fc601b4068673381940484f01a11cb503f2800dc5f02704207c1a01701717c05c5e01717404b5f012d7404b4f016d2c05b49012d0c05b4101a97c0ca5d01a95c06a5501293c0ca4d01a91c06a450168fc0da3701a57c0395d01a56c0695901a55c0395501a54c0795101253c0694b01a51c049430164fc0d93b0364dc059330424ac1092701a17c0a85d01a15c0685501213c068470160fc0d83707209c1081f04205c05d750175a80cd660131b80cc6a03319804c62016dd40fb74032db805b6a032d9805b6201697805a4e0168f805a3c00e5341294900e514129410164f41293904a4d405931052134148450160f4188350331b006c64012d3004b6c01ad600cb500329b012a4c01e9000394404a4d007a4804a9100394c02a11018a4c02a0f00fc6503317c05c5b03715c05c53032d7c04b5ec50d6c06b5ac4cd5c06b56032d4c04b5201693805a3e03257c1795b04a55c0c95301653c0f94b03e51c0594304a4fc0393dc484ec0793904a4dc03935c444cc0793103217c1c85701613c0f847c400fc0a83dc3c0dc0a83510c07c1281703317c05c5b03715c05c53032d7c10b57016d3c12b4700e97c0ca5e01e96c03a5701e94c07a5200e93c05a4e00e91c05a4301690807a3b01e8e803a3704a8d80795f0125780795b01a5680795701a558079530125480394700e5180793b01e4e80793704a4d80592f0164b80592d02e17c0b85701613c0b84702e0dc0782f01e0b40382702e0940781f01e0740781702a0540cc5f01716c0dc5701714c0ab5f012d780ab5b01ad680ab5701ad580ab53012d480ca5f07295c05a4f03a91c0aa3f0628f40aa3702a8d40b95f02e56c0b95702e54c0594f02e52c0b94701650c0a93f00e4f40a93b01e4e40a93700e4d40a93301e4c40b92b02e49c0a85e0161380583e02a0980a816c251940cc5f01716ef945a03715ed345601714f09365032d7c04b5e016d6ef135a032d5f16356016d4c04b5203297e9425701693e582470168fe7f23dc548df0e23503257c1795b04a55c0c95301653c1294b04a51c059430164fc0393d04a4ef0d13904a4dc039350164cd611314f04ac1292703217c1c85701613c940470160fcb303d0620df0c03517809c4201f04a05c06c5701b15806c55012d6c04b59012d3c08b4d01ad1c06b45012d0c06a5f01a97406a5703295404a4f01a91c0da3f0228dc0695f00e5740695b01e5640695700e5540695301a5440494f0325340694b01a51c0694501250c0d93f0224ec089370364cc1092b04249c0685f01a1740685702a1540484f01a11c0d83f0220dc1b82704207c108170235bc08d6b02359c08d6301717c05c5b01716805c5702315805c53016d7c05b5b016d5c05b530229bc08a6703297c0ca5701693c05a470168fc05a3d0168dc0fa350225bc0896b02259c0896303257c0c95b03255c0c95301653c0594b01651c059430164fc0593b0164dc0593303e4ac0f9270221bc0886703217c0c85701613c058470160fc0583703a09c0e81f03a05c0fc6f01b1b40cc6b0131a40fc6701b1940cc6301318408b4f03ed2c08b47032d0c08a660228d80f96f00e5b40f96b01e5a40f96700e5940f96301e5840c94f81452de614703250c0f93f0224ec0893703e4cc0f86f02a1b40f86702a1940c84f06e11c0e83f0220dc1b81f06e05c08e7e00f9f407e7c0235f80cc7d0231e408c750331c403c6d0131a40cc6500f18405b69022d640cb4a022d180fa7d0229d403a6d03e99409a550225e8039790225e00397600e5d40397400e5c40396600e5940c94a00e5180893a00e4d80e87d0221d40386d03a19408e7e0335f408d790235d40cd710231a40cc5a0231580fb7d022dd409b6500e9f408a7a01e9e407a780229d803a750229d00ca5a03295808a4a0229180397e00e5f40397c0125780c95a0325580495200e5380f93a03e4d80892e0224b40b87d0221d40e81d03a05404b5e01ad6806b56012d4803b4e022d2808b4600ed0810a5601e8f80795a0425580794a0225180793901e4a40a83d02a0d408c5f04316c08c5703314c0cb5f042d5c0fb4f022d1c03a5f01e96c07a5a00e95c10a5601e94c03a4f01e92c07a4a00e91c08a4601e8ec03a3701e57c0495e01e56c0695a01e55c0695601e54c0495200e53c0394e01e4ec0793a01e4df0513601e4bc0792e01e4b40b85f02e15c0b84f02211c0b83701e0bc0382701e07c0781d01e05c0a81502b1bc06c6d02b1ac04c6902b19c06c6502b18c04c61022d3c0eb4b022d1c0cb4302a9bc0aa6d02a99c0ea650629540ca4f06e91c0ea3f0228dc0a96f00e5b40a96b01e5a40a96700e5940a96301e5840b94f02e52c0b94702e50c0b93f0224ec0893702e4cc0b92b02e49c088660220db0956e0331bf0a46d0231ac04c6902319ed446503318c04c61c24d6408b4fbdcd2ef634a022d1ed2346032d0c0fa6fc209b408a67990996b525503293e9224703e8fc08a37c1c5bc0396d0225ad9016902259c03965c1858f0416103253e0414b79451c0c9436ac4fc0893b0224dd6e1334ec4ad2512703a1bf0306d02219c9b06503213c1c84703a0fc0883706e09c4101f06005c04c69022d9408b550269980396d01e5a40396501e5840a86d02a19404d6e0131ac04c6901316408b6701ad9408b55012d2c04b4a012d1c04b46012d0c09a6fc049b409a6702699404a4f01291c0da3f0228dc0996f00e5b40996b01e5a40996700e5940996301e5840494f01252c0494701250c0d93f0224ec089370364cc1992b05649c0986f02a1b4098670261940484f01211c0d83f0220dc1882706207c158170135ac04d670331ac09c6a03319c09c6601317c04c5e032dac08b67012d6c04b57012d4c08b4701ad140ca6601297804a4e0228d80c96b03259c0495f01256c0495701254c0f94f00e5340f94b01e5240f94700e5140f94301e5040d93f0224ec089370364cc0c86701217c0485703e13c0a84d03e11c0a8450360fc0883706e07c15817 16 65535 6 63 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0e829e76326a6f6068533549283c343b82336127af27021ee11b4e0faf0e840d840d800cc3065a064005440501050005000308024302400201020001040004 0x12d7804b5a012d5804b52012d3804a5601693805a3e00e4f40793900e4d40793102a0f40a835012d3c04b47012d0c04a4f01292c04a4701290c04a3f0128dc04a3301253c049470164fc0593702a4bc0a92701213c0484b01211c048430160fc0583b0160dc0583302a0bc0a82b02a09c0a82302e06c0b81701317c04c5e01315c04c5301314804b57012d5804b4f012d3804b4d01297c04a5701693c05a470168fc05a3d0168df3e23501257c0495b01255c0495301653c0594b01651c059430164fc0393d0164ec079390164dc039350164cc0593104a4ac1292701217c0485701613c058470160fc0583d0160e8058370160d80a835cf40d06202704a07c1281701316c04c5a012d7c04b5e012d6c04b53012d4804b4f012d3804b4d01297c04a5702293c0da4d02291c08a450228fc08a3701257c0495b01255c0495302253c0394d02252c0794902251c0394502250c079410224fc0893b0224dc0893303e4ac0f92701217c0485702213c0a84d02211c088450220fc0883703a09c0e81f03a05c04b5f012d6c04b57012d4c11b4f022d340db4b016d2411b47022d140db43016d0404a5e0129380495f01256c0495701254c1194f00e5341194b01e5241194700e5141194301e5040d93f05e4ec159370364cc0485f01215c1184f02a1341184702a1140d83f2980dc1981f05605c04c5f01316c04c5701314c04b5f012d5c0db4f05ed1c03a5f01297803a5701294c04a5200e93c0da4e01e92c03a4701e90c07a4201e8ec07a3a00e8dc15a3600e55c0395601e53c0594e01e52c0794a01e51c0894601e50c0594201e4ec0793a01e4dc159360124bc0492e0124b40485f01215c0b84f02e11c0b83701e0bc0782d00e09c0b82501e07c0781d01e05c0a815012d7c04b5b012d5c04b5302ad3c08b4d02ad2c05b4902ad1c08b4502ad0c05b4101297c04a5702a93c18a4d02a91c0aa450368fe7623701257c0495b01255c0495302a53c0394d02a52c0794902a51c0394502a50c0794102e4fc0b93b02e4dc0b93302e4ac0b9270121780484e01359404c65012d7c04b5b012d5c04b53012d3c04b4d012d2f3c349012d1f3b345012d0c04b4101297c04a5701293c04a4d01291f3a2450368fe7523790c5a40495f01256c0495701254c0494f00e5340494bce45240494700e514049430125040d93f05e4ec159370364cc1992b05649c0485f01215c0484f01213404847ce01140d83f2940dc6102706607c158170179f32a27c01b9f80de7d0179f004d7e0131a404c5901ade806b7901ade006b7601add406b74036dc406b6601ad9406b4a01ad1b2f27d01a9d67426dcd89941097d01a5e4069750425c40396d0425a4039650425841887d01a1d41486d05219404c6b0131a406b6701ad9806b6501ad2c06b4a01ad1c06b46012d0c08a6f0229b408a6703e99404a4f01a91c08a3f0228dc0896f00e5b40896b01e5a40896700e5940896301e5840494f01a52c0694701250c0893f0224ec089370224cc0f92b03e49c0886f0221b40886702a1940484f01a11c0883f0220dc0e82703a07c0e817022df32127c0139f804d690371f406c7a0171e405c7801b1d806c7501b1d006c5a01b15806b7e036df408b7c012d7806b4e01ad372e27d01a9d40da3dccc8d41097d01a5e4069750425c40393d0424e4039350364c41887d01a1d40d83d0520d404b5e01ad6806b56012d4805b4e01693805a3e00e4f40793900e4d40793104a4940a83d02a0d404c5f01716c05c5a01715c06c56012d7c04b5e016d3c05b4e016d3404a5f01a95c05a4f01691c05a3f0168f405a37cc48d40495f01a56c0695701254c0594f01652c0594701650c0593f00e4f40593b01e4e40593700e4d4059330164c41092b04a49c0485f01a15c0584f01611c0583f0160f40583702a0d46002704207c128170179f00db78022dd32a2640171e32d474022df3212340179f008b6ccb4d8004d7e0131672f37d01ade406b75cb8dc67436d036da72c365036d8406a7601a9d006a6601a9181097d01a5e4069750425c40396d0425a4039650425841887d01a1d41486d05219405e7cca0de008b74ca899323364ca11f005c70022dd009b6401ad5010938c9c4d3260340179f008b6cc88d832336c0171e322474022df32123401f9f010a640425e003974 16 65535 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_25 (Nat.sub p 800)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x67a8d73d0699c349ce1a2e70917382939c0450062de6c997186df8c36dccd1ae30d8f3146b8c361cb1bee58dc72d6c196365c6137e549931c6df9347cc989a64c0d31c6d78e367c8db66431d3214698e363c70b7e3859f1c0df8e067c6136e344db182c38c06d0062be18d5b0c46f87b5bc3dabe1e4ef0f2678783fc3c1be188d70c27386035005ade071b7036b381a6dc0cb7e0658f0526d81961c0c36802d5f014db7dc66bed22df6526fb2917d944bec22802d3ed78d57c37cb5e33daf19ad78bb79235bc89c5e40d2d76d56bb66b5dab5dc136d746f74b6bba5b3dd20fee906f6ba35b5c9cdcc8d6d70757124db8d1e5c48d6d706f6e93fb749bdbc4badd24b6b836b6d1edae0d6d86af6c12fb5c1a002d2ecdad566d66b35b559ad9acd69366a5db3c9b59a546cd0ba00b47b2dae57f156c94db5fb66b1d1ad7ed3ac227761133b081fd840debf46b5f939afc1a802d0ea58db52b6fa95b6d720dab906952b63adc1a54ad86a56ab59b7cacc1a54ad2ea568f56b7daba3e55c8d2ad6d35296faa23ed511c6a98f95414ea94b1d4a586a50da00a57a763353ad56a10694eb49a75a2d3a5269d08a00a4fa12b552edb2976c14b960a5c3650959a956d94236ba4eb8508d9e846bf4235da3c1ad08d4e846a345c5ea2ca2508d368468b42266a10a8d0cd86840bf4205d00523d02dfa810fb3cd679e5b54f2d9a7d0693cb5a9e5ab4f24e67906a00a3f9da2ccec15645ad736c7e9b6394db1c66d8e13795c9bc9a4da5c66d0fb22d679a9b34d44e6458d722c6a996364ca582650d922c6697ebd4c4d725f6f52fb7697c9cc8b16e458b522c5696dbb48b14e596b922b6b951bb4a8d72554832a034915adca2dda516b922b539151f49c4e24caf526476914a7c915ea482ed24166914a1c8a5064509a00a3787eb4c845161f69f1e95e8f4aec7a5723d2a50fb478ed1bc3e55a3968b0f94f8dd1ac3e53a356bb0f94787ca345b16a312b916c568bdac45a57a2d2ad0f9378ad22446d3e298b911b4b89d2e446d1e254991245488da1c3e4da2069f1034787c0a80256e158db0ab6d8691ac340d2156c30aa6d85e38c2a8de150da0095784d36c0f19a1046b0803481da4c0ed16074ab03a4582e384135da098b303a3781c2280253e056faf646780e3ebd8d9e004a5001527b1a3bfc571fc68efe1367b1353d8999f92b8fbb477dc9b3d85a9ec2ccf9c7c7cdbe3e299df146af614e7b0a33d84d9ed274f6015004a5b875a9c3ad0f424579ab83cc9f5c36cee1b5d78d1ab86d45dbae0f056876dbebb91f1dc6f8ee23476da8b8699dd88e0ec27c75db3b86975c349ae1a4573f3d39f9e1cf8c2e7c6073ca13868ddcd298e5a3772c933865a9c30bae416d7112bb8c9b5c42aee212770c2e00251dc02bce015c6c9a3b7c8ddb22ccde2356c8a7364519b6696db3476dd1cb6c919b226cd912e6cda3b6405401286d82656b5be35cdd1ad4facb56765a33b549b5966cccb356691bf348df1a42e4d217065933b44db1964aecf57a679bb33cd719648ece47c66eb3b2c8d5984cecc235658ad32c0d40127eca17e61db3b0e939912a8c396a61cb330e5698c4bac605c61cab30e4d98926cc392e61c0a8024ed8546ac047060e3c3009f58124cc01705c6b3afc8d5718d4b8c5a5ea392f51c1714cebc4605c52baeadc1754f8b9d675cd332e29357109a009375bcbe27d19d6b4fcb597e5acbe27cd9d69af49f3474f92d27c959652989f2465889b2c40513e2d4b02374f8b32ba4d95d0289f15a4f8ab27c4dd536d6a9b675592caac5b9534cca995a54cab27c4d93e25c9f12d53c9b27c0694d06c9f0165292b2944e93e02a9fb5751cb727e95d448d4a20414fd1ba7e5293f28ca02564fc15a7c050012669546b4aa33a5517d2a8a69525a4a92b2549292a48c9a0144a8b52545992a2b4951564a8a72545292a28c960144a8a12540540125694370472b3a4cdc11c8ce8e36a471ad238d29208cc90024471a12385691c2948e03d004939bb1b4dd6de6eb6d45d1a9bad8d1546a6eb6144d2aa20df1116e088235375a59bad1d0c6e28635937537a0717d038ae81b5b41d1a206d4d046d88236440da59ba9b4dd4aa7f5703fdbe1fcd44dd48e7c57d3e1b91f09f8f96b47c27c3751f9e95f4f48e47a4703751b9ded3cf12b877b473bc9b1ba584e9ae0765683a5be9d4df0e96a26e947399be1cc5c0dd27e724703749b9bcdc0e14f86f34237da11bc5c0dd24e0085734e331b48d4d369269b4534d229ab5d8d58b069a3734ca480213cb8ad467a6d33cb0171598b86ba662352e1a8970974c6cf463a7c31cb818d9d8b847e60e7a30a381845c0c1cec5c2372fcae17ad1cbd26c5c1512e497974dc0b924e5c0660042396c9f4a9ace5a2352a5b5152d98b146a54b5a2a5ab15299ca94ae564702aeb39528d4a92720083f29e2814c95464ad652235286381451e0a14fa32567192351391b09c4d84e160192330c916c9946a3245a1922b0c914c956b83236b191ad924d70646a6484701913391d160644be43c6221e3010ed88876c04426021c370c895c854a83f56b209b81049f07eace3fb521fc2f0fc9586449a3215f1eb3c0f5180642ae3c136190a08ecd706427e3a350190938e49f0694963496d1a4aa8db5c06d4a0349471ae300d45186927a32066199a40cc514640bc3203e0041b8c516445ad630471116b388b1ac5c68c2e0461162d8b40f85948822c53115b508ad98456b422b56115a709f5ac508e02827c13eb388ad284d28022b46115a108a4c4496f823b4b11d1d08a1984508c0082710da28411ac208ce10367081a7840d1c3d68e1025a0812b06cd3c392b81b3470dd2706c4d8202d4101660cda3840568202ac1014e080a50405182d26c101420809d054d20298d6101360892a8448fc258e0112370881b044098200cc1005e0040f83c9e01b6fa0e13606d3800559c194e00146705d38004d9c154c00135704d28004d1c1168e0126a0092d0049280d2f805b6702c9b004908092e0045670091d00c8e8022b40194000c950041180102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 831 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 831 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 831 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 831 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 831 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_25
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3972048896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3972048896)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3972048896) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88023

theorem PEqualNP.Outside.L_meta_88023 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3972048896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3972048896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88023.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3972048896) 12 PEqualNP.Outside.L_meta_88023.root_lb PEqualNP.Outside.L_meta_88023.wg 17 rfl PEqualNP.Outside.L_meta_88023.wfits PEqualNP.Outside.L_meta_88023.weval
