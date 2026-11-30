import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84081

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

def m_2 : Nat := 0xc0c0c0c0
def s_2 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_2 : Nat := 0x4040c0
def ep_2 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_2 : ep_2 = edgePack 0xc0c0c0c0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xa0a0a0a0a0a0a0a
def s_4 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_4 : Nat := 0x20202020a020a
def ep_4 : Nat := 0x208000800000200000000000002000000080008000000000000000000020202020002000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a0a0a0a0a0a0a g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := fun _ => []
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xc0c0c0c0c0c0c0c0
def s_5 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_5 : Nat := 0x404040004040c0
def ep_5 : Nat := 0x8000004000000040800040000000400080000000000000000000000000000000000040404000404000
theorem epk_5 : ep_5 = edgePack 0xc0c0c0c0c0c0c0c0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_5 : ∀ b ∈ bds_5, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_6 : Nat := 0x20002002a00aa
def ep_6 : Nat := 0x2800a800000000000000800000000000000000000200020008000000020002002000000000000000000000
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

def m_7 : Nat := 0xaaaa0000aaaa0000
def s_7 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_7 : Nat := 0x20000222a0000
def ep_7 : Nat := 0x2228000000000000000000000002000000080000000200000008000000020000222000000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaaaa0000aaaa0000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcccc0000cccc0000
def s_8 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_8 : Nat := 0x4440000044c0000
def ep_8 : Nat := 0x8000000000000000000000040000000480000040000000408000000000000000000000444000004400000
theorem epk_8 : ep_8 = edgePack 0xcccc0000cccc0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_8 : ∀ b ∈ bds_8, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf0f00000f0f0000
def s_9 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_9 : Nat := 0x5070000070f0000
def ep_9 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000504000004000000
theorem epk_9 : ep_9 = edgePack 0xf0f00000f0f0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff000000ff0000
def s_10 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_10 : Nat := 0x570000007f0000
def ep_10 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000054000000400000
theorem epk_10 : ep_10 = edgePack 0xff000000ff0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccccccc
def s_11 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_11 : Nat := 0x44c44cc
def ep_11 : Nat := 0x40800000000000480088000000000408000000000000000000000000000004404400
theorem epk_11 : ep_11 = edgePack 0xcccccccc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f0f0f0
def s_12 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_12 : Nat := 0x307070f0
def ep_12 : Nat := 0x40800000000000400080000000000000000000000000302020000000000000404000
theorem epk_12 : ep_12 = edgePack 0xf0f0f0f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff00ff0000000000
def s_13 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_13 : Nat := 0x1500570000000000
def ep_13 : Nat := 0x4200000000000000000000000000040002000000000010000200000000001500540000000000
theorem epk_13 : ep_13 = edgePack 0xff00ff0000000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_13_2 (Nat.sub p 64)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 64 bds_13 (dagTraceF m_13 s_13 5 f_13) (cur_13 0) s_13 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xffff0000
def s_14 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_14 : Nat := 0x377f0000
def ep_14 : Nat := 0x480000000000000408000000000000322000000000000004400000
theorem epk_14 : ep_14 = edgePack 0xffff0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xffff000000000000
def s_15 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_15 : Nat := 0x1557000000000000
def ep_15 : Nat := 0x42000000000000040200000000000010020000000000001554000000000000
theorem epk_15 : ep_15 = edgePack 0xffff000000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xaaaaaaaaaaaaaaaa
def s_16 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_16 : Nat := 0x20202222a22aa
def ep_16 : Nat := 0x222820a800000200000000800002000000080088000202020008000000020202222022000000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaaaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_6
  · exact lb_7
  · exact lb_1
  · exact lb_0
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9639609609609609039008e170f6e16e06e06e06a26a06a06434cc4c04c04c04c04c046346042242040140028c033001 0x84261003c1f048381706c2a0d024184685ad48a9a101e3d292bc505485c9e9385e260b44415878290e84e190842e0f40e1501c260808824d4020ae0804c0f07808090552f0264e0224a281784c2d088560e0a409138122101c3e038640409429a804a50082b80c4f01092021500c4bc169681d2b02a5204c9c099080f1f01e32032ac074f8089701019de697acd0f4125e4243b64676453eb4a38253f03a5f5013e7425c10475f086a20fd00199782f160461a06c040b8001f 12 4095 5 31 10 1023 19 524287
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87e0f8383e0380d8760d8341c8720b8ae0b80f0380a2280a01886018060180601806000c0000000 0x81247a9324479e124e4926c4918259994a6008fed6be4bdda5ae92b7094b749daa425d1e874b43a55a1260e92e449310bd80525c18dc8d240696234ac9a4ad4244a1195c 10 1023 5 31 10 1023 17 131071
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42f2bc2f0b0ec0b0293a4290a4281a01bd6499064181601715c1705c1434c53048520481020b802 0x4a344bc26928d22e1245b14498699648e2c09a54124ba8b568d7ab9ad56356aa6a518d369920d22396a46212534249e849358c0833011218124e024986a128132481e48024840490813219a14203da08a518536782f4d05a960ad1c14a3026c503e32064120b42415048268804b04091011a33134 10 1023 4 15 11 2047 19 524287
def cc_16_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c0b80700d85b03606c0c89902d2da0b4168292520a4148242c80900f95f03e07c0f81f03646c0d81b001b 0x7f2507e05c7c4507b05c7203c6e0346b02c670244a04c7103c6d0340482c660247204c710446a02c650246e04c6d0442003c0382c640246b04c048446a03c03834040246704c660446503c6403481459804517815d6015a7d1567a1553013e281327905e7805d7704e7604d7504c74045470427303e7003d6f03c6c0351e0326902d0e02a6802663025620246101e6001d 11 2047 5 31 11 2047 20 1048575
def cc_16_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9437506a56056005c25c05c05255205204854804424404404404403c43c03c03c03c03253203013002e1017000000000 0x4a04c2003c04024a7459a6451a515ea415d8315560152a305683055a204e4d042a003e260321302a9f0269e01e6001d4c35c9825c952509015c049508445c9725c942508f15c89150840497c0412435c9825c972508e15c039509535c943508d15c881508605c8604e7f0429025c8f2508e15c8d15004b5c8935003a5c882500815c86150844508345e6145d9c35e573599b3529a351993509625e3b2599325292251912508c15e8b15d8a15c07155871528505e7905d8504e830497d0427a041 12 4095 5 31 11 2047 20 1048575
def cc_16_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809239209209208a48a08816716606606224ac4a04a04a04622ec2e02c12c02c00d00c00c00a1081023020020001000 0xc0124bf028be024bb342ba24a5403d2c0212b030c7452c635ac525ec325ac1256bd2520392d0392abc12603925b91245304d2a0313502db8029b702519021b42400814c04b4904b4103a4903a41b1156b11460392e0c04db5049b30450e04115019af04c0402404b5904b5103a5903a51b115eb114e0493eb005d1305907055ae05103015ac1349e45e7845dab34955341aa249382410c14da9145a505aa4059850567805185046a30453102e290227e0447b0544c350242500815ca1124 12 4095 5 31 11 2047 20 1048575
def cc_16_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xee1d83a0f40e81d03a06e3a1f4028050094728186b005c2b0560282500984570620821002002104000400000 0xdc452dc34de3239c32310493d0493ae213604935e1134a7059810515d04d5703de0039df0354d031dd1444c340d9230d813cdc45adc34dc7241db239bd2310494d0493d04935a605980051500415503dda039d703547031d404c2003cd3024ce352c6342d524ec3242ce23d0393d0392d039253f03d3b02dd2029d102526021cc124cc13ccc24a2e02124230ce35acf24ebd242ce23d0392d0392acd12603925cb1242d0313802dca029c90251e021c2254bb124ba124c4124c2340 11 2047 5 31 11 2047 20 1048575
def cc_16_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1069820 0xdd499bad09781ea504c 5 31 2 3 10 1023 19 524287
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_16_7 (Nat.sub p 224)) (cc_16_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_16_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_16_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_16_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_16_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xdf473be4db7c9a6f839df06a02d2f74a26bb4dd7473ae0e761186c13cd706a02d0f45276984cd3049a20a7441280a4bc949d928f724936624ac9249920a7241280a43b78a56ed6add2f62124b74b584d02dd2b5f124be0517c092dd295b926ba6857492adc925b829b704a028cecc24da240b308a0253eb8a75705daf0995c14404a3d6134a969352926a4a28084f9e8b33d14678af4f15d9e0ad3c13a84924f03e9e04d3c0780425c1b5e836a506d460da84ba5c974a10697a51ae4a350834a5069460d2846a5c8d4a11a57234a84195e832bb0657221a844250832a50c5420c2742450830920211d822cb04517e4a0fc17180ab3dc507b0b8c0555802f3005d6009cc01358026300456007ce2131c4223003d60078da131b422300356a098d40f18016b002664098c8111901e320346004ac0091800f3001d01086bc4d14a2d2da485b288a4d79611c2c134526b4a4d5949a92a12452482a48e4041fa0c52410bc9c091042d26350410ac90131201e24024410a482135041f2082542684840f5041200833306b460978f1261e124304b460958e492182523049c6c490c121181263329460490c02f180520105e5c8d05da915a342b2682ed085caf0b952170bc2e1688da811a50232b82e1587c260f83c1f0482e1485c270d05c1a0a8340905c210c2341707a0208c392f0705e0e0b424d40382b0784c0f0781c148040d8125e024b410d4021280415c024ac0c4f0092902150022ac04064040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 228 bds_16 (dagTraceF m_16 s_16 7 f_16) (cur_16 0) s_16 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_2 : treeBlockF 64 96 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_3 : treeBlockF 96 128 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_4 : treeBlockF 128 160 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_5 : treeBlockF 160 192 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_6 : treeBlockF 192 224 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_7 : treeBlockF 224 228 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nj_16_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_1 (fun _ h1 h2 => treeBlockF_at nb_16_2 h1 h2)
theorem nj_16_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_2 (fun _ h1 h2 => treeBlockF_at nb_16_3 h1 h2)
theorem nj_16_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_3 (fun _ h1 h2 => treeBlockF_at nb_16_4 h1 h2)
theorem nj_16_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_4 (fun _ h1 h2 => treeBlockF_at nb_16_5 h1 h2)
theorem nj_16_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_5 (fun _ h1 h2 => treeBlockF_at nb_16_6 h1 h2)
theorem nj_16_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_6 (fun _ h1 h2 => treeBlockF_at nb_16_7 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 228 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := nj_16_7
theorem lb_16 : LowerBin m_16 s_16 g_16 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccccccccccccccc
def s_17 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_17 : Nat := 0x4444444044c44cc
def ep_17 : Nat := 0x8008800004000000040800040000000480088040000000408000000000000000000000444444404404400
theorem epk_17 : ep_17 = edgePack 0xcccccccccccccccc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_5
  · exact lb_8
  · exact lb_11
theorem sub_17 : ∀ b ∈ bds_17, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 5 f_17) (cur_17 0) s_17 5 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 5 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f0f0f0f0f
def s_18 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_18 : Nat := 0x5070707070f070f
def ep_18 : Nat := 0x208000800000200000000000002000000080008000000000000000000020202020002000504040404000400
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f0f0f0f0f g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_4
  · exact lb_9
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 5 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f0f0f0f0f0
def s_19 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_19 : Nat := 0x10505050307070f0
def ep_19 : Nat := 0x202020a000004000000040800040000000400080000000000000000010000000302020001050505000404000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f0f0f0f0f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_12, s_12, 5, g_12), (m_2, s_2, 4, g_2)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_5
  · exact lb_12
  · exact lb_2
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x88220882117c9f07c1f07c1b46c1a1681a0681915c9705c1705c1344c1304851144101388e007401 0xe134e95cd950ca44c128b924b028a04882348a5c7a506944613c593450182920213421242a341944fa4ff24bd247aa43994f914b71474943412f392b31271123084a001f 10 1023 4 15 10 1023 16 65535
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x2048 2 3 1 1 7 127 14 16383
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_19_1 (Nat.sub p 32)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x8048064f064b6d5c71346d5006475a4459285924582806435048054f054b3e5c42343e5005472944293c293428180543052f052b05270e3411240d440523044a001f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 33 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 33 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 33 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 33 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 33 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 33 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00ff00ff
def s_20 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_20 : Nat := 0x570057007f00ff
def ep_20 : Nat := 0x2800a800000000000000800000000000000000000200020008000000020002002000000054005400400000
theorem epk_20 : ep_20 = edgePack 0xff00ff00ff00ff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_10, s_10, 5, g_10), (m_1, s_1, 4, g_1)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_10
  · exact lb_1
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff00
def s_21 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_21 : Nat := 0x1500570037007700
def ep_21 : Nat := 0x2200200000004200000040000000000000000000040002000400000010000200320022001500540004004400
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff00 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 6 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000ffff0000
def s_22 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_22 : Nat := 0x15570000377f0000
def ep_22 : Nat := 0x2228000000000000000000000042000000480000040200000408000010020000322000001554000004400000
theorem epk_22 : ep_22 = edgePack 0xffff0000ffff0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_8
  · exact lb_9
  · exact lb_10
  · exact lb_7
  · exact lb_0
  · exact lb_14
  · exact lb_1
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96832d02580cb0095832b02560465276d8e1319c9b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x124901d25001a05008b4a022d181e25a07095808a4e0229081b23e0688c80495e064568181560125480894a0225180692e01a4b40685601a13805c5f02316c08c5701714c05b5b016d4c08b4b022d2808b46022d0c05a5f01297806a5b01a96806a5709495805a5301294806a4f01a92c06a4a01a91c08a4601a90c0595f09056c2115701654c0894f02252c0894702250c2013f07c4cc0692f00e4b40692b05c4a40692700e4940692301a4840685601a13808b4a01697805a5202292808a460125780595a016558049520225280894601615805c5f01716c05c5701714c05b5a012d4808b4a0229280595f01656c0595701654c0894f02252c0894702250c0393d0544c40585602c5300813c0164e00593401a4c00a23c00e9b0122600445b0069600244f00624c01a4b00681400ed100524c01a0500392401b17806c5d022d7408b550209640d25100e5740794901e5040893a01e4d80385601a1180684401a0f8038160128d00a15001a0500b35a024d5808b4e022d0804a5e0209680725601294808a4a02291806a3e01a8f40894a022518061390144c40685601a13807c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f01a52c0694a01a51c0894601a50c0693f0104f80693b01a4dc0693301a4c80685601a1380382600e05807b5e01ed4808b4a022d1808a4a00e91803a3d00e8d40495e01e568079560125480894a0225180393e00e4f40685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4b02292803a4700e91803a4300e8fc03a3e00e8ec03a3700e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc0393301a1580382e00e07a5034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f35c128cb0472901186a03f09c0dc1602f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428005c4f7005c006b15a816a01984660194164057865c097005b056815a01641560d5804f1c9a926005cf11183c20f002070410004 0xf894034a806928864bd00948452508a466e474c88d824af3f15a7a2ac12549e09f2a1320d25c1a4b4342b06a34746a0e49701d2c06a54074a01a4901d2e372506c2b81a55168902d1200d6b0d0d4199280395c642a0c048178a62d1405e248b051160922d234092b8ac551811a2e15c0d2b01a55150a8291440d0281b17c262f06c5bca8b41b15c362b06c53098a422d7c45abe325fc44b77895ec92986a4f0d4961a924352386a43a0482228ec451bce15f9a2b72455e20a98694f0729a1a52c34a4869470728a1a50dd8a08893b1126ee04bda895b1127502461a158362f05c5d116ba22d542d2485a4111474168d81cae99159072aa985442c23068440d07c788e01d1a0693c322701e4d034981d138072688cd81113603a68074c81a980e094039240d4786c4e01c9a06824344700e8d01c9e06814 14 16383 6 63 11 2047 19 524287
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48e08c18c08a17897617607607037007006a36814714603873043003003002462402022001c208a061060060003000 0x1b1b30a306016cbe2c15c8c2b12055350ba4b812960352a04a50b84896c4a2d092068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520d47c1a8f5d09eb31350725b444a41c92aa1210d0ac0f1727a2c06c54078a00e53218a0068540f2b81a56034aa3f1500d8d80f1a01e324c460964d9289801c9e4213007299045001d2e40250902b81256034aa049508e289184f2289a068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a084b8408407a57a07a07437216c36a16a06a06816806806615682f42e02a22a028110c100084004000000000 0x8125a7f2567923e712320495e7e15a7d156049527c13e6d1320685603a487a24479148039440682477348761440681470130743486f1200683c03a34702380684c723487124803a446f2346e1546d1486c1440681c04b5ea13569f25f9e25b9a257952538e2398c15f8b15b87157821537b139039357812f7512b731276b123068560682e0681e69128039246713c08c5d08c5506b5606b5568239542310393d66139039353f13106856068546445806c54582400685405a5c06a5805a5454250 12 4095 5 31 11 2047 20 1048575
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8311b16c0b02c0b02669826094650942506358054d0540100388771c0701c0700581004001 0x251a448a4805c880d0b24d1c4eb6c92471385b26cb00346c994a80992261224b928962480d0924ca84a35a926ac0997a452d4825604ca4ee4e5c89881d2d8f25207495b4908345603eb91ad501a2a40a4803c88fc5201ea20341c80270074d229b601f64894d910981fc9c01d34068d90c55012a44294484279064d01a0a40250 10 1023 4 15 10 1023 19 524287
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6274085621407f19ec47909dc27605d417501cc2700dc006f05b816e01b805d457405b096c05b016c05614d610f983810d0408b0200002 0x375908ea20fd3423a281d5d06ab40d5580eaa83d4a07a8c0f4f8229903d2eb7244071780e2e81c4e04884110e8221b5f82eb30440d0781a0e8475e08ea40fd3423a28355a06aac0f5281ea301d3d03a6a0f4bad8910445e068b40d15822290244e078940f118122101c360386b7a0baa81102e3407a680b492ec2e54054a7068074901a2a580440384807492bc2203454ae0895a11013a00244cb40680b490122e01c2c0382807052c526d424504a9c0f508169f58132af2540b498122702c420787d5c0cab41503c260383a07054160a0244cab0880dd62a5a80274ca86894e91017a6dd34505cbd72948132702642b84740b8d81eaf5b95204a9c0950ad89d03d3603a5a0749416925a85e068b40d15acc290244e0589a09130162502c46b208b5811012215503aa606c070b80e168464f06c960d91c23218263fca47a118ef251be223504c660b53c1aa582d47c2286094fc169d82d3704a660b4bf009582d2708a460f13c1a2583447be086090fc1e1d83c37048660f0bef01583c27088460f07c160d82c17a50260991012a248a59a34a207575f8ac81d55a22a20d1581a23034440685c0d07a81aa03454 14 16383 6 63 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa835502aa05540aa03405235340598080ef49de037526d06d905b00b6006b04d50592624f639c0586cae095032982500c5728ac00b2a160000b0000 0x3a34db04c04b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d03a3505a340495e0595a0595604952dc14ada1460393e0393d0585606a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d9123d804605b5a05b5605b4e08b4208a4a08a4605a3e06a3d05939d21310392dd612903925ce121058560684e058260482407a5a07a5607a4e08a4207a3ed12320395e0894a08946d413ece1320692e0692d068560684e03826068160481403a3403934068140681404844cf1440481405924d236003a6cd126005a34d016c0696806964ce1600495ccd1540681c0681406b5f08b5d06b5b06b5706b5506b5304b4f08b4d08b4b08b4708b4504b4305a5f06a5b06a5905a5706a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230485e0484e0683e068360682e058260681e0681604b4f08b4e04b4d08a4f06a4704a3704a3608a350594f0594b05947059430493f0493b04937049330592b059270784f0684b06847078430483f0483b04837048330782b078270581f0581b058170581306c5504a5e04a5d08a4e08a4204a3e04a3d04a3c04a3205959059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a34049340783407954079340483406b4708b4304a4f04a4e04a4d08a3f08a3e06a3708a320594fc814b05947c71430593f0693b05937089330592d0892b05927059250784fc604b07847c50430783f0683b06837088330782d0882b07827078250781f0581b05817ba01306b5908b5105b4d08b4506a5a05a5605a4a05a4605a3e08a32049420893a089360592e0692d05829b90210381dc301903815b301108b5e08b5205b4d08b4506a5a05a5605a4a05a460895e0695a06956089520494e0594a059460494205829b80210381dc101903815aa011 15 32767 6 63 11 2047 20 1048575
def cc_22_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b180c213041c103001be0af80be02f80bd06f40bc06e82b222c80b106b44ad02ac271e90313820a1028006cd1b00546150018f0600006 0x7d0a23cc051fc468f91547e8a63c8051f4268fa1247d91a3e4511e6268f31247a11a3c8511fe688fc25402cb63e0591ee298f613c7a8963c4051de278ee344028a60684f00d048ec3440340e01717eae8b75245702e2981ed780b6b605b5303da9544d2e9c6954c346a51a180e97c0b4bc07a5b01d2b81694c0b4a403a4fa4925d109280748f402469f12180e8fc0747a03a359d11a01657c092bd3915b9a8ad4d055e5c2ac05953024a94a053e442971a14a890a3c04519e02860393f01c9f00e4f40b0bed905a6602ba94158d609e280470f81f8380bc0704eed01f0340ebac05c0d02a04b5f025ae812d6c096ae08b55025a9812d3c0969a04b4b025a3822d140968604a5f0252d81295c094a604a4f025258169240948e04a43025208168fc0b47605a3702d1981257c092b604957024a981253c0729a0494b03ca481251c0728a04943024a081e4fc0f2760793703c998164bc0b2560592702c918121580908cd80440262f012d580b48a05a3903ca281e4e40726a04856025af012d740969c04b4202d2c8169440b47a05a3501cae81e564072aa0795103c9e81e4d40908c0884402dad016d58094bc05a5a02d2b0129480b272de13101c96b984a40724adc12102c2b0129780b4ac05a3e7209480e4940b0ac07a5a03d2b00e9340748a07a3e6e9190125780f2b407956024a900e5180728ae213e6e09901e1580748a0495e03cab3804f80f25c07856 14 16383 6 63 11 2047 21 2097151
def cc_22_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a16ee6e06e06e06e06646606415485214c34c04c04c04444024003e13e03e03c13c03c03c03820b70a0005 0x41c512142880495e908ad480558092a51f146858a2c784fa3a27b1c12e8d896b70169540ac0681d0340ac5c9222c470fe1308a026450490076b11934801d2a4609222a4690b1487e0a044c1700d07803a500342e2a0110096a10e250868a829c1120e2790a12c8509441c4f2060a80684c0262f44516a208ac04c52879ad430d5a1669cf534d01d2480e90612473082318309cc144c5b40b4a60568202701a1340d09806845810211b80f45206afe24402cae3ec55200278f4014 12 4095 5 31 11 2047 21 2097151
def cc_22_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95162ca8b021466c659476405900630531742290414004f433b08e421494500140050014004820b1c2c00a0424108041c102140800104001 0x7688f724c9f91e414551ea25004a4e025210165280b28d2b13d8b09ac5c4b65424a0584a02c23012938094851723a9e11b0161280b08c05b4f02da5816d1c0b68604a429e91d01653c0b2960594a02ca38165180b2872913f9309dc544ddfe2673b12d02c278161280b08e058463781f8c00dddc03eec01702da20169b2664c803a4c03ca60164f00925803a3403426012d78096a53834a02da3012978094a53724a03d2300e8f40746a05a3402cab4cc556422953614602c9f01e4f40b25c0592d02c2d0161580d03a0681501db001ed40074d805a5002d1a0125b2662b00595001c9e2c81500b468b105402d1a01e4d00b248039245782200e9415a0893345e02e2ecc8d76206aa05b4d989a2812978074b207a5201d2880e9400949c05a49025210169066047405a36024af00e574072aa05952024a701e52409284059419789d01e4d80725a0392502c9201a1740d0aa0584d02c250161199a08aac044959244a88e25a6b003b489612c00e91252469251588f8a249c4f1fa28907144850a2498d124a4b90b254920a648c4f1560880684c 14 16383 6 63 11 2047 21 2097151
def cc_22_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5f52461bd0a18504282102f697723a89d02e426472f95782bc049aa480e607013231618b005802c016006283001800c00030000 0x1717c0b8b605c5702e29816d4ace69403a5f02d2d816968074ae05a5602d2980e93eca49603a47b192180e8f4092bc05956b00a357c4b80b0be0585a02c2b816158ea09e350470781780e09c0d02a05b5a0252f0169680b4ac04a5202cad00e5580729a0394501c98cf44c00725a0392502c2d0161580d05a0682502e2f81716c0b8ae05c5302dad012d4aba69405a5a01caf80e56c0b2b40395701cab00e54c0729e0394b01ca380e50c0727a039219d09001617c0b0b40585702c2b1cc13c6208e0683d01c0f80e05c074680683c02daa56cd200f4a95a24801d220168d21e2a959148ac0a2012d10074690e14401c9a0129121a288bb044024a201a052ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c455218288ba0549191c00e8d2122a80393c7a89800e8d0096bc04b5202d2f01694a904954324601d1ed408ea9e46c03a3501d1a4e056a602ad2d14d8c8a280e4f40726ade05a5c02b01a0740d02a04c5202dad016d5a9669a05a5e02d2900e9368e4754223602cad01655a9a29a0585a02c2b01a0740d02a03a34a59a63d88e007469081547a89c00e4d0076a803b4c01da24909320c2a8f512003daf01ed4a90695473460252f0129480748c03a45a311ed148d66e2b52f156960a6c605140727c0393d6e82d2d81580d03a0681501e2f0131480f6b407b5601da74fcd340f4bc07a5201d2500e91a864754223603cad01e5580729d4114d01c9700e4b40f0b40785601c2700e1080d03a06815 13 8191 5 31 11 2047 21 2097151
def cc_22_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf11bb83ee03712dc03700db076c0db032d0b94a7da9f02646990250594025007e59f416d40db73600a8c2a00984260088422008801240012 0xe9b3004c17f16c024ae5f0552f027804a4401c9201a092ee4b37d25103d26df0914072ba0795901caa81e5440f2920794101c9a81a1740d0aa0784d03c2501e1181108a08844bc8a85e8d6af06ac04a5ebb92d5d8958094a5641397b898c704a5ea242e005a0442b0220f41106a0682d0341281e968074ac03a4501d1f4fc8c8092bc0795a03cab0125480728b1e13e7a89901e1680f0ac0882d01c1281a0740d02a07b5fc11addf8d5c0f6a603a5f03d2d80e95c0f4a603a4501d1fd8c8ec0746f3e233024af5ec55aea27d7412e03c2fb7c168110ae088560441f8220dc1105e038270340adb8d5296698f523801d185c84a0072496d35401d1e4788d2e0250039240262f01f1680f8ac04c5203dad01ed580769c03b4d03d2d01e959ea4931e241b711cdb48c40727a0393501c9480e4840f0b4078560342681a1140728807b5a03dab00e9680f4ad3f23e01d1e812578092a40394601ca280e49ad624a0785a03c2b00e0b40d04a05c5f03e2d81f15c0b8a605b5b03dad01ed580b6a77134bb79a180e97c094bc03a5b01d2d00e95c0f4ac03a5301d2900e93c0749603a4a01d23db09180748603a3faf91f00e8f4072be0395e01cad80e55c072a60595201ca780e52ed42940394701ca300e50c072720393301c9881617c0f0b40785703c2b1e013c7008e2003f01c1780e0b40704e0682501c0f80e05c096bc04b5202d2d0169580747a03a3502cab5a04da9625c0585a02c2b01a056c44a93f23cb30a63d44a0076a961254b20a6470490098bc05c5a02e2b0131480b6b405b5602cad016559ea2931c141b109cd844c40b0b4058560342681a1140b6a54b34a01d2f01694a7e49403a4601d1e8125780b2b405956024a93d452a3e28c0393d02c2d0161580d03a06815 14 16383 6 63 11 2047 21 2097151
def cc_22_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24b784dd07740dc07700dc03700dc03292c907240c417004c002fc1bf02ec484ddc927105c406a1da806a0188842801bc030c0c0000c000 0xd0a2f01f174076ba03b5503da6e80d172e4b39f25101cae80e5540f2920794101c9e80e4d40d0ba0685503c2501e11a8c48003a3cca0a4474500094699b150ce1ad668d5b32695983460252f65c96b2c4ac04a5201d2500e919ea47d1d23db309cc904c5c40b4bd0560341681a097202699424cb10aa64c4f1ea2580881401d265148c23c2998f130c809e4749331e48906154c709e01f17f6e8ae07b5fdb1adec8d5c0f6a7b134bd81a380e97c0f4b7af25a01d2bea49580f4a603a4d01d2380e9140747f6a23eb291d80e8de924674423203caf81257b4e2b7a415ad10abe785580f2a60495201ca380e5180728b9d13fca89f6484ef2226f8d1338d09901e17dc20b4088575e02b02211c1107e08837044178220b40704e088250440f81a0741102e0681503daf01ed4b14695873460252f01e9680f4ac04a527a92547c9180747c03a3d01c9e80e4d40f0b4078560341681a094072698a35001d2c3d4942862618912801c92022170078b91f450c392000e5730c2a1421200442e0221300d69e06b4b035a501ad1c0f68c06b4303d2781e91c0d47e06a3703ca781e52c0f28e079430349f81a4ec0d26e069330449582249c0709e0384b01c2380e10c0706e0383301c1580e09c0703e0381b01c0b80e04c078be03c5e01e2d81f168078ae03c5601e298131480f6be07b5a03dab81ed580769e03b4eba1a681e97c0f4b607a5703d2980e93c0749603a4901d2380e90f164838823bc291b80e57c072b60795a01cab80e558072a60393b01c9c80e4c40725e0392e01c9580e49c072474012203c2f81e1680f0ae0785601c2780e1380d09b8404c01c2380e11407084088370441782209c0703e0881d01c0b80e056f42997713c02c9a604910092b97913c 14 16383 6 63 11 2047 21 2097151
def cc_22_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x969683a65fc855944b94460b379d328a2e882e012e002e002b06280624871b921b011b001b00168916800e110e000b060b000b00040e03810086008000800001 0x12d3c0969604b47025a180e53c092960494a01ca3812518092860393f03c9d80e4dc0f2660484f0242501211c0908c8303f2281b81e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f024a580e51c092860393f03c9d80e4dc0f2660392f02c9580e49c0b2460384f0242381210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e038170340981317c098b604c5702629812d7c096b604b57025a9816d3c0b69605b4702da180e97c074ba04a5b0252d00e95c094ac03a5501d2781e92c0748e07a4301d1f8168f80b47603a3702d198168c8072be0395e01cae81253c0929bc514c024a58125280928fc4146024a2f00510092860493f02c9f0124f77e2780493b0249b8124d77c26804933024990124bc0f25c0492d0242f812168090ae048564102791011c0b07e0583703c1780e09c0903e0481d0240d01205c0902c06815de80a01ed780f6b407b5603da90129780f4b407a560252900e4f4072720393501c9880e4b40724a0785a03c2b0220f41106a0682d0341281e93c0f49607a4703d2180e53c072960394701ca180e4bc072560392701c9181e13c0f0940784703c230220bc1104e0381f01c0b8169180729e0394b01ca380e50c0b09e0584a02c238161180703e0381703e2b012d780f6ac07a5f03d2d81e95c0f4a7bb239dd11c6e48d0072be0395b01cab80e54c072920393501c9780e4ac0724e0392303c2f81e1680f0ae078560341a8220bc1104e0381f01c0b80e9b3504c00396c03cb400e590092c00495cd00aa00e510110a807a4c01d1e4dc8c3382999713c02c9c0164d2422619b23c01d366d49800f479b416cd98b06684f2904818e23801d1a66453007278f513001d2e64c9428e4600395c7a8a86604f0110b804a5e03d2ee8c954094a403a4601d2280e558072aa0794d03ca281e4fa6e2640492d0249281e1680f0ac0681d0340a8164935a47bac235024a70125080726c0393502c9301e1280f08c03c5e03e2e80e978074b203a52d7128eac940072bdaa15d024a70125080726c039350342e80e1540f0940784603d36684990074a807954d409e0124b00749a03a4503cab6845540f28c07945d309f4844c80f25da512d03c2d01e1580d03a0681501d2200e993464b00496cd08ac01e5400728803924 16 65535 7 127 11 2047 21 2097151
def cc_22_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88008604850285008481848084018106800280006c286b026b006a816a806a0166086600638563806380638063015f873e433414251e25002500240211260022 0xee11800e51358271de04ced922764093b6469d9234ee1a2012973b44a9c912801c927600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0784a03c2381e1191007e4a037eb017f5409c0703e03817e809c00e4d007249d0250e99b07489b0074d003a64e89300164e39e25003924e69a201297007469c912801c92724943986c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daff90d74076b603b5701daa80ed4c0969e07b4b03da3812d0c074be03a5ef192e00e96c074b203a5701d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1190e07e490371081781609c0703e038170252781292c0948e04a4301ca781252c0728e0494301c978164ac0724e05923024278121280908e0484602c1781609c0f03e0381701e2f00f148096bc04b5a025ab012d480969c04b4d02d248169040b47a05a3902d1a8168c4092b40495603ca481e5040727a0793901c9a81e4c40b25c059220242d0121580d09a068454301e91c0d407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b24605922024278121280908e04846e181ff040dc0b05e0582703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0484a024238121190807e4603702c1781609c0f03e03817 16 65535 7 127 11 2047 21 2097151
def cc_22_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe910e704e700e681e405cd2ec60ebc14ae9bad82a5119d8f9d8095908b1580166d264d404c814c804888488048804684273f27001f101514138302a201030002 0x7b0969cf256638929892465c88f923232012579eb15a7fc558049523d44b91b12d398168c105601a074068154708f14f14000e4b1fb1207f04b11b2387ec8d1091546645300393c01717e15457016d6e1435a838d5805b5301697c04a5e83096e0925a81c95e0325601694c04a5201657dea15b73855c059536c452d881475c44fd671395444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617ce505a02215cc005602211c0883f0220f4088350220bc0682d02209c0682502207c0881701697805a5264c929862460125780595a016558049523d45291f1460161680585601a07406815016d3c05b4b016d2805b47016d1805b4301693c05a4701a8fc06a3701613c0584b01611c0584301a0fc0683b01a0dc068330220ac0882701716804c52016d7c05b5a016d5c05b567ccd3405a5a01657c0595b01655c0595300e535f81416c04ed851375304840585f016168058570161580684d7dc130088370220b40881f02205c0494401a05005a5901694405a490169040395d7a0564039557d45440594d7285140685d01a1540584d0161280584602211408844016d6804a5e01696805a560129494b13100e4b51c12900e494f5121016168058560220f40682d01a095e925a7209597023e3d88c80495e7a0569f21560125491e13e3d44c8e405a0221580882d0220940681d01a05405b5b016d4c04a5e7d0959f323e01657de715b71c55c059535bc4fd4a1337c44a40392501617ce305a02215c088560220fc0682502207c0881701316404c5100ed7803b5d012d3804b4201696405a510168f405a3500e574039550125280394600e4f40393500e4b80592201a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed3403b4b00ed1def34500ed0c04a5f01296c04a5701294c03a4f00e92c05a4900e91c03a4300e90405a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4b80392b00e49c039230164880485f012168048570121580384f00e1340384a00e11c0384601a115ee0442300fc4e0370160bc0582700e07c0381701249005a487b08e003a344e05000793c7ac4e0079344844c1e923800e8d1e813801e4d004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f01e52da414a01e51c0794601e50c0793f01e4f80593b0164dc079334d44c80492f0124b80492d01217c0785a01e15c0785622c13c4d0470900fc0583701e0bc0382701e07c0681d01e05c0681501f16807c5601ed6807b5600ed1803b45794925d124100e5340394500e4f40393501e1680785601a1340684501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058462240bc4b02700e07c0381700e901cd23001a13004b5e016d6805b56012d4805b4e74cd2805b46730d0805a5a016959d124a78891803a3e00e8f40395e012549ae14a00e5180393d00e4e40593800e4d40393400e4c40392d00e4980392500e4900585a0161582303d0160d40682d01a095ad1480164e0039347404a003924 16 65535 7 127 11 2047 22 4194303
def cc_22_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x92bd0b69daf33de48fc8338f251b8b2e2456188c81180218643008600ec8181630005628ac015801d383a006440c80190032002ce028c04040020000 0x4b4b012d1c04b4301292c04a4a01291804a430168ec05a3301253c0494b01251c0494301e4fc0793b01e4dc079330164bc0592901648c0792101213c0484a01211c048468840fe1f0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494f01252c0494701e4fc0793b01e4dc079330164bc0592301213c0484a01211c0484625c0fc5b0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01292804a4601290c05a3b0168cc0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392900e48c0392101213c0484a01211c048462580fc5a0370160bc0381f00e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0693f01a4ec0693701a4cc0592f01648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f01608c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d2c05b4301293c04a4d88c93004a4b01292804a4788891804a4587891004a430128fc05a3e0128f40495f01256c0495701254c0794f01e52c0794701e50c0593f0164e40593301e4c40492f00e4b40492b0124a8079298744a00492701249803925870490049230124840485f012168048570121589504f16411c0583f0120bc0482d0120a8048270120980682586c0900781f01e05c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05b4600e93c03a4b00e91c03a4301613c0584a01611c0584600e0bc0382701715804b5e016d580595f01656c0595701654e191398604e00393585c4d00585f016168058570161580683502207c08817834d8005a6801298004a5c81495008854012d7805b5d820d5404b5201693405a450128f404a3500e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290a1113d8404d40392d01e4940584a01611805c5d84c97404a4e01290a1215183c5400392d00e4940685d01612805846016db2063640169520d24c0128f005a5681895405a4601691405a3e82c8f40392d8284a4039254844840585a0161580682d01a096083580129b2062580169420645e01717405b4d814d1405a490169040395d7ac564039558105440685d01a1540584a0161196e254628930f523c8044e003934022091fc1245409020123c46c8c003934 15 32767 6 63 11 2047 22 4194303
def cc_22_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8295b5688bc95f8aa0fe5dc4e2b755680a1311aa22c239327008de09bc035886908d201a0134006704c42984130804a5c58f074f00b801000200001 0x1293c04a4b01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484a01211c048460160bc0582701e07c07817012d1803a4f00e92c03a4700e90c0494f01252c0494701250c0392f00e4ac0392700e48c0484f012128048470121180382f00e09c0581f01605c04a4f01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484b01211c0484301a0bc0682b01a09c0682301607c0581b01605c0581301315804b5e01297c04a5b01295c04a530168e6402388fc8d00495f01256c0495701254c079398f84e0039358f44d00592f0164ac0592701648c0485f01216804857012158068358f00d00582f01609c0781f01e05c04c5901314404b4e012d0804a4a00e5740795900e5540795101e4f40793501e4840685d01a1540484a01211804b4f012d1c04b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782301317804b5f012d6c04b57012d4e3a3450129680495f01256c0495701254c0794900e5140793f01e4ec0793701e4cc0792101217c0485a01215c0485601a1163904427c0fc6303701e07c0781701317c05c5b01715c04c53012d7804b53012d4805b4b850d2805b46016d0c05a4f01692e0924a01691c05a4601690c04a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d0164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0585a01615c0585627813c620470160fc0582f01a0b4058270160941301f01e05c05c5a01715805b5a016d580394d8d8524039456cc5040585a0161580684d01a11403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90c04a3f0168ec05a370128cc0384f00e11c0483f0160e8058370160d89c02f18009d8113001a13004b52848d2804a5e01696805a5601294807a4e6d492807a4660090803a3d01e8f00395e0165680595600e549b314a8cc5180393d016168058560480b40782501a0740681584492007a3866c4f003a488408e22d1308bc1322c1448a80522c1348a84d22d2440125722b1545e44f2290140284f004b4f016d2c05b47012d0c04a4283c8e80494f01652c0594701250e3113f8c04ee2e1378a04cc0792d01213c0584a01611c0584626c0fc5f03789c07e260170171763535d012d3c05b4b016d1c04b4301290a0e23a00e5763415c8c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13301e4b40685d01213c0584a01611c058462680fc5e03704007c0781701292c04a4301253c0494b01251c049430164bc0592301213c0484a01211c048460160bc0781f01e05c04b5e012d6804b56012d4804b4e012d3404a5a01295805a4901690405a390168c40394d01e5240394501e5040793d01e4e40793501e4c40592901e4840485a0121580684d01a1149903d1700d620240 15 32767 6 63 11 2047 22 4194303
def cc_22_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x11e79cfbb5916b00c6418c02d124c3893151c2a3803d287418dc31b802bae1fe016a000b 0x12d1c04b4301293c04a4701a8fc06a3701253c0494b01251c049430164fc0593b0164dc059330164ac0592701213c0484b01211c0484301a0fc0683b01a0dc0683301e0ac0782701607c0581b01605c05813012d6804b57012d5804b47012d1a4f34501297c04a5b01295c04a5301293c04a4b01692404a4701290c04a410168ec05a3701257c0495b01255c0495301253c0394d01252c0794901251c0394501250c0494101e4ec079370164bc0592b01649c0592301217c0485d01216804857012158088553281500484f0121340484a01211c0484601a116510440220dc0582f01609c0781f01e05c04b5e012d3805a5901694405a3500e5740795900e5540795101e4d40685d01a1540484d0121280484602211408844016d6805b5601696805a560164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40682501e96807a5600e91407a3e5688c80395e01e5680795600e548039459304f95913201e168078560220b40782501a0740681501317a4f35601297c05a5b01695c04a530169164d23901257c0795b01e55c0495301e5164b13900e4d40792f0164ac0592755c48c0485f3a016808857022158068350220bc0582702207c07817016db20b36081495005a443201520b368016d9005b44012910c7054016d6805b56834d2805b4601292804a4601691404a440168fa0b23d0164e55613100e4b64712900e495531210161680585601a0b40682501e9b1a526000e591a015401e510c60546949a007a6401e9100396c012510c505401e96807a5600e935a824a01e91803a4501e8f95523200e5780395200e5340494a012518079450125124313e54c4c80792e6944b40785a01e1580681d01a05404b5f012d7804b5d012d3c04b4e012d0805a5f92496e0925901695e4825391894404a4f01692c05a4701290c05a3d8548ec05a370168d40795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0793d6dc4ec0793701e4d40792f0164ac0592754848c0885f01a1740885701a1540484f022134e704a02211cc9046022114c40440220dc0882f01609c0881f01e05c04a4f01292c04a4701290c0494f01252c0494701250c0592f0164ac0592701648c0484f012128048470121180582f01609c0781f01e05c04b4601253c0494b01251c0494301213c0484a01211c0484601e07c07817 15 32767 6 63 11 2047 22 4194303
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_18 (Nat.sub p 576)) (cc_22_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_22_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_22_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_22_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_22_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_22_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_22_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_22_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_22_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_22_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_22_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_22_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 594 bds_22 (dagTraceF m_22 s_22 8 f_22) (cur_22 0) s_22 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 224 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_7 : treeBlockF 224 256 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_8 : treeBlockF 256 288 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_9 : treeBlockF 288 320 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_10 : treeBlockF 320 352 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_11 : treeBlockF 352 384 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_12 : treeBlockF 384 416 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_13 : treeBlockF 416 448 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_14 : treeBlockF 448 480 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_15 : treeBlockF 480 512 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_16 : treeBlockF 512 544 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_17 : treeBlockF 544 576 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_18 : treeBlockF 576 594 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nj_22_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_6 (fun _ h1 h2 => treeBlockF_at nb_22_7 h1 h2)
theorem nj_22_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_7 (fun _ h1 h2 => treeBlockF_at nb_22_8 h1 h2)
theorem nj_22_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_8 (fun _ h1 h2 => treeBlockF_at nb_22_9 h1 h2)
theorem nj_22_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_9 (fun _ h1 h2 => treeBlockF_at nb_22_10 h1 h2)
theorem nj_22_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_10 (fun _ h1 h2 => treeBlockF_at nb_22_11 h1 h2)
theorem nj_22_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_11 (fun _ h1 h2 => treeBlockF_at nb_22_12 h1 h2)
theorem nj_22_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_12 (fun _ h1 h2 => treeBlockF_at nb_22_13 h1 h2)
theorem nj_22_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_13 (fun _ h1 h2 => treeBlockF_at nb_22_14 h1 h2)
theorem nj_22_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_14 (fun _ h1 h2 => treeBlockF_at nb_22_15 h1 h2)
theorem nj_22_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_15 (fun _ h1 h2 => treeBlockF_at nb_22_16 h1 h2)
theorem nj_22_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_16 (fun _ h1 h2 => treeBlockF_at nb_22_17 h1 h2)
theorem nj_22_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := block_join nj_22_17 (fun _ h1 h2 => treeBlockF_at nb_22_18 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 594 (dagTraceF m_22 s_22 8 f_22) cur_22) i = true := nj_22_18
theorem lb_22 : LowerBin m_22 s_22 g_22 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffffffff
def s_23 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_23 : Nat := 0x377f77ff
def ep_23 : Nat := 0x40800000000000480088000000000408000000000000322022000000000004404400
theorem epk_23 : ep_23 = edgePack 0xffffffff g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_14
theorem sub_23 : ∀ b ∈ bds_23, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffffffff00000000
def s_24 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_24 : Nat := 0x1557575700000000
def ep_24 : Nat := 0x4200000000000042000000000000040202020000000010020202000000001554545400000000
theorem epk_24 : ep_24 = edgePack 0xffffffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_15, s_15, 6, g_15)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_13
  · exact lb_15
theorem sub_24 : ∀ b ∈ bds_24, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 6 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def g_25 : Nat := 0x15575757377f77ff
def ep_25 : Nat := 0x222820a800004200000040800042000000480088040202020408000010020202322022001554545404404400
theorem epk_25 : ep_25 = edgePack fullMask g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 9, g_22), (m_16, s_16, 8, g_16), (m_21, s_21, 7, g_21), (m_19, s_19, 7, g_19), (m_24, s_24, 7, g_24), (m_18, s_18, 6, g_18), (m_17, s_17, 6, g_17), (m_11, s_11, 5, g_11), (m_23, s_23, 6, g_23), (m_13, s_13, 6, g_13), (m_20, s_20, 6, g_20), (m_5, s_5, 5, g_5), (m_6, s_6, 5, g_6), (m_2, s_2, 4, g_2), (m_4, s_4, 5, g_4), (m_12, s_12, 5, g_12), (m_8, s_8, 5, g_8), (m_15, s_15, 6, g_15), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1), (m_10, s_10, 5, g_10)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_16
  · exact lb_21
  · exact lb_19
  · exact lb_24
  · exact lb_18
  · exact lb_17
  · exact lb_11
  · exact lb_23
  · exact lb_13
  · exact lb_20
  · exact lb_5
  · exact lb_6
  · exact lb_2
  · exact lb_4
  · exact lb_12
  · exact lb_8
  · exact lb_15
  · exact lb_3
  · exact lb_0
  · exact lb_14
  · exact lb_9
  · exact lb_1
  · exact lb_10
theorem sub_25 : ∀ b ∈ bds_25, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a8534066804d009a012c2230a46008c0117062e045c07fb0fe05fc03f807996df51ba137016d82db01b01b2cd4be8883d0041b92205c23740310001 0x3b6001a14400785401b45a01a45601293600485a00785600684e00484200481501f56a01e566007c6a01d46601c45e007c5d003b59003b51007b4600db45007a4600794601914400486a00786600685e004852004849004841004825003c6000dd6a01756601646a015466003c5e00db6a014366007b5e007b5d01334e003b4900db42003b4100486a00d86600b85e00485900485200485100b84e00484200483d004835004825010464006c5e004c59004c52004c51007b4e006b49007b42010341005a3d005a3500f15e004d6e007c6e006c6a006c69007c66007c6201146100cc60007b6e006b69007b62006b61007b5500e354005a4d003a49005a45003a41007a3d00da35009464004b4800cb6c006b58004c68009458006b5800c56a00b566006c6a00a466006b6a008366004b5e004b5d004b5c004b4e004b4d006a4d00ba4504356b04156a03d567031566007c6b02f46a02c46702746600db6b02336702235f005b5d00db5b003b59020357005b5500db53003b51007b4f01834d00db4b00db47012345007b4300486b00486a00486700d06600485f00705e00485d00485b00485900485700485500485300485200485100485000484f00704e00484b00484900484700484300484200484100483f00483b00483700483300482500dc6a005c66005c5d005c5500eb6a00eb66005b56005b55003b4e00486a00d86600383d00483900383500483100eb5a005b56005b4e006b4200485a00d85600383d00383500ec6a005c66005c5e006c52003b6a00eb66005b56003b55005b4e003b4d00393600413400486a00d86600384d00384500483900383100dd6b00ed67005c6b00ec6a005c67005c66005c5f005c5e005c5b00545a005c57005c56005c53006c52003b6b00eb6a005b67005b66005b5f003b5b00335a005b57005b56003b5300486b00486a00486700e86600485f00485b00485700485300384f00384d00484b00484900484700384500484300484100383f00483b0048390048370038330048310fd56b0f05670ef46b0e74670dc45f0cb45b0c24570bd45300496b00496a0049670b516600495f0a515e00495b00495700495300495200494f00494b00494700494300493504806604405e00605600384e00204600481e94445b8b54578ad35b88435784434f7cd34b7b234779534377925b7052576f324f69a24b5a124758024356423f53823b5102374d22334b705b45b05a44505734c0562f904f2ed04b29c04726304321503f20c03b1b903719a03316902f10902b0ff02700102300003f 15 32767 6 63 11 2047 24 16777215
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d4ad40d40d40ce3c83c61c60c60c03c00be18d98c070e7006e15c95a15a05815613703413403211cb106100027001 0x484078ad1011f1f9be0db705a4f8f85f03c3e04870160b8121401eb63616c090c016db1a8b604860090c0d89b1a9300486009ad8f15b9da373a46d726dc16db42db603b690b6cae0d881db083b603c69a54d15b9373416e662d8c81b8243684869090ca121882430848601609c121083e32b045e0f8ba16d742daa87b4d1b68a1a17824290684e090921210824208482509080b95a03e342d27c0f0f8121c03c3204850140981210034260f0440d8b81f5b95a2caa36d2e6ca16d342da2a926e500dc121a4243104861090aa381505027048420904a1216024202657c0baf0175d12ab807c782e8e80ed602daa14344484f8121401e360db680b6c84cd503d220486007ad8851b02dae0db500f0d81218024281b154 12 4095 5 31 11 2047 19 524287
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf02bc0af02b81a03a800a0027829e025889602541950250194024c193024c09302481920220a6395881563120e1ab850612080510100001 0x5c45405d7c0bd7805d740bd705f56406c78154745e46403b7805b745d364048685b05c0485003b605816c05c7c03c705937c03b785737403b705636404868543545236c5046c4c15e5346d0b465514554f3664e3654d3554b35404b4e04b4d4a255a446fa346d9c46b06c6996467314658e46306c61864558536f05b6d8236b03b697f36705b657736303b61703556934f6034b5a347553430486b0486a0486904859048580484f4904e0484b0484704843048420483f0483b04837048330785406d6e4746e06c6d06c590bb6d0bb6505b4d05b450486904861048550785406d6e06c5905b6d03b6905b6503b6106b4d0bb450486d048690486504861048550785406d6b06d6a06d674656606c6b06c6a06c67454660bb6b0bb6706b5f06b5d06b5b06b570bb5506b5306b4f05b4d06b4b03b4906b4705b4506b4303b410486b0486a04867078660485f0485b048590485704853048510484f0484d0484b04849048470484504843048410483f0483b04837048333c6742b5740c06c048600684c048400936404b4c2e5653c4651f35d1635505b4d03b4905b4503b410c05e048524204e0484d048490484504842048410484004840 14 16383 6 63 11 2047 20 1048575
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa413ce70ce0949282323d9782f01e03c0744e815fa925029c5382704685b4a1131260484900e41c034406800 0x3f1b67b344f2268121601db47b364e86a8121601db479364e66a8121601e3c7d474e48c816df3e1ae7a354f0268121a0241c04858e8689cc4d01eb77646dbe8cbd4d781dacf2352076a3a0d2ae9a37126e090d212184242d4a04e090843291358a203c580b6d81b1a0d2326b454090b01b5e0f2ba6f564dc8f8171e36a3a05c70d88c816df01db80ca44d4288121a0651a64134076b0121a01db405b64c86a812163112c03c780b8e9a119339be03b78cc6e80edc329b20ca34c6268121a0241c61034 11 2047 4 15 11 2047 19 524287
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a619879619419219018e178b7807237017006846806044e94e04e04e04a24a04a04a02911c61a11a01051000e1007 0x9e354a257c06d70a04749f464048689d04c048400484004848048580484804c6406e7c9b57c3b46c944609a37c993700ca7c9817c9707c04870048589546c92344901440485806c68924648c4540485806c68904648b4540485806d78945748a5643a47c93348913448f14404868048488c3448b14406d6e8d45e06c598a45206c518936d5f3656f34d5e3458826e8706e0486904862048610485a5104e0484203d7c8437805b747536404868048587e3548447c03c7005b7483364048680484803e7c8157c05b6c7d3600ca7c8017c04858 12 4095 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb18ca7619d0828404202100fc669aaa55446a204b322991408053f09f04dce6e03511a04d006612b40ad83cc0aa0408200008000 0x3c5d03c5a07c5603c55bf36a5736605b5e03b4e0486a078660685e048520383d0483903835038310482503d6d03d6a07d6603d6503c7ac047607c6e03c6d03c5e03c5d0497a079760696e049620394d04949049450394104935550760686e078660385e038560384e0384c03846be0440481e06d6504c6504c6406c5e06c5d0bb5906b5106b4a06b4606a460694606856068460c84404c600f03404c6004c50b936c0ea6c03a60b806c06d6e04d6904d6204d6104d6007c5e06c5907c5206c5107b4d0db45bb26eba06eb70660785e0684e0784c078460e0440383e0d83604d6e07c6f07c6bb146907c6707c63bc461b64550db6f07b6b07b670db6307b4f0db4b0db4707b430c86e0784e0d0460383e0e83604d64520640c854b447c06c68b327c0b074510640a05406d6506c6506c5e06c5d068560684606c68b027c4e0744d064a70444c044a846c06d6e04c6906c59ae26ead0664b05408046ab27c4a064a8464a8358a946a4e46606b6aa736604b5e04b5d06a3d0ba3506d6bb256706c6bb146aaf467ac46604c5f04c5e04c5d0bb6baa36706b5f0bb5b0bb5706b5306b4f0bb4b0bb4706b434906607056a604606d7ca24783b4748d46404868048583b456a045505b5d03b5905b5503b510485a048595304e048429545405b6c03b60a116c04860 13 8191 5 31 11 2047 20 1048575
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8282f24d9b2b301628ec4057a3ab8f5700ab0d5602ac055809559280a2c945808b00fa714ab2900482890010082000391c7008c0802d605000028000 0x5a4407d6adf566de46a6d46603c5e07b5a07b5605b4507a4605a440486a078660685e048520484d0484904845048410482507e7ae567607d7ae457603d6e03d6d07c6a03c6907c6603c6107c560dc5507b56e335407a56e02540497a079760696e049620495d04959049550495104935690760686e0686c07866180640585e0585c07856dd0540384e058460481ed61340cb44d5244db07c05874680640384cce044048680497807974d907c66074650640384c0e84403c6a0cc660496a0c9660b95e049520493d0493a0a936049350c8660d8560384e0a83e0481ed606c058646405403c6ad546607c5e03c52d42360496a0d9660b95e049520394d0494504925630660685e0d8560384e0384c0384604044d303ed20360481e62064d036a07b6604b5e04b5207a3661066078560384e0783e03c6ace46603c5d03c55cd36a6636605b5603b4e0486a0d8660383d04839038350383103d7ada57607d6e03d6d03d6503d6203c7ad84760dc6603c6503c5e03c5d03b46d734403a46d12440497a0d9760b96e049620395d049550394d0394a04949049480394604945cf1440394104935600760686e0d8660385e0385c03856030540384e0384c03846cc0440481e0ab7c0797c04970ca07c058745f0640b85c170540384c058440d964c807c150745e0640b85c058540384c05844c607c058745d0640b85c058540b84c140445c05407d6ac456604c5904c515b0660785607846058360de7ac96760dd7ac757603d6e03d6d0dc7ac547607c6e07c6d07c5e03c5907c5203c510497a0d9760b96e0496dc316c04969049650496204961049600b95e049520494d04945049355a0760b86e0b86c05866058640685e0b85c0d856120540384e0384c05846058440481e0ab7c07964c107c5707456064 15 32767 6 63 11 2047 20 1048575
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8122e479c8037c56c8cd025a0032866308c4097452e415c02ae291719c5a38806920cc197882e825d00a650d9d1a822d204e3060f0c0014100490002 0x7d6507b5d0db5505b4d03b4905b4503b410685e048520684e0484d04849048450484204841048400482507e7507d7507c6d0dc6507c5d03c590dc5503c510696e049620695e0495db115c0495904955049520495104950049350686e0686c078662f0640685e0685c07856fe0540384e0d8460481e0587cfc074890640b85c2a054f817c04970bb1543707488054290440a96e0496d0496504962b314e049420a8662d0460481e04e7c06d6cf827c32074870542804404c6907a6e078660784606d6cba05405b6d03b6905b6503b61e634dc83450486d048690486504861b9054b80442e57cf347c0eb7c03b703726cf217c048703206c04860b705407e7e07d69fb47d03c79c947503c71e545dc7455fa37ef937cf717e0497df617c049790497504972049710497004965b6164b215e0495204935f507ef407cf107631074860640685e4605c2c056270540384e0e8460481e03d7503d6a0dd6603c7507c6e03c6a0dc6603c620b96e049620394d049490494503941049350b86e0d8660385e0385c038560e8540384e0384c038460e8440481e049680796404950760742606cee0640384c058440587471054058340496d04965ab14e049420a86624046058360481e03d6c2646d06c69e946506c61db34ac63460486d04869048650486103e7eed57d07d79c957507d7103c69da45ac5456ec37eeb37c0497d049790497504971aa15e0495204935ea07ee807c0587605874700640b85e230560384e0384c05846058440481ee21440cb54e125407964e607c1e0746f0640585cdf054079640e87c6d0746c0640685c1d05407d6a0cd660496a079660695e049520494d049450c8660685e078560784e0383e058360481e07954e206c1a0646b05407d6ae156612a460496a079660695e04952049256a0660685e0685c07856190541084e128460383e058360481e05a4407854 15 32767 6 63 11 2047 20 1048575
def cc_25_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc591b836b7c1b40fb343b340af50af40ae44ae40ae40ad05ac04ac00ab04a69298b8941292088d927fb872f367ad5d2a52aa46713fda33f0282f187f0d6c0035 0x1b5b8098d206c5902db680eda40b6ca03b6104d368269940d49a09a45024368121a4090ca048610242a81e1500dad606d670363581b1a80d8cf1e4660262f813178098ba0bb6b05db381ad7c0d6b606b57035a981ad3c0b69a06b4b01da481ad1c0b68a06b4301da082699c0d4be06a5d0352b8269540d49e06a4d035238269141347e09a37024358121a8090ce078660242f81216c090b204857024298121440909e0484d0242581211c0908a0483f0241d8120dc09066048278cb3a45d596328ca04c5a02da680ed240b68a03b4104d2e8269541349a09a45024268121240908a048418cab40331f00f4f91956e066370331b40b6da03b6902db280ed84194dc07a6d03d3601e994134c409a4d04d228121b4090ca04d788bab402a9f00f0c91557c02ebc0175d228ae00aa7c01e36036da00b6c80aa4401eb64451b00b6b80db50026b701f1b80d8d407c6603e3101edb80f6c407b55025a7012d340b49a03a4902d2280e9040f29a0794503c9e8264d638ad71b56a8d2b3c615980f8d7164670262f813178098ba0db6b899b3c48d7c0b6ba0db5b01dacc40d5c0b6aa0db5301da881ed3c1b6960db4703da182699c134be09a5d03d2b81e9540f49e09a4d04d238269141347e09a37024358121a8090cf0f0660242f812174090ae048550242981213c09096048490242381210c090820483f0241d8120dc090660482d024138120940b8ba05c55075b503ad980b6ac05b5501da7012d280968c03b4203d1e81e8d4090d40d86601c1e8120e40706a04831075ad016d580b69c06b420242d0361580707a03835076350171980b8bc06c5202dab00ed540b69c03b4d01d1e8268d40726d0c134024350361980709a038450241c80e0c41bad60ed6702e3583b1a80b8ce05c6602e2f8171780b8b70d45a02e2b8171580b8a606c5201db5816d9c0b6be03b5b859ad016d5c0b6ac03b53025a7812d380969a09a6704d2f82695c0b49e09a4d02d238169140747e09a3d02d1b8168d4090d60486a0243383a198090be0485b0242b81214c0709e0384d0242380e114090860383f0241d8120e40906e038330241881209ecead761567b0235d6919ea48bf4345b9ea2bcd914c136ce09b5f04dab826d3c1368e0496b024b501259e622cc0495f024ad81255c092a60494f024a581251c092860493d0249b8124d4090d60486a02433c7c198090bf1d05e0242d812168090af0e056024298121480909e0384e024258121280908f0a0460242180e1080906e098360241a81f9f80fad20dc7d01e3c8371d4078e207c5d06e2a81edf80f6fa07b7c04dbd01ede4136f007b7603dba81edd0136e407b7104db801ad780f6b407b56035a900ed381369407b4601da10269f4134ea07a5d03d2d01e958134aa0ca540251f0128f40f0fa0487903c3a8121c40f0ca078640241481208407cfc0dd7d03ebc8375d40fae203c6906e2d037158196fc07b7d03dbe016de8136f205b7802dbb01edd40b6e809b7204db8826dc0176bc09b5a065ab026d480769c05b4a02da300ed08134fa09a7504d2d0329581349a09a450251f0128f40f0fa0487903c3a8121c4090520482103eb701f1bc0f8da07c6b0363481f19c0f8ca07c630363081edbc0b6da07b6b01db481ed9c0b6ca07b6301db081ed3c0f69607b4703da181e9bc0f4dc09a6d03d2781e9280f48e07a4604d1f8268dc0f0de0786e03c3681e13c09096078470242181e0fc0907607837024198120ac0dad606d670363581b1a80d8ce0cc660362f81b1780d8ba0bb6b05db381ad7c0d6b606b57035a981ad3c0b69a06b4b01da481ad1c0b68a06b4301da082699c0d4be06a5a0352b81a9580d48e06a4604d228268fc1346e0486b04c3501e19c0f0cc0685f0242d81a15c090a6068470342301e1140f07e0483b03c1b8120cc0905607c5b03e2d01f15c198ac07b5b03dab812d2c0f68e07b430652d83295c0f49e07a4b03d2381e90c0f47e07a3b03d1b81e8cc132ae0794f03ca381e4fc0f26e0992f04c9381f5ac19ad407d6703eb301f1ac0f8ce07c5f03e2f01f174196d60cb6703daf816d740f6b603b5903dab816d540f6a603b5103da781ed2c0f68e07b4304d3381e97c0f4bc09a5d03d2781e91c1347e09a37024358261a80f0ce0786603c2f81e1780f0bb0405c03c2781212c0f08e0484303c1f8120ec0f06e048330241581f5ac0face05c6b0663501719c0b8cc05c5f02e2f01716c0f8b405c5702e2b01714c0d8a403b6b02db3816d7c076b605b5701da9816d3c0b69c05b4d04d3381e97c0f4ae05a4f02d270269340747e05a37024358261a80f0ce0786603c2f81216c0f0ae0485302c278161380f09a0383f0241d8160dc070660482b056b582b59c0f8d607c6a03e33833198196d60cb67055af82ad6c156ae0ab5303da781ed2c0f68e07b4303d358269a80f4ce07a6603d2f81a978094b604a5903d2b81e94c134a404a510252801e93c0d49c07a4b03d2481e91c0f48606a4203d2081e8fc0747c07a3b03d1b81e8cc074640486b04c3501e19c0f0cc0785f03c2f01216c090b20785702429826148090a20784f0242581e11c090860783f0241d81e0dc0906604d6e03e3781f1ac0f8ce07c6303e2a81edbc0f6d607b6703db181ed3c0f69607b4703da181e964134b007a4f03d2701e92c0f49407a4703d2301e90c0f48407a3f01d1f01e8ec1347407a3703d1b01e8cc074640796f03cb701e5880f29e0794a03ca381e5181327e09937024978124b80925a07d6b842b38371ae0e8ce07c5f06e2d83715c0f8a609b6b04db501ed9e0c6cc07b5f829af01ed6c136b407b57819ab01ed4c136a407b4f01da7026d2c1369407b47811a3026d0c0768409a6703d2f826968134af0125604d2782691c0947e04a3e0251e8121ac130d4078678003301e17c090b6078570242981e13c0909607847024218120ac0905204821 16 65535 6 63 11 2047 21 2097151
def cc_25_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa70518da30043c987030039fe0bad45de0bb0172127da491a69a4ac995022a005304a601442241248008a18f091e0034206608c42188030045040028 0x9f83e0161d01bcf54167606ebd5015d807adc03d6d06e3d4f91d80f8dc07c6d03e2f00f1640f8a403c5104db6826d94092f40d976024b68125a4092ca04961024a68125140927a049350243d4941d8170dc0486d05c360121a8090d20486802c330121940b0c804862024308121800d0bc0485a06c2b0121480709c0484d01c260121280b08c0484502c2200e1080f06c04835055be0125e00f2e8079649e03e0121e2480e80487091832488190078b407c569d1b501ed98090d5210660342f0121480709c0384203c1f0120f40f04c04825025a200f1680f8ad3836a921b3016d78096b404b56025a900ed380769403b4601da100e8f40f46a0486a03c3300e0f40706a0482d0241280f5b407ad407d6601eb280f1ea768ec07c6e01e3680f178078ba03b4d04da28125e80f2ec0394d01ca50125240929003946024a2ce4510072820493d0249a8121ea400ec0686e0243501e198090c40385e01c2d00e158070a40384e01c2680e13007094048490242400e1180908b3704401c2100e10407080078360241a832db00f2d804d69026b081f1780f8a407b4d06da28329b8134c407a4d04d22cd41b8090d5340660243101e178090ba0684e0242501e118090840383e0241d0360d80706407826024128135b80f6d207b6103daa81ed340d69207b45035a08169340749205a4501d2081e59409adc07c6f03e3581f19c0f8c73345506db781edac0f6ce0db6303da7836d2c1b68e07b4303d3381e93c1348e09a3f04d1b8121be640dc0486d0242781e138090960484a02423c3c11809086048420241f80e0f8090760483a0241b83a0d809066038320241381e0980904a06d6e026b481358809ac204d600662f01b164198a406c51979a6c98d14194dc09a6d04d328269881349a09a4502434812184154892c144026b04b1150090b12f5640663e0171e25c8e805c7096a3202a912562880486801db4016d90090b003c7802e3a032df0076f12937401db802a8d2502680486802ebe02f5e00bae80bd709323200ede00b6e80486803d3600f580090d122258065be00ede2486e803b70919b20121a00907121034026b70331bc198da0cc6b0363483319e308ca0cc6303630cc1154196de05b6d065b580eda4196ce05b65065b180ed865469f2734b929a3c80d0c134ce07a6504d2a82693c1348e09a3f04d1b812164090b00484f0242581211c090860483f0241d8120dc0906604827 15 32767 6 63 11 2047 21 2097151
def cc_25_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x95892a06540474d7956ee11d0339826730ce019812d9641e68204fc21f803d087a00f011d823b007408e8015202a0052088480279048004140020000 0x4541b0090d15f064024300139f22a8da06c69ae23281b184076d35134a9f9a301e9b40f4ca09a3d04d1a8121b4090ca03e7eaf2be81f5e682aea07d7101e34d4116a7c8ac0cb7e04dbe82adf0136ea09b7204da6826d14092fa04979024ba8125c40927a04935ae83f0121f6b60f80487a0243c8121e00b0ec0487502c3a0121c8090e20487005c2f01216a260ac0485201c270121280b08c0384204c1b0120d4156a95725403cb24bc1900f2c80e87c0243c4b81d0090e12d06403caa4b01500fad55756604d2504a918092d40796602496812494090d52b0660342f0121680f0ac04852084270121282508c0484201c1f0120e80b06c0383203c130120940769155144aa2354b9198078bc04c5a0262b00f1480f6b407b56025a680ed240b68a03b4103d2681e9280f48c07a450243501e1980909a04845024168120940fcf55967603ebd5615d807adc03d6d03e3500f1a40f8cc03c6103e2b0371540f6ba07b5a03dab026d54156a807a56ab12a0125e80f2ec0495d024ac812554092a20493d0249a8121ea540ec0686e0243501e198090c40585e0242e816170090b4048590242c01e158090ab5305402429012144090a00384e0242501611807084078360241ad344d0156894c244a883e0161d29e0f8048789483a0121c29a0d80586403c1e5280b2942680792401e355311980f8bc03c5204d1d52c8d8092d40d96601ca68125140925a04925024354a01980d0bc0485a06c2b0121480709c0384d01c2600e1280708c048458602200e10a9207c0483aa401b0120c80f04c04825025a25184d28a6d529366025af012d680b6ac04b5201da700ed280768c03b4201d1e81e8d4090d40d86601c1e80e0d407af55057603eb700f5b407aca03d6201e3d5391d81b8cc03c6501e2f00f1740769a03b4a01da3026d141568803a46a39220125e81b2ec0395d024aa80e534092920494501ca08124f40926a0487a9383b01a1b8090d40d8660243100e178070ba0385c01c2d00e158090ab0b05401c2900e1380709a0384c01c25012124090900384602422d10110070840384101c2001e0d80906a0ab7ca103e0121e00b0e80487006cb24981900709805844 15 32767 6 63 11 2047 21 2097151
def cc_25_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe5de55fca07454e881bd537a06f01dd83ba073116486b0e3408650c431c79b2f205d63b80b63b2a87d3471ca839006c18d21978b2b8e28bc0140000 0xfad60dd6702e358371a80b8ce05c6602e2f8171780b8b60dc5a02e2b8171580b8a606c5201db5836da80b6ce05b6602daf816d78076b605b5701da981ed48090d60986a03c338361980f0be0485b03c2b81214c0b09e0784d0242580e1240b08e0584501c2180e1040707e0783d0241d8160dc0b06a0383303eb701f1641b6da03b6906db280ed840f69a0db450953684a9a4254ca12a6103d2684a9140f28d7314403c368121a40f0ca0486103c2a81e1500903203d6e06e3681f1a41b8ca07c6101dac836d281b68d7c26d09534ddc994254c20da3dbb11a8365180f0da0486903c328121840903212d6e0963681f1a4258ca07c61bd1b680eda6ee6ca03b610952c84a9282548c12a3aba91b04a5180f0da0486903c32812184090320a96c0953000e982f08d57746603e2f0371681b8ac07c5206db55d8d980f6bc07b52095a7036d34254d57526603d2f01e9480749c03a4d01d1f04a8e4074640da3106d18036558130d40d86603c268121240f08a0484103c1e81e0d40f04a0481903e2f032d240f08a0784403c1f0260c8198b60ac5703dad81ed680f6af7335606d2d83695c1b49e0aa4b0552383690c0f47e07a3b03d1b81e8cc252b612957094a781e4fc0f2760793703c998364bc1b2560d92706c9181216c130b40785703c2b01e13c0f09c0484b0242481e11c0908609842024208121000f07e0483b03c1b8120cc0f05e0482b03c1381208c0f02e07c5bbea2b836d6ef66ae07b4f06da5836d1c0f68612a5bbc92b81e93c2549612a4703d218368fc254777423706d19dc8518090b60985a03c2bdbc1580f09e0484b03c2381210c0f07e0483b03c1b8120cc0f04e0481903daf81ed740f6b607b5703daa81ed4c0f69e07b4b03da381ed0c1b4be0da5b06d2b83694c0f49e07a4b03d2381e90c0f47e07a3b03d1b81e8cc0f29c079360262f01ed7c0f6b607b5703da981ed140f4be07a5b03d2b81e94c0f47e07a3b03d1b81e8cc0f2be0795b03cab81e54c0f27e0793b03c9b81e4cc1b25e0d92b06c9383648c0f0bc07836026b701f1bc0f8d607c6903e3381f18c0f8c207c5503db781edac0f6ce07b6303da781ed2c0f68e07b4303d3701e9180f2cd7015403ca701e5180727c0d936b780a01f1b00dadc04c690362c81e91ada2cc0c96403ca301f1b40f8ca07b6d03db5032d980f6ca0cb64025a7012d340f28c07936036b581f59c0d8d607c6a03e33db1198098be04c5e0262e82edac1b6ce06b5f03dad81ed5c0d6a606b4f03da581ed1c0d68607a5603d235ac5980f2ac07946820a201f5af2aace0dc6bc923381f17c1b8b60dc5703e29e38d5b0e4cd8325ebf92b00e93afc48d71124024358261a80f0cf6e06603c2fda8178090b607857024298261480f09e0484b03c2381210c090720982503eb28131680b69a03b4902da280ed040f4ba09a5503d2681e9140909a04845024168120940fcea07d7503e368371940f8ba03c5906e2a80f1440f6da09b6503dae826d54092ba04959024aa8125440927a04935034370121a80f0cc048620342f0121740d0b80485a0242c8121600f0ac04855b402a012148090a20485001c270121281b08c0384203c1b0120d40b0f804878b303a0121c007098058440273e01b5b26a0a804c6902db680eda40b6ca03b6103d3681e9941349a09a450243681219409cf91757c0663e01e9f0194d809a609a02a01f9f80fad36547d01e3cd051d4078e35945da022a832df8136fa0ab7c04dba826dc8136ba09b55024be8125e4092ea04971024b2ccc5900927a04935b203f0121f6c60f80487a0243c8121e2c40ec048758c03a0121c8090e20487002432cc01900d0bc0485a8b02b0121480709c0484a0742300e1080f06c0483501eba80f5a81bacc03c7503e3700f1a81b8cc03c6201dae826d540769a09b4501ca68125240928a039410249e8124d4170dc0486a06c33012188070bc0385a01c2b00e1480709c0384d01c2600e128090920484801c230121141d0880384201c2080e1001306c04835 15 32767 6 63 11 2047 21 2097151
def cc_25_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x93828c1e836377af67ff6742648b644162c65a235a00578a509c50414d0d47d53cad3b45384c368735453405308e27a42741244c210d153014c110520cce0033 0x242e8121540fadc07c59cf9b700edb73c6d803b6901db280ed88076c203b6001da680ed14134da09a6504d26826914232da1196908cb28465841729a11945024368121a4090ca048610242a8361500707a048350262f01ed7c0f6b607b5703da9836d14074be03a5b01d2b80e8fc0747603a3701d1982657c0f2b60795704ca981e4fc132760993703c9980e4bc072560392701c9183617c0f07e0d83b06c1b81e0cc0705e0981f04c0d82605c130260bc5bcea2b80ed6c076ae03b4f01da580ed1c0768609a5b04d2b82693c1349609a4704d2180e8fc0747603a3701d1984656c232ae0b94f08ca584651c172860393f04c978264ac1324e099230242d812168090af9c0560242781212c0908e0484301c1f80e0f407076038370241a8120bc09056048270241181206c17ad7b256701e3580f19c078be03c5b01e2b80f14c136d609b6704daf826d6c136ae09b5301da780ed2c0768e03b43024b58125a8092cfb1166024af81256c092ae0495301ca780e534072960394a01ca380e5180928a0493f0249d8124dc092660386b01c3500e19f540cc0385fd302f00e16c070b403857d002b00e14c070a40384f01c2700e1340707e0383b01c1d00e0dc1306c0383301c12e6c0900703e0481e01c0ee449100f0a805b6d01db4816d94076c207a4603c368121a40f0ca0486103c2a8120a40f0a807d7ccba3e01e1f00f0d80986003c2a01f9f80fad20dc7d01e3c8371d4078e207c5d06e2a81ed5b206a99927ecc13e6589db024e806a5ec292e01e95b004a803a4e06d235f44900f0fc0787d03c3e0121e40f0ea09872024388121c00f0ca0786403c2f01e148090720782506e3681b1a41b8ca06c6106d2301e1b4090d207865024308120a407cfc0dd7d03ebc8375d40fae203c6906e2d0371581b6ad9427ec993e0169d80b4e80ba5e06d2b00e9380749805a4602d225ec4900f0fa0487903c3a8121c41b0bc098520241c8260940f08807d6e0662ce449b81949c03a3eb989201e1b8130c40785503c2a01e138130840782503e35033198196d40cb6606d2e82a9540747203a3104c3501e1980f0bc0785d03c2e01e154130a40784e03c2101e0f80d07a0683504c190335ac15ace07c6b03e3501f19f208cc0db6b06db3836d7c156b60ab5706da981ed3c0f69607b4703da1e2099b1e4bc06a4e01d1f5c8490090d60986a03c3381e1980f0be0785e0242d8121640f0ae0485304c29012144090a00784f03c2701212c0f08e0484303c2101e0fc09076078370241981e0940daf807c78c123a01e1900f0a98245603e2a816d74076b205b5501da881e1940f0c80785603c2a81e1380f08406e7c03ebe6091b00f8c00787c0243801e15007af80db7802dba0361900f0a803e7c06ebe016db01b6c00d854066348331640d6d206b6101d3480e9840f0cc0786503c2a81e1500f09c0984203c1f01e0cb1a8df8c46d03e3581b1a7168cf8146503e3181b187146de05b6d06db580eda7126ce05b6506db180ed840f69e0db4b06da381ed0f1048c078670643301e1940f0ab7005403c27dac1380909607847024218261080f07e0483b03c1b8120cc0f0a806d6ec323701b1b4076d203b6102da6816d140d48c0786d03c3281e1540f0a806d6e0362c816db4076d205b6501db081a9180f0da0486903c328121840f0aa07854036b581b5a80dacf855660363581b1a80d8cf8446605db582ed9c0d6be06b5b05dac81ad5c0d6a606b51035a7816d340d69603b49035a3816d140d68603b410352b01a918090d60986a03c3381e1980d0be0685d0242d81a15c0f0aa048530342781a13409096048490342381e114090860484103c1f8120ec0f06e0483303c2a01f5bb048dc07c6d02db680eda40b6ca03b6103c3701e1b40f0d80486903c32826188090c20785503c2a01e1380f08407d6e03e2c80eda4076c205b4d02da281e1b80f0da0786504c3101e1540f0a80784e03c2101f5ac0fad407d67c0ab301f1ac0f8d407c67c0233036dac1b6ce07b5f02dae81ed6c076b207b5702daa81ed4c076a207b4f03da5836d240f68e07b4303da08121ac130d40786703c3301e17c0f0bc0785d8202e01216c090b20785703c2a81214c0f0a40485103c2781e1380f09a0484b03c2381e114090860784203c1f8120ec0f06e04833 16 65535 6 63 11 2047 21 2097151
def cc_25_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa802d2a2e65611f27825ab94fdc30edc8a6d81b5235a802d0875a5c270c5310e950748c3a46012300859836591b004c8205b911c630e20070022f1217408944c02900002 0x6b4e01ad080485501e0f80483d01b17806c52016d5803b5501ed3803b4d00e4d9be1340121940784e01213405c5f03b17807c5b70116805c5703b15807c536fd14805b5f00ed6dbd35a016d5c0eb5600ed4c04b4f012d3804b4d01e97c09a5b02695c07a5302693c09a4d01692c05a4702691409a4300e8fc05a3b0168dc03a330121940485f01216c0485701214c0484f03a1380484d00e0fc0383e0120ec0383300e0c80482f0120ac0482701208c07c5f01f16c07c5701f14c05b5f01ed7803b5b00ed4c07b52016d3c03b4b01ed2805b4701ed1803b4300e96c07a4f01e92c07a4a01e91c07a4601e90c04a3b01e57c0795b01e55c0795301e53c0794b01e51c0794300e4fc0593b0164dc0393303a4bc0992b03a49c099230135b807c6f01f1ac07c6701f18c07c5500edac03b6a00eda407b596ecd6005b4f01ed3807b4b01ed2805b4701ed1807b4301ed0805a6f01e9b803a6b00e9a403a6301e98803a6101693c03a4b01e92805a4701e91803a430128fc04a3e0128f40796f01e5ac0796701e58c0794f01e52c0794701e50c0793f0324f40593b0164dc0793501e4cc0392f0164ac0592700e48c07d6b81959c0ec6b8151a805c6780119805c5f7f517807c5b7ed16805c577e915807c537e114803b6b016d9c05b5f00ed6def35a016d5ded35600ed4c04b4f012d3804b4d0269addb26701e97c09a5b71095c07a5370c93dc124d01692c05a4740891409a4300e8fc05a3b0168dc03a330121adbc06a01e19dba06601e17c0485b01e15c0485300e13c0384e00e1340383f00e0f80483b0120e40383300e0c80483101e0bc0482b01e09c0482300f9f00d95400e1e1a40746b0151a204467c0900496d0125940586600e1940384a02e118038256780900481e00e07403e7c01b5b00d85400f1a403b6d00eda403b6500ed8409a6d02699409a4d0269140486d0121a4048650121840d85400f9f00bd7c6d11f003b70690db003b6003615007e7e01f5a5b847e00f1f5b747c00f1e403c7500f1c803c7100f1c003c5d00f15409b7d026dd409b5d026d540497d0125e4049750125c4049650365900394d00e52803946012515b607e00e1f5b507c00e1e80387900e1e1b307600e1d5a307400e1c80387100e1c0038656ac1900685e00e175a805c00e1680b85600e155a105400e1480384e00e1340383a0260d8038256740900481e00e07404d6e01f1bc07c6b01f19c07c6303715403b6f00edb403b6b00ed9c03b6500ed3c03b4b00ed1c03b430269bc07a6b01e99c09a6301e93c09a4b02691c07a4300e8fc03a3b00e8dc03a3300e1bc0d86e00e1b40384f01e1380384b00e128038470361180384300e1080383f00e0f80383d00e0bc0382b00e0a8038270260980382300e0559c01401b5f003d6802f1e1a54746b519004868012161a545602f15403b5902697409a550121680485901b9f00bd7c6951b00bc6003adf003b7001216006d6e00f5a403d6200f58403d606b517806c5902f14806c516b0db803b6900ed8803b6100ed3403b450269b409a6502693409a450121a4048610121680383a00e0d803d6e6c11bdaf46d02f1ac06c696b919da346502f18c06c616ad15403b6b00eda403b5900ed3c03b4b00ed1c03b430269bc09a6d0269ac09a6702699409a6302695409a4f02692c09a4702690c03a3f00e8ec03a3700e8cc0486b0121a8048690121640485801213c0484b01211c0484300e0fc0383b00e0e80383700e0d80482f0120ac0482701208c0785401b5b9a946e01b1b406c5900eda403b6100ed3403b450269b409a6501a93409a450121a4048610121540785401b5b803c6901b16403b6d00eda403b6500ed8409a6d02699406a4d0269140486d0121a4048650121840485501e15006d6b01b5a806d676a159806c6b01b1a806c6769d19803c5f00f17803c5d00edac03b6700ed7c03b5b00ed6403b5700ed4c03b5100ed3c03b4d00ed2c03b4900ed1c03b4500ed0c03b410269ac09a6701a97c06a5d01a96c06a5702695406a5301a93c06a4d01a92c06a4702691406a4300e8fc03a3b00e8dc03a330121ac0486a01219c0786601217c0485b0121640485701214c0485101213c0484d01212c0484901211c0484501210c0484100e0fc0383b00e0dc0482f0120ac0482701208c03d6c02f5b9a546e02f1b5a436e00edb403b6900ed9403b6200ed8403b600269b409a6502693409a450121b4048690121940486103611007d6e00f1a40bc59688db803b6900ed8803b6100ed3403b450269b409a6502693409a450121a4048610121540d85400e0f40483502f5ac0bd6a02f59da356601f1ac0bc6a02f19da146600f17c03c5e00f17403b6b00ed9c03b5f00ed7403b5b00ed6403b5700ed5403b5300ed4403b4f00ed2c03b4900ed1c03b4300ed0409a6b02699c09a5f02697409a5b02695c09a5502694c07a4f02693409a4b02691c09a4501e90c03a3f00e8ec03a3700e8cc0486b0121a8048670361980485f0121740485b01216404857012154048530121440484f01212c0484901211c048430121040383f00e0f40383b00e0dc048350120bc0482b01209c0482300f5b00d844 17 131071 7 127 11 2047 22 4194303
def cc_25_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc800c800c683aeb0ab86aa82aa80a609a600a4049f0a9c069b819b8099848d198c8181968082808074197400740074007302708550413aab329016390c930019 0xef1be00edc3ba269eb57d03ebcf5d5d40fae20ec7e02e3e8171f0158f40ec790563c02b1d80b8ea05c74f523903b1c7d08e00ec5ef2a2d03b15bc28a40eb7e02dbe816df0076f205b75ef9b900edc4076e1dc35a075ab012d380969a09a5ae292b0269341348a05a3a02d1b01e1f4090f2078750243880e1380709a0383e0241c80e0c80906205c5c0662c017153a48a00785c0242800ed000906005c7c0563c0171d3b28e005b7c01db87605f00f0f804870e723c7591c01549807864075b602ada0156c9d2360e71ac01ad40154780787403c360121800b6d806b500351e01e1b0130c00483002418017180076c1d116c0243001f1680f8add236ae81b3016d780b6a403b4e025a5012d180768406a3d0351a8261a80f0cc0384e01c2100e0f80707a0483901c1a8260c8090620483003c1681e0940f0c805c5d02e2af38da80f6cc05b5d02daa8269ab904cc07a5e03d2e80e9380748407a3a03d1b0261a80f0cc0785e03c2e81e154130a40782d03c12f1c9500f0a805c5d02e2a81adab986cdcb35e035ae81ad340d68a09a6ae313301a9780d4ba03a4e01d2101a8f80d4640986a03c3301e1780f0ba0785c03c2a8261480f05a0782501db071c950156f1c9370e41a4718d00074e1da67aebb3b01f5ebaaaedd447a03e3b01f1b80b8da05c6c0563501f1a4158d007c6602e32817193a68c407c61e7a3001b1780f8b407c59e6a2c01f1580d8a407c51e5228016db4076d205b6501db081ed680f6ac04b4e025a68269eb8a4ec07a6e03d3681e9780f4a407a4e04d2682a9300f48a07a4201d1f00e8c8130f40787603c3701e1b40f0d80486903c32826188090c20486001c2700e1340707c0483901c190120c40f05a07825076bd0175d80badc07d6a02eb301f5880f8d405c660262f0131741d6f40eb7603db701eda80f6cc07b62025a5012d180768407a6a03d330169680b4b005a5602d2a8169500b49405a4602d1b0168d4130f40787601c2f00e1740709c0484901c210121040707a038350241881e0b40f04a0cd6a066b302b1780f8ba05b5d02daa8169740b4aa07a4d04d228261a80f0cc0785d03c2a81e0b40f04a07d6b066b380f1ac0b8ce05c5f01e2d81715c078a60ab6b055b502ad9c196cc07b5f035af02ad6c156b40ab57e11ab01ed4c0d6a404b4b025a5016d1c0968c03b4304d3381e97c134b409a570552b00e93c0b49405a4702d230168dc0b46c05a35024358261a80f0ce0c86603c2f81216c0f0ae0485301c2781212c070860383f01c1e81e0dc0706a0483303c168120ac0f04e0782502e2e8171540b6ac05b5501da7012d280968c03b4203d2e8269541347a07a3502432812174090aa0483d0241c8120d40906205c5d0362d01b1580b8aa0ec5402daf016d740769c06b4d025a5012d180968a04b4401da101a974134aa06a3d04d1a812194090ba048550241e8120e40906a04831 16 65535 7 127 11 2047 21 2097151
def cc_25_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x929541eedfc26dc44611a2d86122948a8d4383a1c010e00860243002120cd8624fb91f1187110370217880b80858081c200d8106c00281c1302098004410083404000004 0x362d81b15c1d6b60eb57035a780e96c0b4ae05a4f01d2581691c0748605a3704cad83a55c0d29e0694b034a381a50c2127e0993b0849b8264cc0725e0592b02c9380e48c090b60e85a03c2b81e1580d09e0484b0342381210c0f06e0382f0241580e08c0f03e0481b03c0b81204c0dad606d6702e358171a80b8ce0ec6602e2f81b1780b8ba03b6b02db3816d7c076b606b5a02dab816d58076a605b4702da3016d14134d60ea670352f81a96c0d4ae06a5302d278169340b49605a4a02d238169181548bff24402d2180e8fc0b47605a3701d1981651bfc2880486b0743501e19c0f0cc0685f0242d81a15c090a60584702c2301e1140707e0483b01c1981e0bc0905607827024118171740b8aa07b6503dab03ad540769c04b4a025a300ed080f4bbce2550551e82a8d40f0ca0786401c1e8120e40706a0483103eb581f59c078d605c6702e2f817174078b605c5702e2a80f14c0f6d7fc36a03db381ed980b6ae05b5602daa80ed3c0769c04b4b025a5016d1c0968c03b4301da10269afca4ce07a5f03d2e81e96c0f4afcd25503d2980e93c0b49605a4701d2181e8fc1547a07a3b03d1b81e8d40f4660486be003501e19c0f0cc0785f03c2e81216c0f0ae078550242980e13c090960384301c1f80e0f4090760483903c1b80e0d4090660483103c178120ac0f04e0482302eb583b5a80bace05d6603e3581f19c0b8be05c5e03e2e80edac0b6ce05b5f02daf016d740b69e03b4b02da380ed0c134d60ea6702d2f82a9740b4b605a5702d2a81694c0f49e07a4b03d2381e90c0747e05a3b02d1b80e8cc090d60e86a03c3381e1980b0be0585e03c2e81e13c09096078470242180e0fc090760383303c178120ac0f04e04823036b70171a40d8b205b6d01db4816d94076c203b5902da681ad280d68c05b45075a202a9b4154cbe225503526f309140f0da0486903c328121840f0aa07854036b581b59c078d605c6702e2f817174078b606c5a02e2b81b1580b8abee45401e2981adac0d6d406b67fc9b3016d7c0b6bc05b5d01da780ed380d69a04b4b025a5016d1c0968c06b45025a200ed0c0768409a6bf093381a97c0d4ba06a5b0352bf289540d4a603a4f02d2581691c0748606a3f0351e81a8ec0d46e0aa35035198121af7e0d40786703c3301a17c0d0ba0485b0342b81e154090a60384f0242580e10c0707e0383d0241d8120e40d06e03835024198120c40f05e0482b03c1381208c078ca05c5601e2a816d940d6bc06b5201da500e51bec2880786503c3200e0f80707a05a550352701a9080f0aa0785401c1700e0b4090500782402da47c8d001324007c5b03e2b81ed6fec6b405b5703dab016d3c0d69c07b4b02da381ed0c0d685f525bfa12b81691c0f47e0995bee8ab81e53c0f2960794703ca181e4fc0b2760593703c99fcc4bc13257f112704c9181216f7c0b40785703c2b01e13c09096078470242180e0fc0707c0383d03c178120ac0f04e0482303c0f81206c0f02e0481303eb581f59c0f8d7f746a02e3381f1980b8be06c5e03e2d81715c0f8a606c5201db580ed9c076ae05b5601daa80ed3c0f69c03b4d04d35f7099c0f4be07a5b03d2b81e94c0f49e05a4b02d2381e90c0747e03a3b01d1b80e8cc0726df013402435ef41a80f0ce0786603c2f81216c0f0ae0485301c2780e1380709a0383f01c1d8120e40706e0383301c1881e0bc09056078270241181716c0b8ae06b5b035ad01ad5c1d6ac05b4f02da701ad34134b60ea5702d2781692c0b48e05a430351f81a8ec0d46e06a330242d83a1680f0ae0785602c2781212c0b08e0484301c1f8120ec0d06e0483303c178120ac0f04e0482302eb581759c0f8d607c6a03e3383b198078be03c5e01e2e816dac1d6d405b6702db3016d7c0b6bc04b5b025ac816d5c0b6a605b52025a8812d400b69e05b4e02da5816d240b68e05b43035a1016d07dc68009a6b0753381697c0b4b605a5702d2981e93c0f49607a4703d218168fc0b47605a3702d198121ac1d0d40786703c3301617c0b0bc0485b0242c81615c090a6058520242881e13c09096078470242180e0fc0707c0383d03c178120ac0f04e04823025a20171b3d88d005c64f323079d163c88a005b6c01db0016df0076a004850035af798d6bd26ac06b5201da7012d280968c03b4204d2d7249580b49405a4601c1e8120e40706a0483102daa79d5f00fae007b7c055bc01edd3cc6e1c825402e2e03ad138e489e457c036b80171f0078e00ec54f19be01ade0156e806b70f11b2012d138c4a80aa340563c02b1d00b6f9e0134 17 131071 7 127 11 2047 21 2097151
def cc_25_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb80fa66fc223c930e480724038e09b3a7cc9ade6fec165492f9858ca0460e84ff8f6ee2302e9447aa0044f41a5055280091853d17984c8ab2e49191ecb8b48421720021 0x485500f17803c5d00ed6803b5901ad5803b5100ed3403b4a00ed2403b4801ad1803b4500ed0406a4d01a92806a460269140ca4401a51a1e1440121940485d0121540484d0121240484501210403c5e00f17403b5d00ed6403b5500ed4403b4900ed0407a5d0269540486501217404859012154048510121340484500f17c03c5b00f16803c5787d15803c5300ed7e1d35e00ed6c03b5a00ed5e1c35600ed4c03b5200ed3c03b4e00ed3407a5f02696c09a5701e94c03a4f00e92c03a4700e90c03a3f00e8f403a3b00e8dc09a3500e8cc0486501217c0485b01215c0485300e12c0384a00e11c0384600e10c0383700e0d8048350120bc0482b01209c0482303a9b003a600265421906c00f15c07b5f01ed7407b5b01ed5c07b5501ed4c07b4f01ed2c07b4701ed0c03a5b00e93c07a4e00e91c03a4300e90803a3f00e8ec03a3a00e8dc07a3600e8ce1a15f02656e1815702654c0794f01e52c0794701e50c0793f01e4ec0793701e4cc0392f00e4ac0392700e48c04d6e01f1bc07c6b01f19c07c6301f15403b6f01edb803b6d00ed9c03b6500ed8c03b6200ed3c03b4b00ed2803b4701ed1803b4300e99c07a6600e99403a5585c95003a4f01e93803a4b00e92803a4701e91803a4300e90803a3f00e8f803a3d01e5bc0796b01e59c0796301e53c0794b01e51c0794300e4fc0393b00e4dc0393300e4bc0392d00e4ac039270324940392301f5ae5c56700f1ac03c6700f17c03c5b00f16803c5796515803c5300edac03b6a00ed9e5036600ed7e4935e00ed6c03b5a00ed5e4535600ed4c03b5200ed3c03b4e00ed3409a6b8c499c07a5f02696e2225701e94c03a4f00e92c03a4700e90c03a3f00e8f403a3b00e8de2023500e8cc0486b86c1a8078678581980785f01216c0785701214c0384b00e1280484900e11c0384600e10c0384100e0dc038368340d40782f0120ac0782701208c07e7e01f5a40ec7e0171f405c7c00f1e405c750371c803c7100f1c005c5d01715409b7d026dd409b5d026d540497d0125e4049750125c4049650365900394e0125340494500e5080d87e0121f40d87c0121e8048790121e00d8760121d40d8740121c8048710121c0048650361900685e0121680d856012148078460121140483a0260d80381e00e07404d6e01f1bc07c6b01f19c07c6303715403b6b00eda405b6700ed8c03b61016d3c03b4b016d1c03b430269bc07a6b01e99c09a6301e93c09a4b02691c07a4300e8fc05a3b0168dc03a330121bc0d86e0121b40484f01e1380484b01212804847036118048430121080483701e0d8048350120bc0482b0120a804827026098048230135b80dc6f0371b40dc6b01b1a40dc670371940dc6301b1840dc55016d9c05b65016d5405b4f00ed2c05b4700ed0c09a6f0269b409a6b02699c09a6502698c09a4f02692c09a4702690c03a3f0168ec05a3700e8cc0386b00e1a8038690121640485801213c0484b01211c0484300e0fc0383e0120dc0383300e0c80482f0120ac0482701208c06d6e0131a406c59016db403b69016d9403b61016d3405b450269b409a650121b404869012194048610121540785401b5ac06d6701b1ac06c6a01b19e1146601317c04c5e01317403b6b016d9c05b5f016d7403b5b016d5c05b5500ed4c05b4f016d3403b4b00ed2405b47016d1403b4300ed0409a6b02699c06a5f01a96c06a5701a94c06a4f01a93406a4b01a91c09a4501a90c03a3f0168ec05a3700e8cc0486b0121a80486701e1980485f01216c0485901215c048530121440484f0121340484b00e124048470121140384300e1040383f0120dc038330120bc0482b01209c048230375940dc6501316805b5d016d5405b4d00ed2405b4500ed0409a4d0269140484d012124048450121040dd6b83d5a80dd6703759807c6b03719c04c5f01317804c5d00edac05b67016d7c05b5d00ed6c03b59016d5c05b5500ed4c03b51016d3c05b4d00ed2c05b47016d1403b430269ac09a6702697c09a5d02696c09a5702695409a5301e93c09a4b02691c07a4300e8fc05a3b0168dc03a330121ac0486a01219c0d86601217c0485d00e16c0385901215c0485501214c0385101213c0484b0121240484701210c0484100e0fc0483d0120dc0483500e0cc0482f0120ac0482701208c07d6b01f59c05c6b03b1a805c6701719805c5f01717805c5b01f16805c5701715805c5301b14803b6b00ed9c03b5f00ed6c03b5a00ed5c05b5600ed4c09a6b02699c07a5f01e96c07a5701e94c05a4f02693405a4b01691c05a4501690c03a3f00e8ec03a3700e8cc0486b0121a80486701e1980485f01216c0485701214c0384f00e1380384d00e0fc0383e00e0cc0383200e0c40482f0120ac0482701208c0dd6b85159c03c6b01719c05c5f00f16c05c5700f14c09b6b026d9c09b5f026d6c09b57026d4c03b4f016d2c05b4700ed0c0496b0125a80496784c5980495f01256c0495701254c0394f00e5380494d01251c0494500e50c039420124fc0493b0124dc049330121ac0486a01219e1206601217e1005e01216c0485a01215e0e05601214c0485201211e0d0460121140483f0120ec0483a0120dc098360120cc0381f00e0780381d016dd007b6403ad500786403b15005b7c01e19005c5d01f16807c560171540ec54016d7803b4e012d2804b4600ed0807a5d7589540aa3d02a8d4078650121240484100e0f40483900e0d4048310171f2084780171d00ac7002a93007e7e01f5a407c7e0171f405c7c82d1e807c797f11e007c760171d405c748291c807c718251c006c5e01f16807c5601b14805b7d00ede405b7500edc405b5d01ed6807b56016d540eb54012d3804b4d81c9f5d727501e975d525503293407a4501e1f40487901e1d40487101e1940786400e1380384d00e0f80483900e0c80483101719405c5f00f16df745a01715c0ec5600f14c05b6501ed7c06b5e03ad6dfc35a03ad5c0eb5601ed4c06b52012d2c04b4a01e97c09a5b75095c07a5300e93c05a4b01691c03a4303a8fc0aa3d0268ec0ea3702a8d409a3301e195bb06401e17c0485b01e15c0485300e13c0384e01212c0384300e1080383f00e0f80383d01e0bc0482b01e09c04823016d3c03b4b016d1c03b4301e93c07a4b01e91c07a4300e8fc05a3b0168dc03a3301e13c0484b01e11c0484300e0fc0483b00e0cc0782f0120ac0782701208c05b4f00ed2c06b4a016d1c05b4600ed0c06a4f01a92c06a4701a90c03a3f0168ec05a3700e8cc0684f01212c0684701210c0383f0120ec0383301e0bc0482b01e09c0482301ed7c07b5b01ed5c07b5301697c03a5b01695c03a530168fc03a3b0168dc03a3301e17c0485b01e15c0485301e0fc0483b01e0dc0483300e0bc0482b00e08c07b5f01ed6c07b5701ed4c05a5f0168fc03a3b0168dc03a3304a57c0995b04a55c0995301e4fc0793b01e4dc0793300e4bc0592b01649c0392301e17c0783f0120ec078370120cc0382f0120ac0382301e07c0481b01e05c048130175b805c6f0171b807c6d8111b005c6b0171a405c6701719405c6301718806c6180d18005b6f016db805b6d016d3c03b4b01ed2805b47016d1803b430169bc05a6e02a9b60226c0169ac05a6701699405a6301698807a4f01e92c07a4701e90c03a3f0168ec05a3700e8cc0596e8045b00586f0161b80786d01e13c0484b01e11c0484300e0fc0383e0120ec0383300e0c80782f0120ac0782701208c06c5b01b15c0ab5b02ad5c06b4f01ad2c06b4701ad0c03a5b01695c05a4f00e92c05a4700e90c05a3f00e8ec05a3700e8cc0485b0321680785701e1580684f01212c0684701210c0783f0120ec078370120cc0382f0120ac03823 17 131071 7 127 11 2047 22 4194303
def cc_25_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0993f0a7c0cf809d872f325e04bc097032e024a4c940900aedcdce339427280dc25b0236006810ca1990131826204a0913e0a6852efa446413d8009 0x5c5d8fd15405b5600ed563634e00ed0803a3d0268d404859012144038360160d405d7c02f5c003d7c016db23b16c0121823345d01b1663a45501b14403b5d00ed6403b5500ed440585d01216405855012146373548e11f006c7802b1d006c708d8df003b7000ed200aa448d45123357c01f5e00ad7401f5c00aa549095f407d798b55d407d719051f803c7d8f91f003c7900f1d403c7200f1c403c7000f16a3d4568f0df803b7d8e4df003b7a00ede403b7802add803b7502add003b7200edc403b708d0d7803b5a8c8d5803b5200ed3803b4d02696a2325600e92803a4600e8f403a3a00e8d809a3502a8d00787d0121e4078750121c40384a0121240384600e104038360260d62735c00ed600cb5400ed400785c01214005b6c01218005c7c00f1c22f37c00ede00ab7400edc22e17c01e1f0048708a0d700ab5400e8f00786402b5f22757802b5d22b57002a9f00786401e1700485000f1b007a6c00e9100786c0261800484000e9100785401a91004840016db00486001f5aa2856689d1aa2646600f17803c5200ed6807b5600ed3403b4900ed1403b410269aa2426601e97807a5201a93403a4a00e91803a4500e91003a3e00e8c80986a01e1980784e01613404849016114098420121040484000e0e80383601e0b40782500e98003b7000e9e003a708909700aa548c19ea2d67601f5ea2c57600f1b403c6900f19403c6100f16807c5600edea2a3768a4db803b6d894db003b6a00eda403b6802ad9803b6502ad9003b6200ed8403b6001ad7803b5a01ed5803b5200ed3803b4d0269ea2327601e9b807a6d01e97807a5200e93803a4200e8f803a3d00e8f009a3500e8c80987a01e1d80786e01e1b40786c0121a407865026188048610121800384a0121240384600e1040383601e0d40782d01e0940cb6a032d9807b5602ad5403b4e00ed0809a6a02a99807a5e01e97409a5501e94803a4e00e90803a3d01e8e803a3600e8d403a340261a80786601e0f40783501e0b40782501f5ac0cd6702b1ac0cc6a02b19c0ac6601f17c06c5e02b16e2145a02b15c0ac5601f14c06c5200edac03b6700ed7c03b5b00ed5c03b5300ed2c03b4900ed1c03b4300ed0409a6a02699c0aa6601e97c07a5e02695c07a5200e93c03a4e00e93403a3f00e8f803a3700e8c80486b0261a8078670321980785f01216c0785701214c0784f01e1340484b01e11c0584500e0ec0383700e0cc0782d0120ac0782701e09403c5e00f1740bb5e00ed7406b4e00ed080486500e0d804835 15 32767 6 63 11 2047 22 4194303
def cc_25_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x864042815e166f0017545b38e5970ac60b61c2af82d7808bc005dc0ae01d3e649e814a4a22e48f24a77832f590df386e022f8f148681d100e00060201830041002000002 0xab7c00ede25e37400edc00aa3401f9f807d6900f1f403c7900f1d403c7100f17403c5a01f15803c559691526237e00edf66137c00ede803b7900ede25f37600edd64737400edc803b7100edc006b5e00ed764e35c00ed6807b5600ed564635400ed4803b4e00ed365d27d8b49d407a5d8b095403a3d0328d40787d0121e4078750121c40786501e1900384a0121240384600e1040383601e0d40784401f5b803c6902f1665b36e00ed880bb4e00ed340785501e150038360160d40bd6b01759c07c6b01f1a807c6796919803c5f00f17803c5d00edac03b6a00ed9e5536600ed7c0bb5e00ed7403b4f01ad3803b4b00ed1c03b4300ed0809a6b8f499c0ba5f01696c05a5702694c07a4f01e92c07a4701e90c03a3f00e8ec03a3700e8cc0486b87c1a80786701e1980785f01216c0485901615c048530121440784f01212c0784701210c0383700e0d80583501e0bc0482b01e09c0482301b5f007c789211d00786401e1524845601f15403b5902a9740aa5501e1940786401e158078550121240484101b9f007d7c9211b007c6001e15003d6e02f1a40bc5901ada406b6100ed3803b4d0161980586501e154078540269e00aa7401e1921a0548641125357c03adf003b7002a9b009a609485f21805400f5ba5846f95d1b407c6b01b1a65646791d19407c6301b18403b6b00eda403b5900ed3c03b4b00ed2803b47954d1803b439509bc0aa6d0269ae5126702a99409a6301e93c09a4b8a891c07a4300e8fc03a3b00e8dc03a3301e19c0e8660161940785585c1500784f01212c0784701210c0383b00e0e80383700e0d80383301e0bc0482b01e09c0482301e15006d6e93d1b806c6d00eda403b6100ed3403b4a01ad1803b4501a93406a4a01a9180aa450329100694692c5100786d01e1940785501e15006d6e00f1a406c5900edb403b6900ed9403b6100ed5403b4a01ad180aa6d02a9940786d0121a4078650121840785501e15006c5b01b16806c570331580ab5b02ad5c03b4f01ad2c03b4700ed0c03a5b00e95c03a4f00e92c03a4700e90c03a3f00e8ec03a3700e8cc0485b0321680785701e1580684f01212c0684701210c0783f01e0f80483b01e0dc0483302a0c80382b00e09c0382301b1780784501e11006c5b01b16806c5792d15810b5b042d5c03b4f00e96c03a5700e93c03a4b00e91c03a4300e8fc03a3b00e8dc03a3302656e3515701a53c0694b01a51c069430424fc0993b0424dc0993300e4bc0392b00e49c0392301216e1e05a01e15c0785601a13c0484b01a11c0484301e0fc0483b01e0dc0483300e0ac0382700e08c0781f01206c0781701204c06d6b01b5a806d6793959806c6b01b1a806c6793519803c5f00f17803c5d00edac03b6700ed7c03b5b00ed6803b5900ed5c06b5600ed4c03b5100ed3c03b4d00ed2c03b4a00ed2403b4800ed1c06b4600ed1403b4300ed0409a6b8d099c06a5f01a96c06a5701a94c06a4f01a93406a4b01a92806a4701a9180aa4593091006a4300e8fc03a3b00e8dc03a3301a51a4a1440121ae1d06a01e19c0786601a17c0685d01216c0685701e1540485301a13c0584d01212c0484901a11c0784501210c0484100e0ec0383700e0cc0782f0120ac0782701208c0785401f5ba4846e01f1b403b6d00eda403b6500ed840aa6d02a9940586d0121a4058650121840785501e15007d6e00f1a407c5900eda403b6100ed3403b4501e9340aa4501e1b40786501e1540785401f5ac07d6a01f59e4756601f1ac07c6a01f19e4646600f17c03c5e00f17403b6b00ed9c03b5f00ed7403b5b00ed6403b5700ed5403b5300ed4403b4f00ed2c03b4900ed1c03b4300ed0409a6b8c899c07a5f01e97407a5b01e95c0aa5501e94c07a4f01e92c07a4701e90c03a3f00e8ec03a3700e8cc0486b8701a80786701e1980785f01e1740485b01216407857016154048530121440784f01e1340484b01e11c0784501210c0383b00e0dc0383301e0bc0482b01e09c0482300ed424415c0171b003c608ccdb003b6890cd9003b6000f5f003b7802add00aa348dcdb24016c 17 131071 7 127 11 2047 22 4194303
def cc_25_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd24065283044b7f85b613d5aae9d2131ba9488c72661842e64c6e49b40657f42b90d59862b23546269816470a20468df4665152d0b1228c645a0c4c054180a4004020004 0x3d6e00f5b68046e02f1b67f46c01b1a40bc6502f18806c6101b1827e36e02edb67e35e00ed640bb5200ed440bb4a02ed1809a6d02699409a3d0268d40486d0121a4048650121840485a0361580484a02e1180982e01208804c5f01317804c5d01ed7c07b5d01ad6c07b5701ed5406b4b01e97c07a5b01e95c07a5303693c0ba4b03691c0ba4301a8fc07a3b01e8dc06a3301e57c0795b01e55c0795302653c0994b02651c0994301a4fc0793b01e4dc069330264bc0992b02649c0992301b15407b5601ed5404b4a012d1807c5b9ed16807c5701f15807c5301ad6c06b5701ad4c04b4f012d3804b4d02e97c0ba5b02e95c0ba5301e93c07a4b01e91c07a4301a8fc06a3b01a8dc06a3302657c0995b02655c0995301e53c0794b01e51c0794301a4fc0693b01a4dc069330264bc0992b02649c0992301b16e8245701b14e8135f02ed6e7d35702ed4c06b4f02ed2c0bb4701ad0c09a5f02696c09a5702694c06a4f02692c09a4701a90c09a3f0268ec09a370268cc0485b012168048579f01580485301213c0484b012128048479e81180483f0120ec048370120cc0482f0260b80482b01209c0482301208806d6e01b16405b6d00eda405b6500ed8409a6d026994078660121940485501e1500484a01a1180782e01208806d6b01b59c06c6b01b1a806c679e11980bb6b02ed9c06b5f01ad6c06b5701ad4c06b4f016d3406b4b00ed2406b47016d1406b4300ed0409a6b02699c06a5f01a96c06a5701a94c06a4f01a93406a4b01a91c09a4501a90c09a3f0268ec09a370268cc0486b0121a80486701e1980485b0121680485901215c0685601211c068460121140483f0120ec048370120cc0482f01e0b80482b01209c0482301208806d6e01b16403b6d00eda403b6500ed8403b4d00ed1409a6d02699406a4d0269140486d0121a4048650121540785401317807b5f01ad6c07b5701ed1403a5f00e96c03a5700e94c03a3f00e8ec03a3700e8cc0795f01e56c0795701e54c0693f01e4ec0793701a4cc0392f00e4ac0392700e48c06c5b9d915c03b5b00ed5c03b4f00ed2c03b4700ed0c09a5b02695c06a4f02692c09a4701a90c03a3f00e8ec03a3700e8cc0485b012168048579d41580484f01212c0484700e0fc0383b00e0dc038330120bc0482b01209c0482301b5ac0bd670171ac0bc6a01719c05c6601717c05c5e00f16c03c5a01715c03c5601714c06c5200edac0bb6a016d9c05b66016d7c05b5e00ed6c0bb5a016d5c05b5600ed4c06b52012d3c04b4e012d3409a6b02699c06a5f02696c09a5701a94c05a4f02693405a4b01691c05a4501690c03a3f0268f405a3b0168e405a370168d403a330268c40486b0121a8048670361980485f01216c0485700e13c0384d01212c0484901211c0384501210c0484100e0fc0483d0120ec048390120dc0483500e0cc048310120bc0482b01209c0482301b5b806c59016db403b69016d940bb61016d3405b450269b409a6501a93409a450121b4048690121940485501e1500484d01211404c5e01ed7c06b5b01ed5c07b4501697c07a5b01695c07a530168fc07a3b0168dc06a3301e57c0795b01e55c0795301a4fc0793b01e4dc069330264bc0592b01649c0992301b16e7245702ed6c05b57016d3c0bb4b016d1c06b4302696c09a5701a93c09a4b02691c06a430268fc05a3b0168dc09a3301216c0485a01215e7105601213c0484b01211c0483f0120ec048370120cc0482f0120ac0482701208c06d6e01b1640bb6d00eda40bb6500ed8406b4d02ed140486d0121a4048650121540785400f5b80bc6d01b1a40bc6501b18403b5902ed280bb460121b4048690121940486101317807b5f01ad6c07b5701ed1407a5f01e96c07a5701e94c06a3f01e8ec07a3701a8cc06c5b9bd15c0bb5b9b8d5c06b4f02ed2c0bb4701ad0c0485b012168048579b41580484f01212c048470120fc0483b0120dc0483301b5b806c5902edb403b6902ed9403b6101ad340bb450269b409a6502698406a4d0269140486d0121a404865012154078540121340484501e0b80482200f5b80bc6d01b1a40bc6501b18403b5902ed280bb460269b409a6902699409a610268f409a350121b404869012194048610260b80482201317807b5f01ad6c07b5701ed1407a5f01e96c07a5701e94c06a3f01e8ec07a3701a8cc0795f01e56c0795701e54c0995101a4fc0793b01e4dc069330264bc0992b02649c0992301b16e6b45702ed6e6a35701ad3c0bb4b02ed1c06b4302696c09a5701a93c09a4b02691c06a430268fc09a3b0268dc09a3301216c0485a01215e6905601213c0484b01211c0483f0120ec048370120cc0482f0260b80482b01209c0482301208806d6e01b1640bb6d00eda40bb6500ed8406b4d02ed1409a6d02699406a4d0269141096d01a5340486d0121a404865012154078540121340484500f5b80bc6d01b1a40bc6501b18403b5902ed280bb460269b409a650268f409a350465b4109690465941096102e4f4119350121b4048690121940486101317807b5f01ad6c07b5701ed1407a5f01e96c07a5701e94c06a3f01e8ec07a3701a8cc0795f01e56c0795701e54c0693f01e4ec0793701a4cc0992f0264ac0992702648c0785f01a0fc0b82f0360ac0d82702e08c0981f02606c0981702604c06c5b99d15c0bb5b998d5c06b4f02ed2c0bb4701ad0c09a5b02695c06a4f02692c09a4701a90c09a3f0268ec09a370268cc1095b04655c0694f02e4fc1093b0464dc0b9330264bc0992b02649c0992301216c0485a01215e6505601213c0484b01211c0483f0120ec048370120cc0482f0120ac0482701208c0481b01b5ae9956702f1ae9346701b17c0bc5b02f15c06c53026dac09b6701ad7c09b5b026d5c06b53026d3c09b4b026d1c09b430125ac0496a01259e9216601257c0495d01256c0495a01255e8e1560125540494f01252c0494701250c0493f0264f80493b0124dc049330124c80486d0121ac0486a01219e830660121967906401217e7705e0121740484f00e1380484d9d01300484b012128048479cc118048459c01100484300e1080483f0120f66c03c0120ec0483a0120dc098360120d6680340120cc048259900900481f0120780481d00f9f25b34401e15003c6900edb403b6900ed9403b6100ed2807b4602a9b40aa650161b4048690161940486101e1540483900e0c40785400f9f007d7c9811f007854 17 131071 7 127 11 2047 22 4194303
def cc_25_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f8293b0847d83057f10723470c570c06c526b836751587c49bb4902454f3d602e7c2bca2b42294829402940212120c120421fc21b910d790719015701010004 0x1f5f29f57001f5aea256a01f59c07d6601b1ac06c6701317c04c5e01317406b6b01ada806b67a80d9804b4f012d3804b4d02e9ac0ba6701e97c07a5b01e95c07a5301a93c06a4b01a91c06a4301a8fc06a3b01a8dc06a330265ae9e16701e57c0795b01e55c0795301a53c0694b01a51c0694301a4fc0693b01a4dc0693302e4bc0992b02e49c09923bad5aee556a01f59ee156601f1aedb46701317c04c5e0131740db6bb58d9c0db5fb54d7407b5b00ed6407b577e8d540db5300ed4407b4f036d2c0db4701ed0c09a6bb3499ec725fb1897407a5b01e95d0325502694c07a4f02692eba24701e90c0da3f0268eea92370268cc0486ba9c1a807867a8c1980785fa7417a7705d01e13e9d04e01212c0484901210e8e0420121040783f0120ec078370120cc0782f0120ac0782701208c06d7c01b5b00487801e1d00785401b5b806c59016db403b69016d9403b610269b409a6501e19804865012154078540121280684601e0b80482201b9f806d6902f1f403c7902f1d403c7101b1740bc55026df409b7501ad7409b550125f40497a0125e40497801e5d80497501e5d00496501e5900495d012568069560125540793e0124ca9b07e0121f69a07c0121968206401a1780485d00e1380484d9d81300484a02e118048459c8110038420120f66f03c0120e8098360120d66b034012096670240120780481d01b5f0048780161d28a0640161100495d0125540993e0124c8048659fc192970560121540484d01212805846012114058440120f4048350120940481e01207404e7c00f5f003d6c00f5b805c6d01b1a405c6501b18403b6900ed640bb4a02ed1809a6d02699409a3d0268d40486d0121a40486501218403e7ea615f80bd7da595f006d7902f5d40bd7201b5c406d7000f1a40bc5a02f15809b7d026dd409b4d026d140497d0125e4049750125c40495d0125680b9560125540993e0124ca9507e0121f69407c0121e8048790121e0058760121d4058740121c8048710121c004865a201900b85e0121740384e0121340384c012128058460121140584400e1080483d9b80f00483a0260d8048359a80d0048259980900481e01207404d6e01f1bc07c6d01b1ac07c6701f19407c5501edbc07b6b01ed9c07b6301ad3c07b4b01ed1c06b4301e9bc07a6b01e99c07a6301a93c07a4b01e91c06a430268fc09a3b0268dc09a330121bc0786e0121b4048559f01500484f01e1380484d0120fc0383e0120f67503c0120ec0483a0120dc0d8360120d6710340120cc038320120bc0482d9b40b00482b0120a804827026098048259a4090048230120566501401f19007b6401b59407c6501316804865a141900685e0121769104e0121368604c0120f4048350120b40482501205407c5ba1916807c5701f15806b5b01ad5c04b4f012d0c0ba5b02e95c07a4f01e92c07a4701e90c06a3f01a8ec06a3701a8cc0995b02655c0794f01e52c0794701e50c0693f01a4ec0693701a4cc0992f0264ac0992702648c07d6ba415a807d6701f59806c6b01b19c04c5f01317804c5d02edac0bb6701ed7c07b5b01ed5c07b5301ad3c06b4b01ad1c06b430269ac09a6701e97c07a5b01e95c07a5301a93c06a4b01a91c06a430268fc09a3b0268dc09a330121b40486b0121a804867a10198048659e81900485f01e1780485da3c1700484f01a1380484d0120fc0483d0120ec048370120d4048330120bc0482d0120ac048270120940482301205403d7c0135a004d6402ede005b7402eda2893640121a00d8640121600485803615003e7c02f5f28c47c01b1c005b6c02ed800485803615003d6e00f5b404d6901359403d6201358403d60a291b80bc6d9fd1b006c6902f1940bc6201b1868935e00ed640bb5200ed440bb4a02ed1809a6d02699409a3d0268d40486d0121a4048650121840485a0121280b8460260b80482201ed5006c5501ed5404b5a012d2804d6ea1d1a807c69a191a007c59a1516007c5501f15006b6901ad6406b55012d3804b4d02e9640ba55026564099550135b806c6b01b1a406c59a091568d36f016db40bb6b00eda68b367016d940bb6300ed840bb59a20d5406b4f02ed2c0bb4701ad0c09a6f0269b409a6b02699c09a6502698c09a5902695406a4f02692c09a4701a90c09a3f0268ec09a370268cc0486b0121a804869012164048580121567c05401213c0484b01212804847a101180483f0120ec048370120cc0482f0260b80482b01209c0482301208806d6e01b5b406c5902edb403b6902ed9403b6101ad340bb450269b409a6501a93409a450121b40486a0121a40486801e1980486501e1900485a0121280684601e0b80482200f5b803d6d01b16406c5102eda803b699f8d9803b619f8d580bb5502697409a550121a80d866012168048590121600d8560121440484a02e1180982e01208806c6c0121680d8560260b804822 16 65535 6 63 11 2047 22 4194303
def cc_25_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f013b0e7604e4280f10101fe13dc87988f301e603b857586eb01d603a426ba4d701a81b500680899dd28299ae3282650083203b3038e07000038000 0xaf91a00aa4c01e1900ac78af11c2c567ab099dabf57a01f5d804d6a0135a404d6801f59807d6501f59004d6101f1eabd47601317804c5d036db403b69036d9403b61036d7403b5901ed5403b5101ed340db450269eabb27601a9b806a6d01e97809a5d02a97007a5501e94806a4e01a9080ba3e0268c80987a01e1d80786e01e1b40786c0121a407865026188048610121800685e01a1740684e012124068420121040782d01e09403a34ae44d005c5cae116005c54ac514005b5c00ed400aa5c0361d00cb6c01eda007b64ac4d8007d7c0175e005d74ad55c2b417c01ed7003b4000e8f003b60ac05b2b136aabcd9805b5e012d6804b56016d4803b4e00ed0803a3d00e8d40986a0361980b85e0261480683d0120e4068350120c405d78ab55c00aa5c02b5e2ab57001697003a50add9e80de760135b804d6dad91eab34760371b805c6d0171b007c6a0371a407c6801f19805c650171900dc62ac9186ae46001b1780dc5a03715806c52036deaac376036db805b6d016db003b69016d940db6200ed8403b600269eaaa2760369b809a6d02a9b009a6502698803a4e00e93403a3e00e8c80987a0361d80b86e0261b40b85e012164098520121440784d0121240784501210404b5e012d7404b4901e5640995101317c04c5e0131740db5f03ad7407b5b00ed6407b5703ad540db5300ed4407b4f036d2c0db4701ed0c09a5f02697407a5b01e95c09a5502694c07a4f02692c09a4701e90c09a3f0268ec09a370268cc0486501217ea805e0121740484f01a1380484b01210c048420120fc0483b0120dc048330120bc0482b01209c0482302652007c5f01f17807c5b01f14c07c5201ed6c04b4b012d2807a5f01e96c07a5701e94c07a4f01e92c07a4701e90c0da3f0368ec0da370368cc0795f01e56c0795701e54c0794f01e52c0794701e50ea613f0264eea51370264cc0d92f0264ac0d92702648c04d6e01f1ac07c6a01b1a407c59a9116007b6f01edb807b6b01ada407b6301ed8806b6101ed5404b4f012d3804b4d01e9bc07a6b01e99c07a6301e93c0da4d01e92c03a4901e91c07a4501e90c03a4101e8fc07a3b01e8dc07a3301e5bc0796b01e59c0796301e53c0c94d01e52c0794701e5140794301e4fc0793b01e4dc079330364bc0992b03649c0992301b59406c65a8519004c5e01317407b65012d6806d6e01f166a1458012da406b59012d3804b4d 15 32767 6 63 11 2047 22 4194303
def cc_25_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc001bf81bd05a928a881a011a0009d8588aa66c46601658164825b9258865880558640aa3f033f003e813e803e0129a90d390a850a800a800609060004830009 0x784c01f16004d78b795a00787c01a192dd05c01b9f804d7a0135e404d7801f5a6e056801b1a404c5e0131740db7d00ede40db7500edc40db5d00ed6407b5500ed4407b4d036d16df27db089d40ca5d01e95407a4daf49140787e01e1f40787c0121e6dc0720121c40487001e1940786401a1780685d01a1380484901a1080484101f1f005c5e01316804c560171480db5a036d5803b4902a9340aa450368f6ad2350121640485101a1340484901a1140484101f5f2d857801f5d00ad7002a97003e7e0375f807d7d01f5f005d7a0375e405d780175d807d750175d2da5720375c6d95700371f406c790371d406c7101317804c5d00eda405b5d00ed6405b5500ed440db4a036d1ad727dacc9d40ca5d0329540da3dab08d40787d0121e4078750121c40b85e02e1740b84e0121240b84201210407d6b03759c05c6b0171a805c6703719803c5f00f17804c5b01316805c5701315805c5300f14803b6b016d9c05b5f00ed6c0db5a016d5c05b5600ed4c05b47016d1805b450269ac0ea6701e97c09a5b03695c07a5301693c05a4d01692c05a4702a91405a4300e8fc0da3d0168ec05a370168d403a330121ac0e86a01e19c0d86601e17c0485b01214c0584f0161340384b00e1240584701e1140484300e1040383f01e0f40483b0160dc0583500e0cc0782f0120ac0782701208ecb57c01f1f00ac6ca7c1b006c5e01316804c5601b14805b4d00ed2405b4500ed0409a5aaf095809a3aaac8da9f05e0261480684d0121240684501210407d6c0135a007d640135800486801e19005d6cb3d5a007d6401758005b5c00ed42d457e01f5f407d7c02b5eaca57902b5e00ad7601f5d407d74b4d5cad2571b455c2d047d01b1e6c247501b1c404c5e013176ce37d00ede6b337500edc40eb5d00ed640eb5500ed4409a5d02695409a4aaec91809a3aaa88d80787d0121e4078750121c69e05e0261769e04e01212409842012106c957402a91007874b2d1b2c9568b319e807e760135b804d6db291eac847601316804c5601b1480db6d01eda407b65036d840db4d00ed240db4500ed0407a6a01e9a007a6601e99407a6401e96807a5601e91807a450268e80da360261e80787601e1b80786d01e1780485901e1480485101a134078450121040782d01e09407d6b03359c0ac6b02b1a80ac6703319804c5b01316809c5701315807c53032dac0cb6701ed7c0db5b036d5c07b5302ad3c05b4d02ad2c03b4902ad1c05b4502ad0c03b4102699c07a5f02696809a5702a95807a4701e91807a450268fc09a3a0268dc0aa360121ac0986a01e19c0c86601e17c0485b01214c0784f01a1340784701e1140484301e0fc0483b01e0dc0483301e0b40482b01e09c078250331b007c640271800784c01210007d7c0135e007d740135c2c437c00edc2c317c01e1f00487000ed2005b44b04512be574b011b004c6802719009c6002a9300787401e1b004860 16 65535 7 127 11 2047 22 4194303
def cc_25_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9c06ce03620b9fa3c319d9afea5515084a506cccba3563158a7dda38ec1b91cc0b84fe1204f4ff066f2136429a814d008660430c4926c07c2e3297111081adc02160002 0x7c6cbf89b00ba60026542fd06c01f15c04b5b01ed3c07b4e01ed1c06b4301ed080da5f02e96c0da5702e94c07a4f01e92c07a4701e90c06a3f01e8ec07a3701a8ceff15f02656efc15702654c0794f01e52c0794701e50c0693f01e4ec0793701a4cc0b92f0264ac0d92702648c04d6e01f1bc07c6e01f1b407c6701f19406c6301f18807c5501ed9c07b6601ed9407b55becd5004b4f012d3804b4d01e9bc07a6b01e99c07a6301a93c07a4b01e91c06a4301a8fc07a3d01e8ec03a3901e8dc0da3501a8cc03a3101e5bc0796b01e59c0796301a53c0794b01e51c0694301a4fc0793d01e4ec079370324d40693302e4bc0992b03649c0992301b5af4556701b1af4446ad0919f3946601317c04c5e0131740bb6bcd0d9c06b5f02ed6c0bb5701ad4c06b4f7f4d340bb4b00ed240bb47cccd1406b4300ed0409a6bc9899c06a5f02696f1c25701a94c06a4f41493409a4bc4c91f1224501a90c0ba3f0268ef032370268cc0486bc001a807867be81980485bbc81680485901e15e9d05601214c0485101e11e9d046bbc1140783f0120ec078370120cc0782f5a80b80482b01e09c0482329408806e7e01b5a40dc7d00f1e40dc7500f1c407c5d03715409b7d026dd407b5d026d540797e0125f40797c0125d4049720125c4049700125940796401a5780495d0125540495201e1d80487501e1d00486501e190078560121540384e0121280784600e1080483a01e0d80481e01207406d7c0121e0058740161500495d0125680d9560125540485d0121680585601215405854012128058460120780481d00f9faf757e0375f6f657c01b5e40dd750375c806d7101f5c003c690371680dc56026df409b75026d3409b450125f4049790125d40497102e5780495d012554049520361f80487d01e1f00487a0121e4048780161d8048750161d0048720121c4048700361580485500e1380484a016118038420120e8098360120780481d0135b807c6b01b1a407c6701f18c06c6101f15407b6f01edac07b6701ed8c07b4f01ed2c07b4701ed0c07a6f01e9ac07a6701e98c07a4f01e92c07a4701e90c09a3f0268ec09a370268cc0486f01e1b80486d0121640485801211c078460121140483f00e0f80483b0120e80483701e0d80483300e0c80482f0120ac0482a01209c0782601208c06d6e0131a406c5901e1980486501e1900485501e1500684601211406d6b01b59c06c6b01b1a806c67bcd19804c5f01317804c5d02edac0bb6701ad7c06b5b01ad5c06b5301ad3c06b4b01ad1c06b430269ac09a6701a97c06a5b01a95c06a5301a93c06a4b01a91c06a430268fc09a3b0268dc09a330121ac0486a01219c0786601215c068560121540484701a11804845a3c1100483f0120ec048370120cc0482f0120ac0482701208c04d6e01f19c07c6501f15407b6f016db407b6b00eda407b67016d9407b6300ed8407b4f01ed2c07b4701ed0c07a6f0269b407a6b01e99c07a6501e98c07a4f01e92c07a4701e90c09a3f0268ec09a370268cc0486b0121a8048690121640485801213c0784e01211c048430121080483f0120ec048370120cc0482f0120ac0482701208c07d6501f19405b4d00ed2405b4500ed0409a4d0269140486501e1900685e0121480684e01213407d6bbc15a807d6701f59806c6b01f19c0bb6b036d9c07b5f016d7407b5b00ed6407b57016d5407b5300ed4406b4f01ed2c07b4701ad0c09a6b02699c07a5f02697407a5b01e95c07a5501e94c06a4f01e92c07a4701a90c09a3f0268ec09a370268cc0486b0121a80486701e1980485f01a1780485d01213c0684e01210c048420121040483f0120ec048370120cc0482f0120ac0482701208c07d6b01f59c05c6b03b1a805c6701719805c5f00f17805c5b01f16805c5701715803c5300f14803b6b016d9c05b5f00ed6c07b5a016d5c05b5600ed4c04b4f012d3804b4d0269ac09a6701e97c07a5b01e95c07a5301693c09a4d01692c05a4701691405a4300e8fc05a3b0168dc03a330121ac0486a01219c0786601217c0485701214c0384f00e1340484b0121240484700e114048430121040383f0120ec048390120dc038330120c40482f0120ac0482701208c07d6bbe159c0dc6bbd519c07c5f03716c0dc5701f14c09b6b026d9c07b5f026d6c09b5701ed4c09b4f026d2c09b47026d0c0496b0125a804967bd05980495fbc85780495d01255c0495501254c0495201253c0494b01251c049430124fc0493b0124dc049330121ac0486a01219ef106601215eef0560121540484f00e1380484b01212804847bb81180484300e1080483f0120ec0483a0120dc098360120cc0481f0120780481d02a9b009a6001e13007e7501f9d007d750135b804d6d01f1d404c5a036db407b6901ed940db61036d3403b49036d1403b41b309b407a6901e99409a61b28936ec24501e1d40787401e1b80786da881b00785e012164078520121440784e01a1340684c0371d003c5c036d6005b540361d003c5c016d300db400361d00785cb251d009a5802a952a607402a93009a40a941d00785c01b59407c6501316806b65a84d9006b5e01ad7409949026506e056501f19404c5b01316807b5f036d6c0db5701ed4eea34f016d340db4b00ed26e9347016d140db4300ed0407a5f02696ebf25701e94ee824f02a93409a4bb9c91c0aa4502690c0da3f0268eeb72370268cc07865a901900785fa881780485b01214e9005201e13ee604e01a1340783f0120ec078370120cc0782f0120ac0782701208c05b5f016d6c05b57016d4c05a5f01696c05a5701694c07a3f01e8ec07a3701e8cc0585f01216c0585701214c0783f0120ec0483301e0bc0482b01e09c0482301ed7c07b5b01ed5c07b5302a97c0aa5b02a95c0aa5301e8fc07a3b01e8dc07a3301e17c0485b01e15c0485301e0fc0483b0120cc0782f0120ac0782701208c07b5f03697c0da5b03695c0da5301e8fc07a3b01e8dc07a3304a57c0995b04a55c0995301e4fc0793b01e4dc079330364bc0992b03649c0992301e17c0783f0120ec0483301e0bc0482b01e09c0482301e07c0481b01e05c0481301f5b807c6f01f1b807c6d01edbc07b6e016db6e436c01edac03b6901ed9c05b6501ed8c07b6200ed8403b6001ed3c07b4b01ed1c07b4301e9bc07a6e02a9b6e326c01e9ac07a6701e99407a6301e98807a4f01e92c07a4701e90c0da3f0268ec0da370268cc0796eb885b00786f01e1b80786d01e13c0784e01212c0484301e1080783f0120ec078370120cc0782f0120ac0782701208c07b5d036d5407a5daf89540786e01e1b6de06201a1780685201a1380684d0275e00aa5c 17 131071 7 127 11 2047 22 4194303
def cc_25_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7114a122bac4c289811302260434686030716081b5ae4cfa9901243a30646008c010a3a0c241808300dab1b4035846b00d210d7418882e0c0170000 0x275e31f56801b1a00aa7c01e1900785c0121400782c01ade006b70026d700787cc959eb2167601b5eb2057601b1eb1e4760271b806c6d0271b004c5e0131740bb6d00eda40bb6500ed8406b5d02ed5406b4d00ed240bb4500ed0409a7ac749d806a6e01a9b406a5e01a94806a4e01a93406a4c02691406a4202e8f809a320261e80787601e1b80786d01e1b00486901e194098620121840486001a1680485901a1580485101a1180784501e0b40782c01e0971657401e1331a47cc64df003b70c605f00787c0121c00784cc595a00aa7c01e1900785c01e0b006b7801adc00787cc6d9eb176760135a406d6501358406c7ac551d804c5e0131740bb6d00eda40bb6500ed8406b4d02ed240bb4501ad0409a7ac509d806a6e01a9b406a5e01a94806a4e01a93406a4c01a90806a4002e8f809a320261e80787601e1b80786d01e1b00486901e1940685a012164068560121440684601e1140782d01e0b00782502b5ac0cd6a02b59c0ad6601b1ac0cc6701316c04c5902715c06c530131440bb6b032d9c0ab5f016d740ab5b00ed640ab57016d540ab5300ed4406b4f02ed2c0bb4701ad0c09a6a02699c0aa6601a97c06a5e01a97406a4f01a93809a4701a90809a3f02a8f809a370268c80486b0261a8078670321980785f02a1780785d4101700485b01e15c0785501212c0784701210c0783f0120ec078370120cc0782d0120ac0782701e09405c7cc291e005c74c451c00d86401e1300484001ad730a358032d5006b5001e0f004830c391f005c780171d006c70c345f00787c0121c006b5c00e9700bc6ac1d19b0a36ac24d9804b5e016d6805b56012d4803b4e00ed0809a6ac1499803a4e00e90803a3d00e8d40986a0361980783d0120e4078350120c707348016d1305348016d100bd7ac415d804d6e0135b70f47ac311d806c6e02f1a80bc6601b18806c5e01717405c5c02f16b0b459c211600bc5601715405c5401b1480bc5101b1400bb7ac18dd805b5d00ed6405b5500ed4409a7ac109d809a5d02695403a4e00e93403a3e00e8c80987a0361d80986a0121a40b8660121840b8560261540d84e01e1340784c012124078450261080484101210004c5e01317404b4e012d3404c5d012d3804b4d01317c04c5e01317406b5f02ed6c0bb5701ad4c06b4f03ad340bb4b00ed240bb4703ad1406b4300ed0406a5f02696c09a5701a94c06a4f02693409a4b02691c09a4501a90c09a3f0268ec09a370268cc0486501216c0485a01215f0205601214c04847c04118048450120fc0483b0120dc048330120bc0482b01209c04823 15 32767 6 63 11 2047 22 4194303
def cc_25_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f019e819a099883920d79327881720d72006e085630344434003204308330012e83288c28802782278026822386210508b10684060106000600030600850001 0x2fe044bf41131657ccf8df00bb7002a9b009a60cf45f00787c0121c2fc05401b17804b5901ad2407c6ea851b006c5e01edb807b6d012d6406b4901e9b807a6201e5b807962cec5800786e01b5b804c6b0131a406c59d04dbc05b6d02edac03b69d00d9c05b6502ed8c03b6101ad3c0bb4b02ed1c06b43cfc9bc0aa6d0269af3c26702a99409a6301a93c09a4bc7891c06a4302e8fc09a3bc408dc09a3301e19f3a06601e19407855bec1500484bbcc12807847a801180484301e0fc0483b01e0dc0483301e0bd6c02e0120ac0782701208cac02201b5f005c5d01316405c5501314403b5902a9740aa5501e1740485901e154048510121240484102b1f006c78cd91d006c7002a9100487801e1d0ab02000f9f80bd7d01b5e40bd7501b5c73847e02f1f73747c0171e806c790171e005c7602f1d405c7402f1c806c7101b1c004c5e01317403b6902ed680bb56016d340bb4a00ed2403b4802ed1805b45016d1003b41cd49f70c27502e9340ca4502e8f70623501e1f40487901e1d40487102e1680485902e1580485102e1180d8450360b8aa0220175ac0bd6a01759c05d6601b1ac0bc6700f17c03c5d01316c04c5901715c03c5501714c04c5100edac0bb6a016d9c05b66016d7c05b5e016d7405b4f016d3803b4b016d1c03b4301ad0809a6b03a99c05a5f02a97405a5b01695c05a5501694c06a4f02692c0ba4701a90c03a3f0168ec05a3700e8cc0486b03a1a8078670361980585f01e1740485b00e164058570161540385300e1440484b01e11c0484300e0fc0783d0120ec058370160d40383301e0bc0482b01e09c04823016db003b60cc85b00786ccc51900786c01218006d7c02b1900786c01218009c5d0131640ac5501314405b5d00ed6405b5500ed440785d012164078550121471a47ccb051005b6cca85b005c6c01b1a32946401718005b4c00ed0004e7c01ede00ab7402ad900a934cc15f406d79c855d406d71cbd1fb2e47dcb51f00ac7a01b1e406c7802b1db1747502b1d32b47201b1c406c7001317804c5dca0df403b79c30dd403b7103ad3403b4903ad1403b4102696b1d25602693409a4ac5091809a4502a91009a3ac108db2707e01e1f40787c0121e4078750261c8048710121c00985a0121669e0560121469e0460261171f5740271600784c01210004850c911f32337c00edc32217c01e1f00487001b1a006a4c01e1900485001e0b00784c 16 65535 7 127 11 2047 22 4194303
def cc_25_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xebd9d703ae07503e125b537584e710c42987070c0da9cab294252354409874b2d1616ed2c8550a29a1d30125c1488c67a86d88c8407c60a140a28005 0x275b806e3780bc6b01b8ce02f18c06e2a803b6f0076d600ed9c01db1803b4f00769600ed1c01da1803a6f01b4dc00e9ac01d35003a6700f4cc00e98c01d31003a4f00f49c00e92c01d25003a4701b48c00e90c01d2100a96f0192dc02a59c06cb100a94f01b29402a51c064a300393a00726e00e4d801c9380392601924a03adb00653635c06c009ad202758406e2f00dc5201d6dc036d8802da6805b4500747cd745b9ad8b300d95e00f2ac01a53803ca600d9466b02880324d804eb700db5501b69a01ad2406da2806b4100b4da01699402d26803a4900b48a00e90401c97004c590138a2036d3806da100ea5e01b4a40168f402d1a80392e013adc0371b803e35007c6601b8c4036db806db100db556b06a801693401d24805a450074820168f402d1a80392e013adc0371bc06e3580dc6701b8c6d6915402db7803b6b00b6ce00ed8c02da7803b4b00b68e00ed0c01d1f35916e00f2cc01e539ab8a300c936019488016930026b4809d6101b8bc037148065b735536a0196ccd50d88065af007b5a00f6ac036d48035a7005b4d00f698036d28065a3005b4501968801ad0802d26805a4501529a02a51401c9f00393d00725c00e48804eb700dc6901b8c203715402db6805b6500b4dc0169b40352700da4a01b48c01a90801d1f003a320152da02a59401c9f00393200725a00e49404eb700dc6e01b8c403715402da6805b4501b4dc01e9a803d3300da6200b48c01691401d1f003a3201529a02a51401c9f00393200725a00e49404eb700dc6f01b8d603719c06e31b5345500b6de032db8065b5807b6a00b6ce01ed98065b1b5236200b69e01ed38065a5b5134a00b68e032d18065a1807b4200b4de00e9ac02d33803a6300b49e00e92c02d23803a430152de02a59c054a780a94700727e00e4f801c9e80392f00725c00e48804e2d804c5901b6be036d7405dad80db5701b6aa02ed4c06da780bb4b01b68e02ed0c01d2d803a4f00749600e91c01d21803a3f00747600e8dc01d1980d94e01b26c00e49804e2f00db5f0176b6036d5c05da980db450074be00e96c01d2b803a5300747e00e8ec01d1b803a3301b2bc0364d806c2f80d85b01b0ae03614c05c1f80d83b01b06e02e0cc01c17809d6e01b8de02f1ac06e3380bc6301b8aa00edbc01db5803b670076c600ed3c01da5803b470076860369b806d23003a3601b2dc01e599a78aa00794e01b28c00e4f9a700a44345e8846bf104d6e1d9abc353537c068af7c97def12dbd825779c4a6ed88fdd611dba3237730466e4857dc80adb8f15770c2a6e084fdbf09db621376be266d784bdab095b5012769a24601b9f0026b234807800f0e801e190036b2804d6400d8d2016d7401dac805b550076a202a9740552a80786500f0c8d201680242c80684a00d08c01e0b85a01100ac7c0138e801b1c00552200487800f0e82cc080026b200786400d6b0d211f00363400787400f0c8d1c1516e822006e7e00dad2d2d1f80363eb4a47c00d8d201b1a00262f004c5d0176fa00ede405dba803b7100d6ba02ed54035a6803b4901768a00ed05a493eb2127500d4bac809540352680ca4568c0f40121e40243c00787600f0ea01e1d00243880786500f0c801a1680242c8068560090a201a11803c2280782e16404401b59403632806c5f00d8bc01b174035af806b5b00d6ae01ad4c035a7805b4d00d69600ed24035a3805b4500d68600ed040352f806a5b00d4ae01a94c03527806a4d00d49601a91c05522806a4301747e0268ec05d1b809a330090b601a1680342b8068560090a601a11c0342300784500f07e0120ec03c1b80483300f05e01e0b8024158078270090462c408804d2400aa4400f0e82c00800373f004d7900dad201b1a403634004c5e0098ba02edf401dbc80bb750076e201ad3405da480bb4500d682d0c9f58b93a806a4d013492c549140352080787600f0ea01e1d003c3280786400d0b40121640342b00485100d08c01e1155002200782e15e04400f9f005dbc005b7400f0c803615001f3e00bd7c00b6d802ed8006c2a009a780154e801e1917f82a0ae020 15 32767 6 63 11 2047 23 8388607
def cc_25_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa92d404a3d147028d831b022e240178000f52de80bd007982f00d9b1b2836500ca0194031c3592aaf0d5a12ac25580a7113c49da822e230542ec8017 0x275b807c6f01f1ac07c6701f18f80455036dbc07b6b01ed9c0db6301ed3c0db4b036d1c07b4301e99807a4e0368fb7f16e01e5980c94600e4f80e93601f15407b5501ed3c07b4701ed0c07a4f01e92c07a4701e90c07a3f01e8ec07a3701e8cc0794f01e4fc0793702a4bc0a92701f5b807c6d01f1a407c6501f18407c55da915007b6e02adb406b4e01ad080da6d01e9a407a6503698405a3d00e8e405a3500e8c40a96d01e5a80796801e5980796501e5900794e01e5080693d01e4e80793601e4d4079340324b80d922dd91900695c01e4d37945801f1400a94c0364837545501ed3f7b34701ed0c07a4f03692c0da4701e90f7a23f0368ef782370368cc0794f01e5380794201e4fc0793a02a4dc0c93602a4bc0c92e02a49c0d92201ed377634503257b7415201a5380794d01a5080793a01e4d80b92e02e48b73014dccd037445001a4f3720140135a407d6101f17807c5a01f16407c5801f15807c520331477545001ed7807b5a01ed5807b5203693403a4903291403a4101e8f40da390368d407a310325bb7116201e5680795601a5380694d01a4f80793d01e4f00693201e4c00b92e02e48b6e35001e5600a9440168d006934db00d007c5edb914b6d35edacd4807b4e02ad3405a3d0168d40c95ed9c5480a94d01e5280794601e5140693d01e4e80793601e4d4079340324b80d9220168f00a9540364800ab6c02a5b007934d980500ca3e0328e7662320328c40cb4e032d2767342032d040a95e01e5180c93e00e4bb6501401f17c09c5b01f15f6f45302ad3c0cb4e01ed2c0cb4901ed1c0cb43da8d080cb41da497c0da5bda095c0da5303693c07a4b01e91c0da430328fc0ea3d02a8ec0aa370328d40ca3302a57c0c95ed905480a94f01e5280794701e5180793f01e4f80793d02a4bc0c92e02a49c0d9220275b80ac6f0331b807c6b01f1a80cc69df51a007c6701f1980cc63df11880cc61ddd18007b6f01edac07b6701ed8f70355d8cd500da6f01e9ac07a6703698c0ca4f03a9340aa4b00e9240aa470329140ca4300e90407a3f0368ec0da3701e8cc0a96f01e5a80796701e5980794f01e5380794d01e4fc0793e01e4c80a92f0324b80a92703648807c5b01316406b5b01ed3c06b4b01ed1c06b4303697c0ba5b03695c0ba5301e93c07a4b01e91c07a4301a8fc07a3b01e8dc06a3301e5380793601f17807b5f01ad6c07b5701ad4c07b4501e97c07a5b01e95c07a5301a8fc07a3b01e8dc06a3301e5780793601e17c0785b01e15c0785301a0fc0b82f0360ac0d82702e08c07d6e01f1bc06c6b01f19c06c6301f15407b6f01edac07b6701ed8c06b4f01ed2c07b4701ad0c07a6e01e9180796e01e59b6115401e5380393e0364db60014 15 32767 6 63 11 2047 22 4194303
def cc_25_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x91019100910090c18f4684ab76f77681760275046c6365da5aec54994e59436c41093d103c823c803659364032ce2cd826d825071be513e008ad084104110010 0x39c014e705539e264e745700395401a5300393ce6c05003c5f01f16c04c5900f15c03c5300f14406b5b01ed3c07b4e01ad2c07b4701ad0c07b4200e96c03a4f01e93803a4b00e91c03a4300e90803a3f00e8f403a3b00e8e803a3701e8d803a35e8857fa115be7c55f9a15301e53c0794b01e51c0794301a4fc0793b01e4dc0693300e4bc0392b00e49c0392301f5b807c6f01f1b806c6b01f19c06c6301f18807c5500edbc07b6e00edac03b6700ed8c03b6200ed3c03b4d00ed2c03b4a00ed1c07b4600ed1403a6f01e9b803a6b00e9a803a6701e99803a6300e98803a55e6495003a4f01e93803a4d00e8fc03a3e00e8f40796f01e5ac0796701e58c0694f01e52c0794701a50c0393f00e4ec0393700e4cc0392f00e4b40392b00e49c0c92500e48c06b4c012d600ca3c0131a00cb4c01e4f3960140135a407d61e5d1b804c6a4d11980cc6201ed7807b5202ad3807b4d032d3006b4901ed1407b4201ad0407b4003293403a4903691403a4101e8f40da350325bb9516201e5680795601e5180794501e4f80793d01e4f00a93501e4c80c92e03648806d6d01f59407d6101f1780ab6e01edb407b5e01ed4807b450169b403a6901699403a6101e5b80796d01e5b00796501e5880795a01e5580793e01e4f40a93501e4c80c92e03648809d6e01edbc07b6b01ed9c07b63e50d540ab4f032d3407b4b01ed240cb47e4cd1407b4301ed040da6f01e9ac07a6703698c0aa4f0329340ca4b00e9240ca4703a9140aa4300e90407a3f0368ec0da3701e8cc0796a01e59c0796601e51c0794601e5140793f01e4f80a93701e4c80a92f0324b80a92703648807c5e01ed7c07b5b01ed5c07b5301ed1407a5f01e96c07a5701e94c07a3f01e8ec07a3701e8cc0795e01e4d80785701e0fc0783b01e0dc078330360bc0d82b03609c0d82301f5b807c6f01f1ac07c6901f19c07c6301f18407c5501edbc07b6b01ed9c07b6301ed3c07b4b01ed1c07b4301e9b807a4601e5997015401e5380794600e4f80d936e4405007c6e0271b007c5e01edbc07b6d01edac07b6901ed9c07b6501ed8c07b6101ed7c07b5b01ed5c07b5301ed1407a6f0369b407a6b00e9a407a6701e99407a6300e98407a5f01e96c07a5701e94c07a3f01e8ec07a3701e8cc0796f01e5b80c96d01e57c0795e01e5480793f01e4e80793701e4d80a92f02a49c07d6501f19407c5e01f17406a5e01a9380ba3e01e5580794601f59407c6502719007c5e01f1740db5901ed4407b4a01ed1806a5e01e9180ba3e01e55807946032510078460271838913401f5b804d6902758807d6102758007c5e01f16407c5201f14407b4d036d178c26e01e95807a4e01e9300da3ee2c5b8b716601e5780694e01e53007946e205100393e0364d807c5e01316409c5201f14407b4e01ed2407b42dd8d0405a3d0168d78915e01e5180793e0364b807d6e01f1b806c6a01f1a407c6601f18b7b46103318007b6e01eda407b6201ed8407b55e20d5005a4d00e92405a4500e90407a3d0368d40796601e5380793e0364b809d6e01f1bc07c6be391a407c6701f18f8d461e291540db6f01edac07b67036d8c07b4f036d2c0db4701ed0c07a6601e9380da3e0325b80794ee1c5180393e03a4d807b4e01ed0805a3d0168d40a95501e5380794201b17c07c5b01f15c07c5301ed7f8535e01ed7407b4f01ed3806b4b01ed1c06b4301ed080da5f02e96c0da5702e94c07a4f01e92c07a4701e90c06a3f01e8f407a3b01e8dc0da3501a8cc0a95701e53c0794e01e51c0794201e4dc079360324d40a92f02a49c06c5f01f16c04c5901f15c07c5301314407b4f01ad2c07b4701ad0c0ca5f02e96c0ca5702e94c07a4f01e92c07a4701e90c06a3f01e8ec07a3701a8cc0a95701e53c0794e01e51c0794201e4e80793701e4d80a92f02a49c07d6e01f1bc06c6b01f19c06c6301f1578445401edbc07b6e01adac07b6a01ed9c07b6601ad8c07b6201ed578335401e9bc07a6b01e99c07a6301a93c07a4b01e91c06a4301a8fc07a3d01e8ec03a3901e8dc0da3501a8cc03a3101e5bc0796e01e59c0796201e5280794701e5180793701e4d80c93502a4bc0a92702a4d004d6901f58407c5e01f14807b4d036d178126e01e95806a4e02e8f80c96601e5780795601e5180c94400e4f80d93601f5b807b6d01ed9407b5501ed3406b4901ed1406b4101693403a4901691403a4101e5980794601e4f80d92e 16 65535 6 63 11 2047 22 4194303
def cc_25_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf015e02bc05780ac8b570a6d0c4a46b78d601ac035806908d105a2034016704a79ce1b9c0036086c00d801947328063087158134020004000800004 0x1ed73bc350eec9700595c00e5401083c05a0d006b4f01ed2c07b4701ed0c12a4f01e8fc07a3b01e8dc07a3300e52c0594700e50c0593f00e4ec0593700e4cc05927ef813fbd04bee811fb904301e0fc0783b01e0dc078330420bc1282b04a09c1082300e07c0581b01605c0381301f17807b5f01ad6c07b5701ad4c07b45ee0d1007a5f01e96c07a5701e94c03a3f01657c0395b01655c0395300e4ec0593700e4cc0592701e17c0785b01e15c0785301a0fc0783b01e0dc068330420bc1282b04a09c1082300e07c0581b01605c0381301f5b807c6f01b1ac07c6701b18c07c55f0d15007b6f01edb805b6b01eda807b6701ed9805b6301ed8807b55f08d5003b4f00ed3803b4d0169bc07a6e00e9ac05a6700e98c07a6200e92c07a4a00e92405a4701e91803a4300e90405a3701e8d80da3501e5bc0796b01e59c0796301a53c0794b01e51c069430164fc0793d01e4ec0793af044e00793701e4d80c935efc4d00593300e4bc0592b01649c0392301e0dbb7034ecc9600ea3800e8c3b1010ec0113b0014ec4493af05403717807b5f01ed6c07b5701ed4c0db4500e97c03a5b00e96803a5701e95803a5300e8fc07a3e00e8dc03a3300e8c80d95f01e56c0795703654c0d93700e4bc0d85f01e16c0785703614c0783f0360ec0d83701e0cc0382f00e0ac0382700e08fb501fed006fb2017eb804c0dd6e01f1bc0dc6e01f1ac07c6701f18c0dc6203715403b6f00edac03b6a00ed9c07b6600ed8c03b4f01ed3803b4d00ed1c03b4500ed0c03b4200e9bc0da6e00e9ac03a6a00e99c07a6600e98c03a6200e91c0da4600e91403a3f00e8f803a3d0365bc0796b01e59c0d96301e53c0d94b03651c0794300e4fc0393b00e4dc0393300e4bc0392d00e4ac039270324940392300e09bad02400e5300594400e4f00593401f1b3a9460016db003b600169b003a60ea01b00b94ce9805007c5f03716c07c5703714c03b5b016d3c0db4e01ed2c05b4702ed0c0db4201697c0ea5e00e96c03a5303694805a4f00e92c07a4a01691c07a4600e90c05a3f01e8f807a3deac57faa15be9c55fa515303653c0794b01e51c0d94302e4fc0c93d0164ec059370324d40b93300e4bc0592b01649c039230375b805c6f0371b807c6b01f1a805c6701f1980bc6303718807b6f01edac07b6701ed8c0db55e90d5003b4f00ed3803b4d0169bc03a6b01e9a805a6701e99803a6301693c07a4e01e93405a3f01e8f803a3b00e8e403a3301e8c803a310365bc0796b01e59c0d96302e53c0c94d01652c059470325140b94301e4fc0d93b0364dc0793300e4bc0592b01649c0392303a9b003a60e78543a006c 15 32767 6 63 11 2047 22 4194303
def cc_25_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xef6bc56750ee3d9c11b5f8e41fc8009001200238246c18d811a063013c675e6ab3255e22b815586a909500a9824f109c092a399701f4e313434b801a 0x7d6e01f1bc07c6b01f19c07c6301f15403b6f01edb803b6d00ed9c03b6500ed8c03b6200ed3c03b4b00ed2803b4701ed1803b4300e99c07a6600e99403a5585c95003a4f01e93803a4b00e92803a4701e91803a4300e90803a3f00e8f803a3d01e5bc0796b01e59c0796301e53c0794b01e51c0794300e4fc0393b00e4dc0393300e4bc0392d00e4ac039270324940392301f17807b5f00ed6c07b5701ed4c07b4901697c03a5b00e94c05a3f00e8ec05a3700e8cc0795f01e56c0795701e54c0793f01e4ec0793701e4cc0392f0164ac0592700e48c07c5e01ed7c03b5b01ed5c06b5301ed1405a5f01e97803a5b00e94c07a520168fc03a3b01e8e805a3701e8d803a3301e57c0795b01e55c0795301a4fc0793b01e4dc0693300e4bc0592b01649c0392300f17c07c5b01f15c07c5301ed3807a5f01e96c07a5701e94c07a4f01e92c07a4701e90c07a3501657c0395b01655c0395301653c0394b00e50c0592f00e4ac0592700e48c07c5e01ed7c07b5b01ed5c07b5301ed1405a5f00e96c03a530168fc03a3b0168dc03a3300f17c07b4e01e97c07a5b01e95c07a5301e93c07a4b01e91c07a4301e8d40595f01653c0394b00e50c0592f00e4ac0592700e48c1285f04a16c1285704a14c0784f01e12c0784701e10c0782f01e0ac0782701e08c0381f01606c0581700e04c03d6f00f5b803d6d01f1b9bb46c01f17807b6f01edb807b6df74db005b6b01eda405b6701ed9407b6301ed8807b61f70d8007b5f01ed6c07b5701ed4c07b450169bc07a6e0369b405a5f01e97803a5b00e96403a5301e94803a510168fc03a3b01e8e805a3701e8d803a3301e5bc0796e0325b7db16c0165ac0596701e5940796301e58bda16001e57c0795b01e55c0795301e4fc0793b01e4dc0793300e4bc0592b01649c0392301e1bbd906cf549600ea3800e8c3d3010f48113d2014f4c493d105403717807b5f01ed6c07b5701ed4c0db4500e97c03a5b00e96803a5701e95803a3f01e8f803a3b00e8dc03a3300e8c80d95f01e4fc0d93b0364dc0793300e4bc0d85f01e16c0785703614c0783f0360ec0d83701e0cc0382f00e0ac0382700e08fd701ff5806fd4017f4004c0dd6e01f1bc07c6b01f19c07c6303715403b6f00edb403b6b00eda803b6701ed9803b6500ed3c07b4e00ed2c03b4700ed0c03b4200e9bc0da6e00e9b403a4f01e93803a4b00e92803a4703691803a4300e90803a3f00e8f803a3d0365bc0796b01e59c0d96301e53c0d94b03651c0794300e4fc0393b00e4dc0393300e4bc0392d00e4ac039270324940392300e09bcf02401f16407c5101ed3807b4201695407a4e01e9080a93d02a4d40ab5c016d400a934ef80d005934032913cb144ef41100a934ef00d3bb03ceec9700a82401f1b3c9460f20db005a6c00e9800a934f1c1b3ba0340324d0168340329100594c0325100393c0164d3b9044f1405006c5f01f16c07c5701f14c07b5ff34d7807b5d01ed3c07b4e016d2c07b47016d0c07b4200e96c05a5700e94c05a4f01e93803a4b01691c03a4301e90805a3701e8d80da35f3057fca15bf1855fc415301e53c0794b01e51c079430164fc0793d01e4ec0793a01e4dc079360324d7c01340164cc0392f0164ac0592700e48c07836ee00d005c5f01f16c04c5901f15c07c5301314403b5b01ed3c06b4b01ed1c06b4301695c05a4f01e93803a4b01691c03a4301e90803a3b01e8e805a3701e8d803a3303a57c0e95b03a55c0e95301e53c0794b01e51c0794301a4fc0793b01e4dc0693300e4bc0592b01649c0392301f17807b5f01ad6c07b5701ad4c07b4501697c03a5b01695c03a5300e8ec05a3700e8cc06b4f01ed2c07b4701ed0c0aa4f03292c0aa4703290c07a3f01e8ec07a3701e8cc0394b01651c039430164fc0393b0164dc039330164bc0392b01649c0392301f17807b5f01ad6c07b5701ad4c07b45f00d1007a5f01e96c07a5701e94c03a3f01e8ec07a3701a8cc0595f00e56c0595700e54c0393b0164dc039330164bc0392b01649c03923 15 32767 6 63 11 2047 22 4194303
def cc_25_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1037c2df037c0df037c0dc0f508b18eb83ad06ac2a51a901a4028049f064cc93023c48e063808b0e2c0890a2407f29fc072357d333b0033 0xbd607fc8a0fe8971fc89200a824013692ff0d040b52f3fb23e7f0464f1c4b5d409280a82d0198dc01f1b403e36004c6900f8ca03318a0b230c144600138b304d144065b741236d81e6d9034d3a031a100ca6e01d4db0049b001d3480ca650194c400e98406d303ff25d7fa4aaf188f5d391a80c96e0192da032579f78a93ed15001527a0321b9fb83600ca4c00f288fa8051f480a01083c02d068fd0d100652200694c019288fcc111f400a3e70140138c0fc4db1f80b63e60147ca0280331780262c809c520138a2027140065af3ee35d0194bc032948064af00c85e7c8028027580026343ec34c00d6800324f1f491a00c93402d068026d41f392e00cb4e009692026d0804da0809b4001949cf94934064a700c94201909c02716404e28bea34e7d0684f148f5d311abe61567c82a8e58539b909b36513401907af8c0d404eb4809d617ea8bcfc9149e21a6ba53457de4ccfb4991ca92f3712466c84880325b9f58af00795600d29c01e53001c9f00e9367c402801f17e19a2d804c5900f8af0c914d3e228807b4f86069c01ed2c03da3807b438566850a897c06d2dc2825701b4a603693c03d25807a4701b48601e8fde191e80da3b01b46ee908d403d19c2015f82e2b6fd855df08a9b9414f00f29601e51dc50a180793f70827ae004edb809bb6313500f2660364bdad095b5312701b2460375b801e37803c6e0078da01edbc03db5807b6700f6c6036d5402da780db4d00f69601ed2406da380db4500b68601ed0401d35807a6a0074d201699c03d33003a630074c201691c03d23007a4500b47e01e8f801d1d805a3700746601e8c806cb780796b00f2ce03658c02ca780c94d01b29603651c064a280594300f27e0364ec06c9b80793300725e0164ac02c93803923 14 16383 6 63 11 2047 23 8388607
def cc_25_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xca190720604bc5782cacbe8710c1c5b35642c81812a6540919099f23e0694d0155192300600c012609c10002 0x693483c6880329120e8a241c0447e02a80324d0026b4004c608326b8032d30035a0009d69013ac307d17a0da293ca34d75468b0689b8064b341815e00f2ac032518064a200393e01d26c0135a0026b0004c6081c6b9030d405c9a6006b400132c00131460a9a740c3428004baff8955e491eba92350192bc02654804ca800993d00fad80135820293600ba607f80d8fb858002d1a41103482069c2e4d0802d1e805a350192bcfc454803e3640e4601726c10109b006d303fb06c81446802a4d20401a005a4c7f409801ed72051a8005a5c0174a0fe417003dae4083507f44b900c57005ca8007c6c8188c102cdb20113600ba6081246802a4d1fc03640703400b49802a49201812009b5980a6a201693802d2140423e80446402a4b600230003a60 11 2047 4 15 11 2047 23 8388607
def cc_25_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa78cd1e3e6c4717bd858cbf471ed1ae89c6b522d7096310a0a2475223014ef52750534cb9785c9b42353112cf886202934128409008480024000f85078083c0004340004 0x1f17c03e2d807c5700f8a601ed3803d2f807a5b00f4ae01e94c03d27807a4b00f48601e8d4054af80c95b0192ae02a54c03ca780794b00f28e01e50c03c9780792b00f24e01e48c03e2f007b5f00f6b601ed6403da9807b5100f68a01e97c03d2d807a5700f4a601e8fc03d1d807a3700f46601f17c03da7007a5f00f49e01e92c03d21807a3501b2be03656c06cab80d95300f29e01e52c03ca380794300f25e01e4ac03c938079230250be04a16c0942b81285300f09e01e12c03c2380784300f05e01e0ac03c1380782301b03e03606c06c0b80d81300fade01f5b803eb6807c6e5488d801f17803db7807b6e00f6da01ed7c03daf007b5b00f6b201ed4c03da9007b5100f68a01e9bc03d3700da6d8804d801e9ac01d34807a6700f4ca01e98c03d31003a6187e4c001e97c03d2d807a5700f4a601e8fc03d1d807a3700f46601e5bc03cb700c96d87c2d801e5ac03cb380796500f2c601e58a1e8b000795f00f2b601e55c03ca980793f00f27601e4dc03c9980d92f01b25603649c06c9180786e8780d801f17803daf806b5b00f6ae01ed1401d2f803a5b0074ae00e94c01d1f803a3b00746e00e8cc03caf80795b00f2ae01e54c0349f80793b00f26e01a4cc01c9780392b00724e00e48c03e2f007b5f00d6b601ed5c03da2c2e34400b4be01e96c02d2b807a5300b47e01e8ec06d1c805a3700d46601e8c403caf80795b00f2ae01e54c0349f80793b00f26e01a4cc05c9780592b00b24e02e48c03e2f007b5f00d6b601ed5c03da2807a5f00f4b601e95c03d29806a3f00f47601e8dc03519807c5e00f6be01ad6c03dab807b4585a68801e97c03d2d807a5900f4ae01e94c06528806a3f00f47601e8dc0351980795f00f2b601e55c03ca980693f00f27601e4dc0349980c92f01525602a49c05c91807c5e00f6be01ad6c03dab807b4585868801e97c0351f80795f00f2b601e55c03ca980693f00f27601e4dc0349980d92f01725603649c05c9180785f00f0b601e15c03c2980683f00f07601e0dc0341981082f02505604a09c0841180b81f01b03603605c05c09807d6e00f8de01f1b403635807c6a00f8ce01f19803e32807c558568a801edbc03db7007b6d00f6aa9f0d50035a7807b4e00f69a01e9bc03d35807a6700f4c601a93c03d2580da4900f48e01a90c03d20806a3f00f47a01e8ec03d1d003a3987447001e8dc03d1b00da3587246801a8cc01d1880796f00f2d601e5a403cb380796371a2c201a53c03ca580794700d28601a4fc03c9e80793b00f2750e04e003c9b80793601926b0dc4d00349980b92f01b25603649c05c9180783686c06801f17802629004c5100f6920168f402d1a80993d01326a01f5b803eb6804d65009ac4013584026b0007c5900f8a401f14406db680db6901b6ca036d8403da680db450134da0269a404d32809a6100f49a02691403c3300486500f0bc01217403c2300484586808800e0f80241d00d8360070640120a804c13006d6d009ad40135a4026b4007d6600faca01f59003637006c6d0098bc01317403daf007b5d8626b801ed54035a480da6d0174d203699405d3080da4d00749203691401d20807a3d01b46b09c5b404cb4c131650132c201e56404ca880c94d01928a01e4f5b789a806c5e00d8ba01ed5405d2c80ba5100f8be01f17803e2b807c538628a401ed5c03da7807b4e00f69a03697c06d2d80da5701b4a601e93c03d25807a4700f48601e8fc06d1e807a3b00f46e01e8d403d19c2615f83e2b703455dfa8a980794f00f29601e51c03ca180793f01927a01e4ec03c9b80793500f2660364bc06c9580d92701b24601ed6402d26805a4501529a02a514035a7807b4b00f68e01693c05d25805a470174860168fc03d1d805a3700f46709453e0f0a5c091477e828601e4fc03c9d80793700f26602e4bc02c9580592701724601ad3c03da5807b4701549e03292c0552380ca4300f47e01e8ec03d1b807a3301b29e02e52c06ca380b94300f27e01e4ec03c9b80793301925e02a4ac0549380b92300d69e01ed2c03da3812a4f00f47e03653c05ca580d94701728601e4fc03c9d80793700f2660364bc05c9580d92701724709013e0e025c070477e608601e0fc03c1d80783700f0660420bc0941581282702104602e07c06c0d80d81701702601b17c03e2d807c5700f6bf0bcd7803dae807b4f00f69c01ed3406d2f80ba5b01b4ae02e94c03d27807a4b00f48e01e90c0351f807a3d00f47601e8e803d1b807a3601b46b0b88d003519c2315f8362b701855df90a980794f00f29601e51c03ca180693f00f27a01e4ec03c9d00793700f26c0324d61689a00693301725e0364ac06c9380b92300f06d0b00d001eb7003d6d01b8d20371840362e80dc5900f8aa03714401dac80db4e01b6840369a801d3480ea660074c203a95806d2a80da4e01b4840368e806d1b005a3501d4690885b5ff8b280c95d0192aa0364f5b489a80e92901b24203716406e2880db4e01b68403a97806d2900a93d01526a00f5b801eb6807c6d0098d201f19406e3080dc5901b8a203adb806db6c2936c01b69c036d080753700da6d01d4bc00e96406d29003a5100b47a0325b4064b2c2115d7fa2aa0364f5b409a809d6800fac801b19004ca800a93c0156b801ad421291a00a93484806802f59004e34c2746100d8ba02716403e2a80cc5184c69d08cd0a11136c212650194ba00e9640752a803a5179847aeac8d60d0b500c9660192ac032554064a738c1427022740324d80549a80c9348322b801e550064a6007944 17 131071 7 127 11 2047 23 8388607
def cc_25_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x86216120d7e0d1eb9974cc5c6996e865a824622fd8409610018302608097b8d5cc4549544c2c51aac44054fb2a3ac80da222e508b012250e0753e18a944fa60d2d81a3503664001b 0x35a7006b420090aa00e0f801c1e806c5e00d8a4016d5801daa80eb4e00769a00e4da2f09a00486500709c00e1340241c80383100b8be03b1780762dc6045a00b8ae03b15807629c5f45200b6be00ed6e2e9ad005b5701d6ac00ed4c025a7804b4e00969a02697c04d2d809a570134a602693c04d26805a4b00b48e02691404d21803a3f00b4760268e402d1b803a330134620121940242f80485b0090ae01214c01c2780384e00709a00e0fc01c1f00483b00907200e0cc01c1900483100905e0120ac0241380482396669f29cd2e529a3ca034393e49e02692e43923809a4390647e0268ee4011b809a338860ab1fc13c02425c660470090871840fc0241dc5c0370090660260bc0241580982700904601f15c03e2b007c5500f6be016d7403dad803b5900f6ae016d5403da9803b5100f69e01ed2c06da4807b4700f68601ed0403d2f80aa5d00f4b601e95c03d2a807a5300f49e01e92c03d23807a4301b47e0268ec06d1b809a330090b601e1680242c80784f00f09c01e13403c2380784500908601e10803c1f80483b00f06e0120cc03c1780482b00f04e01208c02da7805b4b00b692016d1c02da1805b4100d49e01a92c03523806a4300b47e0168ec02d1b805a3300d09e01212c0342380583f0090760160dc0241980782f00905601e09c02411806b4f00d69601ad1c035a1806a4f00d49601a91c0352180aa3f01547602a8dc0551980684f00909601a11c03c1f80783e00907601e0dc0241980a83200f05e0120ac03c1380482300d69e01a93c03525806a4700d48602e8fc05d1d80ba3701746601a53c034a580694700d2860424fc04c9d81093701326602e4bc04c9580b92701324601a13c0242580684700f07e0120ec03c1b80483300f05e0120ac03c1380482300f03e01206c03c0b80481300daca01b19402632006c5f00d8bc01b174035af806b5b0176b201ad5c035a9806b5100d69e016d34035a5806b4a00769200ed20035a3806b4600b68b164d10035a1803b4100d4be01a96c0352b806a5300d49e01a93403525806a4a00d48e01a91805522c5824400d48602e8fc04d1d80ba3701346601a51a2b8a200685f00d0ba01216c0342d00685700d0ac01e1540242580684a00909201e0fc0241d80783700906601e0bc03c1700482b00f04e01208c5e011009d700194880261e003c3600486800f0c8012180064140bb0200138c00261a004e2800985800faf80135c004eb045447c8a66f8036dc004d3045217c00f0f80121e003c3a0048700130d00135a403e2f007b4d01b68a01e93404d2280786e0090da01e1780242e80684e00707c0120e806c1b00383200905402609803eb7806d6e009ad60135a403eb3807d63504ac4013584026b0007c5f00f8bc01f16c0362c807c5700f8a601f1480362880db6f01b6d6036d9c06db1807b5f00f6b601ed5c03da9807b4f00f69a01ed2c03da380db4500f6871549bc04d35c512670134c601e97c03d2d807a5700f4a601e93c03d26807a4b00f48f12491403d2180da3f0134760368dc04d1980786f00f0dc0121ae198350048690090d001e19c03c330048638a00c401218403c2780784e00909601e12803c2380784600908601e10803c1f80783e0090760360e803c1b8078360090660360c803c1780782e0090564cc0a803c138078260090462d808802e2f805c5d00b8b601b16402e2b80dc5500b8a601714402dab805b5600b6aa016d3c02da7003b4b00b68e00ed0c03da1005a5f00b4ba01696c02d2b80aa5500b4a601e93c04d2580da4700f48600e8fc02d1d805a3700746600e16c01c2d00385900f09e01212c03c2380484300707e00e0f803c1e80583700b06a00e0cc01c1900782f00905601e09c02411804e7e00f8fa01f1e403e3a807c7100f8ca01f17403e2c807c5500f8a2036df403dbc807b7501b6e2032d7401dac80db550076a201e9e803d3c007a7600f4ea01e9d003d2b007a5500f49c01e9080651f009a320090d20261a003c2700784a00f08c01e10803c1f00983a00f06c0260c803c1680782c00f04c01e09403c1200ac6e00f8da016db401db4805b650076c201e9b803d36807a6c00f4ca01e98803d27007a4d01348a01e9080551f009a3200f0da01e19403c168078250158be02b17403e2d806c590158af13115403e29806c510156be016d74055ad803b590156ae016d54055a9803b5100f69e036d2c06da3807b4300f4ae01e95803d2a807a4f00f49c02691c03d21009a3f01547c0268dc04d1900784f00909601e11c0242180783f00907601e0dc0241980782d00f04e01e09403eb2806c5e00d8a4016d3401da4805b4500768201e97803d29006a4d00f49401e91803522806a4401947c0268c803c2f00785a00f0ac01e14804c2500484900f07c0260e803c1b00983200f05a01e0b004c1500782600f04a01e090036b7009d6200f8bc01f16403e2900cc5101b69a032d1406537009a6200f4b401e95803d27007a4d01947c0268c803c3700986a00f0cc02618803c2700984a00f08c02610803c1f00983a00f06c0260c803c1680782c01305401e09803c12807824009cfc01f5f8056be80ad7c00faf401f5e403ebc007d7600faea01f5d003eb900cd71894ae001f1f40363c807c7500d8e201f19624a3200db7d0076f201edd401db880db5d0076b2032d5401da8809a7d00f4f401e9d803d3a807a7400f4bc01e97403d27007a4201947c0268c80243480986800f0bc01e17403c2e00985a0090b201216003c2b00785500f0a80261480242880485000f09c01e12803c2300784200f07c0260e803c1b00983200f05a01e0b004c1500782600f04a01e090035af00db5a01b6ac01ad4801da7003b4200749c00e90801d1e803a3501b0bc02614802c2500584600b0740120e404c15009826009cfc0375f405ebc80dd75017ae20375940663f005c7d00b8f801f1e80663c807c7800f8ec0171d402e3a00dc720198e311d1c003e2f00dc5a0198ac01f14802dbe803b7900b6ea00edc404d3e809a7500749c00e93401d1f003a320090d20261a006c2f00985a01b0ac0261480642700784d00f0980161280242480484800b08c01e11403c2200984200908201210001c1f00583a00b06c00e0c804c15009826009adc01f1be2d236807c6b6888d201f19d70a32807c638ac8c313d15406db7c4e36d00f6d600eda403db3a0036501b6c600ed8403da780db4b01b68e01ed0e26937c4b26d00f4d601e99c83132809a6300f49e02692e24123807a4301b47e0268ee2311b809a330090b310c16003c27afa04e009096bd012803c23aa3046009086a4810803c1fa1603e00907684c0e803c1b9ba0360090666c40c803c1796e02e0090564c40a803c139000260090462d408803e2d807b5f00f6bc01ed6c03da9807b5200969e012d38025a6807a5f00f4b601e95c03d2980da4f01b49603691c06d21807a3f00f47601e8dc03d1980795f00f2b601e55c03ca980994f01329602651c04ca180793f00f27601e4dc03c9980992f01325602649c04c91807c5f00f8b601f15c03e2980db5f00f6b601ed5c06da9807b4f01b696036d1c03da1809a5f00f4b601e95c04d29807a4f01349602691c03d21809a3f0134760268dc04d1980484f00909601212802423c440460090860120fc0241d8048370090660120bc0241580482700904601f5b803e37807c6e00f8da01f1640262c007b6b00f6d401eda403db3807b6600f6c601ed8403daac3035400f68e01ed1803da2807a6f00f4d601e99c03d31807a4f01b49a01e92c01d24807a4700f48a01e90c01d20807a3f00f4760368e403d1b807a3300f46201e5bc03cb580796700f2c601e53c064a680794b00f28e01e51403ca180793f00f27601e4dc03c9980d92f01b25603649c06c91807d6e00f8de01f1b803e36807c6700f8ca01b18c03e31007c5500f6ce01ed9803db2807b555f66a801ad3c03da7007b4d00f4de01e9ac03d33807a6300d49e01e92c03d23806a4300d47e01e8f403d1d803a3900f46e0368d403519803a3100f2de01e5ac03cb480796700f2c6e38584034a780794b00f28e01a50c0349f80793d00f27601e4dc0649a80693301725e0364ac06c9380b92300b8be01f16c03e2b805c5300f69c01697c03d2d807a5700b4a601e93c03d25807a4300f46a01657c06cad80d95700b2a601e53c03ca580794700f28601e4bc03c9580792700f24601f17803daf807b5e00f6b601ed4c03da9007b450074be00e96c01d2b803a5300747e00e8ec01d1b803a3300f2be01e56c03cab80795300f27e01e4ec03c9b80793300725e00e4ac01c93803923 18 262143 7 127 11 2047 23 8388607
def cc_25_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x87090b0e121424083070602061be897c82f319e603c817708ed05d80bac1730ae30dc60364a6812cf059a132444c628d2d1809c5b30222cd03298019 0x1e3647d36800b6c80361d23a1a247b2348f226800ed0006c3247b35c0076a00361923c9ae003b5001b0c91f51b001e30005b648f86a80268e23d11a47813401b0e91b00d006c32003d6c8ec8d8016d72399a800d8740170d91d0d7001e3447346400b6d80361d003c3200786400f0c91c51b004d244702448de28801e1d0075ae003b5000f0c803b1b001e30004b6c0076d0016d9001db046d13400f0e80120e23601a003d6c009ad001359001eb0005b5c0076a001e1d005c3600486000f0c91a4db003c3a004c5e0098ba012d38025a6804c5f0098bc0131763f1af80eb5d8ee6b600ed663a9ab80eb558e46a600ed46371a7c6b34b8d468f1a0d0c04d2f809a5d0134b602695c04d2a809a5301349e02692c04d23809a4301347e0268ec04d1b809a330090cb1101900242fc6705e0090ba01213e3382700484b00909201210c0242100484100907e0120ec0241b80483300905e0120ac024138048230078bc00f17405daf003b5d00d69c00ed08024328048590090a200e0d80241a8048550078bc00f17401dad003b5900d6ac00ed4401da6803b4a00769200ed20035a3003b4500768201a93403525006a4601348a032910034a34641440090ca0121740242a80484d00909201211402420803c5e0078ba00ed7401dac803b550076a200ed2401da0809a5d0134aa0121940242e8048590090aa012144024268048450078be00f16c01e2d003c578ca8ac00f14c01dafc6335e0076b600ed6801dabc623560076a600ed4801da7803b4e00769a02697c04d2d809a570134a600e93c01d25809a4900748e00e90c01d20803a3f00747a00e8ec01d1b809a350074660121940242f80485b0090ae01214c01c2580384a00909200e11c01c2300384300708200e0dc01c1b00483500905e0120ac0241380482300b8ba01715402dab005b5500769c012d28025a3003b420134ba02695404d1e809a350090ca0121740242a80383d0090720120d402418805c5d00d8b401b15802e2a80ec5400b6bc016d7401da7006b4d009694012d18025a2804b4400768401a97404d2a806a3d01346a0121940242e80485500707a0120e40241a804831 15 32767 6 63 11 2047 23 8388607
def cc_25_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x9901300a562c9c48f9117222c0c541880b1002200434386810c06180430086010a0a140424184810901f2832af6386b1594479e693422593c6538032 0x24702e00485093c8d802a9124e8a248d06c0090c003ad7001da848c05c0090a003b1b001e30003b6800b6c802a8d24d89a48b06c0090c000f5b002eb2005b5c0076a1260d000553648a05c0090a001210001d2249845492e6d800e8f24483600486092a69802a4d24a01a4920240152692380d246012004b4b01368e026d0e49927c9124b92048f23c90e4691fc8b23b91446f2248cc04ca780994701327e0264bc04c9380cb5f01d6ba02ad6c01dac80ab570196aa032d4c01da8c9c34f934697264d1e4b1a1809a5f0194bc02697404d2780ca4e0134840268fc0651f009a3701346402619404c2f80c85e0130bb2201700242d8048590130ae026154024298098520090a201214004c2780484b01308e01210c04c1f80483b01306e0120cc04c1680482b01304e026094034a500694600f0aa00f17801e2e803b590076a200ed3401da2806a5d00d4b401a95804d2a805a4d00d49401a91804d2280ca4400d28d21851003c3280684d00909202611402420803c5e0078ba00ed7401daa803b4900768202697402d2a809a4d01348a02619404c2e8048590130aa01214401e2f803c5b0078ae00f14c01dafc8535e0076b600ed6801dabc843560076a600ed4804d2f809a5a0134ae03295801d25003a4700748c00e8dc01d1b009a350130ca02617c0242d8098570090a600e13c01c2580384700708600e0fc01c1e80383b00907200e0dc04c1a8038330070620120ac04c13805c5d00b8aa016d5802daa803b4e00768402697404d2a803a4e00748400e8f401d1a80986501307a0120e404c1a80483100b8ba01715402daf005b5d00769c00ed080352e809a5500747a00e8d403c3280683d0090720260d402418805c5f0198bc03316e4122d005c570198ac03314e40a29005b5f0076b6016d5c01da9809a5f0134ae00e93c01d27003a4d00747e00e8f801d190098650130be01216c04c2b80485301309e0261340242580484900b08e0261140242180484100707e0120ec02c1b80383300905602609c0262f804c5e0098ba01ad7c05dad80bb5700d6a601ad3c075a680bb4b00769202ed1c075a2806b4300768201a97c04d2d809a5700d4a601a93c04d26809a4b01348e02691403521809a3f0134760268dc04d198048650090b60121680242c8048578ce0ac01214c024288048478ce08c0121140241f80483b00906e0120cc0241780982e00905601209c02411804822 15 32767 6 63 11 2047 23 8388607
def cc_25_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6c1a546993195109404910c8473753d6f1866a26194543653824fcf4f814d884d804cc34cc04c424c4042e63e1331342c531ff21f421bce1b4215d609f00027 0x1b0c800f5b25f236005b5c01b6a00361d003c36004c5f0098bc0131765f9af805b5d01b6b600ed665e9ab805b5501b6a600ed4403da780db4b01b68e01ed0c04d2f809a5d0134b602695c04d2a809a5300f49e02692c04d23807a4301347e0268ec04d1b809a330090cb1101900242fb0205e0090ba01213d8102700484b00909201210c0242100484100907e0120ec0241b80483300905e0120ac0241380482300b8ba01715402dab005b5500769c012d28025a3003b420134ba02695404d1e809a3500707a0120e401c1a80483100b69c01ad0801c1f00383d00b8bc01b14802dab003b5500b69c00ed3401c9b4ba13400709c00e1340241c80383100b8be01717802e2dcbb45a00b8ae01715802e29806c5200b6be00ed6e5c9ad005b5700b6ac00ed4c025a7804b4e00969a02697c04d2d809a570134a601693c04d26805a4b00b48e01691402d21803a3f00b4760168e402d1b803a3301346201217c0242d8048570090a600e13c01c2700384d00707e00e0f80241d80483900706600e0c80241880482f00905601209c02411ccd45f98c8b731115e60a29809b5f0136b6026d5c04da9809b4f013696026d1c04da18049658862c801257d800af00495b0092b401255d538ab0049530092a401253d0d8a700494b00929401251cde0a30049430092840124fc04c9f00493b0092740124dc04c9b0049330092640121940242fcc005e0090b60121680242bcbc0560090a60121480242780384e00909601212802423cb804600908600e1080241f80483b0090740120dc04c1b00483300769e026d2c055a3806b4300749601691c01d21805a3f0074760168dc01d1980785500d09e01212e3802380484301907e0120ec0541b80483300705e0120ac02c1380382300769e00e92c02d23803a4300b46e01a53c04ca5c9d14700d2860424fc04c9d81393701326600e4bc02c9580592700724601e1540342780484b8de08e01210c0841f80483b02706e0120cc01c1780482b00b04e00e08c04c0f80481b01302e01204c01e2f004c5a0098ac00f14a591ad00eb5600969a00ed2402da2803b4101349a0269140243280786400d0bc01214802c2700484d0090740160d801e2f803c5e0078ba00ed6e589ad003b5900b6ae03ad5801da9803b5100b68e03ad18075a2806a5f0134b727095c03529805a4f01949a02692c07525009a4801d48e03a91806522cb624400b48600e8fc02d1d805a3700746603a51a5a8a200786500d0be01216e3702b80485300b09e03a1340242580484901d08f2d01140242180484100707e0120ec02c1b80383301305e0120ac04c1380482396026801e19001e2f003c5d00b6ac00ed54035a3003b4594868801a9280352300694600726d2bc4d003c3280684d96408a01e15001da7003b4d00d46c01a4e80349b00785500d07b2c00d4075a4003b400132400264a256092003b4f95e69c00ed1c01da1803b4201d48e00e8fc05ca780994b93628e02650c01c9f80393b00726e00e4ce5709780992b95a24e02648c06c2a80b84f0090971b411c0242180383f00707a00e0ec01c1bc5e0350070672ac0bc02415caa02700904602607c0240d809817009026012d78025ad005b560096a400ed3801da5003b460076840268f404d1a8048650090b51b015801c2700384200707c00e0f404c170048220078bf2c517801e2e803c570078aa00f14c01e29003b5701d6ac00ed5401da7803b4e00769a02e97c04d2dc9a2570134a600e93c01d25803a4700748600e8fc01d1e803a3b00746e0328d401d1980393695226803619405c2f80485b8d60ae01214c01c2780384d00709600e11e2e82280384300707e00e0f401c1d80483900706f2a00d401c1980383101305e0120ac04c138048230078ba01316401e2a804c5100b6ba00ed64025aa803b510134ba026954024328058560090aa01212805c2300483a00b06c0260b802411003c5f0078bc00f17402daf80eb5e01d6ba016d3c075a7003b4b00769200ed0e519a1003b410174be03297402d2d805a570194aa02694c05d27809a4b93248e02690c01d1f805a3b00b46e00e8cc06c3280b85f94c0ba01216c0242c80585701d0aa01214c0242880b84f0090971a811c0242180383f8ca07a0120ec02c1b80e8350070660260bc0241580982700904602e51803c2a803c5e0078ba02ed7801daeca435c00b69c00ed3403526c9824500f0ca0121240242080383d94406a012d0003c32003c5a9448ac016d78025ad004b560096a400ed3801da5003b460076840268f404d1a80486500f0c801a1780242900384e00708400e0f801c1e80482a01304c00f17c01e2e803c5b0078b400f15e51a2b003c550076be03ad7801dae803b4f00769c00ed340352f809a5b92c4ae01a94c01d27803a4b00748e00e90c01d1f803a3d00747600e8dc0651a803a3300f0ca01a17c0242dc680570090a600e13c01c2580384700708600e0fc01c1e80383b00907200e0de5081a8038330070620260bc0241580982700904601ad7c05dad80bb5700d6a601ad3c065a680bb4b00769202ed1c075a2806b4300768202696804d2b80ca5601348e03291804d22809a3f01346e01e1940342f80485b0130ae01214c0342780984d00909601212404c2380984500908601210404c1f80483b01306e0120cc02415809827 16 65535 6 63 11 2047 23 8388607
def cc_25_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa00d4e06a6034699a2c150c1685034280a100d08026441222089cec186deb42ec13710a307058300c10160802aead46229a123be29bc449b8643151c0b06aec04620004 0x3b6000729802a9b005dab4df26a9bc4cc02e97805d2ecd52550174a400e93a6e8b54dc1660172ad35455401ca700394d00729802e4b805c9680986a01b0cc0260b404c1280981d0090320260540240880d84c009080016db001db000aa6c01b0d801218006c2a003a609b4ad536559805e354d84669aa8bc02f17401dae803b590076aa00ed4405d234d716a9ac2cc02e57805cae80b94e9aa29202e50805ca080393e0130d403619806c2f00985d01b0b801216404c2a8098520090a202614004c0e8098150178b73ad15c01dad803b5700769e00ed2c01da3803b439ce48d39056e700ab80b94f9b629735051c05ca180393f0130b602616804c2bb4e05601309e02612c04c2380984300707e00e0ec01c1b80383301303e02606c04c0b809813017ad742559c01e35803c670078be00f16c01e2b803c53a086ac00ed1a7d1334f625e9e04ac00e93a6989200986b0130d402619da683300985f0130b602615c04c2980384f00709600e11c01c2180482901304a01259403cb200695e0092b401e558024a900794e00929401e518024a100393e0092740164d801c9900486500d0bc01216803c2b00485201909c0121280542300484200707c0120e802c1b0038320092ca01e590034af00495a00f2ac01254803ca700494a00f28c01250801c9f00493a00b26c00e4c803c9700492a00f24c0124880243280685e0090b401e1580242901084e00909404a1180242100383e0090740160d801c1900482a01304c00f1780262d004c560078a401ed6803dab004b4d007692016d1401da0809a4d00f48a0121940342f00485200f09c0121340241d0058360078bc0131680262b003c5200f6b401ed58025a6803b4900b68a00ed0404d26809a450090ca01e1900342f00485200b09c0121340241d005836007adc00f5b403e35003c6900f8cc00f18403e2b00dc5500f6ba01ed6804dac007b560136ab344d5003d2b4d02540092ea01e5d0034b700496a00f2cc01258802caf00495d01d2b8012568024ac80495800f2ac012556678aa0049520092a201254001ca700494a00b28c00e50803c9f00493a00f26c0124c80243a80686e0090d401e1980243100585e0090ba0161700242d0048590090b001e1580242acce0540090a40121440242800384e00909401611801c2100483a01306d33049003e2f003c520092ca03659005caf00495a01b2ac01254801ca700394d00729800e52801ca300494537c28800e50806c9f00493a01b26c0124c804c9700492a01324c0124880243280685e0090b40361580242900384e00709a00e13001c2500384600908b2e811001c214cb03e0090753280d80241900482a01304c012d78025ad005b560096a400ed3801da5003b460076840268f403d1a8048650090b401e15801c2700384200f07c0120f4025af004b5a00b6ac012d4801da7003b4a00768c00ed0804d1e809a350090b403615801c2700384200707c00e0f404c1700482200fadc00f5b401eb2803d6201b8cc00f19401e2f003c5d00769a026d1401d234c92440092ea0365d005cb700496a01b2cc01258801caf00395d0072b800e56801cab00495537a2a800e54801ca700394d00729800e528024a480494800728c012516640a200394200728200e50004c9f00493a01326c0124c80243a80686e0090d40361980243100385e0070ba00e17001c2d0038560090ab2e415001c2900384e00709a00e13001c2500484900909000e11802422cc704400708400e10401c2000483a01306c00f1740262c803c550098a2016d7401dac804b550076a201e97404d2a80486500f0ac012154024250078460090740160d801eb7003d6d00f8dc01f1b403e2f003c5900f8a400f14404db6809b650092ea0365d005cb700496d98a2d80125a8024b480496800b2cc012594074b20049620092c201258005caf00495a01b2ac01254801ca700494d43e29801252802ca300494501d28800e50804c9f00493a01326c0124c80243a80b86e0090da02e1b0024350048690090d0016198024328058640090c40121840243000685e0090b40361580242900384e00909a00e1300242500584600908a01611001c2100483a01306c00f16803e2b005b5e0096b4012d58025a9003b4e00769400ed1801da1009a3d00f46a0121940342f00485200709c00e10803c1f00483d00905402609801e2d007c5600b6bc012d68025ab004b5200769c00ed2801da3003b4201347a0268d40243280786400d0bc01214801c2700384200707c00e0f402415007826007ada00f5a803eb3003d6500f8dc00f1b401e2f003c5d00769a026d14024ba80797400d2dc0125a803cb30049620072bc00e56801cab00395200729c00e53401ca600394a00929201252001ca300494598628800e50801ca080394000f27c0124e803c9b0049320090ea01a1b8024350078660090c400e17801c2d0038560070a400e13801c2680384c0070940121240242400384600908b30811001c210038410070800120e804c1b004c5f0098bc013174035af806b5b00d6ae01ad4c035a7805b4d00d69600ed24035a3805b4500d68600ed040352f806a5b00d4ae01a94c03527806a4d00d49601a91c04d22806a4301347e0268ec04d1b809a330090b60121680242c80485700d0ac01214c0242880484700d08c0121140241f80483b00906e0120cc0241780782e00905601209c024118048220078d8036da002db200d874 17 131071 7 127 11 2047 23 8388607
def cc_25_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xaea55d02a6550d08fc91e06226c10d6a60d305a2130505f84b235097204340028001000199a32825d20b418b2e16002a0838706c10b88170000b8000 0x1b5ba8022f006c590178a401b1467f9b7003b690076c400ed8401da6803b4501748d3f091001d1b00986d0130ca01e17403c2a806c5e0196933f497801d29003a3d00746a01e13403c2280c83e0130640331a40662c806b6900d6c202ed567e1aa003a690074b200e93401d2280786d00f0ca02615406c2a00c84e01308540d1be8123680bc6b00d8d340519e79a3280bc6300d8c33f915401db5803b690076b200ed3c01da5803b470076873ec91801d1b00986f00f0da0261ac0243480986700f0ca02618c0243080985569e0a802613c04c2580984701308600e0fc01c1d80383700706601e150036b74f946e00d8da01b16401db4803b6100769a00ed140352300786d00f0ca01e15403c2a006d6e00d8b200edb401db4803b650076c201a91803c3680486900f0ca01218403c2a80785400dad601b5a8036b3cf856600d8d601b1a803633cf74660076d600ed9c01daf803b5b0076b200ed5c01da9803b5100769e00ed3401da5803b4900768e00ed1401da1803b4100d4ac01a91803c3580986a00f0ce01e1980342f80685d00d0b601a15c03c2a80685300d09e01a1340342580484900d08e01e1140342180484100707e00e0ec01c1b80383301b0a800f5b006c2200bd6e9ea8dc02f1b67a1b7003b6d0076d200ed9401db1003b610076c001e1b4024348078650090c202615406c2a003d6c01b08802f5b805e2ccf236e0076d200ed8801db0803b6000769a00ed1404c368098650130aa03615005eb580bd6a017acf3cd59805e3580bc6a0178cf3c519801db5803b670076be00ed7401dad803b590076ae00ed5401da9803b5100769e00ed2c01da4803b4700768600ed0404c3580986a0130ce03619804c2f80785d0130b601216404c2b8078550130a601214404c2780984d01309602611c04c2280984300707e00e0ec01c1b803833007ad93a88d006c2200ba36017adc02f166779b7003b6d9dc6d800eda401db2803b620076c200ed8001da6803b4501748d3a4912768b6cdd1699b22cb3b058405ca6cd81450130da0121a404c328048610130aa03615006c1a00bc5e0196933a897801d2900984501b0880320f804c19003a4802d4880261400662d80ac570176b602ed6805dabce93560074b600e95c01d27803a4b00748e00e90c01d1f803a3b00746e00e8ce730adce21579d029e02e4fc05c9d80b93701726600e4bc04c2d80985a0130ae03615804c2780d84e01309602611c04c2180984201307e0260ec04c1b80983300705e00e0ac01c1380382301303e02606c04c0b80981301b0b8012142731ab4e12659be4b535c95a708b280b95e9ba2b539455805ca900394e01303a01206404c0a8048110154b802b1b009e30016a6c0074c13855ba71a3680bc699b28ca02f1840b5b7003b6d02d6d800eda401db2803b620076c200ed8009d37013a6c9c448d3845666f0a54d61460130da0121a404c32804861 15 32767 6 63 11 2047 23 8388607
def cc_25_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x93ea8f1381b67e4d7564728b6a2268c562d860c856e84bec469538b82af7290727c52703244b240122861a22194318c214d0101305aa04450209004700400001 0xcd7a00baec0175b802eb6805d6c017ad401759802eb2805d640178f40171d802e36805c650176f4032dd802db7005b6d00b6bc02ed768f9ae003b4e0076840329e80553b00aa6d0154ca00e97801d2e803a4e00748400e8f401d1a80c87a0190ec01e17402c2c8058550130a202e0f40241c80d83500906201b5b802e34806c5900b6da00eda402db2803b6100b69a016d140553680aa6500d49a02a91403c3680486900f0ca01218403c2a80785400dad601b59c01e35805c6700b8be01717401e2d805c5700b8aa00f14c035b5806b6a00d6cf474d9802daf805b5e00b6ba00ed3c01da7005b4700768600ed0805533806a5f00d4ba01a95c0552a803a4f00747e00e8f40351b803a3500f0d72041a803c3380786600d0be01a16c0342b80685300709e01612c02c2380384300d07e01a0f40341d80483900d06e01e0d40341980483100f05601e09c02e2b005c550076ca00ed7401daa803b4d00768a02a9740552a803a4d00748a00e8f801d19005c5f0198b746d16802e2b80cc560178a600ed9401daf803b5b0076ae00ed4c01da780cb4e00769a02a97c0552b803a4f00749c00e93401d1f803a3e00746402e17c04c2d80d8570130a603213c02c2580584701308600e0fc01c1d8038370070660260ac04c13803d6e00b6dc016d8802da3005b4500b4dc0169880552680aa4500747a00e8d401eb7005c6f00b8d601719c02e31805b5900b69e016d2e8c9a5005b4700b68c016d0c02d37805a6e00b4c402a93c05523803a3f00747c00e8f402c3780586b00b0ce01618d8302780984b55808e02610c02c1f80583b00b06e0160cc04c1580982700b8ba01715402dab005b5500749c01717c0662dd1745a00b8ae03315806629805b5f0076b6016d5c01da980ca4e00747c02617c04c2d8098570130a602613c02c2580584701308600e0fc02c1d80583700706600eda401db0805b4d00b68a02a9b805531005a4600b48a02b1bc0563580ac670158c600edac01db480ab5900b69e02ad2e8a9a5005b4701568c02ad0c02d3780aa6e0074d600e9a401d3180aa620074c201693c01d25805a4700748602a1bc04c3580a8670130c6c1013c04c25aaa04701308602a0fc02c1d80583701306600e0bc02c158058270070460335e802ebb005d6e01bad401759803eb100cc7a0198ec02f1b806e3500dc660178c40131780262e804c5c0196f4016dd801da4803b410134f402a9d801d2f003a5d00749a00e91401d1f003a320130f40321d806c3700986200b0b401216402c2c00585600b0aa0161500242880584600b08a0160e802c1b00982a01304c01f5b803e36806c6900f8ca01b18402db6803b6900b6ca00ed8404d36809a6500b0cc01619403c2a80785400f09c01e10802c1d00583601305401e09803eb5807d6700f8d601f1a803e33d1246600f8be01b17803e2d807c5a00f8ae01f15803e29806c520076d6016d9c02daf803b5b00b6ae00ed4c01da5803b4900b68e00ed0c01da0809a6700f4be01e95c01d27803a4d00f48e00e91401d1f80486b0130d401e19c03c3300785f00f0bc01216c03c2b80485300f0a401611c02c2300584500707e0120ec02c1d00583700b06c00e0cc0241580982a00f04e01e09a9b2b5d325670198d74c51a802e33d2e46600b8bf4ad17a9522dd2245a00b8af48115a8f229d1c4520076d7468da802db3d1836600b6be00ed6c02dab803b53a2c4d402a99e8a13300aa5f0154ae00e93c01d27003a4d00747e00e8f801d1900986b9000d511819da803330305f0130b6aa415c04c29d1304fa2209a01612c0242480584720408a02610c0242080383f00b0760160dc01c1980982b01304e00f9f2841a24f42749fe4a93c89127789200d85401768c01699805d234ee12400905201b5b28392200d8540076da00eda401db2803b6101748c01e1b4024348078650090c202615406c2a00d854017af942d1f001db84f436c0076c003615005f3f00bd69a1e8fc00f1f68723e003c790078ea00f1c801e38803c700078ba00f15405dab50635400768d4349fa8613e50a2769e64e93f89900352f4f825c0174ad3c495001d274eb1240130fa0121e404c3a8048710130ca036190024148078259fa4893a849006c22006c5c01b08802f5b80662cd0836e0076c400ed3401da2d0726e9f84a803293801d1f4e91240130aa0361500642700984200f04a0335a8056b300cc6a0198cc02eda8065b3003a590074a200e92401d2080986a0190cc02a17804c2c8098520130a202614003c26807845019ad602b59c05e3580bc6a0178cf41919801db5803b670076be00ed7401dad803b570076aa00ed4c01da7803b4b00768e00ed0e7d93350525e00d49c00e8fa7389200986b0130d402619c06c3300985f01b0bc02616c04c2b8098530130a402613c04c2580984701308600e0fc01c1d80383700706601e094036be00bc789ea8e940119006c324f54560178aa00ed6404c3280d86400f0ba01216403c2a80485100dcf802f5f27aa3600bc6001d6f800edc006c2a4fd234 16 65535 6 63 11 2047 23 8388607
def cc_25_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe80be80be41bb4caf70a42d9d1c99108e2c8d048c4388ce7d6e73e66f52689b5e2a55a24c653f7434ab338432c32f0f2e822e802e802a511b7c14da063b0018 0x29e89a54046ea7e8c54f8dba9e1b1003a690074c201693402d22805a3d00b46a0260e404c18d5056ba9ead553559ea3ab300bc6ba8c8d551119ea0a33003b6b00b6ce016d7c02dae803b5b0076b2016d5c02daa803b530076a2016d3c02da6803b4b00b68e016d1401da1d3b26600747c0261ac04c350098676ae0cc02617c03c2e80985b0090b202615c03c2a8098530090a202613c04c2580984901308e02610c04c2080383f00b0760160dc01c1980bd6b019ace0171ac06635005c6700b8cc01717c02e2f005c5ba3e8b401715c02e2b005c5300d8a400edac01db5003b6700b6cc00ed7c01dad803b570076a602a99801d27003a3e0130d60261a804c3380c8660130be02616c04c2b80985300b09e01e13402c2580484900b08e01611402c2180484100707e00e0ec01c1b803833ac4ad757159c01e35805c6700b8be00f16c02e2b803c53aaa6cc00ed3aaa13355125ea744ad4e491804c3580986a0130ced5819804c2f80985b0130ae02614c01c2780584b00b08e00e10c0241480982500b8ba01715402dab005b5500769c00ed080552e80aa5500749c00e90801d1e803a3500f07a0120e403c1a804831017cea02f5d403637005c6d00d8d802f1a805e33005c650198c801b1880362f005c5d00b8b802f1680662cd374580178ac01715402e2a006c520178a201b14002db6805b6500b6ba00ed6402daa803b510154da02a9940552e80aa5500749c00e93401d1f003a320170ba01216406c2a80485100f09a01212403c2280484100b6e9490d90065aa35506400b6f8016d71aa032005c5d00b8aa016d7802dae803b4e00768402a9740552a803a3d00746a01e0f40241c80783500906202f9f805eb480cc7e00b8fa0171f29aa3d00cc79a4e8f00331d802e3a805c74a688e40331c699a38006c5e00b8ba03317294a2d00cc5600b8aa03315003629005b7d0076f2016dd401db8805b5d00b6aa02a9f40553a80aa5d0154aa00e93801d26803a3e0074640361f40243c80d8750090e2036195a983200784d00909201e11402420805c6500b8be00f16c02e2b803c5300b6ca032d7c035af00cb5ba4e6b4032d5c065ab00cb5300d6a402a9940552f80aa5700749e00e8fc01d1eb0f05f0130b6ad815c04c2980384f00b09601611c01c2180c83f00f07a0260ec0241c80c83700f06a0260cc0241880982b01304e01715802e2a805b5d0076b2016d5401da8805b4d00b68a02a9740552a80aa4d01548a01e1740242c8078550090a202612404c20813b5f0276b604ed5c09da9805a5f00b47e00e8ec02d1b803a330152be02a4fc0549b80392f0270be02616c09c2b80985361a07e0260ed5a01b80983300705e0160ac02c1380382301303602605c02eb7005c6fa608da0171ac02e34805c6700b8ca01718c03630805b6f00b6dc016db402da7803b4b00b68e00ed0c02d37805a6e0154da02a93c05523803a3f00b2dd4bc5b002c3780786d00b0d60121a402c3380586500b0c60121858602780984b56608e02610c01c1f80583b00b06e00e0cc04c1580982700d8b601b1680362b80cc560156b602ad5c01da7806b4700d68600e96c02d2b805a4f00749601691c01d21805a3f0074760168dc03c2d80c85a00f0ae01e1580342780684b00d08e01a10c03c1f80783b00f06e01e0cc01c1780582b00b04e00e08c0362d806c5a00d8ae033158065ad80cb5700d69e00e96c02d2b805a4f00749601691c01d21805a370152ae01a53c034a380a93700725e01e16c0642d00785700f0ac01a13c0342580684700d08601e0fc03c1d80783700f06600e0bc02c1580582700704601e06c03c0b806d6b00dad401b59c066b3005c6b00b8d401719c06633005c5f00d8bc01717401db5805b6700b6be00ed6c02dab803b5300b68e016d1802da280aa6700d4be01a95c02d23805a4601548b4b491001d1f805946a5828801e1ac0643500786700f0cc01a17c0342d80685700d0a601613c02c2680584b00909201611c03c2280584300908200e0fc02c1d80583700706601e0ac03c1380cd7a00baec0175b802eb6805d6c00bacc01759402eb200bd620198f40171d802e36805c650196f4032dd802db3005b6500b6bc02ed74035ae003b4e0076840329e80553b00aa6d0154ca00e97801d2e803a5c00749c00e90801d1e803a350190f40321d806c2e80585900b0aa02614406c1e80483901b06a0120c402dba52436400b6a803619292a3a005c640196c801717402e2ad253650196ac032d5401da7003b420154ba02a95401d1e803a3500f07a0120e403c1a804831a4a6d0016d5292ab7005c65a488aa016db401db4805b650076c2016d3402da280aa6d0154ca02a9340552280786d0090d201e1940243080bd6ba52ace00f1ae8da35005c67a328cc01717c02e2e803c5b00b8ae01715401e29d2836ba4e6d5498d9e919b3005b5700b6ac016d5401da7803b4e00b68e00ed0c01da151726a0154cf4549980552f80aa5d0154ae02a95401d27803a4e00748400e8fc01d1e80aa3700746a0261ae4103500d8676a20cc02e17c04c2d80d8570130a600e13c02c258058470070860360fc03c1e80983b0090720360dc03c1a8098330090620260ac04c13807c5b00f8b401f15c0662b007b5b00f6ae01ed3c03da5807b4700f68600e96c02d2b805a4f00749601691c01d21805a3f0074760168dc01d1980a95700f29e01e51c03c9f80793700725e0175ac066b5005d6700bacc02f1ac0663500cc670198cc01717c02e2f51f45d0076d6032da802db3805b6600b6be016d7802dae805b4f007696016d1c01da180ca6a0154ce02a99802d2f805a5e0154ba02a93c05523803a3f00747c00e8c804c3580c86a0190ce03219802c2f80585e00f0bb48417002c2d80485900b0ae01615402c298058520090a201214005c2780984b01b08e02610c01c1f80583b00b06e00e0cc04c158098270178d401719802e2e805c550196d4032d9802dab005b5500769c00ed080653500aa660154ba02a95401d27003a4200747a00e8d40643500c86600f07a0120e403c1a804831 16 65535 6 63 11 2047 23 8388607
def cc_25_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd0fd87d87b543d4073c5cf033c0c81eb1c8d7e08b74391ae4408e0c3800cc53300c423100bc22f0075213284c00e143800d0400d0000000 0x1d4b9528941ae02254557c01d8f8032df0075b654b360abc2f8d6c15005f3f00bd6901d8fc0171f402e3e003c7900b8eb5851c801e38803c7000b8ba01715401da756027eabe4f95749daa393a006a5eaa64b951095aa092a00ca460130fa0121e404c3a8048710130cad6819002414807825ab04f95009729f12253d144007690016d129e12a53f244ab4289560db4055b2d4034daae68a01699404c34809861ab68de02b1ac05633d594630076d600eda402db3803b630076c2016d3c01da5805b470076875589ba9d92300aa360130de0261ac04c3380986301309e02612c04c2380984300707e0160ec02c1b80383301d8de03b1b407635806c6901d8cf51d19407631806c6100b6ce016d9402daa805b4f007696016d1c01da180986f00f0da0261ac0243480986700f0ca02618c0243080984f01309602611c04c2180383f00b0760160dc01c19806d6e01d8dc01b1b402db6805b6500b69a016d140243480486100f0aa01e150036b7006c5900b6da00eda402db2803b6100b69a016d1403c3680486900f0ca01218403c2a80785400dad601b5a8036b3d5356600d8d601b1a803633d524660076d6016d9c02daf805b5d0076b6016d5c02daa803b5300b69e016d3401da5803b4900b68e016d1401da1803b4100f0d60261a803c3380786600d0be01a16c03c2c80685700d0a601a1440342780684d00d0960121240342380784500d08601210401c1f80583b00b06e00e0cea633a543574a8aacb53119402dae805b5500b69a00ed2402da2803b4100f09a01212403c22804841a98ad003b1f002dbe003b70a9c2f8016db2a50b600ea6ca944c15315b80763700ec6d01d6dc016db402db6003b6900b6cb52cd8801db0805b4d00b68b5245baa40b600786d0090d201e1940243080bc6501d8bc02f17402dae805b5500b69a016d1401d1f0048490090835155a005e34005b7c0076e003619006c2a00bd6ea868b203adb802db6805b65a846c4016d3402da2803a3e0090d201218404c2ab58054 14 16383 6 63 11 2047 23 8388607
def cc_25_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xadc6d661282633f839f414e62a4f4912aa84c93fe51fc06e8ab649fb0a35781abc005e002da2d337499804b82a4c20fd525d4328cb8d2e8326e138b03cc016100a02000a 0x78d200edb401db2805a6d00b4ca02a93405d2500ba4601548a01e1b4024348078650090c200f9f005ebe00cc7c01b0a802f9f805eb4803c7d0078f200f1d401e38803c5d0078ab5fcdf801dbed7e37c0076f400ede401dbc57d3760076eb5c4dd001db9003b710076e001ad7801daed7635c0076b402ed5801daad703540076a402a9f40553a80aa5d0174b402e9580552a80ca5400749400e91801d1b00ca3501b0fa0121e406c3a80487101b0ca03619001c1e80483900f06a00e0c6b79ae003b50adc68800f58005da8003d6e00b6d202ed86b79a6d7a34500b4cb5ac8e80651b00d86d00b0ca00f5babda37805c6b00b8ce02f18c01db7d7936e0076da00ed3c01da5803b4a00768f5b4d1801da1805a6701549f5a89280552380ca4600746e00e8d802d1a80d86f00b0d601619c04c3180b84f01309603611c04c2180383f00707600e0dc01c1980982b01304e00f5b80663780cc6d0178d601b1a406633d714650178c601b18401dac803b4f00769600ed1c01da180aa6700b4ca02a95405527d6924a01548e03291801d1d003a3700746c0321bc03c3680986b0090d203219c03c328098630090c202e13c04c2580d84701308600e0fc01c1d8038370070660260ac04c13806d6e0198dc01b1b401db4803b6100769a00ed140553680aa6500b49a01a9280352300aa4501948801a51aba0a200785500f0a801b5b801e34806c590076da00eda401db2803b610076aa02a9b405532806a4d00d49401a9180552280786d0090d201e1940243080785500f0a801b17803c2280784400d8b601b1680362bd744560216b6042d5c01da7803a5b0074ae00e93c01d25803a4700748600e8fc01d1d803a3700746602a55c034a780694a00d28e01a5180549f80a93700724e01e16e4302d00785700f0ac01a13c0342580684700d08601e0fc03c1d80783700f06600e0bc01c1580382700704601e06c03c0b806d6b00dad401b59ebb2b3006c6b00d8d401b19ebaa33003c5f0078bc00f17401db5803b670076be00ed6c01dac803b570076a600ed4401da7803b4d00769600ed1c01da280aa6700d4be01a9740352d006a5700d4ac02a95403527805a4d00d49401a91c0352300aa45a5a48800e8dc034a357314400f0d72141a803c3380786600d0be01a16c0342b80685300d09e01a1340342580484900d08e01e1140342180484100707e00e0ec01c1b80383300f05601e09c05eb700cc6e0178da00edb401db2805a6d00b4ca02a9340552280786d0090d201e1940243080bd6e0078d202f16401db4803b6100769a00ed140553680aa6501549a01691406c2a80d854007add5bd1b805e3156e36e0176c400ed3801da6805a4d00b48a02a8f40551a80bd6b017ad402f59eb8ab300bc6b0178d402f19eb8233003c5f0078bc00f17401db5803b6a0076cf5b4d9801daf803b5d0076ae00ed5401da9803b4f00769600ed2401da3803b4300768202a99c0552f80aa5d0154ae0169540552780aa4d01548e02a91401d1b80986b9080d403619c06c3300b85f00f0ba02616c0242c80b85700f0aa02614c0242880b84f01309602e11c04c2180383f00707600e0dc01c1980982b01304e00f5bab59b7003b6d01548c00e8d801eb7006c6900d8c200ed6405523003a3600f0da01e19405eb580bd670078d600f1a801e33d6a4660078be00f16c01e2b803c530076d600eda801db3d693660076be01ad7801dad803b570076a600ed480552b003a4600746c0261ac04c3500986701b0cc02617c04c2d8098570130a600e13c01c2580384700708600e0fc01c1e80383b00706e01e0d401c1980ad6b015ace02f1ac05e3500bc670198cc00edac01db5003b670196cc00ed7c055af003b5d0076b600ed5c01daa803b530076a400ed3c01da5803b4700768600e9ac01d35003a670194cc00e97c0552f003a5da5a4b800e96c01d2b803a550074a600e94801d27806a4e00749a00e92c01d23803a4500748600e90804c3580c86a0190ce0321980542f80a85e0130b602a15c04c2980a85201709e02612c05c2380984300707e00e0ec01c1b80383300705e00e0b401c1580382700f04a00e08c03db2806b5e00f6b401ed58035a9003b4e00769400ed1801da1007a5a00f4ac0268f404d1a80786500f0c801e17803c2900384e00708400e0f801c1e80982a00f04c01f5ac03eb3803c6b0078ce00f17c01e2d803c570078a601edaeb31b5007b6700f6cc01ed7c035af007b5b00f6b401ed5c03dab007b5300d6a400ed2c01da5003b4700768c00ed0c04d33807a5f00f4b401e95c03d2b003a4700f47e0268f403d1b805a350090d60261a803c3380786600f0be01e1780242d8078570090a601e14801c2780384e00709600e11c01c2180384200707e00e0f801c1e80482b01305401e09c03c1300bd6baf8ace00f1ac01e35003c67af08cc00f17c01e2d803c570078a600edac01db5003b67aee6cc00ed7eb91af003b5b0076b400ed5eb61ab003b530076a402a99c0552fd6825a0154af59c95801d25003a4700748c00e8dc01d1b5392350130d720c1a806c33b5e0660170be02616c06c2b80985300709e00e12c01c2380384300707e00e0f401c1d80483900706f5940d401c1980383101305602609c02dae805b5500b69a00ed2402da2803b4100747c01e1340242480784500908202f9d405eba805c6d00b8ca01717401e2c805c550078a200ed3803537006a6c0174cd5189900352f006a5c0174ad58c95005d2300985d0090b20261540242880482900f04a0171f2a593a54225401b0c8d7415002db6803b6900b6ca00ed8402da6805b4500f0da0121a403c32804861 17 131071 7 127 11 2047 23 8388607
def cc_25_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa13da6b9e5edd8db81b7036c0e61eb7d36a16ca2d940ac994a3e4f1beec66dcbb497602a13510c74b8e8018d131806204c2098011fc21f8006e0003 0x5c6d00d8d20171940363080ba4600f0da0121a403c32804861007cfc02f5f4036bc80bd7500dae200f1a405e2d00bc560176ad67c9facf13e005a7600b4e964899005d2f003a4e00749801691802d2258b12400f0fa0121e403c3a804871009052026094036b700cc590194dc03293801d1f58a12400f0aa01e15003c2700984200f04a0335a8056b300cc6a0198cc01ada8065b300ba5d0154b202a95405d28803a490074820261a803c3300785e00f0ba01e17003c2c8078550130a401e14404c2800784d00f08b6645b2cd22dd9845700d6b601ad5c05d2d80ba5701749e02e92c05d2380ba4300d47e01a8ec0351b806a3300f0b602616803c2b80785600f09e01e12c03c2380784300d07e01a0ec0341b80683300f05e01e0ac03c13807823019ad602b59c03635806c6a00d8cf67119805db580bb670176be02ad6c055ab80bb5300d69e01ad2c035a3806b43b224cd66c97acb92e006a4e00747d62449003c3580986a00f0ce01e19803c2f80785e00f0b601e15c03c2980985200d09e01a12c0342380684300f07e01e0ec03c1b80783300f04a00f5f005dbc005b74b266c803619001f3e00bd7c00b6d802ed8006c2a003d6e00d8d201b186c99af003b590176a400ed4405da500bb4601748c01e1b403c3280cc690198b201ada8035b4806b5900d6b000e9a401d3080ba5500f0da01e19403c2a80785400f09c02610803635806c6900d8b3654dbc02db680bb6b0076d3650d9c02db280bb630076c3648d54035a780bb4b01768e01ad0ec892300786f00f0da0261ac0243480786700f0ca02618c024308078556c20a801a13c03c2580784700d08601e0fc04c1d80783701306601b5ac036b5006d67019acc01b1ac03635006c670198cc02edac05db3806b5f00d6b601ad5c035a9806b4f00b69a01ad2c01da4806b4700b68a01ad0c01da0806a5600d48c01e1ac04c3500786700f0cc01a17c0342d80685700d0a601a13c0342680684b00909201a11c03c2280684300908201e0fc03c1d80783700f06601b5ac05eb3805c6b0178d401719c02e33005c5f00b8bc00f16c01e2d005c570078ac01714c03629003b6b0176d4016d9c02db3005b5f00b6bc00ed6c02dab803b5300d6a40261ac04c3500786701b0cc01a17c03c2d80785700d0a601613c03c2680584b00909201611c02c2280584300908200e0fc03c1e80583b00b06e0160d401c19806d6e00d8b202edb401db480bb650076c201ad3405da2806a46b144880325b4034a680786d0090d201e1940243080785500f0a800f5b805e36806c690178ca01b18401dac80bb4a01768c02e91ac60b6810969b0a2ca04258405c9ed8413500f0da0121a403c3280486100d8bc032d2403c2280784400f07c0260c80662d80ac5700d6b601ad68035abd8a3560174b602e95c05d2780aa4b01548e02e90c0351f806a3b00d46e01a8cc084ad81095702129e01a4fc05c9780b92b01724e02e48c03c2d80985a00f0ae01e15803c2780784e00f09601e11c03c2180984200d07e01a0ec0341b80683300f05e01e0ac03c1380782300f03e01e06c03c0b807813021adc0431b403634810c6500d8c3620db401db4d853650076c2042918084ac81093ab0626c01e1b4024348078650090c202a9b0084b0003a60b0c8d56151980362f00bc5a0178ac01b14805db558436600d6bc01ad48085a700bb4d0174ac0425aac18b300695e00729c00e53401c9f01093900726402e4c405c9800986a01b0cc01e1340242480784500908201e0f403c1a80781d00f02a01b16ec6a2b80bb5bb166ae01ad3c05da580bb4700d687624918084add8715700d29e02e4fc0849dd8213701726602616c04c2d0078576c00ac01a13c03c2580784700d08601e0fc04c1d80783701306601e07c04c0d80781701302601b5aed02b380bc6bb3a8ce01b17c05e2d80bc5700d8a7658d5ac813358f25e00749d63891ac089200986b0130d401e19daf83300685f00f0b601e15c0342980784f01309601e11c04c2180482901304a00f9f00652200d854 15 32767 6 63 11 2047 23 8388607
def cc_25_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb802e00b316cc0b206c41ab1aac0ab02ac0ab02a039c327009b065c4950a540950250190124008c122c18b022818809d14596c6bf0164001 0xb808d96fcdb2df1b000a96cb7a0d96d4912da1225b33540094a96ec932dd12200a924b720496d48d0054925b40240098b2013146db9aebfe355b6c49d6cc90ad711d5a92360192bc02654804c96809925778688f25152d89aa00a934b6006802a492d60125ac244b5c6a96b4950054925ab0247fc8a8ea4d52d492a5a7230b4c4896988d2d39a25a52540098bd73cd7ee69addc8357b886a7050d16e192fdc125bb784af6e094ed9122daf23fb544776a08ded211980995f0132ae0264fc04c97809927bd08b779915ef29adde3357bbc69f760d2eea1a3dd03430134ae02693c04d1f809a370090b60121680242bda305600909e01211c0242180483f0090760120dc0241980482d00905601209c0241280cd6bd32ad402b59f4a2b369246bd208d5a2119f3b23367536bcde6cf9b8d7f369ae80ab5b0076b202ad5e901aae6c3530076a3960d3f1e1a5e32347c3e6878549a805533e072660154bf81897ac792e80aa4fc0c49d6589080551fd6723e01546f4108c804c35c8706a8900ced8819b0282fe0305ec020bb7e017004c2d8048590150ae40c15404c29de90520090a36881418e02780984b57408e02610d1101f80983b38806e0260ccc701680982b01304e4040940373f006d690178fa00f1e405e3a803c7100d8ba02f154035ab59c3540194fc0329f00352f00ca5c00749c02e91ac689200787d0090f201e1d40243880786500f0c80120a403c12803d6c 14 16383 6 63 11 2047 23 8388607
def cc_25_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x84ec08e002fe17f039b15f8aa25312888d7856a2a0938c4aa221110080440020010008002ca1600a084840cc0220100004000000 0x6d6abc4acc01b1aaf0a33003c5e0078ba01ad6801dac806b560076a201ad1805da2806a4d00d49401a91804d2280aa4400d28d77c510024355af0660090ba0121540242680484900908a0121040241680482501546976c4d2d702a5ad054b5808800ed6aed9ab006b4e0076840264aaed09300485ab560ac00e0f40241a80481d00902a00f1aaeea33006c5e0078ba00f15401e29003b6abb86cc02ed5801daa803b4e00769a00e8f401d1d003a3601346a02a8d001c9b5d91340090d56a819801c2680484500707a0120e40241a80482d00904a02a9b1ff02a003b607520a801ad82d482a00bd6abaeacc02f1aaeb233003c5e0078ba02edaaea9b3006b5e00d6ba01ad3801da4806b4200768374cd0004d2e809a550090d56a01980242e8048550090a20121340242280483d00906a0120b402412803b5aba46ac02ed3801da680485ab4e0ac00e0f40241a80482d00904b698112e91a200aa6cb4a0a800f17401e2d006c560078ab74d15001db55d136600d6bc00ed7401da7003b4d00747a0268d4024355a406600707a0120e40241a80383100905a0120960a9aa5ce354b988d972c9b2e513000a96cb920d9028d12041a240c4540096a971c8e2e311a00a934b8a068013162db12a5c2254 13 8191 5 31 11 2047 23 8388607
def cc_25_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1054202820cbd28f230c49e6cb4a15e2cbc01760adc45a84b501641aac75502a31d46028814f0868d8ac915411fac2b50540845907060d04180800c 0xf8d801f17006e36007c5ebfe6be01ed6eff1ab807b53bfa4be03696efe12b80da5300f47e0368ec06d1b807a330152be02a55c03c9f80a92f01524e01b5b803e36807c6500f8c201f16403e2c006b5900f69401ed1806d36803a6901b4ca00e98403d1e80da350152da01e4f401eb700dc6d00f8d203719403e3080db6d00d6d2036d94035b0803a5901b49403691806d1d00da360152da02a5940549680a92500f8b6df516b0022bdfb45600f6b77e8d5c03da5807b4700f68603696efc92b807a4f01b49603691c03d21807a3f01b4760368dc03d1980a95700f29e02a51c03c9f80a92f01524e0335a8066b300cc6a0198cc00f178036295f235abdc6ac02ad18055a2809a6a0154cc02a97804d29006a4d00749402a91804d2280aa4400747c0268f404d1a803a320130d403219803c2680384901308a01210404c1e80983501305a02609401e2d00bc560076d4032d98035af003b5200769c00ed3401d26809a4500747a0268d404c3500c86600709a02611401c1e80483901306a00e0c404c1680982500f0b97d51b0055225f414400f0d802a8d2f889a5f135c0076a001e172f9236003c600076d002ad900551a5f013400f0d800ed3001eb6009d64bdc6b802ed42f61a000aa6c00f0b800e912f622a5eb36c00747801e1b0056b580cd6a015ace02b5980663580cc6a0198ce033198065b580cb670156bf7dcd74055ad80ab590156ae02ad54055a9df6351be669f7bcd2ef69a3dea3430134d402699c05533009a5f0154bc02697404d2780aa4e0134840268fc0551f009a370134640121ac04c350098670190cc02617c0542f00985d2080b802613c04c2380484301307e0120ec04c1b80483301305a0120ac04c1380982500daca01b194035ae80bb5500d69a00ed2405da2803b4100d4ba01a9340242e80485500909a0121240242280484100905a0120960002a006d6e00d8b379cdb401db4dd73650076c3788d36eb1a280ca6e0134da02a9b004d31009a4d0090da012194024308048558280a80121340242280482d00904a00f19401e2d00bc560076ca01ad7801dad00bb560076a400e93404d22803a3d01346a00e1340242280383d0090720120d401c1880482d00904b6dc19001eb75e446d00d8d375d19403630803b59bba695754d1806537009a6d0154d802699404d31009a3d01346a0121b4024348048650090c2012156d902a00483d00906a0120b40241280aa44bc0288f24152d882a3bc04400d8b578115801d24803a410132740424d80242d5b005600909a0121140240e804815 15 32767 6 63 11 2047 23 8388607
def cc_25_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xd001a0033a1e701cc09950f2a06501c8877572ea05cc2b9816e16dc05b41b40b6316c40d880b0836006b434b2e7d64bfed44e9b3629b217f002b0001 0xc3c8d80329130e8a200eb5c01d8d8016d900651a61b13400b6b9860d0005d36003a44c308a985cdb001d1e00cb5f01d6ba02ad6c055ab80cb550196a7870d3f0d1a5e19347c2c68603297803527003a3e0130be03217804c2d8098570130a602614804c2780984b01308e02610c04c1f80983b01306e0260cc03c12803b6000d4c1850df0055ba61335c0074e18484d00752600eb5cc204f802a9d002d2a60f124015af002f5c002e2a005a4cc1846182c9530591a003a600076e1830d1001d3c003a70c144c982497005635806c690158b202adbc055b700ab6b00d6d202ad8c055b1006b610154de02a9ac01d3480aa670154c600e9840552780ea4d01549602a91c0552280aa43c2247f8388ef0691be082330150de01e1b404c3580a86700f0ca02618c0542780a84e01309602a11c04c2180a84263a07e0260ed5d81b80983344605e0260ace2813809823015ad602b59c03635806c6a00d8ce033198035b5806b6a00d6ce032d9805d3580ba670154be02a96c0552b80aa5300d49e01a92c03523806a4300d47e01a8ec01d1c806a3700d46600e8c403c3580c86a00f0ce01e19803c2f80785e00f0b601e15c03c2980a85200d09e01a12c0342380684300d07e01a0f40341d80683700f06a01a0cc03c1780782b00f04e01e08c0673d00ae7600faf40335d8026b7004d6d009ad801f1e80663b004c5900d8a2036db4055b480ab6501b6c201ed7401dac80db550076a20269e80553b007a6e00f4da01e9780352e806a5c0134aa01e94803d27007a4201547c0268c804c3d0078760130d40121a404c3400786600f0ca01e19004c310048610130c001e15803c2a80784e00f09401e11803c2100783e01307401e0d804c1900782d00f0580260a803c1300782500f0480335a8066b300cc6a0198cc032da8065b3003b5e0096b4026d5803da9003b4e00d68403696806d2b00da4a01b48c02a8d80551a80c96a0152cc01a4f401c9d00a93600f26a01e4d001c9700a92d01524a00e488056b580cd6a015ace02b59803e3580cc6a0198ce03319804e2f809c5e0138ba01317003db580cb6a0196ce032d9803da5807b4700f6860329ac0653380aa5fc084ba02a96c0552c80aa570154aa02a94c06d28807a4f01b49603691c03d21807a3f01b4760368dc03d1980c96a0152ce02a59803caf80795e00f2ba01e53c03ca700a94700f28401e4fc03c9f00793201525e02a4b80549380d92200fadc01f1b402634807c650098c2016db401db4805b650076c20269b404d3280786600f0ca01e15403c2a00784e00f09401e11803c2100783e01307401e0d804c1900982a00f04c01f5ac03eb5007d67c04acc01f1ac03e33804c5b0098b201f15c03e29804c5101b6d6036d9c03daf805b5d00f6b600ed6403dab805b5500f6a600ed4403da7807b4b00f68e01ed0c04d33807a5f00d4ba01e95c04d2a807a4f01347e0268dc0243580986a00f0ce01e19803c2b80785600f0aa01e13c03c2700484b00f09401e11c03c2300484300f08401e0fc03c1f00483b01307401e0dc03c1b0048330130640120ac04c1500782700f04c01f5b803e2c807c5800f6da012da403db2806b6100f69201ed1403da080da6d0074d203699401d30807a4d01b49203691403d2080a96d0152ca01e534054a2807d6c 15 32767 6 63 11 2047 23 8388607
def cc_25_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd83a7ac86c284057f897f807a8a7a01750a750071086d874d414a854a014a004687450344024302349d3382338031842d092d002a852982290128811a9c0035 0x1d1863f150bb40a192d5ab24ab300bc6ac908cc00edab231b364535e0076bb910d7001dac803b550076a400ed4401da8006b4e00768590c9772112c805a55c824a386c5ab078b300695e00d2ba01a538034a100393e0072659004ab1f09349b06a01b0cc03617803c2e80d85c0090b201e156f8029004851bb20a000e0f403c1a80781d00f02b95d9eb2ab3b00bd7aca8aec00f1eb2923b65146e0078db9411b001e34803c650078c400f18401e30006c5e0078ba00f15401e29003b7ac986ec00edb401db5003b690076d002ad9801db2805b640176ac00ed5401da7003b4dc344f58389d803537006a6d00d4bc01a94801d27003a4200747a00e8e801d1b00aa3501546800e4db1e89a49a07a01b0ec0361b803c3680d86c0090d201e196f7831004861bb00c002616404c2880384d00f08a00e0f40241c80783500706201e0b403c1280ad7c00bae802a9f006c2e5d7050c6eae802f1b002e3200bc60c586a0016d3001da000784c0090800175f001ebc005d74007ae0016df001db862b340c722f801e1f00243800784c017ad18dd1a002e2a003b7000b69800ed000552e00d86401b09975810002e3c6354700078b8017150035b800aa5c01b09975410001eb6005d640076b800ed300553600d85cbdc0a002f9eb1db3b63a57ac70aec00f5b801eb6803d6c00bacc02b59402eb2003d620178f58d91d801e37003c6d0176f58d0dd8035b7006b6dc666bc016d7402dae003b5900b6aa02ed4801da8803b5000d69c00ed24035a1003b41c546818649eb0693b00ba6e0154da02a9b00553280ba6200d4bc01a97403527006a4200747c00e8ca4c83d00d87600f0da0121a403c3280486101b0bc01e17406c2e00485900f0ab7b414802428dd405001709a03611403c1e80783500f05a01e09716232629374c446b801e17002428005b6c00b8f800f1c315a2a63037cc5e2f801e1f00243862335c00747801e193141b20048400078c00121831623562b4660078bc00f14801db56273660176bc00ed77129a7003b4dc304d583099805d2f00ba5200d49c01a93401d1f003a329300d401e19803c27004849bd8084012106e982000383d00f06a01e0b403c12e2835400f0998a0d630592a007854ba40618895e314ab4006c68c4e68802a9f30513200786400f0b9744143129aa006a6c00748801e1b2f5830003a4400f0a801691002db6006d6ac46acd8891ab10a33003c520076b401ad5801da6803b45c2e4d58249980352f006a5200b49a00e92801d23003a4500748800e8f801d1949706a00f0cc01e1340242480784500908201e0b403c12e3167ac5ccec01b5eb16abb003c6d0078d200f19401e30803c5d0078b401b15801e2ae2a4540076f5898ddb121b7003b6dc406d801ad7801dae803b4e00769b8589eb0413b006a6e00d4da01a97803529003a4e00748400e8f801d1e803a3c01546a00e8ca4b03d00787600f0dc01e1b403c3600486900f0cb7a818802430dd006000f0b201a14401c1e80483900f06a00e0c403c16807825 16 65535 7 127 11 2047 23 8388607
def cc_25_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0f380c917201c4128636bd9889600954b50153c147210072c50b002b04ac023207c41f00646180460014104430530140020c0410004000 0x65b56400f0780120c32e9b6005a6c0074c001e1b00243000783ccb68b001e15003c265e0040cbcad59715980363565a4660216ba01697401d2c805a550074a200e92401d20e1d16ac242cc01a578034ae80694e00d2840424e80849b00392e0072452741a803c3300785e00f0ba01e1700242c807855be80a4012146ef82800684d00f08a01e07403c0ae6b67acd0cec01b5eb332bb006c7acc88ed98d1b803636e5f46c0078bc00f17402db6803b6900b6ca00ed84035ad003b5900d6ac00ed44035a300bb45c384f58449d803537006a6d00d4bc01a94803526806a4a00d48c02a91405522003a3e00746401a51b2c8a249c07a00f0ec01e1b803c3680786c0090d201e196f9831004861bbc0c001a17403c2a80684d00909201e1140242080782d00f04a01717001e2800eb5c0076b0032d500551a64b13400f0b801214009d36013a6400b8f800f1c002dbe003b7800b6e800edc00551a65617cc9226801e1f00243864d36400b6a802a8d32409a00d864c8e2680175e329ab8003b5800b6a802a8d32309a00d85cbba0a000f1b001db4005b640154699144d006c365f206000b8d403b19801e2f003c5200b6ac00ed5402da3003b4501d4d403a99801d25003a4600747a02a8d401c9b64413401d0d403619802c26807845c9e28802b5f0076bc005d74c9cae19351900553a00d85cbb80a0016d3001da000784c009080016db001db0013a6cc944c001e1b00243000d85400b8d191d18006c265db0400076b8036172f8828005b5a01d6ac00ed3801da100e95a01d2ac00e4e801c9b00e85a01b0ac0160f403c1a803a4c00905001e0931f91a009850 14 16383 6 63 11 2047 23 8388607
def cc_25_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xe201be1b665ebc4d703ad07580e947bdd543e28214cce970b2d064c3bbb85c6c79fc87b0f071d0438086040b43138c26043e386c40d801b003210019 0xcfc8bc032d2404c22b6504401907c0260cb3fab700cc590154dc03293801d1f67d1240130aad901500642700984200f04a01b5b003d3600785400f05801e11003c2a00784457caf802b1f33d1be6793700154f99e05f003c2a68756e0198b3a18dbf421b5e83367d006c6032d3c075a680ab4b01568e032d14065a180aa6f0194dd9f09880552780ca4e01949a02a8fc0651f00aa37a0c4659ec1bc04c35e770670130c7124155b182a00c84f01909c02612c054238098430190848b00fc04c1d9d50370130666400b404c1580982701904a00f1d401e36803c6a0078d200f1a005633003c650198c800f18401e2d00bc560076ea032db801db680eb6c0076d400eda401db400ab660076ca02ad9001db1003b610076c001ad7801dad00bb560076a402e9b805d3680ba5e0174a400e93801d26803a4c01548a00e90801d1f003a3d00747802a8d401d1900c86e01b0da0361b00243480c8650190c4012186f283000383d00907201e0d401c1880d82d01904a02b1f001da4005c5e00b8a594cd6b1a9ab00ab4a00769201a9340352280aa3d01546a01e1340242480784500908202b5b002eb200aa6401b0b979014004c20005d7800bae8016d500553e003a3cce224802614001f3f00cd7e015afa02b5f002ebd00cd7900baf00175d8056ba805d74ce8ae40335c739ab867247d00d8f38ed1d403638803b6900b6ba02ad6801dac803b580156ac016d5402daa003b51ca46958d0d180653f00aa7d0154f802a9d73813900ba5e0174ba02e93805d21003a3e01547a0328f00551a803a3200f0fa0121e403c3a8048710190bc036176fc82e0048590190aa03214802428de305001b05a0320940673d00ae76019af40335d80663d00cc760078dc00f1b401e36003c5e00d8a402ada801db480ab680156cc016d9402db2003b61ca26b58ccd58055a300ab450194f402a9d80553700aa6d0154bc02e94803526803a4a01548c02a91405522003a3e01547a02a8f00551a803a320190f40321d80543700d86dc080d80261a40543280a8620130c37dc18003c2680484900f08a01210406c1680a825017ad603b5a8076b380ed6600b8d60171a802e3380ec660078be00f17802e2b805c530078a400edac02db3805b5f0076b7940d6802dab805b560076a6016d1c02da3005b4501d4d402a99c0753300aa5f00b49e01693401d25005a4700b48c02a91696922003a3f00747c02a8f402d1b805a350074640261ac0743500d86701d0cc02e17c04c2d80d8570130a601613c02c2680584b00909201611c03c2280584300908200e0fc02c1d8058370070660260ac04c1380ce7a015cec02f5e8066bb003c6d0078d400f1a401e3400ac660078ca02b19001e2d00bc560076f4032dd8055b7003b6d00b6d801ad7801da9003b4e00769a0329e80553b00aa6e0154da02a97805d29003a4e00749a00e93005522803a4200747c00e8f401d1e00aa350074640321e80643b00a86e01b0da0361b004c3480a8650150c4026186fb03000383d00907201e0d401c1880d82d01504b99d9d332aba6624580154a997855003c260048400076a19745732e9b600a934cd48f8016df001db800aa44cd22f997051003c3e0048700154a996c55003c2666756801548996851003c3200785cbc40a001e133312bc66556800d8d002a9d003c3200785cbc20a001a9b001d1e00786cbea0c000ed83308b6006c5a00d8ad988dab301b3003b5200769c00ed0b0f13561326600d4bc01a94801d27003a4200747c00e8f401d1a806a3293c0d401e19803c1e80483900f06a0120c403c16807825 15 32767 6 63 11 2047 23 8388607
def cc_25_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x80337d8a78946c7164de5a6a580953d14d1b48d13c7238112bf1290b1eaa1bcb1bc01a0719c119c018c417070ab20612050404c103850245024001c200460001 0x2b5ac066b500ad67015acc01b1ac0663500cc670198cc02edac065b380ab5f00b6ba02ad6c01dac80ab5700b6aa02ad4c01da8806b4f01769602ed1c035a180aa6600d4bc01a9380551f00986b0130d401e19c0643300785f0150bc01e1748202e00985b0090b201e15c03c2a8098530130a40121440242800684f00f09601e11c0342180783f01307601e0dc04c1980782501d6b4016d5801da7003b4201d2ac00e4f804c2d00d85600f07a0160d407635005c660078bc00f14801db500eb6600b6ac00ed5402da7003b4d01d4cc00e93801c9b69d1340130d403619803c2680584500907200e0c405eb580ed6700b8d603b1a802e33805c6600b8be00f17802e2dd1f45a00b8ae01715801e29803c520076d603ada802db3805b6600b6be00ed6f4e1ad005b5700b6ac00ed4c07533003a4e00747c0261ac04c3500986701d0cc02617c04c2d8098570130a601613c03c2680584b00909201611c02c2280584300908200e0fc02c1d80583900b06e00e0cc04c18ef256bddaacfbb11af73233ee045fdaa8b7b4115f67229ebc366d746bd5a0d3b4f93369e25600749da6c91804c3580986a0130cedf819804c2f80985b0130ae02614c04c2780984b01308e02610c04c1a80482901304ba3d59405632e6b35fcae6b78e8d5f189a980cb4f00b69a032d2c01da480cb4700b68a032d0c01da080aa650154be02a93c0352680aa3f01546ec9417c04c2dac50570130a603213c0642700784d6fa09802612c0242480c84700f08a02610c064210048410090808c00fc04c1d9da0370130660260ac04c13805b5d0076b2016d5401da880aa4d00f0ba01216403c2a80485100b6be016d6c02dab805b5300b4be01695c0551f80585f00b0b601615c02c29b2303f013076b100dc04c1980982b01304e05ad7c0b52f816a5b02d4ae05a94f3491fe5623bc7246f8bc8cc054af80a93f01525e02a49c0b42f80985b02d0ae02614d9101f80983b58606e0260cd1701780982b3b004e02608c04c0d80981700f6be01ed6c03dab807b5300f4be01e96c03d2b807a5300f47e01e8ec03d1b807a3300f2be01e55c03c9f80a92f01524e02b5b80563780ac6ed308da02adbc055b7005b6dd2e6d802adac01db480ab6700b6ca02ad8c055b1003b610076c19a0d3f2a9a5e38347c5c68602a9bc0553700aa6d01549e02a8fc0551b80a96ed2c2d802a1bc0543700786dd2a0d80261ac0243480a86700f0ca02618c054310048610090c0c8413c04c25ac20470130868b40fc04c1d9d70370130660260ac04c13806d6500b69a00ed2402da2803b4100d4bc01a97403529006a4a01747c02e8c803c2680484900f08a01210403c1680782500daeba1d5d00363a80cc6e00d8dba4d1b005db6803b690176ca00ed84035ae80bb590176aa01ad44035a6803b4901768a00ed0403537006a6d00d4bc01a9740352e006a5200d4a001a93803526806a4c00d48402e8f805d1900786e00f0da01e1b0024348078650190c4012186f403000685d00f0b201e1540342880684d00909201e1140242080782d00f04a01b59402da6805b4500d4bc01a97403529006a4a01747c02e8c803c16807825d0e8ca03317c0662f69145d0196be03ad74055ad80ab570196aa02ed4c035a780bb4b01768e01ad0c0352f806a5e00d4ba01a93c03527006a4201547e02e8f80551b80ba3200f0be03217804c2d8078570130a60321480342780784b00f08e01a10c03c1f80983b00f06e0260cc03c1680982b00f04e01e097339aee373550194dc02a9b74613100aa5d01909c01e13403c26007845019085a395e002dae003b500154e802e8c006c2e5e7050d16249a2d1633f1ac372054013081a315a33fa3400aa7c00d499a28491b883200985000dcfc0335a747ab4006c69d0e8d1a34df401dbce3b3750076e203ad7401dac80cb550076a3998d372a1a4e36345c5a6820329f80553e80aa7cd124e401a9780352e806a4e01549a0329300352159c24001747c02e8c803c3e80487900f0ea0121c403c32b700640190bc01e176fd02e00485900f0aa03214802428de605064009a0261255e82280984100f05a01e0940662f006c5d0176ba02ed540653767f26200d4bc01a97403527006a4201747c02e8c803c2f00c85200d09a01e11403c1680782500b69802a9928411836905401b0a9934d90055aa00aa34d0a26803619005ebe00ac7cd046c002a9f1b402a003a4401b0a9a091d00762e68135c00748000e8f006c3267e124 16 65535 6 63 11 2047 23 8388607
def cc_25_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xb016ac58b820895b9d6c056154c352054804e113804e01206480118245051404308f853c08f003c00ec1341cc822a20a80231c8c01f1001f 0x3c700076f000edc35f9b26132340156ca01693402d228098690130c202b1ac0363480ac67d988c601b187659b780ab6b0076d202ad9f639b1803b61d8869fb04d2f601a3ebe343d7a4dc02a9180751b00986f00f0da0261ac04c338078650130c602613c04c258098470130860260fc04c1d80983701306601b5b80362c803b690076c201a91803c3680786500f0aa01e150036b5806d6700d8d601b1a803633ebb4660176d602ed9c035af806b5b00d6ae01ad4c035a7806b4b00769201ad1c035a1803b4100d4ac01a91acb92200786b0130d401e19c03c3300685f00d0b601a15c0342980684f00d09a01a12c0342380784500d08601e0fc03c1d80783700f067aa8d37519a2eb926e00f0ba01e15401ebe6b637800b6e9ac0d535b23e003c7000b6e9ad4d9001f3e6b357c00b6d9abcd800653e6b217cd606d9ab44d001db4003b68d5a6c800f1e357a3a005b7cd5c6a9ab04d0065226a8144d508a9aa959310a3a6a946400b6f800edc0065226a71440076d0016d9001e3c005c7401d6f800ede0065ba003b70019469a944d002ebe00bd7800bae802f5c351a32003b7800b6e80171f001e38660374d426c803319c05632eb8455d6e6de016db75a1b5803b69d626ce016d97559b1803b61d4c69fa90d2f511a3ea03430130de01e1b404c358048690130ce01e19404c3180486101309e02612c04c2380984301307e0260ec04c1b809833 14 16383 6 63 11 2047 23 8388607
def cc_25_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xce1b245bb3aec0b90ae01b802e00a15de687415b866e01a4541a0f051e787411910583160058015043c60f003c00a1428009041050010000 0x19689b7c9f002d3a003a4c00b489b68510055ba00ca7c0194e800e93007522003c6a0198cc032da8055b3003b4e0194cc02a95801d2700aa3e0130d403219803c1e807835009053b6c5b002cb2003b400078d5b691980362f003c52d844cc01a97801d276d9236d4a2cc02e55801ca700394c00728da745136c09f6d71360130d403619801c2680784500f04a01206403c0a803d7adbcaec01b5b801eb6803d65007ac400f1eb6ea3b00bc660078ca00f17801e2eec137600d6dc00ed7801da36dc344d484ec02e99801d2f003a5c0074ada7095001d27003a4c00748d47c91001ca36d61440130f40361d801c2e80785500709a01212403c2280384100f06a0120a403c1280ab7c0154f80169d001d26005a44d464c800e97002d2a003a4c00b48803619005dae6d227c00b4e800e97002d2a00be7ada8cec02f5eb69abb003d6e007ada02f1eb68a3b006c6e00d8da01b17801e2c806c520078a3b00dd805db700bb6c00d6bc00ed3b5113b003a6e0074d801699802d3200ba5600749c00e93002d23005a440130f40361d803c3680486900f0ca01218403c2680784500f06a0120a403c1280ab7cd7e6c99809d350932007864007ada00f5a8036b3003d650078f5b3d1d803637003c6d0078bc00f1775f1bb006b6e0076bc00ed3801da66a027600d4cc00e97801d2b003a46cbe4880261e803c3b00384d00909201e11401c2080783500905201e09405632006d78015ae802a953668a2003d7c00b4b80168d00749a003c78d946b9b24d500752200ea34d90269b191f00563a003b70c12489b145100749a6c337c0156e803a9100551a6c2134015af002f5c002d2a005a34 14 16383 6 63 11 2047 23 8388607
def cc_25_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x968195848ca4822a77aa7741740d692c5a3c54d546f839b53359334032c231c43007291c21dd208520021e081e001b8a145d130512040d530cc208d000620001 0x3615005ebe6fe47c0176c0036150036b700cc6fe008dc0331b77f9b780bb6bdfa6ce02ed8c035a780cb4d01769602ed1c075a2806b430154ce02a91c0652300ca4501547e02a8dc03c3780986b00f0ce02618c03c2ab8405400d09e01e12c03c2380684300f07e0260ec03c1b80983301305601e09c03632806c5f00d8bc01b174035af806b5b00d6ae01ad4c035a7805b4d00d69600ed24035a3805b4500d68600ed040352d006a5700d4ac01a91c0352300aa4501547e02a8dc0342f80685b00d0ae01a14c0342780684d00d0960121240342380784500d08601210403c1f80783b00f06e01e0cc03c1580782700dadc01b164065b7805b6d0176d600eda4065b3805b650176c600ed84035a780bb4b01768e01ad0c0553380aa650154abaec9280552380ca4601547e02a8dc03c3780786d0130d60121a403c338078650130c601218403c2ab8305400d09e01e12c03c2380684300f07e0260ec03c1b80983301305601e09c036be005c5d00b8aa00ed640552e80aa5501749402e9180551e80aa3500f0ba01216403c2a804851007cfc02f5f4036bc80bd7500dae3be51f805e3eef847c00b8f401b1e402e3c005c760178ea0171d005e39006c7100d8e000eda405dad00bb5600b69a02ed2801da4803b4801768c016d1402da2003b410154fa02a9d405d2d00ba5601748c0329140551e80aa3500f0fa0121e403c3a80487101709a01212406c2280484100bad602f5a802eb3805d6600d8d602f1a805e3380ec660078be00f17402e2b803c5500b8a600edac05db5005b6700b6cc016d7c02daf005b5d00b69e016d3801da5805b4700768601ad0805533805a5f0154ba01695c02d2a80aa4700747e02a8f402d1b805a350130d603a1a803c3380d86600b0be01e17402c2d80485900b0ae01615402c2980485100d09e01e12c03c2380684300707e01e0f402c1d80583700b06a00e0cc04c1580782700f8ca01b1780262d004c5600d8a4016d3401da4805b4500768201e96803d2b009a4d01348a01e19403c3200685e00d0a401a1380342680982a00f04c01b5ac03eb3807c6bdea8d401f19c03e33004c5b0098b401f15c0262b006c530176d6036d9c035af807b5b00f6ae01ad4c03da7805b4d00f69600ed2403da3805b4500f68600ed0404d33807a5a00f4ae01e95803d27809a4d00f48e01e91404d1f809a370090d60261a803c3380786600d0be01a1780242d8078570090a601a1480342780684e00d09a01e0fc0241d8078370090660120ac04c1500782700f04c01b5af822b5701567df8acc01b1af7da3500cc67df48cc02edaf7b9b3806b5f0176b602ed5c035a9806b4fa5669a02ed2c01da480bb47dec68a01ad0c01da080aa67d744b402a95f0312b00aa47c0c48da789140551f80aa370130d727c1a803c33b8206600d0be01e16c03c2b80685300d09e41413403c2580484900f08fbd01140342180484100f07e0260ec03c1b80983301305601e09c0373a806d7500d8da02f1940362e803c590178aa00f144035b7006b5e00d6b802ed380353300ca6400d4ac03295001d2700ba4600d0ba01216403c2a80485100f06a0120a403c1280ab74de24e802a9d35c92a00aa447020a800eda401db080aa6601548c01e1b403c3280482900dcfc01b5a77823e803c79da88ea00f1c772a2eed3455dde6fdbb8df0035af00bb4e0194ec02a9d35c13200ca560194a800e9380752300787d0090f201e1d4024388078657000c801e0d402414807825007aea00f5a805eb3003c7500d8dc00f1a805e33003c620176dc00ed7801dae003b4e00769802e99801d2f003a5c0074ac03a95001d27003a4c00748c03a91001c2680484900f08a00e10404c1a80482901304a02ad9005536005a6400749801691002d3a005a3400d8d201b1840553300aa4600b46c01e1b403c328048290158da0171a405632805c61dbe695b48d1803c3680486900f0ca01218401f3f6eb57d00daf3b515d4036b8803c69dbc8b5b4515b751bf6e937c0176bc00ed3ab51a66e827edce4f80169d802d3a00ca5600749c00e93002d23005a4400f0fa0121e403c3a80487101306a0120a404c1280cb54d544c988c953710aa0078640156e98849d35493200786400dad40335980663500ac660078bc00f17401dac803b510194cc01a95801d27003a3e00b46c0261a803c3300784d00f08a0120a403c12ea815400f0a801b5ab712b36c526600d4bc04291801d1f6a716600d2ac04251801c9f0059360130d401e19803c1280481900f02a01b9eb72b3b006d7adc8aec00f5b801eb6806c6a0078d201b19801e30806c560178abb10dd8035b7006b56dc66a800ed3b5313b006a6600d4ad88095001d27005a4600d2adb8455004c3d00787600d0ba01216403c2a80485100f06a0120a403c12edb134 16 65535 6 63 11 2047 23 8388607
def cc_25_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xba056a2ad4058c7b1035632ac054c3a9815302a40cf949f013d066a440b37c92f901f203c487880ea1dc442fa449d665b88710fc4189c0a9c0830004 0x2db671f16c00b8bbc7915402dab003b5500b69c00ed3401d1e80aa3500707bc480d402ebe00bd7000d8f18ad1d38b9b271c35cc1848800f5f00562e805c590158aa01714401dae803b590076aa00ed4403c2e80485900f0aa01214405e28006b58c16469c5449001eb7003d6200d8b201b1478c1af003b590076a400ed4401da6803b4ae2e68c00ed178b137714262d7e49582891801d1d003a3600f0ba01e15401c1a71247c0078e001edf0055bc007b74e226e00121e003c3a72157d00daf38b95d4036b8f2047e0078fbc751f001e3c803c750078e400f1c401e38003c5d0078b5c6d15801e2af1a37e0076fbc64df001dbd003b790076f002add801dba80ab740076e400edc401db8003b65e266c803ad7801dae803b4e00769baf896b0412b003a4a00748c00e8f401d1d003a3601546a02a8d003c3e80487900f0ea0121c401c1e804839e2006a00e0c4036be004d78013ae801f5c386a3c70a47401548801216003c2a70d57c00dae00271f00363c00ac740098e1c3119005522006e7c009cf00279d003f3870a46c00f8c002a1f001ebe004d78013ae80175c001dbc005b740090b001e1500273f004e7d009cf9c391f403e3c80ac7500f8e2b511b785a34f094656568c3c20df4055bc80ab7501b6e203adb401db480eb650076c202692805523009a3a01546c0261e80243c8098780150ec01e1d403c3a0048710150cc0261959382700984201305402609803e37807c6d00f8d601b1a403e33807c6500f8c601b18403db7805b6d00f6d600eda403db3805b6500f6c600ed8403da7807b4b00f68e01ed0c03d27807a4a00f48e01e91804d1f809a3700f0ce01e19803c3280784f00f09c01212c03c2380484300f08401e0fc0241d8078370090660120ac04c1500782700f04dddd1bfb523680ac6bdf68d202b19f4a232f62463ec08c3d44dbfa69b680ab6b0076d202ad9e971b2f443630076c3ce8d3f941a5f22347e1e68602a93f5e12500aa47c0e48c02a8feaa91d00aa37a2846dc1c1bf8303680986b0090d202a19c830328098630090c2c9813c04c25acd0470130868c40fc04c1d9db0370130660260ac04c13806d6500d8ca01ad7c035ae806b5b00d6ae02ed54035a9806b4f00d69601ad1c035a1806a5700d4ac03295403525006a4700d48c02a8fc0551b80685f00d0b601a15c0342980684f00d09601a11c0342180783f00f07601e0dc03c1980782b00f04e01b9f00363400ca4400f0c801b1a402dae803b5900b6aa00ed4403525006a4601548a01e19403c3200785d0090b201e15402428806e7e00dad201b5a381a3f006c7de048f802edf401dbc80bb750076e201ad7405dac80bb5500d6a201ad3401da480bb4500768202a9d40352d006a560154aa0329500352300ca4500f0fa0121e403c3a80487100f0ca01e1900342e80785900f0aa01a1440342680484900f08a012104036b7005b4d00b68a02a99403c2ab8505400b8d801718002da200d854 15 32767 6 63 11 2047 23 8388607
def cc_25_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x8600f659ec03c065ee6b5216222c0158009e4938127004e009c0134126414c8099012e11f5a3e8077188d8918022043e187c00dc7045e050c0028000 0xe7c8da01b1a72e232806c610276da042da409db2810b6100b4da00e9a402d32803a61d8a29584851809c9d01393600b25401649803c3680486900f0ca01218403e3e00ac7800f8e9cf11c002dbe003b70e86afa01b5e7342ba806d71e848fc03b1f7a0a3e00ac7a00b8f20171e00563b00ec750158e803b1c802e38805c700078bc00f174075bf005b7d00b6f800ede402dbaf3f3720076e200edc39c1ad003b5901d6ac00ed44075a300eb45d884b58449580552680ea4a01d48c02a91405522005a3a00b46c03a51b9e8a200787d0090f201e1d40243880e84d009093cec11402420803c6800b8c8016db001db4005b640076c002a8d39a09a73637c0076e1c70d139989a003d7c00b8ba01b16402e2a806c510076ba00ed6401daa803b51e6c69c00ed0b6192561024600f0ba01216403c2a80485100707a7780d401dac005b5400b6d800ed839689a00ea38e5a2c1cd11b403634e4946500d8c200edb401db4803b650076c3cccd3801da173226de624d3cc099797930ec214ac1e28c00e4e801c9b72e12ae5824c01e1b4024348078650090c200e0f4ee81a807b7c0156f001edd3951b800787c0090e1ce55f4036bce5557500dae200f1f401e3c803c750078e3ce117801e2e803c550078a5cdcdf801dbef3537c0076f400ede401dbc00ab760076ea02add001db9003b710076e003ad5801daa803b4e00769bb0496b0712b003a4a00748c00e8f401d1d003a3601546a02a8d001c9b72b13400f0fa0121e403c3a80487100709a77011401c1e804839e5206a00e0c402e3e72714400bad800f5a002eb2003d600076d0016d93922be007d78015ae801f5c00552a00787c0090e003b5f802ebe805d7c015af402f5e4056bc00ad7600baea0175d3932b900bd71017ae1c951f40363ce3847500d8e200f17801e2e805b7d0076f2016dd401db880eb5e01d6ba03ad3801da4f1b34200768202a97402d2d005a560154aa02a9536012560d24600b4740168d803c3e80487900f0ea0121c79182e80485901d0aa0121451e81e80e83500b8d800f183351b2003d7c0076f002add38c1b200aa34 15 32767 6 63 11 2047 23 8388607
def cc_25_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x8885082610042008401002200040008000ff05fe03d89778ec9998e130c4562e81acee51dc037906e04c85184325ac451837505850a8205400a00005 0x1b163ab22a006d68eaaac80171b001e3475846400b8c000ed2002da275e144eb8af801b5c3ada3e006c780158e800f1c3ad23200aa44eac28801b9f001f3c00ae74eb0ce1d5d1b3aaa3000ab7c0154f9d505f001ebe004d7800fae80275c00552e00787c0130e000f5f801ebe803d7cebe8fa02b1e40563af5d47101d8bbd65167a9a2a80ec510156f400ede4055bc00ab7600b6ea016dd001db880ab560156aa03ad3b901a16cb24a01548c02a8f402d1b00aa35015469c201f404c3c80a8750130e203a1740242cf520550090a29040f40741a805a6ce3e4c00168fb8f91924002d00b04a0171b802e36805b6e00b6da016db001db4805b65e3c6c400ed8402da7005b4d00b68bc78d080553680aa65ea02ddd3c5b003c3680486900f0ca0121851f81e80583500b8be01717402e2d806c5900b8afd3915402e29805c5100b6ae016d5802daa805b4f00b69c00ed2c02da3803b43e3a68402a93c05523803a3f01547a0168dc02d1a80585f00b0ba01616c0242c80585700f0aa01614c02428b2804f013096b3811c04c2180383f47c07a0160ec02c1b8058350070660260ac04c13803c6801d8c8016db001db400eb640076c1d2cd73a49aa00aa54e8e269d2d5f0036b800ec7c00d8f002b1d002e386ca25801548800ed6002ebe006d78015ae802f5c3a4a3e00bc700076a000ed000552a6c92480076b003ad50054a274746d0158d202b19405e30803b6d0076d200ed97a01a7003b4201d4dbb20528054a300393a00726c03a4a80549300d86d0130d202a19404c3080383d3c006a016df0025bc007b740136e001e1f004c3874c57d015af202b5d405eb8803c7d0078f400f1e401e3c00ac760078ea02b1d39fa2f003c520156fc00edf402dbe74a35e0076b5d20d5801da9003b4e00769bb1c9680552b003a4d00749400e9180552280aa4400747400e4dba309a00d87d0130f202a1d404c3880384d3be08a00e0f40241cf450350070638c119002db6003b60015489cf851002ebe00ac5d0078b202b15401e28805b5d0076b2016d5401da8ec624ac2848c0168e802d1b00785d0090b201e1540242880ac780158e8016df005522740134 15 32767 6 63 11 2047 23 8388607
def cc_25_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60963268704e898f390a52063b8626e88dc05b21b6406a0ad401a4134806804cb158e231034ece9911282a4c149029104fe91e4629cc347c1160008 0xf008a9dfcdb003c3600486000f69601e93c03d25807a4700f48601e8fc03d1d807a3700f466032d7c02dae80cb5b0076b2032d5c02daa80cb530076a3e10d3fc11a5f81347efc68602617c0642f00785defa0b802616c0242c80985700f0aa02614c04c290048510090a002613c04c258098470130860260fc04c1d80983701306601717402e2a805b5600b6aa00ed3803c1e80483900f06a0120c402e2f805c5e00b8b7ded16802e2b805c5600b8a601b14802daf803b5b00b6ae00ed4c04c2f80985b0130ae02614c02c2780784d00b09601212402c2380584500b08601210401c1f80583b00b06e00e0cfc9a2ff8c45bf168afe2114f0a9ab516346f0e4bddf095801d2777a2460130be02616c04c2b80985301309e02612c04c23809843009052026094036be004d7800fae80275c00552e00787c0130e002b5fbb4abe806d7c0158f402b1e40563c00ac760158ea02b1d3b4a3880ac560158abd7cdf4055bc80ab75e986e203ad7401dac80eb550076a202a9340552300aa4501548956c8e80551b70e07d0130f202a1d404c38ad405d0090b3de015402428803d6ceae8a9dd4da002db2771354eea8d800f18002db2003d6c00b6b9dc0d400553677316cee26b9dbc4d001dac76f3540078d1dc119002db6749354edc2680135b38522a00986800f0c80135b003c2e0098500158ae02b1580562af7635f00b6bbdd0d6c01dacf7235700b6abdb4d4c01da8f4334fe72697c94d1f909a180aa4f01549a02a91c0552280aa3f01546fdb017c03c2e80985b0090b3dac15c03c2a8098530090a2cc013c04c25ad00470130869080fc04c1d9eb0370130660260ac04c1380ad640158b802a953b38a2006d78015ae9d9cdf0054aa6cd13801528805b1500b4a276746d00d8d202b197b31b6f5e26d0154d202a99405d30ecd14a01528dd944e80549b55a12a01524c01e1b404c348078650130c201f1f00263c007c740138e001e1f004c3876957d015af401b5e4036bc00ad76015aea02b5d00563f76947dd308f802b1780562ef5d37d0156f202add405db880eb4d00769203ad1401da080aa5dd984b402a9580552a80aa54d984955648e80551b768146ec828801e1f404c3c8078750130e2cac13402424f6304500908201ad3c03527806a4b00d48e01a90c05d1f80ba3b01746e02e8cc034a780694a00d28e01a5180549f80a93701525e02a49c0342780684b00d08e01a10c03c1f80783b00f06e01e0cc03c1780782b00f04e01e08c03c0d80781700d8be01b1780362e806b5f00d6b601ad5c035a9806b4f00b69a01ad2c01da4806b4700b68a01ad0c01da0806a5f00d4ba01a9680352b806a560154aa01a9280551f80aa3700d28dd845100342f80685b00d0ae01a14c0342780684d00d0960121240342380784500d08601210403c1f80783b00f06e01e0cc03c1580782700bad800f5a3adab2005d60eb88d1d5d19001dac005b54 15 32767 6 63 11 2047 23 8388607
def cc_25_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x9245488163f0b063377d6b40fd6576a7174223196f4c016521c288114400a102508027c11203c723c2b1c15800a41038340d1e068003008130a078402038041801020001 0x1e88dd38a1b200aa7c0074c801a97001d267a01247340c9e7c0a003c1200797c0092e001e59003c3a0078640092f001e5d003cb200787c0070c800f5b803635805c6900d8b200edac01db4803b5900769e00ed3401da5803b4a00768feacd1801da2faa26f0154dbe9c9afd213380aa65f3c4c7c4c95403527ecf24bc4c48e01a90c01d1f803a3b00746e00e8cc03c3780786df3a0d60121a403c33807865f380c601218403c2ab9905400d09e01e12c03c2380684300707e00e0ec01c1b80383300f05e4ec0ac03c138c002300d8b601b1680362b80ec5601d6b603ad5c01d2d803a5700749600e91c01d1b80e95b01d2ae01a53c034a580694700d2860424fc0849d81093702126600e4bc01c9580392700724601e16c0742d00785700f0ac01a13c0342580684700d08601e0fc03c1d80783700f06600e0bc01c1580382700704601e07c03c0d80781700f02601b5ac036b5006d6701dacc0171ac02e35005c6701d8cc00edac01db3803b5b0076b400ed6401dab805b5600768e016d1801da280ea6b01d4ce01a97c0352d806a5700d4a601693c02d26805a4b00b49401691c02d2300aa45a5a48801690c01d1f803a3b00746e00e8cc02ca379a14400f0d603a1a803c3380786600d0be01a16c0342b80685300b09e01613402c2580484900b08e01e11402c2180484100707e00e0ec01c1b80383300f05e01e0ac03c1380782300dad603359c01e35803c670078be00f16c01e2b80ab6b0196d402ad9c055b3006b5f00b6bc02ad5c035a9806b5200769e00ed3801da3803b430076840329a80553380aa6600d4be01a9780552b806a5200749e00e93801d23803a4200747e00e8f801d1e80986b0190d401e19c0643300685f00f0b601e15c0342980384f00709600e11c01c2180783f00f07a0260ec0241c80783700f06a0260cc0241880782d01305601e09c03c12803c5a00f8ac01ed94035af004b5a0096ac01ad4801da7003b4a00768c00ed080551e80aa3500f0ca01e1900342f00685200709c00e10801c1f00383d27405401e098036b5807d670078d600f19c01e2f803c5b0078b400f15c03e2b007b6bf2e6d401ed9c03db3006b5f00b6bc012d6c025ad007b570096ac01ad4c035a9003b4f00769c00ed2c01da5003b4700768c00ed0c01da1009a6be204ce01a97c03d2d807a5700d4a600e93c01d25803a4700748601e8fc0551e807a3b00f46e01e8d403d1980486b9860d401e19c03c3300685f00d0bc01216c03c2b80485300d0a400e13c01c2700384b00708e00e10c01c2100383f00707c00e0f403c1780482b27205401e09c03c1300482300dad7ec159c01e35803c670078be00f17401e2d803c5a0078afeb115801e2a803b6b0076d400ed9fcd9b3003b5ff326bc00ed7401da7803b4e00769be209af87933806a5fd9c4b787c95c03529803a4f00749600e91c01d21803a3f00747a00e8ec01d1bf982350074673041ae500350078677300cc01a17c03c2d80785700d0a600e13c01c2580384700708600e0fc01c1e80383b00907200e0dfcb01a80383300706201e0bc9b01580782717a04787495809d23005a3600d2bde14558084a701394600727c0164d80240c807815007adc00f5b7c9235003c6901d8cc00f1840762b00ec55c386cc03ad58065aa005b4600d4dde1099802d2f005a5c01d4ac03295001d27005a4601d2ade5055004c2e8048590130aa01214402414807825f148a9e44510075a4005b48007681e4517801e2961b25600748de408d8034af78315600729c00e51bc789f78e13600709a0261140240c807815f24adc00f5b401eb2803d6201d8cc00f19401e2f003c5dc346cc00ed5801da300cb4400d4dde0899801d2f003a5600749c00e93001d2300ca4400728de3451001c2e80985500709a01212404c2280384100905201e09401eb7003d6d01d8dc03b1b40762f003c59f128a400f14402db300cb64c326ac016d1805d3700ba6c00b4cc0169900352f78125600749c01691804c368048690130ca01218404c2680984500905201e097c523661835400d4b9e0095001eb6803d6af12acc00f59407637003c6d0078bc00f1770b1b3003b5600768c032d100353777e2660074bc00e95801d27003a4c00748c03291001c2680484901308a00e1040241480782500d6be01ad6c035ab806b5300d69e016d34035a5803b4900d68e016d14035a1803b4100d4ac01a9180342f80685b00d0ae01a14c0342780684d00d0960121240342380784500d08601210403c1f80783b00f06e01e0cc03c2e004850f0c8d8032913c28a200786c0090c0016d7001da800785c0090a00171b001e30005b64019469e0c4d003c36004860007ad8016d7001da878034000f0b801214002420005a44 17 131071 7 127 11 2047 23 8388607
def cc_25_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a454d00665072f079642c52c1fb5ce6ae659bab6ed462a81442fe19741498444c0022478d0842c780d1205428280414000804040001e04080e040001418080401060001 0x18dd5f002e3e003c7000b6f800edc3e11b07c117c01b0f9efc1c1d382a3a60540174b9ef4491d283200dc7001b2c801e19001c2e00585400709801611006e3800d9640170c800e13002c2200bd6e0078d600f1a405e2c805b6f01d6dc00edac01db4803b63f8c6c400ed8402da780eb4e01d69bf109bfe1935fbe267f784c602e93c06526805a4b00b48e03291405d21803a3f00b4760168dc01d1980d86ff760d603619fdd03180d8557480a802e13c02c2580584701708600e0fd2d01e80583b00b06e03a0d401c1980d82f28005603609c63811803c5f0078bc00f17401db2803b5f0176bc00ed7401da7806b4e00769600ed2401da1803b4200768202e97c05d2e805a5b00b4ae03295405d2980ba4f01749602e91c05d21803a3f00747600e8dc01d1980b85f00b0b601615c05c2980b84f01709602e11c05c2180383f00707a00e0ec01c1b8078350070660360bc06c1580d82701b04600f5b802e35805c6900b8b2016dbc02db7005b6b00b6d2016d8c02db1006b6100769e00ed3801da6805a6f00b4d601699c02d31805a4f01949a01692c02d23805a4500b48602e8ff6891de342370174660161bc03c3680586b00b0ce01619402c3180584f00b09601611c02c2180b83f01b0760360dc05c1980d82f27c05603609c62811805d6b00bace01b1ac03635006c6701d8cc00f17c01e2f003c5d00b6d6016da802db380eb6600769e00ed3801da680ea6b01d4ce01697c02d2d805a5700b4a601a93c03525806a4700d4860168fc02d1d805a3a00b46e0168d802d1980593600f0d603a1a803c3380786600b0be01616c02c2b80585300d09e01a12c0342380684300b07e0160f402c1d80583700f06a0160cc03c1780782b00f04e01e08c056b580ad6a015ace03359805e3580bc6a0178ce03319801e2f803c5d0158ae00f15405629803b6b0176d4016d9c065b3005b5f00b6ba016d5c02daa803b5300b69e00ed2c01da180aa6700b4ae01695802d2a80aa4f01749402a91c05523003a3f00b4740168dc02d1b00986b0190d403219c0643300a85f00f0ba02616c0242c80a85700f0aa02614c0242880b84f01309602e11c04c2180383f00b0760160dc01c1980982b01304e01f5b803e36804c6900f8ca01318402db6803b6900b6ca00ed840553680aa6500b0cc01619403c2a80785400f09401e11802c1d00583600f05c31008803eb5807d6a00facfed159803e35807c670078be00f1740262d804c5900f8ae00f15403e29804c510076d6016d9c02daf805b5d0076b600ed6402dab805b550076a600ed4402da7803b4b0076860269af91933807a5f00f4ba01e96c03d2b80aa5500f4a601e93c03d25807a4700f48600e8fc02d1d805a370074660121ae6283500786700f0cc01615c02c2b00585500f09e01212c03c2500784700f08c01210c01c1f80483b00b0740160dc02c1b00383300f05e01e0b80241580782700904630c08805eb5fcc56a00bacff2959805e35fc946af8e8cfee519801e2f803c5e0078ba00edafdc1b5005b67f6e6cc016d7fdb1af79935d00b69fed8d3801da5803b49007687eb0d0801da0f8b26be444ce02e97fda92e805a5b00b4af48095405d2980ba4fda04978c891c05d21803a3f00b4760168dc01d19cc406b94a0d403619dd183300b85ff660ba01616c0242c8058573f40aa02e14c0242880b84f01b09603611c05c2180383f4b207a0160ec02c1b9ed0350070660360bc9e81580d827184047ebd150055be00eb740076e002a8d00373f006d690078fa00f1e401e3a803c5d0078b401b15801e2afae45401d6fc00edf4075be006b5e0076ba03ad7001da7003b4df624fb8b89d40352ee2d25500747a0328d403c3e80487900f0ea0121c403c3280786400707a0120e403c1a80383100dadc00f1a405e2c80eb6e0076da02ed3801da6faf26dc564ca0121a40243080785500f0a800e0f403c1a80bc5b0178ae01ad6c035ab803b4f007687e2896f8e12b80ba4f01749602e91c05d21806a3f00d47601a8dc0351980b94600f0b729016803c2b80785600f09e01e12c03c2380784300d07e01a0ec0341b80683300f05e01e0ac03c13807823017ad601759c03635806c6a00d8cfeb919801e2f803c5e0078ba00edac01db5003b67f566cc00ed7c05daf003b5df5a6b800ed3c02da7003b4df124d7c6c99c05d2f805a5b00b4ae02e94c03527806a4d00d49601a91f15122806a4300747e00e8ec01d1b803a3300f0d728c1a803c3380786600f0be01616c02c2b80785300d09e01a12c03c2480684700d08601a10401c1f80383d00707600e0dc03c1a80383300f05e01e0ac03c13807823007adc02f1a405e2c805b6a00b6d201ad64035ac003b4e00769bc5c9540351ee2723500f0da01e19403c2a80785400f07201a0c401eb67a92780154e9c58951d102a7a3264f526f802a9d3d41323a1064740089e995f0075be003b700154d9e88983d28be39f054f464d9e84491cf02a39c044f424c9c54951cd82a007854 17 131071 7 127 11 2047 23 8388607
def cc_25_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x8480c200a0e05040682003f041f506fa807c4239e89cf00e70172c1b5e717c66b39548e21c10cb458550a1f960a0b84e040e32034781a000b04028600c10040402000002 0x3b00447de1243af054003a30004840005b5c003b50003b407dc12400785c004850003c6a7e94667e845e003c527e62367df2347dd1667db15600394e7da13e00986a3ae06600384d00984500481900781501286c0058647d7054003b68005b647d7354004858003c6a7d8466007c5e003c52009a3d009a3500496a00d96600394d00494500d93e00493d00493500493200486a7d606600685e00485a00d85600485200384e00384d00384c00384a00384600484501284400384200783600483500482a00982600481e00481d7d406c003b68005b64004858003c6a7d3466007c5e003c52009a3d009a3500496a00d96600b95e00495200394d00494500493d00493a00d93600493500486a7d206600d85600384e00384d00384c00783e00483d00482a00982600481e00481d00bc5b819457003b5b003b5a003b57814356003b4f81234e003b47003b43003b4280f25b80a257807247003a3f78d15b72b15700b94f6d614b63d14700b94300393f00393b0039370039337ff12f7f712b7ea1277d91234c905b4a905a00d8573ad05600b84f00d84b00d84700b84300383f00383d00383b0038371f003500383300d82f7d502b00d8277d102300d81f14701b00d8170d1013007b65004b5e007b5a007b56004b52003b4e003b4a003b46003b4200aa3d00aa3500786500786400785a00785600384e00384200383e00383d00782e0d0022007d6b007d67003c6b003c67003c5f003c57003c53007b6b7cf36a007b67007b66007b5f004b5e007b5b007b5a007b57005b56004b53004b52003b4f003b4e003b4b003b4a003b47003b46003b43003b42009a6b729267007a5f007a5b007a57007a53003a4f003a4b003a47003a43007a3f00aa3d007a3b007a37007a35007a3300486b4c806a00786700786600785f00485b00785a00785700785600485300384f00384e00384b00384700384300384200383f00383e00383d00782f00782e00482b0078270048230cf02200bd6b83f567003c6b003c6a003c67834466003c5f83245e003c5d003c57003c55003c53003c52003b6b003b6a003b67821366003b57820356003b55003b4f003b4e003b4d78c26b72826700ba5f6d525b63c25700ba53003a4f003a4b003a47003a43003a3f003a3d003a3b003a3781f235003a330039367d01344c606b4a706a00d8673ac06600b85f00d85b00d85700b85300384f00384d00384b0038471ef04500384300383f00383d00383b0048390038377ce03500383300383100d82f14302b00d8270cb02300bd65005c65003c5b003c5a005b65005b5f003b5b003b53005b4f005b4d00ba5f00ba5b00ba5700ba5300ba4f00aa4d00ba4b00ba4700aa4500ba43003a3f005a3b005a37003a3300b85f00b85b00b85700b85300b84f00784d00b84b00484900b84700784500b84300484100383f00583b00583700383300d82f00d82b00d82700d823003b59005b4d00aa5d00aa5500785d00485900785500485100d84900b841005d6e005c6f005c6e7cb46d005b6f005b6e005b6d005b4f003b4b003b43005a6f00aa6d005a6b005a67005a65005a6300ba4f6d424b63b24700ba43003a3f005a3b005a37003a3300586f00786d00586b00486900586700586500586300486100b84f00d84b00d84700b84300383f00583b00583700383300d82f14102b00d8270c902300bc6500bc5f00bc5e00bc5d005b5f006b5e006b5d005b4f006b4e003b4b003b49003b43006b42003b4100ba5f00ba5d005a5b005a5700ca5500ba53006a4f00ba4b00ba47006a43003a3f005a3b005a37003a3300785f00585b00585700b85300684f00784b00784700684300383f00783d00583b00583700783500383300782f00d82b00782700d82300bd787af340006e7e003d7a003d79003d7800bd6900bd68006c6900bc68003c5e003c5d00eb7e005b7d005b7c003b7900bb72003b71003b70006b5e006b5d006b4e005b4d00eb4c003b49006b42003b417ae3407c827d63827500ba5d00ca5500ba4d6d324963624500ba4100787d00487900787500487100786500d86400785d00485900785500485100b84d00d84900d84500b84100783d00783500bd6e003c6900bc59005b6e003b6d00bb4e003b4d7c526d7c226500d86900d86100d85500d85400383d0078357c53703ab0546a3264003a5c005a54003a4c005a443aa064003c607c00603a80447c03603a9054 17 131071 7 127 11 2047 24 16777215
def cc_25_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60f303903c80e20ef0b685654b00d50ea034439c1cc0a50500a8004001e86f40275120488244020090007823c01c08e0070000e 0xff62a9f9c493fd9aa005b5c0076a0016d2001da0003c6affc8cdff517801e2972e266c804adff08fbfd0b300695eff22ac00e53801ca37f81360130d4ed019801c2680984501305201206403c0afe512000b6d1fd8d83f20907e3120fe8690016d03f1090005a48007480ecc19001da6005b44fc246000e5300752d00ea5600b2b403a558034a700594201d0b403a15802c0e8078150174a000e8c004c28003c6afea8cdfcd17801e297f236ae606cc01ad7bf89ad005b5600d6a400ed3801da57f0349fde69000ed1801da1003b41007681fb89abf69337ec256f202d5cb059b6c8ad63e156fd627df684f7f58977e6122fbe2412b41a9d903300384d3e208a01e0f40241c8078350090620260a404c1094b0191a8023f908d3f111a7e713cfca4a1f8c8e001dad7e4356fc469c00ed0bf091c803a31fbc2adf7051bf009700985a7620ac00e0f404c1a804819 13 8191 6 63 11 2047 23 8388607
def cc_25_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90bd83f603d41f5035ded7035c0d50b501ae9a9c773d1cc071098115e097805e01780475d1c03b306e01b006c01b006c01a046801904019 0x3d6c00d844003b5900585d007855003a4c006d6e006c5981e36e003b6d81d36c003b65003b62003b61003b60006b4e003b4d003b45003b4281c26d81b269005a65013a6100ea4581a16d64916500b94d64814500786d00486900786500486100785500d85400383d00783501693c01693400786c003c5e005b5b006b59005b5700bb53006b5181825f005a3781715f00595b00595781615300b93f6da13b64613700b93380612f7fe12b7f51277e912300d85f00785d00585b00585700785581505300b83f00d83b00d83700b83300d82f7d802b00d8277d302300d81f14c01b00d8170d5013005c5e003b59006b4900785d007855007845007844006c5b006c57005b5b006b5a006b57813356003b4f003b4e003b4d81125b80d257005a47006a37006a3679115b73315700694f00694b00694700694300593f00693b00693a00693700693600593380512f7fd12b7f31277e812300785b4af05a00785700785600684f00684b00684700684300583f00683d00683b00683700783500583300782f00782b00782700782300781f00781b007817007813005a48003a4081145e003c5280c36500eb5680c26500ea56003a4e80413d7ee13573112d81012500384d1f504500782d004829007825004821003b58005b5480c56e80e46d006c69005c65006c61003b6d003b69003b65003b6180d34e003b4280c25900ea4680b16d73016580312d7ed12500786d00486900786500486100383d1f4035003b5a005b56005b4e003b4200992d00992500485a00e85600383d00483500482d00482500ed6a005d6600bc6a00ec66003b6a005b66005b5e003b5d010b5c005b4e003b4200ea6a00ea66003a3e80915d00595580212d7ec12500e86a00d86600585e00785d00d85c00485900585500585200485180805000383d00583500782d007825009850005b5c003c6a80646680545e003c5280436a80336680235673126a801266800256003a4e7fc13a7eb1367eb1267f81254ae06a3b506600384d1f304500983900983100782d004829007825004821 14 16383 6 63 11 2047 24 16777215
def cc_25_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xac115412a21d440a80350029c15188a301430e2b7420d66f6cd01884b0c15f88be057c02ec35d80b80d7002dc15b80b701642ab0654867bb87bf003d 0x3d6e005b65005a6983c26100aa4d00aa4500586983606100ab6c003b6000aa34817134003a5483b24483912483b36c83936c01693483c47c00cb4400ba5c83a254003a4c00ca4481614483812483647c81524400787c003d6e005c6b006c69005c6700bc63006c61003b6f83e36e003b6d003b47005b46003b4583d26f005a6b005a6783726300ba4f6de24b65224700ba43003a3f003a3d003a3b003a3700ca35003a3300393681413400d86f00786d00586b00586700786583506300b84f00d84b00d84700b84300383f00383b00383700383300d82f15002b00d8270da023005d6e003c69006c59003b65003b55005b46003b4500393681313400786d007865007855007854006d6b006d67005c6b006c6a006c67833466003c5f003c5e003c5d003b6b003b67003b57005b56003b55003b47006b46003b457ad34479226b738267006a5f006a5b006a57006a53005a4f006a4b006a4a006a47006a46005a43003a3f003a3b003a37003a3300694600393681213400786b4b106a00786700786600685f00685b00685700685300584f00684d00684b00684700784500584300383f00383b00383700383300782f00782b00782700782383136e003b62003b61003b4d003b4500ba4d64d24500785d00785500d85482d27800aa7482f06800d86482826482d37c00aa7482c26482a57c00aa6c82726082826c82737400aa7c826254003a4c82512400d97c00497000787400d86400384c00e84400497800d97400787c003d6e00ec67005c65830455003b6b003b69003b59003b4f003b4d003b47003b45003b4382e26f00aa6d82b26b82926700aa6582426300ba4f6dd24b64c24700ba43003a3f003a3b003a37003a3300d86f00786d82306b00486900d86700786582206300486100b84f00d84b00d84700b84300383f00383b00383700383300d82f14e02b00d8270d8023005d6b00bd6a005d67005d66006c6b00bc6a00bc6700ec66003b6b003b6a003b67005b66003b5f005b5e003b5d003b4f005b4e003b43003b42003b4100ea6b00ea67005a5f00aa5d005a5b005a57005a55005a53006a4f00ba4b00ba47006a43003a3f003a3b003a37003a3300d86b00e86a00786700d86600585f00785d00585b00485900585700585500585300485100684f00784b00784700684300383f00383d00383b00383700583500383300782f00d82b00782700d82300bd6b00cd67003c6b003c6a003c6700cc66003c5f003c57003c5300ab6b00cb6a00ab6700ab6600ab5f00ab5b51f35a00ab57005b56003b4f003b4e003b47003b43003b4200ca6a00aa6700aa6600aa5f6dc25a00aa5700aa56003a4f003a4e003a47003a42003a3f003a3e003a3d00986b00c86a00c86700c86600b85f00985b00d85700985300384f00384b00384700384300a83f00783d00983b00483900a83700783500983300483100982b00a8290098270d7021 15 32767 6 63 11 2047 24 16777215
def cc_25_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9c159a6ab53149239f4acb096334b02ae6ce931c958e00b99b5c80ae0096f02b70159c3ac80d6204b0024f12258410b426e2f31ca907103e8a1c060b4585a002b04002b 0x7954006854006c5e00ab5f00cb5b00ab5700cb53003a5b005a57003a53005a3f003a3b005a37003a3300785f85f05b00785785e0530078453c004400783f00a83b00783700c83300382f00582b005827003823007d6a00cd6600496a00796600695e00495200494d00494a00794600494500393e00393200486a00c86600685e00785600485200784e00484d00383e00483a00583600481e00481d006c5b86145a86045785d45600cb5b00ab57003b4f6e334b00ab47006b43003a5b005a57003a4b005a47003a43005a3f003a3b005a37003a334d105b4b605a0078573bf05600684f00784b00784700684300783f00a83b00783785c03300382f00582b005827003823006d6a00ed6600ea66006a5e006a56010a4e010a46003a3e005a3600e96600395e00695601094600393e00593600986a007866007829007825004819007815006c5b006c5a006c5700ec5600eb5b00eb57003b4f003a5b005a57003a4b005a47003a43005a3700e95700694f00694701093700392f00592700785b00e85a00785700785600684f00684b00684700684300783f00783b00783700783300382f00582b00582700382300781b007817006d6a00ed6600ec6a00ec66003c5e006c56003c52003a59003a51005a4d003a49005a4500e96a00e96600695e00695a00695600695200594e00594d01093e01093a01093200392e00592a00592600392200e86a00786600784d00484900784500484100781d007819007815007811006c5b006c5a006c5700ec5600eb5b00eb57003b4f006b4b006b47006b4300ea5b00ea57003a4f010a3f00395b00595700394b00394900594700394300394100593f00393b00593700393300592700785b00e85a00785700785600684f00684b00684700684300783f00783b00783700783300782f00782b00782700782300381f00581b005817003813006d6b006d6a006d6700ed6600ec6b00ec67003c5f005b6b005b6a005b6700eb66003b5f003b5e003b5d003a6b005a67003a5b006a5a003a59005a57005a56003a53003a51005a47005a46005a37005a36005a3500e96b00e96700695f00695b00695700695301094f01094b01094701094300593f00593d00593b00593a85a13985913800593700593685813585713400593300593100392f00592b00592700392300786b00e86a00786700786600685f00685b00685700685300784f00784b00784700784300583f00583d00583b00783900583700783500583300583100382f00582b00582700382300781f00781b007817007813006b55006b4f003b4b006b47006b43005a47003a3b005a37003a3301094f01094b01094701094300693f00693b00693700693300392f00592b00592700392300784f00784b00784700784300683f00683b00683700683300382f00582b00582700382300781f00781b007817007813006d6e006c59006c58010b6d003b4d003a69005a65003a61003a49005a45003a4185416d65c16500694d6e214965a14500694100786d00486900786500486100785500785400684d0078490078450068413be0446a81543bd0543bb0443bc04465b46c85036c005a6c003a6000786c84f0603ba04401094c0169443b9054007954007854007954006854006c5e013b5f003a5b005a57003a53005a3785215f85115b84e15784d15301093f01393b01393701093300392f00592b00592700392300785f84c05b00785784b0530078453b804400783f01283b00783701083300382f00582b00582700382300781f15701b0078170e1013010d6a013d66013a66010a56010a4e01396600395e01095601094600393e00593600986a012866009829004819007815010d6a013d66013c6a013c66003c5e010c5a010c56003c52010b6a013b66005a4d003a49005a45003a41005a3501396a01396601095a01095601094e01094d01093e01093201386a01286600784d004849007845004841009839009831012819012811006c5b85545a85345784a456010b5b013b57003b4f003a5b005a57003a4b005a47003a43005a3779415b73d15700694f6e114b65914700694301093f84913b84813701093300392f00592b0059270039234d005b4b505a0078573b705600684f00784b00784700684300783f01283b00783701083300382f00582b00582700382300781f15601b0078170e0013007c65006c5e004c5a004c56006c52007b5a007b56005b4d003b49005b45003b4100aa4d00aa4500786500786400685e00685200584e00584d00583a005836006d6b007d67007c6b84646a007c67007c66003c5f003c5e004c5b004c5a007c57004c56006c53003c52003b6b005b67003b5b007b5a005b57007b56003b53005b4f005b4d003b4b003b49005b47005b45003b43003b41009a6b73b267006a5f007a5b007a57006a53007a4f00aa4d007a4b007a47007a45007a43003a3f005a3b005a37003a3300486b4cf06a00786700786600685f00685e00485b00785700485300685200584f00584e00584d00383f00483b00583a00583700583600383300782f00482b007827004823006d6b88356a87e56786e566005c6b86b46a00ec6786a466003c5f003c5e003c5d003b6b005b67003b5b83235a003b59005b577b6356003b53003b51005b477b634682034579326b73a267006a5f6e025b658257006a53005a4f52b24d86924b86824a86624886524786324686224585b244005a43003a3f005a3b005a37003a338561468471444cd06b4b306a0078673b606600685f00785b00785700685300584f1fd04d00784b00484900784784504500584300484100383f00583b00583700383300782f15202b0078270dc023003e7c005b74831354005b4481e13400d854003c69005b66003b65005b46003b4500393681d13400586d00786500483900383184137481a134006e7e006d6984347e003c7d84247c003c75003c72003c71003c70006c5e003c5d003c55003c5200eb76003b75005b74003b6583036400bb56003b5500eb54003b4e003b4d84027d65527500ba5d654255003a3d00ca3500393681913400787d00487900787500487100786500d86400384d00784500383d004839007835003831 17 131071 7 127 11 2047 24 16777215
def cc_25_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa357d0a22800b3f029e42cee0a7407388399c54c80e5c112d819680ca81a530327058758c0c5de542d93360982b4a122708b0c40c9998dcb52e3bbe0d218386002340002 0x6e7e006d69006d6888247e006c7d88147c003c5e003c5d003b79005b75003b71006b5a003b59006b56005b5500eb54003b51006b4600bb4587f27d668275006a5d6e5259666255006a51006a4d006a4a867248006a4600ca4586024400694685314400787d00487900787500487100786500786400685d00785900785500685100684d004849007845004841006d6e005b6500aa4d00aa458730698700610078553cd05400ac6c005c6000aa448521443cc054005a443cb05400cb546aa26487b2548511543ca06485014c3c805485036c00a9343c704400aa4484f1443c905466757c87947c005b7c003b7000aa4487817c84e14400787c8770703c605400ca440169443c505400cb54005a5c00ca54003a4c005a4484d1548751243c406400796400785487357c85f35484c25400796400786487205400686487057c85e35484b254007964006864006d6e00ec6f87d46e00ec6d003b6b003b69005b67003b63003b61005b4700eb4600eb4587c26f87a26b876267874263005a4f00ca4d00ea4b00ea4a00ea4700ea4600ca4585d244005a43003a3f005a3b005a37003a3300e94684a14400786f87106b00786786f0630078553c305400584f00784b00784700584300383f00583b00583700383300782f15902b0078270e5023006b4f006b4b006b47006b43003a4b005a47003a43005a3f003a3b005a37003a3300684f00684b00684700684300783f00783b00783700783300382f00582b005827003823006b4f003a4b005a47003a43005a3700694f00694b00694700694301093f01093b01093701093300392f00592b00592700392300684f00684b00684700684300783f00783b00783700783300382f00582b00582700382300781f00781b007817007813005c65005c5f006c5e005c5d003b5b006b5a005b57005b56003b53005b47005b46005b45006a5f006a5b006a57006a53005a4f005a4d005a4b005a4a005a47005a4600aa4586d244005a43003a3f005a3b005a37003a3300594686c14400685f00685b00685700685300584f00584d00584b00484900584700784500584300484100383f00583b00583700383300782f00782b007827007823005d6e003c6b003c69006c59005b67005b65005b55003b4b83334a005b4700eb46003b4300ea6f00aa6d00ea6b00ea6700aa6500ea63006a4f6e424b664247006a43003a3f005a3b005a37003a3300786f00786d00e86b00486900786700786500e8630048610078553c205400684f00784b00784700684300383f00583b00583700383300782f15802b0078270e4023006e7a00ee76005d7a00ed76003d6e003d6d006c6a003c69005c66003c61005c56005c5500eb76006b6e006b66005b5e005b5c005b56864354003b4e005b4600ea76003a6e006a66005a5600aa54003a4e005a4600595685a15400987a00787600585d007859007855005851007839007835004829007825006d6b006d6a006d6700ed66005c6b005c6a005c6700ec66003c5f003c5e003c5d003b6b005b67003b5b006b5a003b59005b57005b56003b53003b51005b47005b46005b4500ea67006a5f006a57005a47005a4686424552d244003a3f005a3700594685914400786b00e86a00786700786600685f00685b00685700685300584f00584d00584b00784900584700784500584300584100383f00583b00583700383300782b007827006d6e006c59003b69005b65003b61005b4500786d004869007865004861007855007854006c5b867457003b5b005b57003b4b005b47003b4300985b00985a0078573c105600684f00784b00784700684300383f00583b005837003833006e7a00ee7600ed7a00ed76003d6e006d66003d62005c7a00ec76003c6e003c6d006b6a003b69005b66003b61005b5d003b59005b55005b46005b4500ea7a00ea76006a6e006a6a006a66006a62005a5e005a5d005a4e005a4d005a4c005a4a864248005a42005a40003a3e005a3a005a36003a3200594685814400e87a00787600785d00485900785500485100584d00784900784500584100782d007829007825007821006d6a00ed6600ec6a00ec66003c5e006b5a003b59005b56003b51005b4500ea66003a5e006a56003a3e005a3600986a00786600784d007849007845007841004829007825006d6b006d6a006d6700ed6600ec6b00ec67003c5f006c5b006c57006c53005b6b005b6a005b6700eb66003b5f003b5e003b5d005b4f86434e005b4d003a6b005a67003a5b006a5a003a59005a57005a56003a53003a51005a4f003a4b005a47003a43005a37005a36005a3500593685713400786b00e86a00786700786600685f00685b00685700685300784f00784b00784700784300583f00583d00583b00783900583700783500583300583100382f00582b005827003823006d6b00cd6a00cd6700cd6600ac6b00cc6a00ac6700ac66003c5f003c5e00ac57006c53003c52003b6b005b67003b5b005b57003b53005b4f005b4d003b4b005b47005b4500ca6a00aa6700aa66006a5f006a5e6e325a00aa5700aa56006a52005a4f005a4e005a4d003a3f003a3e005a3a005a37005a36003a3200986b00c86a00786700c86600685f00785b00785700685300784f00784d00984b00484900784700784500984300484100383f00583b00583700383300782d00982b00a8290078270078250e3021006b55006b4f003b4b006b47006b43005a4f003a4b005a47003a43003a3b005a37003a3300784f00784b00784700784300683f00683b00683700683300382f00582b005827003823006d6e006c59006c5800ab6d00ab6500cb61003b4d00cb4900ab45006b41003a69005a65003a61003a49005a45003a4100786d00486900786500486100785500785400684d007849007845006841007954007854 17 131071 7 127 11 2047 24 16777215
def cc_25_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9e3ad1b4c3e980d301a6034035f63b89947aa8234ec69d813b02644cc80988320460adbfc66e46aeb94c42980500c7d8c93a06310a08053c0a00005 0x5c5f005c5e005c5d005b5f005b5d003b5b006b5a005b57006b56005b55003b4b006b4a003b49006a5f006a5b006a57006a53006a4f006a4d006a4b006a4700aa45006a43003a3f005a3b005a37003a3300685f00685b00785900685700685300685100684f00684d00684b00484900684700784500684300484100383f00583b00583700383300782f00782b007827007823006d7c00bd7400ad7000bc7889a47400aa54006d7889957400ac7c89b474006c70005b5400aa44005e7c005e7489b67089a46c899460005b7c003d7e89d47d005c79005c7589c47100cc6d00bc6989846500bc61003b5983d34a005b46005a7a005a78005a76005a75005a74005a66005a656ea24a00ca46005a3a005a36005a35005a3488b07d00587900587500987100c86d00486900d86500486100c8290ec02100ac6e00ac6d005b6d005b65005a6d005a6500aa4d00aa4500786d00486900786500486100ac6f00ac6d00ac6b006c6900ac6789646500ac63006c61005b4f003b4b005b47003b43005a67005a66005a6500aa4f6e924a00aa4700aa46005a3a005a37005a3600a86f00786d00986b00486900a86700786500986300486133504f00984b2d704700984300383f00583b00583700383300982b00a8290098270eb02100cb6400aa6c00ba6400ba5c89225488f12400cb54006a6c891264006a5c00ca5488e12400ad7c005d78005d7400cd7089247c891470003b58005b5483a34800ca44003d6e88f46d005c69005c6588e461003b5983834a005b4667124600c96d00c93d00593500986d005869005865009861009829003e7e89457d005d79005d75893571003c6983745a005c56005b76005b74670356005b46005b44005a7e00aa7c00ba5e890256003a4e003a4c88d12400987d005879005875009871009839004829009825004e78009e74007e7000aa74004868007864004e7e004e7d004e7c003d7e00dc7d005c79005c75007c7100dc6d00bc6900dc6500bc61003b69003b5900db4a005b4688b27d005a79005a75009a7100ca6d00ca6500da3d005a3500587a00487900587800587600587500587400487100586600586500583a005836007c6f007c6d007c6b006c69007c67007c65007c63006c61003b6b003b69005b4f003b4b007b4a005b47007b46003b43007a6f007a6d007a6b007a6700aa65007a63007a4f007a4b007a47007a43003a3f005a3b005a37003a3300586700586600586500784f00484b00784700484300483b00583a00583700583600383300782f00482b00782700482300496800d96400786c00486800b86400486000b85c887054007d7c005d78005d7400dd7088747c00dc70003e7e88857d005d79005d7500dd71003c6983545a005c56009b7d005b79005b75009b71009b4d005b4500497d00497a00497900497800597600497500597400494a00594600587e00487d00787c00b85e00485a88605600485200384e00483a00983600481e00481d003d6e8ac46f8a046d005c6b86b469005c677ca46589f46389e461003b59005b4f003b4b83434a005b477b7346003b4389726f89526d005a6b005a6752e26588c2636f724f6e624b66f24759d243003a3f57823d005a3b005a37518235003a3388a06f88906d00586b00486900586720006588506300486133404f2f504b2d604729304300383f00583b00583700383319202f15a02b1070270e7023006d65006c65003c5b003c5a005b57006b5600bb55003b4b006b4a003b49005b47006b46003b43003b41005a5f006a5d006a5b006a5a006a57006a5600ca55861254005a53006a4f006a4b006a47006a43003a3f005a3b005a37003a3300695685515400585f00685b00685700585300684f00684b00684700684300383f00583b00583700383300782f00782b007827007823006e7c006c6800eb44007864006c69003b59006b4a006b46005b4500aa5d00aa5500786500786400785d00485900785500485100784900684100ac7c880474005c7000aa44854144 15 32767 6 63 11 2047 24 16777215
def cc_25_69 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c9918190c3908190418e878e808acf80a973366d57646457744c6c48503ee6336e26741d251cc11b851b411ac21a421a401a011a0018c5168915840a2e0028 0x497800797400587c00387800787400487000b86400384c00584400b8648bd57c00d87c00b864007854007c6c004e7c2de57c8bb47c009a708ba07c00786c007854007d6e007c6e007c6d007b6e007b62007a6e007a62009a6000796e00786e00486d8b806c00485500785400684e007e7e007d698be47d00dc798bc47500dc7186f45d7ba455009b7d009b79009b75009b71009b5d009b5500497d00497a0049790049788b91760049758b717400496545016400495a2dc15600993e00493200787e00487d00787c00486528206400685e00384e00484a00e84600384200483a00983600481e00481d94356e94345994236f94136d93b36b003b699373677ca365931363003b6187e34f86e34d83f34b7c73477b93457b034392a26f92926d92026b9012676942658e526370124f6fc24d6ed24b6882476762455a024357c23f55c23b5322375092338e006f8df06d8d506b0048698bf0672e10658b606300486144f0553e005434504f2f804b2db04729904325c03f21403b2060371b203319502f16102b1080270f0023003b4f006b4b003b47003b43003a4b003a47003a43003a3f003a3b003a37003a3300684f00684b00684700684300783f00783b00783700783300382f00382b003827003823003b4f003a4b003a47003a43003a3f003a3b003a37003a3300694f00694b00694700694301093f01093b01093701093300392f00392b00392700392300684f00684b00684700684300783f00783b00783700783300382f00382b00382700382300781f00781b007817007813003c5f003c5e003c5d003b5b003b5a003b59003b57006b56003b53003b51003b47006b46003b45006a5f006a5b006a57006a53006a4f006a4d006a4b006a4a006a47006a4600aa458b4244006a43003a3f003a3b003a37003a330069468b314400685f00685b00685700685300684f00684d00684b00484900684700784500684300484100383f00383b00383700383300782f00782b007827007823003c5f003c5e003c5d003b5f003b5d003b4f003b4b003b49003b43003b4100ba5f00aa5d00ba5b00ba5700aa5500ba5300ba4f00ba4b00ba4700ba43003a3f003a3b003a37003a3300b85f00785d00b85b00485900b85700785500b85300485100b84f00b84b00b84700b84300383f00383b00383700383300d82f00d82b00d82700d823003c5d003c5500ab5600ab55003b4e003b4200aa5d00aa55003a4e003a42003a3d003a3500783d004839007835004831003c5f003c5b003c57003c5300ab5f006b5e00ab5b8b035a00ab5700ab5600ab53006b5200aa5f00aa57003a4f003a4e003a42003a3f003a3e003a3d00b85f00985b00d85700985300384f00384b00384700384300a83f00783d00983b00483900a83700783500983300483100982b009827003c5f003c5b003c5a003c57007c56003c53007b5f006b5e007b5b007b5a007b57007b56007b53006b52003b4b003b4a007a5f007a5b007a57007a53003a4f003a4b003a47003a43007a3f00aa3d007a3b007a37007a35007a3300785f00485b00785700485300384f00384e00384b00384300384200383f00383e00383d00782f00482b007827004823003c65003c5f003c5b003c5a003c577b8456003c53003b65003b5f8b235e003b5b003b5a003b578b1356003b53003b5200ba5f6ec25b67525700ba53003a4f003a4d003a4b003a4751a245003a43003a3f003a3d003a3b003a378af235003a3300b85f00d85b00d85700b85300384f00384b00384700384300383f00383d00383b0048390038378ae03500383300383100d82f16002b00d8270ef023003e7e005d7e00bd7d006d7c005c7a005c79005c78005c76005c75005c7400bc71005c56005c55003b69003b59005b4d005b46005b45005b4489d27d005a79005a7589427100ca5d00ca5557b23d005a3500d87d00587900587588807100d85d00485900d8550048512f704929804100d86489a4548a926800aa648ab05800d8548a62548a936c00aa6400aa5c8a52508a625c8a536400aa6c892254003a4c8a412400d96c00496000495800d87400786400485800485000384c00584400496800d96400786c887054005c57005c56005c55003b5b003b59005b4f005b4d005b47005b45003b438aa25f00aa5d8a825b8a725700aa558a325300ba4f6eb24b67224700ba43003a3f005a3b005a37003a3300d85f00785d8a205b00485900d8570078558a105300485100b84f00d84b2f604900d84700b84329604100383f00583b00583700383300d82f15e02b00d8270ed023003e7e00bd7d005d7a005d79005d78005d76005d75005d74005c7e00bc7d7cb47c005c5e005c5d003b69005b5d00bb5a005b56005b55005b5400bb4a003b49003b4889c27d005a79005a7589327100ba4d00ca4500ba3d005a3500787d00587900587500d87100d85900b85100b84d00484900d845004841 16 65535 6 63 11 2047 24 16777215
def cc_25_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x9189210a2e54446850f031e040c0417a98cca57c72ad34c26854ce499c8039006d14da01a44320a6400be297c02f805a149c613802700481866a8033 0xd96400d87400484800384000d9640058548dd57c00797c00497000d96400787c00487800587400387000384c005844004e7c006d6c0078748ba0640078548d7044004c690078660048658b8064004855007846004845007d68007c6800787c00487000786434704c00484000684c006c5c007d6e8d8459005b4d005b45009a4d009a458d706e00486200486100485543405434704e007e7e007d698de47d00dc798dc47500dc7187145d7bb455009b7d009b79009b75009b71009b5d009b558db17e00497d8da17c00497500497200497100497000496543316434615e0049520078760048750078740048650078648d90560048558d605400384e00484a00e84600384200483a00983600481e00481d007d6e007c5500db6900db61005b4d005b4500aa4d007a4500786e00786d8bb06200785500785400784a00dd6d004d6900dd65005d61007c6e005b5e005b52007b498cf26d009a698ca265009a61007a3d67a23500786d004869004861007845007844007d6e007c59003b6d003b69003b65003b61003b4d003b458ce26d009a698c8265009a61007a4d67924500786d004869004861007855007854009d6d004d6900cd6500ad61007c6e00ab5e007b52007b4900da6d00da6900da6500da61007a3d00da3500786d004869004861007845007844007d6e007c5900db6d00db6900db6500db61007b4d00db4500786e00786d00786c00486900986200486100986000785500785400784e007842009e7c8cf37c8ce37000aa7c8c317c8cc56c005d6000aa6c8c216c00dd6c005d608c716c00786c0048608c936c003b608c616c00786c004860011d68009d608c725c8c625000a95c004e78007e74009e708cb37c00db708ca36c8c836000aa6c8c517c8c116c00787c004870012d6c009d608c226c00da6000786c004860004d69007c6e012b5e007b4900da6d00da6900da6500da61007a3d00da358c316d0099698c116500996100793d67813500786d004869004861007845007844004e7e004e7d004e7c007d7e2e057c007d6e007c7e007c7d8d447c007c59007b7e00db7d8d337c003b79007b75007b72003b718d237000db6d00db6900db6500db61007b4d00db45007a7e00ca7d8d127c007a75007a728d02708cd26d009a698c4265009a61007a4d67724500797e8c017c00787e00787d00786e00786d00786c0048698b90620048618b706000785500785400784e007842 15 32767 6 63 11 2047 24 16777215
def cc_25_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xd707581d30f4c0d10b2c6c90b201c11efc2bf02f81ae42b41ac06b00ab06ac0aa06a41a5129019736581805991c5d1d7405d015c62ea402e 0x8ef1348ef1348fe2448fd1448ee1248fb27c8ed12400cb44003a5c00ea54003a4c00ca448ec1248eb1243f10543f004468c57c8f847c8f727c00aa6c8ea1240098703ef0548e91243ee0648f415e00cd6e00cc6e8f546d00cb6e00cb6200ca6e8f326c00c96e8e812400c86e0048690098620048610098600098553ed05467e25400ca648ef13400ca343e704468b46c8eb36c0098603e60443e505400cc5e00cb5e8e935d00ca5e00ca5200c95e00c85e0048590098520048510098500098453e40443e30548f156e8f14598f036d8ee3698ed3658ec36187534d7bd3458ea2668e826468a24667d24400c96d00c94d8e714500986d0098690098650098610098553e205400982990067e9005698ff47d8fc4798fa4758f947187445d7bc4558f63768f237468935667c35400ca7e00aa7c006a5e00ca5c003a4e00ea468e612400987d0098790098750098710098653e1064009839004829007825004e78009e74007e7000aa740048680078640f8020009e7c8e337c00db708e217c00787c004870004e7e004e7d004e7c007d7e007d6e006d6c004c69007c5900db7d00db7900db7500db71007b6d003b6900db65003b61007b4d00db458e427d009a798e1275009a71007a6d00ca65007a4d67b2458db07a0048798da07800787600787500787400487100786600786500785500785400784a00784600782e0f7022004c6b004c69007b6f005b6d007b6b003b69007b67005b65007b63003b61007b4f007b4b007b47007b43007a6f007a6d007a6b007a6700aa65007a63007a4f007a4b007a47007a4300da3f009a3b00da37009a3300786700786600786500484b00784a00784700784600484300783f00483b00783700483300782f00782e00482b0078270048230f6022 14 16383 6 63 11 2047 24 16777215
def cc_25_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xc802fc9bf02e46b902a8f9b3e681931e4c08d1a0ca7929e01711dc407101bc26f01bc05e453cf4f013814e013024a09241364c26d060c006 0x91c56e91e455005b4d005b4500ca6e00aa6d8f826245405540f05491c57c91a37c00bb7090f17c00787c90807000ed6d00ed65005d6191a46e005b5e005b5291a34900aa6d00aa3d8e306d0098698cb06500986145304540104400bd6e00bc59003b6d003b65003b61003b4d003b4500aa6d00aa4d00d86d00986900d86500986100d85500d854003b4091767c005b7c003b7090e17c00d87c9070703ff05400eb6c003b60013a6c91526000d86c90606000ec7c003c7000eb7c003b78005b7400aa3490d17c91413400d87c905070003e7c005e7400be70005b6c003b6000aa7c90c16c00d86c9040603fd054005b6c00ec7c003c707c245491137c90b17c00d87c903070013a6c013a6490f45e016b6e90f34990e25d90d25990c25590b25187823d7c123500a95d00a93d8e205d0098598c50550098514520453f7044007d6a007d66007d62007c6e007c6c007c5e007b4900da5d00da5900da5500da51007a3d00da3500a95d00793d40005400aa3490613400aa6c3fe0547c045490856e90845990736d90536990436590336187734d7bf34500ca6e009a6d00aa6c009a62009a60009a4d00486d00486500486100485541405400cd7e68f57c91b56e00cc7e91f47d91d47c91b45900cb7e00eb7d91937c003b7900cb7500cb72003b7191837091636d91336991236591036187634d7be34500ca7e00ca7d00ca6e00aa6d00aa6c8f62628f226000aa4d00c97e90a17c00c87e00787d90907c00487900787500c8720048719020708e106d0098698c40650098614510553f605467f364006a6c8f112400cb74005a7c00ba74003a4c005a448f0124 14 16383 6 63 11 2047 24 16777215
def cc_25_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6054c0266cc2a9828b0501f45b5266982d2059833300609695b1280a34746808b0912120872fc637a06a10d0119042c184e28981108a1d1008c8004 0x3d6c00d84400bd6e00bc5993e36e003b6d93d36c003b65003b62003b61003b60003b4d003b4500ea6500ea4592e16d9261699141658fd16100b94d68514500d86d00d86900d86500d86100d85500d85400be7e00bd6994047e003c7d93f47c003c75003c72003c71003c70003c5d003c5500eb76003b75005b74003b6583036400bb56003b5500eb54003b4e003b4d92d27d9252799132758fc27100ba5d684255003a3d00ca3500393693c13400d87d00d87900d87500d87100d86500d86400383d004839007835003831003d6400bc68005b7c00bb7000d86400bd6e93945500eb6e005b6d93636200aa4d00aa458dd0698bd06100d855429054003e7e003e7d003e7c00bd7e00bd7c00bd6e00ec7e93a47d93847c00bc5900eb7e00eb7d00eb6e005b6d005b6c003b69934362003b61932360005b4d00ca7d00ca7592c26d9242699122658fa2616fd24d68324500787d00487900787500487100d86d8dc06900d8658bc06100d85542805400d85400d844003e7c00bd7c93647c93537c005b6c00d85400bd6e00ec6e00bc6d00eb6e003b6d93336c003b4d00ba4d68224500486900486100be7e00bd69003c7d003c7a003c79003c78934476003c75932474003c5d003c5a00bc56003c557c645400eb7e003b7d005b7c006b5e003b5d00eb5c003b4e003b4d92b27d9232799102758f927100ba5d680255561249003a41003a3d00ca3500d87d00d87900d87500d87100d86500d86400d84900384100383d00483900783500383100ca54003e7c00be74005e70003b78005b7400aa644220548fb37492e1348fe67c421054003c7800ec747c5454005b7c00eb74003b7000aa3493057e93045992f37d92d37992c37592b37100cb6d003b6900eb65003b6187c34d7c434592227a92127800ca7600aa7500aa7400ca6600ca656ef24a00ca4600aa4500ca448e407d0098798cd07500987100786d00486900786500486145505542005400c8290fa02100ab6f005b6d00ab6b003b6900ab67005b6500ab63003b6187f34f84034b7c83477b134300aa6700aa6600aa656ee24a00aa4700aa4600aa3f00aa3700a86f00786d00986b00486900a86700786500986300486134904f00984b2df04700984325d03f00983b20703700983300982b00a8290098270f902100ca6400ca5491127400394c00e94400cb44003a5c00ea54003a4c00ca4492614400cb7c00ba7c005a74003a4c005a4491724400aa748f72646b925400ca4441a05400ca668f326400ca4600482992867e92856992747d92547992447592347187a45d7c345592237e92137c00ca7600aa746b826400ca5600ca54003a4e00ea4600987d00987900987500987100986541706400482900782591c46800aa7c8f5270412064 15 32767 6 63 11 2047 24 16777215
def cc_25_74 : Nat → List (Nat × Nat) := unpackCursorV4 0x646ebbb566467f3cbd080dcd4b541a1ab620d211c0143800a 0x3c5b003c5a005b5f005b5e003b5b003b53006b52005b4f005b4e005b4d006a5f00ba5b00ba57006a53005a4f00aa4d005a4b005a47005a45005a43003a3f005a3b005a37003a3300685f00785b00785700685300584f00784d00584b00484900584700584500584300484100383f00783d00583b00583700583500383300782f00d82b00782700d823006e75006d75006c6d00bc65006c5d00bc5900bc55006c51006b6e006b6c006b5e006b5c00bb4e006a6600ca64006a5600aa54003a4e00ba4600685d007859007855006851007835004829007825006d65006c65006b5d00bb55006b4d00bb4900bb45006b41006a5d006a4d00485d00485500484d00484500484100482d004825006e75006c75006b6d00bb6500bb5d003b5900bb55003b51006b4d00bb4900bb45006b41006a6e006a6d006a6c006a62006a5e006a5d006a4e006a4d006a4c006a42006a4000ba3e00ba3200785e00785d00785c00485900785500c85200485194905000684d00784900784500684100782d007825006b4f007b47006b43006a4f007a4b007a47006a43007a3f007a3b007a37007a3300694f00693f00793700a92f00a927006b5f00bb5b00bb57006b5300ab4f005b4d00ab4b003b4900ab47005b4500ab43003b41006a5f006a5e006a52006a4f006a4e006a4d00aa3f00aa3e00aa3700ba3200685f00785b00785700685300784f00a84e00784d94704c00984b00484900784700784500984300a84200484100484000783f00983b00783700983300782d00982b007827007825007d65004c5b004c5a006b5f007b5b007b57006b53007b4f005b4d007b4b003b49007b47005b45007b43003b41006a5f007a5b007a57006a53007a4f00aa4d007a4b007a47007a45007a4300ba3f009a3b00da37009a3300685f00685e00485b00485300685200684f00684e00684d00783f00483b00783700483300782f00482b007827004823943565943465006b5f88335d00bb5b00bb577c9355006b53006b4f86b34d00bb4b003b4900bb4794b345006b43003b41006a5f70425d6f225b692257690255006a53006a4f6fb24d94a24b948247946245006a4300ba3f56223b53623700ba3300685f00785b00785700685300684f34404d00784b00484900784794504500684300484100783f00d83b00783700b83300782f16702b0078270fd02300bb6f00bb6b00bb6700bb63006b5f006b5d006b5b006b5700bb55006b53006b4f006b4b006b47006b4393026f92826b91b267900263006a5f006a5d006a5b006a57687255006a53006a4f006a4b006a47006a4300ba3f00ba3b00ba3700ba3300786f00786b00786700786300685f00685b00685700685300684f00684d00684b00684700784500684300783f00783b00783700783300782f00782b007827007823003e7e003e7d003e7c00bd7e003c6900bc5994037a003b7993f37800eb76005b75005b74003b7100eb6600eb6584334a00eb46005b4500eb4492f27d9272799162758ff27100ca6d00ca656ff24d68624500ea3950f23100d87d8de07900d8758be07100786d00486900786500486100d85542a05400e8391b8031003c6b003c69005b67005b66005b65003b4b84234a005b47005b46003b43005a6f005a6d005a6b005a6700aa65005a6300ba4f6f024b68d24700ba43003a3f005a3b005a39005a37003a3350e23100586f00586d00586b00486900586700786500586300486100b84f00d84b00d84700b84300383f00583b0058390058370038331b703100d82f16502b00d8270fb023003e7c005b7493536483135400eb4493e13400d85400eb66003b65933364003b5500bb46003b4500393693d134004839003831 15 32767 6 63 11 2047 24 16777215
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_74 (Nat.sub p 2368)) (cc_25_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_25_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_25_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_25_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_25_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_25_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_25_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_25_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_25_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_25_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_25_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_25_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_25_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_25_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_25_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_25_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_25_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_25_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_25_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_25_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_25_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_25_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_25_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_25_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_25_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_25_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_25_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_25_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_25_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_25_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_25_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_25_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_25_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_25_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_25_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_25_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_25_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_25_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_25_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_25_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_25_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_25_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_25_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_25_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_25_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_25_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_25_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_25_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_25_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_25_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_25_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_25_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_25_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_25_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_25_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_25_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_25_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_25_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_25_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_25_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_25_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_25_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_25_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_25_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_25_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_25_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_25_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x94568b28a92e524284a2a4794709928a91651422800c5b8b68b316cdbe2d9b6c9e47e93c8f927adba4f5b649e1348b66d72711f64e62ac9c47c8b66cf26b1f24d5be4994769336d92651d22d9b1c95c5992b6fb25c4d24adbcc95b7592b6e316c9be2d936c90d699218fb24c5124863cc90c759218e3242dfa485be45b26b9028fb23d15640a3e48e57c9028b3234d26409be481370917cf9204db64553048a1349026d3204d96445be48136190b69321697642d2cc85a5590b4a32045f24083e481c599036db20c4d240db4c81b659036c32041c22d933c735698e68fb1fa9123f4a24734798fb4f91cd1d639a38c7bc7c8f74f91ccdda3ce36c7a15e8f34d91ccdd239e2cc73b6d8ef2691ceda639db2c73b618eb6d91ce99a3a5aec73a648e728b1cc4922d931c70a7d8e26f91c45f23853ac5b06f8b60db1ad1f6376be46b4758d62fd1ac5f23582b46bc598d70dd1ac1522d835c6047c8c06f9180dc23013e4602708ce6f919cdc230136c6656c8c56f918adb2325b6462b608c64b918c942314be4602658c12db1849b2304b2c6017c8b60cf16f1f62f6be45bc758ba8f91741f22dcbb45c06c8b72e916c18c0062bc59a448b328915cd7a2b9ab45835a8ae46b15c0d4005adc42c6f8ab0b114297e2a5b6450a5b8a14af14c972291b24521248a14a714216e28429c42c6d8858c710b1862623ec4c471899ce11331b22663044c4658854df12d19621536c46d7d88dae31231f224638446a5688e8db11d18623492442a6388b4fb10a1be21436c4357d8878f910c15a21431800b57845ad50ff1fa1fe3e44047487f4fb08b59e1be37437a6f87b4a90de9ae1de3e43b97c8770e10de99e1d492437a63872af90e41521bc35c3857c86f0c708b59a1b1224361448458d508b19a11525c22a4a8678af08a92211523c3234e84548d08a9161722d42e45785e0b70bc14e1722b42e0338454890ae4e615c9c42b93585726908a51a1222d42a16d8488af09657e12cadc27b6c84f0c109655e12ca9c2585b84b0a709115a1209dc2413784528908d1aa11422800b4f8408fd0811f2105ba42027d7ceacf06adba0d537c1c47c83b6d90709520e5b641c1248354c706d1f20d431be74668338ccf9d17a0c5b741145582f0d10449be0b1be4162648224d70555f208933c1426c8256e904a952094924112638220d704418df39b33e73567ce46b034dba069b640d26d81a4d30345b5f462bc0aa5f8152bf02a54e05429be8b568136acfa2d3a0422f4081257d14b70171b602da7405a5980b2dafa295e020aec040507d148f00119a0022f40036a8006cd000d5a001334002567d125eff1199fe22f3fc23e7fb6a8ff0599fe0ab3fc1367d1256fecd81fae333fa3487eb8bcfd6da9fadad3f5b497eb690fd69a9fad333f5a567eb25cfa249df6a333ed45e7e7278fb48d9f95283f03567e3470fc0d39f811cbf012e7da468fbc491f68b33ee1247da2acfb44f9f4491beb4667d76a8fac199f4415bea06c7d28ccfa4199f4411be71347cf6d4f9c0d4005a5bd9d6a7cb8daf67599ece353e427d7b38cef74d89f15b83dd26f7ba4d6f7ed81efcbe3e03607bf0e0f7499def4923dd2637ba0d6f7418dece333d9b6a7b36ccf66d39ecd2ebda5667b30ba002d1dec53ebcb5677af4daf5b199eb5ae3cb45679c68cf389bdea1be3d426479c4d6f4b5f1e94be3ce2677a34d8f3edd1e85323cf92479f050f3898de7035bce0637966ccf34511e59af3cb2357976d4f2c0d4005a1bca15477a8bef1b5b9e3a2f3c723678e27cf1c4d9e34a23bd45b77a8aef151b1e26b33bd45377a4bcf0b1b1e14a23beb4f783268efad2ddf5a3bbfc5477f6d8efad0ddf42e3bd25677b8b4ef49180052dbbc0557068deed6d7ddd6363b5b5b7732d8ed6d5ddc5ae3b746476f6a8edc4d1dada9bb585f76b0aee0d1b5d8e3ebb19467658daecadb5d949d3b194476308ae0d18dd84a23834617528faebc511d4a38bad57c75a8f8eb5191d4a2cbaa6707548d8eac511d52303aa17c7528aaea4155c19b7ba796e74f2d8e9d155c19b6ba2d7d74baf8e8ad79d263e3a2b567478dae8a4d1d141ab8336373bafae771f9cee3e3a013473b6e4e7d1b5ceca239e47073b08ae0cd3dca6beb94c5e7296fce6cd39ca5be39646d72c69ce589b5cb134b9626572c4c2e584a9cb4b0396126729268e54dc1ca41ab8334b727288e475c9c8e3eb9257c7230bae0cd1dc42beb8847e71f2d8e3d155c423e38e35c7108ace20df9c41be38a35e71468ce289b9c549238a2627106c8e231f1c45b8388035706686e111f5c32be3864647088d2e151b1c2232b8437d7060dee0c1b40052bb7a56a7028fce051f1bd2b3b7ec6e6fd6dedfd1f1bf5b3b7a5666f48d4de9199be23f37c47c6f46cede8d15bd63537a04500149ed375adbc53a37747d6ee6fcddcdf1a6eb3b4dc6b6e7afadcedf9b9dbe373a7e6e74f8d3719db873b370d766e16a8dc5599b84aa34dc5f6df4f8dad5d9b5a3b36b3446db2d8daf199b5d1b36b93e6d726cdac511a6e2db68e766d1aecda49f1b463b34dc576cf8ecd3714db34a235ec636bd6ded90d71b21aa3641346bd6c6d8b1f1b14a235eb4f6c26f8d844d1af5a5b5eb476bf6c8d7ad0daf53734db666bb8ccd36d79ae5373504556a06ded6b1f1ad5b235036b6b2af8d645f1a81b3b5836c6ac8e8d58d51ab5b23561346a06c6d4f591a9e323544546a7288d40d3da949a35034b6a38c8d40d1da85b235034369b4ccd36959a749a34e35a69b48c00292d68ab534ac6d6956d8d2a5b1a54362d15666938d8b451ada462ead146a689ad0d1d5e1a25beb4556868b8b0d14491a25392d1467677adcceedbda149a33bb6b6776ced031d1a05ae33bb6367dadccfd1799f49233ba626770decf0df19e1b833c17c6770ceb45199689b5b38572670ae0ce11f59c4923382725a26ceb44d7d689aead1353659cf4cd31f19a4be32ce76667ad0cb35d9996b432cc766598dccc0da9984b63303666598d8cb55a9975b632d56665b8b0cb5199964a22d134f63dcf4cac5f18f73b31ed76653ae0c7b1d98f63731ec6c64f288c9b5c19363231eb7663ead4c949818fab331f4666478c0c7cd998f9af31f35c63e4bac7c9658f928b1f12a63f2a0c7c4998f49a2d134b633cecc675e98e4be319d766378d0c671d98d638319b766336bcb44d1d8833d317b7c62f2f8c419d9882bb315c6a62b8ccc4115189eb4314358627688c40dd9895aa31036e621accc431a98863331036c5a2686c3b1b1874a230b34f61b268c2cd2d859a3b0bc546176d8c2cd0d6893530937c6126b8c244d18211fb07a7c60f248c108ed8211bb04b4460b468c129918252e3042335a24ccb449396882fb0225d5a20bcc055996882eafcc575fc6bebf8d5d7f12fafe2575f98acbf2d5d7e52bad105c5ea6babd4d457d2362fa1445ea69ebe11b17c5ae2f81345ea696bdcd717a9a3af5c545eb6d8bd4d0d688292d1c5b5e76dab4715d68dadaf246d5a36aebbf59977e332f04565df288b46d3d766332ecb665da6acbb44997649a2d1b4b5d5accbab199755b32d1b475d18a8ba4d11745b32d1b435a46beb9cd51691adae4c6c5c94d8b92981724362d23575c5470b8a8d17141a2d23535a44beb849516912dadec6c5bd6d8b7ad816f4362d22575b9498b729116e4122d22535b36bab669396d11a2da0245b3484b489156c1aa2d80345a447eb56d516ad2a2d62445ab048b488ed6a52a2d22375a5688b4c8d16952a2d22335a30acb4414000523ac0d6759e4fcb3c9f160633acbc665974bcb3116d664b62cc4575974b8b02d59645b7ac8b675936bcb22d55645232c0a665814bcb0291960a2bac616d5826aeb14d59609232c436d5822aeb071a960e332c1b665832ccb044dd60492000a4357d6fcafadf15f5bb2b2d675798deaf4d155e5b72b2c665656ccae75995ce332ba456573288acad795b6b32b6c6656e8dcadcdb95b5b32b2b5656b6dcad31995a5b32b2a5a5654acaccda95941a800a3f5634a8a735ad576392aea7e55d4f8abc5f15753b29cd675568deab451155a31aabb6d55768aaac9b94e5b329ca66552accaa51994e52f29dd6b53bad4a9c5f14eeb3aa456e5486c4a94981520b72a416c53bacca771a9516b429dc675428b2a84d894ee3329e46e53c8c4a78db94f49a29e36253b4cca729594e523000a3b5378b0a235ad4ce3d299c725338e0a2359d44635297c6d52f2d8a231994b1222961445118bca2316d48eb3a91b6b5236d4a46d9d492b72924555236cca231694842e288c5651f6b8a2314d475b3288c5251b8b4a22da9465a5288b665178b4a229a9455a5288a6651109ea2519944426800a3750a8fca151f14293f28527c50b8f8a149d934eb3a83b6e5074dca0b1994152f269b564fb8de9f71b53ee33a7fc5e4ff6dc9f71553f52f27e3544fb48c9a69993e63727bd664f78cc9a69793d23727a36e4f1acc9e4db93c633269a564ec6dc9d8db13b0b6a761614d48ae9d49793a1ab27414f4d448c9cad59394ab26a15b4e18da9c2919384aca6a1574dc4d49b8999370b526e1664d42969ab5a9356b326ac664d52d49aa599354a4a6a1474d32480028cd339aa2672544ce2a899c1512e22fa661244ca07c9940d931d222639444c708897116d314b625c4574c22889841112e229a5c05e4bd6be97d1b12f5aba5c0564b98b49744d12e5ad25c0460010b69689112d0a225a04545c69e9641152a22f2580354aa69c9544bd2a893a561244aa05e95409d2a09a25403545c69694c175171a3a5235c4a18ac9451592841aa2e34345c49e93b1b1274a224434f49b268910d2d221a3a4bc544976d8910d0d251a624a03448949e92409122525a44a4748948691c0d12251fa460244894769128dd22519a4405c45c48e90c511211af24235645c47e9031692062922e23745c09e8ced7d1e23623c35447b6b88f08d11e5ae23c1344676b68ed1b119daba3a35c4738c88ced4d1be36237a4446f2888ced3d1b09a2360344676968ced1d1a5b6233b4346709c8b811d18a2b2321444626bc8c4d591701fa2ec5a45d8a48bc4d1175ad22e0370010b488d1b515da222ba4445728888d18514137a2947c4526f88a45f114133a280624468aa88cdb511937a264554464da8935c1126322232474478e088c8dc0042ba2204634d8bc69ad7cd35ada1e26c43c4c08785b10f0b021e06c34d6ae86c8e10d91a21b13843626886c0d0d35a9a1a0443e18b67c314d0c6291f0b4e42c6bc8588d10b09a2160343e16847c297d0a5b61f0a574218c2842d390911a2120344216848429b5085329f095f4188bc838d11070a220e0444188a48309b9065ae20c15e3e12b67ef185055a71fbc603f78a27eedb50441a20834e3f76d881d180fdda7203c604076d8814d4101d1a2043504070687eed09009a8a0123e4030488048c8fdd362004603f74ba7fd140fdd2a9fc3413f847c7f2970fe4921fc2323f70d87c255cf8a2f1f9b443f30887c5148fc1b61f816c3e24cc7dcd74f89321f634c3e22bc7c6d38fa51a1f1b423e74b87c6558f95269f19543e306a7c4050f84a99a6b4534d4be69a96cf65b61ecb603d92d87b2580f64361a6a573d003e7a006cf552c1e80173d12487a4050f442a1e80133cf04869a94cf11af1e215f3cb28878856cf1e301e3b6c3c70d878855cf140a1e21533b78a876ed50edc9c1e03443b726877213cee4259ddb503bb4b877211cee4219dc3443b706869a8fceb80f9d701b3b34b075c05cebc921d80143af0a875c04ceb4121a6a3b3a52be74a56cea2301d406c3a52ae74c050e94a99d235434d46e73457ce68ad9d006c39a2ae736990e6cae1ce15439b02873454ce652a1a6a333958dc72c050e54b11c9b5539368a69a57ce440a1a695b34d2ae70f1a4e1e309c5a6e38b2dc70f154e24af1c435438728c69a54ce15af1c1c543836a869a4fce05371bfc5537f2dc69a4ecd8e341b1c6237868e6f08fcde62c1bc2373638c06ecd14dc6281b94503736806e4050dc4b11b1b553648a66d7148dadaf1b603436b6a46c8d08d912f9b22573656846cc8c8d940a1b21523636a869a4dcd80aa1b001434d26669a4bcd6cb71ae06c35b2cc6af154d5cb71ac35435728c69a4acd51b51aa3623518aa6a2d88d45a51a692734e2a869c050d34918008563468fc68d1f0d193e9a3c7c3470a868c1e8beab397d46a3434fa5f519cce9b799d36733a4de67adf0cf4be19d26733b2c0674198bea3319ac7e3358f866d1d0cd53e97d3672fa68a6645b0cc632193d7d3278fc64f1f4c9e3e1961443278e46545b0ca632193b7d3270fc5f499cc773d19147c3226f86445f0c773b18ed7631fad063b1d8c753b17d257314cf46311f0c61be18c17c314cec62d5a0c523b18a2762fa48e5f4914c46381825763048f461b1f0c34be1824763048b2612da8c25b3182458307690608dd8c15a41822762fa46e602158c042317d06a2fc2be5fa9b0bf43617e1572fb6a85f4198004279775672f6afc5ed5f0bba339771662f38cc5dc578bb83317856a2ee0ac5dc1180042597624529dad65ccd3cb99a397324f2e648e5cc138a76b517136c2e24d85c45b0a76b316e5682dc4fa5bb5a0b742e16e07229d8ce5af5c8b5eb816c5782d74fa53ad9ca75ae96757e2ceae459d5c4b3ab816747d2cfad059cdf4a753396467a2cb8d85911e8b26b416447629d4be53a974aef3d161b7c2c32f85779d8b04a216046c2bbaf457d1a0aee3b15e4702bb4ec53a91cae49a15c4582aacf45551e8ad2b815a17c2aa8ec555184abdb515816c2af6cc555180ab6b81553762abae05549d8a751b95405e29d0d454a4fca949b95245829d0cc53d5a8a862c14f36629fae053c59ca742700084729a0fc5341f0992b394a57e2970ac5295f0a503f14a07c2648ce4c8598a4427147d6a28f0b84c8558a11b794647c2846ce5131b8a25af1423552858d450b1a0a162c1420462640cc4f515c9e9af93f46e27e8d84fcd789e9ab93d05627b8b44f41189903213c4662640bc4eb15c9d42b13204c26408c4e315c9c42b13204426d8ae4dad5c9b42b13203c2698ae4d2d5c9a42b1320342658ae4cad5c9942b1320240010864badf8975be13047c25d6ec4bcdd09753e90b56725b6dc4b519885a2b128c6f2518da4a319c945a3128a6f252af84a45f09453390b36624f8dc49559892a3312524424b8ac494510859af12446e246acc48d198859ab12215c2436c84655f48ca3f12016c23f8aa4651f08ca2b11937e23b2d84751548c9be11ac7c2376a846adf08d4a211935e233af8464d5885933911e7a22e6f845c5f088f3b111d7622bae0446dd888db71135662268d444d19888db611225c2234ec42c95c8862d10b23521c8ac43c510871af10e3562160d443057c8643610c1572174a842c1980041f906d6720d2cc41a1988463310685e20fad441a1588342300083b2078f440f1c881e381044782074fa37559c6ea35100c6c2018c04029b0804b60dd4661fe4883fc5106ea2f0fe36a1ba8b43751587e5b30dd4521f08d43e2d687c52d8f8a571f125e3e4d007c4938f81341ba6b43dcd006e9ab0f64681dcafa3b91c87a5ab0ee4701e6af83ccdc07722d0f157c1e26f83c4d90772290f01341dc6e43badf07749a0ee35a1ba4ce38b9e8762380ec17c1c5cec3ad1c0716bb0e2c7a1c58c43a0da8744b60e83661c58c039cda87162c0e5b661cb6bc38b140719b80e33481c74a838cd007153b0dd2571ba49e384d586e9268dec5a1bd8a437c4d06f5ad0dd06a1bb6b03741980041b8d9c7e1b38f83661f86cc3e0da47c1b30ec33759c66cb30d5c6f1ab8da35719c6b22f0d636e1ab8aa3361986a6370d3d661a78cc336178692370d236e1a1acc344db8686330cd85619e6dc33cdb06722b8ce05619b0480020cc6593f0cb27c1978f832c9d85aab38c9a7e1934f82d519c645370c7c6618f4bc2d4d58622378c446d1888ce310dbc621b38c424616a4cc30d1b8612b30c246616a4bc3051b8602b30c046616a4ac2d49185ca2b8be26d1726ae2f4db45c92b8bac6a1758cc2ead985d5330b92371736ac2e45185a8920b795416f0282d41985b4b30b5c6616b2cc2d4178004178b405410aad62cc1d058a3e8b107e1620f82c41d842ab388546b15f0c82b75f456c3f0ae46515b0f821519c54f3b0a9d76157acc2a6950554a20aa46a1530a821517c5443e0a257614f0f82891d8534360a446614846c2944d05201f0a403614448828c4d0515b50a204410a8b62841f04fb3b09f57613f0f827d1d842a2b89e07c1378ec274da84dca209c36a13708821514c4d03709a0661328aa2641b8428b309045512bac82571d04ae3209645412b288240d3c4a1ba09413412069624d190481a3890b741216c82449604841a09034310a0cc23d1984282f087d6b10fad421f59c466b7087d66117ad021f19c452be08a57010f6ce21ed7c44636087b5710f0cc21415842e2d08613410b6b4214118004158805671008ce200d98401af08205c1006ac200d184012b08006600104e1fc15000ab587e0740f18fa1e2df83c5be07c27c0f12fc1e25f03c43f07887c0f28f81e45f03c43b0015670028d61dc1903a2be87437e0e86f81d01f83a63287407c0028ce1cc1f03773b06ed760dd6a81c41b0386b306ea540deacc1bd1a83742a00145f0db0f81995d83643e0664760cc6881ac1b034a330692360d207c1a40d83312206836a0cc28819b198335b50660440028b61941f030f3b06407c0c3aec18c1f030e3b0625660c32d800515c3043e05f4760bf6d417c11000a2985b4610b74dc16e1b82e1b605c06c0b70cc16d154008b3059c7c0b34f814d59c29a3505827c0a68ce15a9b82b4330534660ab4f814cd9c29e350543580a76cc14c118008af024c6f0498da13b5f0284b604ec7409d8c813cd5027426024c6b097af812edf025db804b97c0970f809319c25636047d7408f69012519023da204846408f28809318c21e2f045b4408b28810f14821db6843a6e0870dc093154125b7841c7c0836c8092dac202be04017c0496ce0fcdb01e23a03c35c07b6c80f0d501e5b203c1340496c60e31b41c5af039b440732680e2d481c537024b5506aac80d51f01aa3a03546406b8a80d4510125a7830c640616f80c2dd0185b20323540612680c49601841a024b4b05bac80b719016db202e45405b0b8092d1c159be02c16c0566e80acd90125a182a35404a8da0a4db012a2a82846c04a6cc094d94129aa82615e04a6a8094954124270010660478dc08b5981163300105e007ad608413801eb501f47c03e6f807c5f001eb381956e0328dc0651b40c9b70193620324dc06a9b00d53001916e0322d80641b801eb301845e0078d405b5a00b53e003c670288b2050db40a13701406e0078cc0495f0092b801227c0076ce00ed7c08636003b57019ad40335980663300cc5e01a8b4035158064a2003b4d013acc0271a804e33009b6601369c00ed1403a30807b4100f2bc01cd5001c3300456a008acc0111980262c00436600709c00415800e2d0021340036b40041180041180003f 12 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 fullMask g_25 ep_25 2380 bds_25 (dagTraceF fullMask rootStock 10 f_25) (cur_25 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_57 : treeBlockF 1824 1856 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_58 : treeBlockF 1856 1888 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_59 : treeBlockF 1888 1920 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_60 : treeBlockF 1920 1952 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_61 : treeBlockF 1952 1984 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_62 : treeBlockF 1984 2016 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_63 : treeBlockF 2016 2048 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_64 : treeBlockF 2048 2080 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_65 : treeBlockF 2080 2112 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_66 : treeBlockF 2112 2144 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_67 : treeBlockF 2144 2176 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_68 : treeBlockF 2176 2208 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_69 : treeBlockF 2208 2240 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_70 : treeBlockF 2240 2272 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_71 : treeBlockF 2272 2304 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_72 : treeBlockF 2304 2336 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_73 : treeBlockF 2336 2368 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_74 : treeBlockF 2368 2380 (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nj_25_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_7 (fun _ h1 h2 => treeBlockF_at nb_25_8 h1 h2)
theorem nj_25_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_8 (fun _ h1 h2 => treeBlockF_at nb_25_9 h1 h2)
theorem nj_25_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_9 (fun _ h1 h2 => treeBlockF_at nb_25_10 h1 h2)
theorem nj_25_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_10 (fun _ h1 h2 => treeBlockF_at nb_25_11 h1 h2)
theorem nj_25_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_11 (fun _ h1 h2 => treeBlockF_at nb_25_12 h1 h2)
theorem nj_25_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_12 (fun _ h1 h2 => treeBlockF_at nb_25_13 h1 h2)
theorem nj_25_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_13 (fun _ h1 h2 => treeBlockF_at nb_25_14 h1 h2)
theorem nj_25_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_14 (fun _ h1 h2 => treeBlockF_at nb_25_15 h1 h2)
theorem nj_25_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_15 (fun _ h1 h2 => treeBlockF_at nb_25_16 h1 h2)
theorem nj_25_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_16 (fun _ h1 h2 => treeBlockF_at nb_25_17 h1 h2)
theorem nj_25_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_17 (fun _ h1 h2 => treeBlockF_at nb_25_18 h1 h2)
theorem nj_25_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_18 (fun _ h1 h2 => treeBlockF_at nb_25_19 h1 h2)
theorem nj_25_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_19 (fun _ h1 h2 => treeBlockF_at nb_25_20 h1 h2)
theorem nj_25_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_20 (fun _ h1 h2 => treeBlockF_at nb_25_21 h1 h2)
theorem nj_25_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_21 (fun _ h1 h2 => treeBlockF_at nb_25_22 h1 h2)
theorem nj_25_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_22 (fun _ h1 h2 => treeBlockF_at nb_25_23 h1 h2)
theorem nj_25_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_23 (fun _ h1 h2 => treeBlockF_at nb_25_24 h1 h2)
theorem nj_25_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_24 (fun _ h1 h2 => treeBlockF_at nb_25_25 h1 h2)
theorem nj_25_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_25 (fun _ h1 h2 => treeBlockF_at nb_25_26 h1 h2)
theorem nj_25_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_26 (fun _ h1 h2 => treeBlockF_at nb_25_27 h1 h2)
theorem nj_25_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_27 (fun _ h1 h2 => treeBlockF_at nb_25_28 h1 h2)
theorem nj_25_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_28 (fun _ h1 h2 => treeBlockF_at nb_25_29 h1 h2)
theorem nj_25_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_29 (fun _ h1 h2 => treeBlockF_at nb_25_30 h1 h2)
theorem nj_25_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_30 (fun _ h1 h2 => treeBlockF_at nb_25_31 h1 h2)
theorem nj_25_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_31 (fun _ h1 h2 => treeBlockF_at nb_25_32 h1 h2)
theorem nj_25_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_32 (fun _ h1 h2 => treeBlockF_at nb_25_33 h1 h2)
theorem nj_25_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_33 (fun _ h1 h2 => treeBlockF_at nb_25_34 h1 h2)
theorem nj_25_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_34 (fun _ h1 h2 => treeBlockF_at nb_25_35 h1 h2)
theorem nj_25_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_35 (fun _ h1 h2 => treeBlockF_at nb_25_36 h1 h2)
theorem nj_25_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_36 (fun _ h1 h2 => treeBlockF_at nb_25_37 h1 h2)
theorem nj_25_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_37 (fun _ h1 h2 => treeBlockF_at nb_25_38 h1 h2)
theorem nj_25_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_38 (fun _ h1 h2 => treeBlockF_at nb_25_39 h1 h2)
theorem nj_25_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_39 (fun _ h1 h2 => treeBlockF_at nb_25_40 h1 h2)
theorem nj_25_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_40 (fun _ h1 h2 => treeBlockF_at nb_25_41 h1 h2)
theorem nj_25_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_41 (fun _ h1 h2 => treeBlockF_at nb_25_42 h1 h2)
theorem nj_25_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_42 (fun _ h1 h2 => treeBlockF_at nb_25_43 h1 h2)
theorem nj_25_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_43 (fun _ h1 h2 => treeBlockF_at nb_25_44 h1 h2)
theorem nj_25_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_44 (fun _ h1 h2 => treeBlockF_at nb_25_45 h1 h2)
theorem nj_25_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_45 (fun _ h1 h2 => treeBlockF_at nb_25_46 h1 h2)
theorem nj_25_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_46 (fun _ h1 h2 => treeBlockF_at nb_25_47 h1 h2)
theorem nj_25_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_47 (fun _ h1 h2 => treeBlockF_at nb_25_48 h1 h2)
theorem nj_25_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_48 (fun _ h1 h2 => treeBlockF_at nb_25_49 h1 h2)
theorem nj_25_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_49 (fun _ h1 h2 => treeBlockF_at nb_25_50 h1 h2)
theorem nj_25_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_50 (fun _ h1 h2 => treeBlockF_at nb_25_51 h1 h2)
theorem nj_25_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_51 (fun _ h1 h2 => treeBlockF_at nb_25_52 h1 h2)
theorem nj_25_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_52 (fun _ h1 h2 => treeBlockF_at nb_25_53 h1 h2)
theorem nj_25_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_53 (fun _ h1 h2 => treeBlockF_at nb_25_54 h1 h2)
theorem nj_25_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_54 (fun _ h1 h2 => treeBlockF_at nb_25_55 h1 h2)
theorem nj_25_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_55 (fun _ h1 h2 => treeBlockF_at nb_25_56 h1 h2)
theorem nj_25_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_56 (fun _ h1 h2 => treeBlockF_at nb_25_57 h1 h2)
theorem nj_25_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_57 (fun _ h1 h2 => treeBlockF_at nb_25_58 h1 h2)
theorem nj_25_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_58 (fun _ h1 h2 => treeBlockF_at nb_25_59 h1 h2)
theorem nj_25_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_59 (fun _ h1 h2 => treeBlockF_at nb_25_60 h1 h2)
theorem nj_25_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_60 (fun _ h1 h2 => treeBlockF_at nb_25_61 h1 h2)
theorem nj_25_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_61 (fun _ h1 h2 => treeBlockF_at nb_25_62 h1 h2)
theorem nj_25_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_62 (fun _ h1 h2 => treeBlockF_at nb_25_63 h1 h2)
theorem nj_25_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_63 (fun _ h1 h2 => treeBlockF_at nb_25_64 h1 h2)
theorem nj_25_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_64 (fun _ h1 h2 => treeBlockF_at nb_25_65 h1 h2)
theorem nj_25_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_65 (fun _ h1 h2 => treeBlockF_at nb_25_66 h1 h2)
theorem nj_25_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_66 (fun _ h1 h2 => treeBlockF_at nb_25_67 h1 h2)
theorem nj_25_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_67 (fun _ h1 h2 => treeBlockF_at nb_25_68 h1 h2)
theorem nj_25_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_68 (fun _ h1 h2 => treeBlockF_at nb_25_69 h1 h2)
theorem nj_25_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_69 (fun _ h1 h2 => treeBlockF_at nb_25_70 h1 h2)
theorem nj_25_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_70 (fun _ h1 h2 => treeBlockF_at nb_25_71 h1 h2)
theorem nj_25_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_71 (fun _ h1 h2 => treeBlockF_at nb_25_72 h1 h2)
theorem nj_25_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_72 (fun _ h1 h2 => treeBlockF_at nb_25_73 h1 h2)
theorem nj_25_74 : ∀ i, 0 ≤ i → i < 2380 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := block_join nj_25_73 (fun _ h1 h2 => treeBlockF_at nb_25_74 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 2380 → (dagCheckNodeV4 fullMask g_25 ep_25 bds_25 2380 (dagTraceF fullMask rootStock 10 f_25) cur_25) i = true := nj_25_74
theorem lb_25 : LowerBin fullMask rootStock g_25 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def wg : List Gate := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [11, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3936921768 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3936921768 * 2 ^ 32 + 3363866624)) (12 - 1) := by
  rw [show canon fullMask (3936921768 * 2 ^ 32 + 3363866624) = g_25 by decide]
  exact lb_25

end PEqualNP.Outside.L_meta_84081

theorem PEqualNP.Outside.L_meta_84081 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921768 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921768 * 2 ^ 32 + 3363866624) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_84081.table2_from_lowerBin (3936921768 * 2 ^ 32 + 3363866624) 12 PEqualNP.Outside.L_meta_84081.root_lb PEqualNP.Outside.L_meta_84081.wg 17 rfl PEqualNP.Outside.L_meta_84081.wfits PEqualNP.Outside.L_meta_84081.weval
