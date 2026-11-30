import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87799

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

def m_0 : Nat := 0xa0a00000a0a
def s_0 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_0 : Nat := 0x20000020a
def ep_0 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa0a00000a0a g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_3 : Nat := 0xa0a0a0a
def s_3 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_3 : Nat := 0x2020a
def ep_3 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_3 : ep_3 = edgePack 0xa0a0a0a g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xa0a0a0a0
def s_4 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_4 : Nat := 0x2020a0
def ep_4 : Nat := 0x20800000000000200080000000000000000000000000002020000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a0a0a0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f000
def s_5 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_5 : Nat := 0x10007000
def ep_5 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_5 : ep_5 = edgePack 0xf000f000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff000000000000
def s_6 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_6 : Nat := 0x17000000000000
def ep_6 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_6 : ep_6 = edgePack 0xff000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xa0a0a0a0a0a0a0a
def s_7 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_7 : Nat := 0x200020002020a
def ep_7 : Nat := 0x20800000000000002080002000200020008000000000000000000020002000202000000000000000000
theorem epk_7 : ep_7 = edgePack 0xa0a0a0a0a0a0a0a g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_7 : ∀ b ∈ bds_7, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xa0a0a0a0a0a0a0a0
def s_8 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_8 : Nat := 0x2020a0
def ep_8 : Nat := 0x2020a000000000000020800000000000200080000000000000000000000000002020000000000000000000
theorem epk_8 : ep_8 = edgePack 0xa0a0a0a0a0a0a0a0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_8 : ∀ b ∈ bds_8, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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

def m_10 : Nat := 0xf000f000f000f000
def s_10 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_10 : Nat := 0x1000100010007000
def ep_10 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x2000022aa
def ep_11 : Nat := 0x22a800000000000000000000000200000088000000020000000000000002000022000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccc0000cccc
def s_12 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_12 : Nat := 0x444000044cc
def ep_12 : Nat := 0x408800000000000000000000004000000088000004000000000000000000000000000000044400004400
theorem epk_12 : ep_12 = edgePack 0xcccc0000cccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f00000f0f
def s_13 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_13 : Nat := 0x5070000070f
def ep_13 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_14 : Nat := 0x1050000070f0
def ep_14 : Nat := 0x60a000000000000000000000004000000080000000000000000000001000000020000000105000004000
theorem epk_14 : ep_14 = edgePack 0xf0f00000f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x150000007700
def ep_15 : Nat := 0x620000000000000000000000000000000000000004000000000000001000000022000000150000004400
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff0000
def s_16 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_16 : Nat := 0x17000000370000
def ep_16 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_16 : ep_16 = edgePack 0xff000000ff0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f
def s_17 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_17 : Nat := 0x507070f
def ep_17 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f0
def s_18 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_18 : Nat := 0x103070f0
def ep_18 : Nat := 0x60c00000000000200080000000000000000000000000103020000000000010004000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f0 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00
def s_19 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_19 : Nat := 0x15007700
def ep_19 : Nat := 0x62000000000000000000000000000400000000000000100022000000000015004400
theorem epk_19 : ep_19 = edgePack 0xff00ff00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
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
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff00000000
def s_21 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_21 : Nat := 0x155700000000
def ep_21 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_21 : ep_21 = edgePack 0xffff00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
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

def m_22 : Nat := 0xffff000000000000
def s_22 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_22 : Nat := 0x1517000000000000
def ep_22 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_22 : ep_22 = edgePack 0xffff000000000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xaaaaaaaaaaaaaaaa
def s_23 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_23 : Nat := 0x20002002222aa
def ep_23 : Nat := 0x2022a800000000000022880002000200220088000200020000000000020002002222000000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_3, s_3, 4, g_3), (m_8, s_8, 5, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_11
  · exact lb_3
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991898164606052503b0e01 0x3e90793152022403ea069020a8385052808100daa1e4022507d0a927ca4b648e290cf18801f 8 255 3 7 10 1023 15 32767
def f_23 : Nat → Nat × Nat := unpackForestF 0x193cc97d50e28191e2810405aa24a0c8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 11 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23 : treeBlockF 0 11 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 11 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 11 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := fun _ h1 h2 => treeBlockF_at nb_23 h1 h2
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccccccccccc
def s_24 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_24 : Nat := 0x4040444040444cc
def ep_24 : Nat := 0x408800000040000040c80000004000000088040404000404000000000000000000000404044404044400
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_12
  · exact lb_1
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c911c6b8d950682e321416020b82854122411106b87a5c39281a540a240583c241a06080526010200c90044d2069cfa4f7525b091d4486984f44259811c8086382f18158809c1046001f 10 1023 4 15 10 1023 17 131071
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_24_1 (Nat.sub p 32)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccaa191732280647a8516042a120643089f2110225b75c6cb8d941aa804474878a48121a0443085e10aca9804271a4024d0211801f 5 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 33 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 33 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 33 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 33 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 33 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 33 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f
def s_25 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_25 : Nat := 0x50705070507070f
def ep_25 : Nat := 0x20800000000000002080002000200020008000000000000000000020002000202000504050405040400
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_17
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f0f0f0f0f0
def s_26 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_26 : Nat := 0x10101050103070f0
def ep_26 : Nat := 0x2060a000000040000060c00000004000200080000000000000000010101000103020001010105010004000
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_10
  · exact lb_14
  · exact lb_18
  · exact lb_4
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00bcabc0a0ea00a00a009849807ce64c4cc292033001 0xd25d6255395d695939556951485d585948555851b35d63555236395d7959395579517929485d58594855585148454825395c8150485c7050945a64565256394d69493945694139353925484d88494845884188293a556a4a3a463955694a6946793a7936481d581948155811595a49564945585a58564845883a8836682e382a382668226a4a3a46595a4956492d392a39263925585a5856684a6846783a7836382e482d381e381dc347a2474237314b3947693b3937792b3927584b4847203b4837882b4827481f381b38171013001f 12 4095 5 31 11 2047 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0x352e8b47b6ba291d62d395070a0b15952b0a37129620ec409801f 4 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 14 bds_26 (dagTraceF m_26 s_26 7 f_26) (cur_26 0) s_26 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 14 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 14 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 14 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff
def s_27 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_27 : Nat := 0x170057003700ff
def ep_27 : Nat := 0x2000a800000040000000c80000000000000000000600020004000000120002003200000014005400040000
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_6, s_6, 4, g_6)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_20
  · exact lb_6
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff00
def s_28 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_28 : Nat := 0x1500150015007700
def ep_28 : Nat := 0x620000000000000062000000000000000000040004000400000010001000100022001500150015004400
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_19, s_19, 5, g_19)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_15
  · exact lb_19
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff
def s_29 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_29 : Nat := 0x1557000077ff
def ep_29 : Nat := 0x62a800000000000000000000004200000088000004020000000000001002000022000000155400004400
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_12
  · exact lb_14
  · exact lb_13
  · exact lb_15
  · exact lb_11
  · exact lb_0
  · exact lb_1
  · exact lb_2
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41837003b3740e81b132264072c16801 0x5b5e5b4e6a5e3a5d3a5c3a557a523a35a15d49594155495131354c5e4c5d835d43556a5e3a5d3a5c3a558a52595e495d594e494949424941493a2136392a39263a5c505c4b5049505c5e645a44565c5233564b4e3a4d3a45495a215649395b4f93473a4f3a473a37594f494b71474943493b1137392b3927001f 11 2047 5 31 11 2047 16 65535
def f_29 : Nat → Nat × Nat := unpackForestF 0x145745a3c35d128e516942e145626ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 11 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 11 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x1517000015370000
def ep_30 : Nat := 0x20000000000000000000000002000000220000040600000404000010120000103200001514000015040000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_22, s_22, 5, g_22), (m_6, s_6, 4, g_6)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_22
  · exact lb_6
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x153777ff
def ep_31 : Nat := 0x62c80000000000220088000000000404000000000000103222000000000015044400
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3), (m_18, s_18, 5, g_18)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_19
  · exact lb_3
  · exact lb_18
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x3c7070f0f24414c6060a110c0a28343068c51102a1c3c204878ea81fc83b706e20cce16801f 8 255 3 7 10 1023 15 32767
def f_31 : Nat → Nat × Nat := unpackForestF 0x8fc47714c11b951146845431a109046601f 4 9
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 11 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 11 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 11 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 11 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1517155700000000
def ep_32 : Nat := 0x40000000000002004200000000040604020000000010121002000000001514155400000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_21
  · exact lb_20
  · exact lb_22
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 6 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x15171557153777ff
def ep_33 : Nat := 0x2062a800000040000062c80002004200220088040604020404000010121002103222001514155415044400
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 8, g_26), (m_29, s_29, 8, g_29), (m_23, s_23, 7, g_23), (m_24, s_24, 7, g_24), (m_31, s_31, 7, g_31), (m_32, s_32, 7, g_32), (m_27, s_27, 6, g_27), (m_28, s_28, 6, g_28), (m_25, s_25, 6, g_25), (m_30, s_30, 6, g_30), (m_7, s_7, 5, g_7), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_21, s_21, 6, g_21), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_13, s_13, 5, g_13), (m_22, s_22, 5, g_22), (m_8, s_8, 5, g_8), (m_1, s_1, 4, g_1), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_9, s_9, 5, g_9), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_18, s_18, 5, g_18), (m_2, s_2, 4, g_2), (m_14, s_14, 5, g_14), (m_6, s_6, 4, g_6)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_29
  · exact lb_23
  · exact lb_24
  · exact lb_31
  · exact lb_32
  · exact lb_27
  · exact lb_28
  · exact lb_25
  · exact lb_30
  · exact lb_7
  · exact lb_19
  · exact lb_20
  · exact lb_21
  · exact lb_16
  · exact lb_17
  · exact lb_10
  · exact lb_15
  · exact lb_3
  · exact lb_0
  · exact lb_13
  · exact lb_22
  · exact lb_8
  · exact lb_1
  · exact lb_11
  · exact lb_12
  · exact lb_9
  · exact lb_4
  · exact lb_5
  · exact lb_18
  · exact lb_2
  · exact lb_14
  · exact lb_6
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xae08ac83ab82a60ba600a2089f859f809a8a968896808d138c818c808b828b808b808b018a817e987e807e017395738073016a126a005d1a3ac5154b00a90001 0x2047c006b7c00d378006b7401f37000ba78006a74004930011358003b5000493000992000582001d454010368003b6001c358006b5400ba58006a5400995800493000585800485401a368006b64008b4800ba68006a64004930005868004864006b7c008b78006b74016b7000493000f368003b60003b5c017358006b54003b5000ba58006a54009958004930006b6c008b68006b64017b6000e358003b50008b48004930006b6d006b6500735a006b56006a66006a65003a5e00d25a014256003a52008a4a008a46005a3a005a3600e95a00482d005829004825005821006a54011454006b54008a44006c6c01256e01056200f45d00e45500a36a006b66006b5d006b5500d26a00c266006a56006a55008a4a008a46003a3e005a3a005a36003a3200586a00406600482d00582900482500582100585000a35a006b56008b4a006b46006a66006a6500ba5a009256006a3e00ba3d00e95a00693200493000586a00b86600683e00483d00782e00582900582200582100996000736a006b66003b5e003b5200ba6a006266006a56006a55006a3e00ba3d00e95a00693200792200586a00b86600683e005829005821004d6e005d6d004a6e004a69004a62006a61011a6000424a006a46008a3a006a3600496e00496900496200696100b95a00695600b94a00694600592e00592d00486200e84a00482200482000681202356f02156b01e56701b56301946f01846701645f015457006b6f006b6b01336a006b67006b66006b63006b5f003b5e006b5b00b35a006b57006b56006b53003b52006b4b008b4a006b47006b46006a6f006a6b00826a006a67006a66006a63006a5f006a5b00525a006a57006a56006a53006a4b006a47005a3f005a3e005a3d00e95a00693200493000692200486f00586b00586a00486700306600586300485f00585b00485700585300584b00484700483f00683e00483d00482f00682e00582b00582900582300582200582113756f13356b11356710f56310a46f10946710745f10645700cb6f10136b00cb670fc36300cb5f0f735b00cb570f23530ed34b00cb470eb2620e225a0e024a0d023200496f00596b00596a0049670ca16600596300495f0c815e00595b00495700595300595200594b00594a0049470c614600493f0c213e00593b00493700593300593200492d00586f00586b00586a00586708d06600586300585f00385e00585b00585a00585704205600585300385200584d00584b00584a00584704004600584502c04400583f02503e00583b00583a00583700203600583300583200482d98945f97d45b7fc4577f14537d435f7c93577b234f79a34779625f75925b6eb2576da2536c724f65f24b5d12475a124356523b55223753f15b53115351514b4fc1434ef13b49512b3bb1233a105f38105b33705732405331304f2d404b2b104729904328f03b23a03722702f1f702b1ba02713c02313901f00101300003f 16 65535 7 127 11 2047 24 16777215
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xad0356127cc4a168a291209f4c3e807d00e459c8038437080cb59940b202592c9184d7319c4308c6100ae515c0279013f02600289050002200208001 0x8b6c22d34ab4516168a8560f5b83d6d0f1643c512adb88b6d22db0ab6922d97e3622ad87d36022d348b45329b4ba6932994ba61121b4586912194586116168a8562b1a88c660f1788c5d231543c522ada8ab6622d588b550ed383b4d229270241328f4ba39328d4ba31161a8a866160e45831231b8ac620f1743c5a0f1588c550eda8ab660ed783b5d22d383b4d0e8f4ba39328d43a31161a8a866160e438311217058502adb4bb652ed68cb5622d288b462a998ba650e978ba5ae49583a522a9388a4a22918aa42161a8a866120f44835120b458291209458212eda8cb660ed78bb5d2ed543b522e9ab726632958ba55d89388a4a22918ba420e8f83a3d161a8b866120b4582912094582122db343602e1503b5d0ed683b562ed543a6acc9983a5e0e977224e0e9288a460e908ba3e0e8f4392a264a0586a2e198382d160a448250e084ca44121705850231b8ac62c11688c562ed348b4a22d188b452a9a8aa660e978ba5abc9583a5222938ba4d228f88a3d161a8a866160a458211317c4c5e171744b5f12d6c4b5712d4cab4b2ad1c4a5f1295c4a532a92c8a47228fcaa3b228dcaa331257c495b1255c49532a52ca947324fcb93b324dcb9332a4bc892b2249ca92312148ac5ffd16fc4572b14c8b5f2ad6c8b572ad4c8b4fecd2c8b47e8d0caa5fe096cca572a94cca4fd492cca47c490cca3f228ec8a37b88cc485f1616c585a1215ed0561614c484f1612c48471610c482f160ac48271608c7b6832d907a68329907b5832d503a5c1e960ca540e942947c1ede0cb74329f07a78329d07a70265c0487c161c274541ed60cb541e960ca5426560585812152b56fa95ae85679958d0c6f4319d0c5f4315c7b6f1edac7b6a1ed9ccb661ed8c7b5f1ed6c7b5a1ed5ccb561ed4c7b4b1ed1c7a6f1e9ac7a6a1e99cca661e98c7a5f0e9787a5b1e9687a57329587a530e9487a4b1e9287a47229185a3f168f85a3d121bc586b1219c58631217c585b1215c58531612c4847160ec5839120dc5833160c448271209643681ad9123580ed40ba681a9904930161a048640ed7223581ad503b502e9606a54265604930124c05a34 15 32767 6 63 11 2047 18 262143
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0184958480828482017e877c057b817b017983790179007802730a7281718271016d086a856707620a618161015f835b095a8159824e962e4126100a380014 0x5f06003d6e03d6d05c6905c6166459654516436e6336208b4d08b450ca6d0ca6560162099605e06e0586905862058610585a440560384e08b6c06a6c07a6004960099605c5685b56403c685a46408b5c058680486416d7c08d7808d7416d7008b5408b64099385646c08b5c0486c08b4405c500585007b6806b640cb545426c07a685326407a6003a5c52254099280584007a50049500995006b6c07b605026c4f26403a5c4e25405828048240cb6c07b6006a640ca540482407b680cb640cb5406a6c03a5c05a540992806b6c07b6005a6c05a6806a6405a600ca5403850058280482406b440495005c50099500585008c6406b6c07b604926c07a684826407a6003a5c4725403c6013b500986004d6e05d6d04c6e03c6904c6217c6113c6004b6e03b6904b6203b614535a4435605b4e05b4d08a4d08a450694d069450c93d0c935048628b56f8956b8856a8456776566705636d46f03c6b6a46a674675d46603c6305c5f05c5e05c5d5936f583675735f08b5d5535708b5503b4f17b470ca6f5126b0ca674d2630ca5f06a5d4c25b07a590ca5706a554b25307a5103a4f0ca4d4a24b0ca470ca4503a434623b0ca370486f0586b0586a0486743066058630385f0385e0385d0384f0384e0584b058490384303842058410583b048370482f0582b048270582308c6603c5e0ab6a0ab6608b5608b5505b4505b4408a4906a3d07a3906a3507a310586a0a866058390ad6f0ad6b0ad670ad6308c6f08c6b0ac6a08c6708c6608c6308c5f03c5e08c5b4145a08c5708c5608c5303c5208b6e08b6608b5e08b5605b4e0aa6f0aa6b0aa670aa630ca5f1ca5b0ca5717a5308a4f06a4d08a4b07a4908a4706a4508a4307a4108a3908a350486f0586b0586a048670a866058630485f0585b0485705853058390482f0582b048270582303d6d03d650ac6603c6503b5d08b5503b4d0ab4908b4503b4103a4d0ba490ca4503a410586a0a8660384d058490484503841 16 65535 7 127 11 2047 20 1048575
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0be0b64b60b60aa6a059c27357207017007007005ab5a052446644142124f2402210cb0c00c0082061060060003000 0x7d6c7e26c7d2600e9607b46c7a36c10b6006a6c0b9600b86c0fb6c1bb600ea6c0ba600486c0b960048608356e7356d8246e8146d8036e08b6d08b6c08b657f3627c26e06a6d06a6c07a6906a657926207a6107a6078162049607706e0486d7546c74674655747346c03c5c05c5472344712480ca4409948058480384408b6c06a6c07a60049606f57805d686e5646c464058680486409960099486c46603c656b45e03c5d08b5d08b5503a4d0ca450586a450660385e0384e0584903842038410383005d7805d746956803c6803c606837c099700487c058700384c038406216005860611606236c613605f06c 12 4095 5 31 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb202c41ad12b01a12e840a102744971a58195065017f55fc07e05f806858b7b2c04a04270480710404001000400082020007041c0040c004 0x995003c6008b6c07a600496003d609e57c03d7006b7c07b709d27c03a789c27403a709b26404970099280ab6c0ca6c0ba600486c05c640ab440ba480ca44941540584805d600c9349436005d6e9946d984699746596461954550ab6d0ab650ca6d0ba690ca650ba610ca55059590994a931460993a0a936048590583a0483603d6005d6e05d6d03c6903c619145d9045506a6d06a650ca5d0ca558f16e0996d099650996209959099510993a0a93605859058510583a1383605d6f05d6e05d6dc146fc046dbd46b03c69ba46776465b546303c61b345db045bae457a745512b6f08b6d12b6708b6512b5712b4f12b470ca6f06a6da626b07a690ca6706a65a526307a610ca5da425b0ca570ca550ca4f9f24b0ca479a24312a3b0ca3792162049608e14a1293a0585b05859058510484f0584b04847058430583b0583a04837138360482f0582b0482705823099608a5786e5648c46404864754648a67c836746657405c5803c500384c058406f56d695656e4668346505c5a05c5608b4d08b4506a4d07a4906a4507a410384d05849038450584183568745608747c8637c0ca7c85270049700487c7b2607e26c7a2600f96008b6c7d26c10a601b960 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8203e19f00f236f53781bc0da26c0b0ad840aea5702b053909c044522010c284140120010004f92130d1c490221100870834200d 0xbf57c03d706e474be46498170049487b46cb84600b96003e7cbc57c8246cb746012b7c0ca7cbb27004970971600487cb946cb82600b96003d78b7574ac5648147c05c6412b44b62480ca44961700994805848b456e03c6903c61b14550ca559114a0a93a058590583a0a83603d60b257c03d7005c7c03c786e47403c70b14640994803e7c05e7805e7403e70af46c03c6012b7c099700487c0587012b4403c6003d600586003d6e05d6903d6205d6103d60ad45e03c59ac45203c51ab36eaa36212b4d12b450ca6d0ca65a9162951529014a1293aa806e0586905862058610583a138360cb7c07b7006a740ca640b9700492807b780cb740cb6406a7c05a640b9700582806b7c07b7005a7c05a7806a7405a700ca640992806a5403a5806c6c0496005d60a357c03d7007b7806b740cb64a227c07a78a127407a70a0264049700582804824 13 8191 5 31 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x87c0c2e2216030b008540c142e0903040181c0bfa29fc02fe007e813a69d74beba005b042d6056212a39b42de1e268b27e4c99189b8be0c5f002c8606208221c01200001 0x494c03b5c03b50d426407a58de2540395c039500482404824d3144dc47c0cb7c07b70db27c07a70d22540497c05970da07c0587004824048241284412944d845407b580cb5407a58d7254059580495405858d60540482403a4007a60d306cd446ad246607c5e07c5d08b5d08b550ba6a0ca6603a5e03a4e07a4903a4207a410ba400596a0b9660b95e0495d0495c04955059520394e0494d04945039420593a0b9360792e059220585d058550584d058450583d058350582d0582a0682605825df56fdd56bd9567d55631cc6f1cc671cc5f1cc570bb6f07b6b0bb6a0bb670cb6607b630bb5f0cb5e07b5b0bb5707b530bb5207b4b0bb4709a6f07a6b09a6707a6309a5f07a5b09a5a09a57d125607a5307a4b09a4a09a470fa460496f0596b0596a049670b966059630495f0b95e0595b0495705953059520594b0594a049470b9460493f0793e0593b0493705933059320492f0492d0592b0592a049270992604925059230586f0586b05867058630585f0585b05857058530584d0584b05847058450583f0583d0583b0583a058370683605835058330482f0482d0582b0582a058270982604825048240582303d7003c7803c70099484505405848cf0440a83408a6c03e7c03e7003c600fb7c09970cd07c05870440440a83404d6e05d6d03c6903c6113b6d04b6504a690ea610496e0996d1796c04965049620993a0a9360b92e099220486e0586d0584d058450583d058350582a0e8260481d0481504d6f04d6e05d6d04c6f04c6b03c6904c6704c6303c61ce45bcc45704b6f13b6d04b6704b650fb570fb4f0fb4704a6f04a6b04a6904a6704a6311a610ba5b0ca570ca4f0ba4b0ca470ba430ba3b0ca3704962cb14a0f93a0b9220486f0486e0586d0585b0584f0584b0584a0584743046058430583d0583b0583a058370a836058352d0340582f0582b0582a0582703026058230481d03d6e03d6d03c6903c6103c5903c5112b6e08b6d13b6c08b6512b6207a6907a61129620394a0f93a0b9220586d058650585d058550384a038460583d058350481d03d6f03d6b03d6703d6303c6f03c6b03c6a03c67c946603c6303c5f03c5e03c5d0fb6f0fb6703b5f03b5703b4f03b4d03b4713b450ca6f0ba6b0ca670ba6303a5f03a5b03a5703a5303a4f03a4b11a4903a4703a4303a410ba3b0ca37129620395a0394a0f93a0b9220586f0586b05867058630385b0385a0385703856038530384703846058450583d0583b05837058350582f0582b05827058230481d13c6a04c6603c5e03c5213b6e13b5604b4e04a490ea410994d0494a049460494509935089340b92e099220586a138660585d058550484e0584d0481d048150ad6f13d6b13d670ad6304c6f04c6b13c6a04c6704c6604c6304c5f03c5e04c5b04c5704c5303c5213b6e13b5604b4e0aa6f0ba6b0ca670aa630ca5f0ba5b0ca570ba5304a4f04a4b04a4904a4704a4311a410a962c715a0494a0b9220586f0586b0586a0586713866058630585f0585b05857058530484f0484e0584d0582f0582b05827058230481d03a5c03a50099580fc7c0ca7c04a7009970c407c0587012d6fc556bc356712d630fc6f0fc670fc5f0fc570cb6f07b6b11b6a0cb670cb6607b630cb5f07b5b0cb5707b5307b4b0cb4704a6f04a6b04a6a04a670ca6604a6304a5f03a5e04a5b04a5704a5303a5204a4b04a4a04a470ca4604a3f05a3e04a3d0e9620e95a0e94a07932049220586f0586b05867058630585f0585b05857058530584d0584b05847058450583b0583a0583706836058330482704826058250481d03d7c05d68bf47882474ad464991700995005d6a05d66b246aaf466824566e45508b5d08b5506a5d07a5906a5507a51a32499e2410585905851b9454 17 131071 7 127 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3404f252544b2a009245c90062f32f5457a40bba31dd00de215f202f8017214b90056cba44e506386dab36c01aa18d4026a00334399608c40e5f85182f89654058c0005 0xbb6503a5efe25a4f25603a5208a4a08a4607a3e05a3a05a3605a320e95a0a94a079320b85e058520584a0a8460783e058320bc7503b6eff3660fb560bb4e0ea6a0aa5a07a420b96e059620595a0a9560794e05942059390593804935049340492d0386e0586a4d066038620585d0585a0a856058550a8540784e0584a0684605842058390583805835fd0340482d09a700597804974fb07c05878a107405870a0064370440783c0603408a440bb6a0cb660bb5d0bb55f926aa126603a5e05a5a06a5603a5208a4a08a4603a3e05a3a05a3603a320e95a079320b922049200586a0b8660783e058320482d0bc7a0cc7603c6e0bc6d0bc6503c620bb7afa3760cb660bb650bb5a0fb5603b4e03b4d0ea720ea6a0ea5a07a4207a3209a300597a0b9760396e039620595a0b9560794e059420493d0593a05939059380b9360493504934059310492d0587a9f0760386e0586a4a066038620585d0585a1c85605855350540784e0584d0784c0584a068460584505044058420783e0583d0783c0583a05839058380b83605835f80340583205831058300482d08b6c0fc7c09a700ba300497c059700b964f607c058789c074058709b0643304403b5d03b5a03b560bb55f426a9c26603a5e03a5a03a5603a5208a4a08a4607a3e05a3a05a3605a320e9620395a0e94a079320b9300492a0586a0b8660385e038520584a0b8460783e058320382e0382d0481d03c6d03c6a03c660bc6503b7af537603b6e03b6d03b5a0fb560bb4e03b4d0ea7203a6a0ea5a07a420ba4003a3a09a380597a0b9760396e039620595a0b9560794e059420393e0393d0393c05939049350393203931039300492d0587a9a0760386e0386a03866038620585d0585a1785605855310540784e0584a06846058420383e0383d0383c0383a05839058380383605835f30340383203831038300482d09a600496c05960f106c0586848064058600385c47054088440fc6e0fc560bb6a0cb660bb4512a6a12a6603a5eef25a4825603a520ca4505a3a0e95a079320b922049200586a0b8660783e058320782e0482d0fd7e0fd660bc7a0cc760bc550bb7a12b7603b6e0bb6af036603b620bb550aa720ea6a07a4207a3209a300597a0b9760b96e059620794e059420793e0493d0493c05939049350593205931059300492d0587a128760386e0586a460660386205855088540784e0584a06846058420783e0583d0783c0583a05839058380b83605835ee0340583205831058300482d08b5d08b550ab4d0ab4507a5907a510ca4d0ca451295e0495d0495c04955059520394e0494d04945039420593a0a9360e92e05922058650585d058550584d058450583d058350ac5f0ac570cb5f0eb5b0cb570eb530ab4b0ab47ec2560fa460ba3e0495f1295e0595b0495705953059520594b0594a049470a9460493f0e93e0593b04937059330593204925058650585f0585b05857058530584d0584b05847058450583f0583b0583705833048250482405968049649107405868ea0640382403824e847c0497c05970e707c058709006403824089341383408a4405968049641394405868e50640382416a7c09a70059780497403824e956f03d6be656703d63e446fe346703c5f17c570cb6f0eb6b0cb670eb6303b5f0eb5b0cb5703b530eb4b0cb4709a6f09a6b09a6709a6309a4b09a4a09a470fa4609a3f0ba3e09a3b09a3709a3309a320496f0596b0596a04967cb166059630395f0395e0595b0495703953039520594b0594a04947c71460493f0e93e0593b0493705933059320492f0492d0592b0592a049270992604925059230586f0586b0586a058678e066058630385f0385e0585d0585b058570585503853038520584d0584b05847058450583f0583b0583a058370e836058330482f0482d0382b0382a058270382604825038240582308c5e08c5d07a5907a510ca4d0ca450596a0f9660f95e0495d0495c04955059520394e039420e92e059220586a128660585d058350ad6f12d6b12d670ad630ab6f0eb6b0cb670ab630cb5f0eb5b0cb570eb5309a6f08a6b09a6708a6309a5f08a5b09a5a09a57e125608a5309a3f0ba3e08a3b09a3708a3309a320496f0596b0596a049670f966059630495f0f95e0595b0495705953059520493f0e93e0593b0493705933059320492f0492d0592b0592a0492709926049250586f0586b0586a0586712866058630585f0585b0585705853058450583f0583b05837058330482f0482d07b680cb64059680496404824 17 131071 7 127 11 2047 20 1048575
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x91024880240092000900047c0a3e011c858e4046e0a2b18f1c8720db60619732b7295b40ac2316100a98e4c511f8d4ea2459381ddd8ec046a183481148b815200a00000a 0x8fab646c9b2304c0049608e9b64689b0214c0049608d936468982306d810b608b0b002e1b00b0c11626006cb60179f0d2af8af47c055be478db2386c11927c8b9380125c22a2c07706c02c3000f9f807cfa03d6901eb0cc51f81f8fb2f47c07e3acb51c8258ba12c55065be82ede4196ea0bb71941390269c1cc4b412a4a6c9194985f8092fa0497c02cbc8125d40b2e40597102cb80165a9982cc0395e01ca90165282728cc313e02c990124b6460fc0587d9003e0161e80b0f2058788a03b0161d4ec0e80587202c388161c00b0da0586a570330161954e0c80385e02c2e80e1700b0b46705602c2a974150070a40584d02c2502a1180b08a3c0441401f0160e83c06c058320241680e96811494d823201caf00e5480b2940894607c9f0164c80925a0385e01c2d00e158070a40f84e02c2685a1300b0940884602c228221100b0842703e02c1d0740d80b0640482d01d2d02a9280f4640395e01ca90165281528c0793e02c990124b4070bc0385a01c2b00e1480b09a0584a05423016114150880783e02c1d02e0d80b0640482d01eb280f178078b403c5601e29022d342f69412b46045a2822d100d49a07a490352281e904072b40494a0549d358488070bc0385202c1d02a0d82505c058220240e80f9d407adc0fc558922a02ed66226b00cb55065aa00e9a8134b00aa4a6a91900e5b8072c40595902cac012554092a80594a054a304a4f80b2640492d01c3700e1a8070cc0386202c2c8161600b0ab1005402c268161281508c05845054220980f80b0741b03602c190120b4116d80fc7c04d380125f00b2e0139448703e0161e0b60e80587001c2e168150110890c45d01e2c96d154078a20fb5607da701a9740f4b206a5503d2883e8e5ca2940483509c1a00f5a61aaca0fc5e05db4832d941f692e425a0e5190165a40b2d004965024b203e5780b2a40494509ca203e4f80b2640492d02c348161a00b0cb0b06401c2f016168b20ac0385202c228221102107c0583a0c81b0160c80905a1bd7d01ebc83f5d407ae20fc56065be82ede4196ea0bb7107d390269c1c64b41ca32024be8165e80b2f205978044bb0125d4092e80597102cb503e5981f2bc0595207c9f0164c80925a0f87e02c3e85a1f00b0f40587902c3c0221d80b0ea0887402c390161c40b0e00586a0943300e1780b0b45805601c29016114110881083e02c1d0600d80b0640482d01eb504b598258d412c6601e2d03edb8076ac0fb460352681e9240d48a07a4102c3503e198070bc0385201c2700e13407cf412e7601ebd04b5d81f8fc03c6601e2b00ed74176b20cb5501da882a9c8074d403a5a04d2c0728c80b2f40f97601cb700e588072bc0395d01cae016564092aa0395201ca880e5401f27c05932024968161e8250ec0386e01c3500e198070c40385e01c2e80e170070b40585902c2c00e1580b0ab0805401c2900e144070a005845044220420f80b0741603602c190120b425cf40fe76096bd04b5d81f8ec03c6e01e2f032db4176d20cb6505db083ed24154e408a6a04d3405e968394640597a07cbb03e5b8092da0496c02cb48125940b2c40596102cb000e578072a40494509ca203e4f80b2640492d02c3d04a1d81f0dc0586d0bc360161a80b0d20586804433016194110c80586202c30816180070bc0585a0bc2b00e1480b08a088440841f0160e82a06c0583202416812560134d00496c02cb04141b00b0d05306402c3000e170a40a83904403c1e0240d0114880bb6d05db282ed68196ac05a6a0353300e97a064b45325601d290229281148c05a3a02d1b03a5680f2640b93002c3502e1980f07c0583203c170120b4178fa0bc7505e35033198178b40cc56065bb02edd4076dc0bb6a821b300ed88176b40fb560753503a9680f4840ba4005d1d0268e00b2f40b97605cb70165880b2b40b95603ca7012534232980494502ca101e4f80927a0493c02c9c8124d40b2640593102c980124b40b0f4a407601c370161a8a20cc0386202c2e816168150ac058551c02a01e1380b09a0784c02c2501a1180b08a0804402c2101e0f80b07a0783c02c1d0160e40b0700b83602c1ac080d00b0640583102c180120b4134c00496c02cb04001b00b0d04f06402c3000e1709c0a80a844 17 131071 7 127 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x91e7416f1c194c5b6549ca1d11001c6ca7360099830ba243c421d020d0306604239f108286c30360019830cc00600c271212820744038041b020a8605400280400280000 0x16456fb12b5d855aabcacf50566a62b1d251bc078d74646701e3181717c0b8bc05c5da19b7d08d9e826be08b5da01ab822d540769f3f3470653781e9ac194ce07a6301d2f80e974094b604a590652b80e9540f4a604a5101d2781e92c0f4920ca4701d2181e9040f4760ca3706cb583658c1b2b60995906ca98265441b2960394306c9d8324ac0f2460486f02c3581219c0b0c60385f01c2e81616c0b0b20485701c2a81614c0b0a20384f02c258161240908e0384302c208160ec0906e0482f02c1581209c0b0460481f02c0982b5bc15ad60ad67056b18231bc118d60ac6a04633823198118c608c5f01e2f02316c218b408c570462b02314c078a408b6e045ab016d38154de07a6b0553381e98c194be07a5b0652b81e94c0949604a4903d1c82a5ac152c60d95b06ca982252c112920894304ca08324ac0f2460486f02c3581219c0b0c60485f02c2d81215c0b0a60584b02c248160e40905e0582b0241381207c1b03c0581302c096e15bf68ad79c567ccab1e511bf268cf9145fc822b832dbc0f6d60cb6703db1832d7c0f6b60cb5703da981ed2c1968e0da6b06d3183696c1b4a60da4b0651d81e8cc092de0596b024b381658c092be0595b024ab81654c0b296049470249f8124f40b2760593a0249be184d80926a0492f06c9701648c0b2440586f02c358161a80b0cf6606602c3181617c070bc0585b02c2d01615e7c0ac0585301c2901612c0b094058479e8230120fc0907c0483d02c178360b80b0460582202c0f8160780b03a03e7d01f3a84b5d807aea03c6d07e3280f1741f8aa03b5d05dac832d54076a20497a06cbb00e5b8072d40396601cb100e578072ba0395c01cad012564092b003956024aa836550072a40395101ca80125281528c0d93e0249d0364d8092640492d06c3d0121d8070dc0386201c2f00e174070b8048590242a80e148070a20385006c250121180907c0d8320241080f9f807cfa03d6901eb084b1f81f8fa0fc7c07e3a86f1c81f8ba0fc55065be82ede4196ea0bb7106cbf0125f41b2f80497a024bc8125e01b2ec0497506cba0125c8092e204970024b5036598072bc0495a06cab00e548092940a94606c9f0124e81b26c04932024968121f8090fa0487c0243c8121d41b0e40487102c380361a8090cc0385e01c290361280908c0483e06c1901208425adf3b56b9d2b384b58c1f8de0fc6707e2f83f15c1d6de0bb6b075b382ed8c1d6be0bb5b075ab82ed4c176960eb47024b78125ac092d40496706cb301258c092be0395e024ad812568092ae0d956024a980e548092960494a024a38365180927e0d93e0249d8124e80926e0d936024998124c80925a0486f024358361a8090ce048660243181217c090bc0485b0242b81214c1b0a40484b06c2501211c0908c0483f0241f0120ec0906e0483306c190120840b8ba03c593722a80f144116ba08b550352e81e9640d4aa07a51750a502a4e80b0740a83601ebccd55941f8ca0bb69065b2ba496815494df23202cb48165a0092ca0496401caf00e5480b2940a9460949f0164c80925a058755983a0161a40b0d0058659c03200e1780b0b46d05601c290161340b0940a84602c2282a1105607c0583a1181b0160c80905a08b6c07e3e0269c0092f8059709b03e0161e0dc0e8058705883200e170d80a80a84401eb680f5940b8d46e46601e2d00f1581169a08b450352681e9240d48a07a4102c3533c198070bc0385201c2700e13407cfa03e759aabb00f5d4078da12c6501e2e83f154076ba0bb59065aa80ed44074d403a5a04d2c04a929ba4640597a670bb00e5b8072c40395e01cae80e5700b2b20495501ca900e544072a00594a09ca33144f80b2640492d02c3d2c01d8070dc0386d01c3600e1a8070cc058653503200e188070bc0385d01c2e00e1680b0b20585801c2b016156680a80385201c2880e1400b09a0584a054230161147e0882a03e02c1d0840d80b0640482d02eb04b05801f0d8058609593803e5f00b2e12507c02c3c4781d00b0e00a86c990322ac150070986404407ca9022178114c4e824a6e1190225b80b2c40595a07cab00e538072840f93e02c990124b4110dc0586d044360161a81f0cc05865980320161880b0b41285601c27016128d008c038421481f0160e84006c0583202416822db00b6c12a1600dc360161801f8f9292700dcbe0165c2480f8058788e03a0161c1540c80385c3182a4b8112580c86204402412184152540880482495a3e4a51c24e2f80597002c3c4541d1520c8600540241217c1100902805e7c07dbe06edc24e2e0058783b83a2a0150bc08805d60045b60179f007ad803c60929be490dc0156d808b6c01eb680f594078d203c61911b7022db4116d808b65909b101a9b40f4d206a6503d30b9c529b42440486502c2d3341598805c05822 17 131071 7 127 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xba9ba0ba0ba0b24a85a239669609609608a68a08434dc4c04a14a03e63e03643033003002082001841230a4081042002 0x2baad14e560b023e57cdf0194f804a700acb80121f00b0e00fa6006cb65585800b0c008b6c085300365b2aa2c005860026b603a5800b0c00fb6c085b00365b2a82c00486c02c30558db2aa6c00ea6caa1305481b00b0c005d6c024b0548182baadd4d56dae23756d1b6b46dc08b6d045b6022d96b26c55826e035368129a40d4cb57262025308129801b2dc09969a98b1026584132c15106e024368161a4090ca0586202c308161829e8d94e674a6a3601e920074880584801c22022db0094c00996002c3052d5e00bad14a56402ebc0175d290ad14737c0653e01e9c0090f805870045b6012980132c005860a2ab4511590116b816d7c046bc0235d02dae008b6408636022d700bad008b5c 12 4095 5 31 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd01b8074c4e980c7198e03180df87bf01682ed005981b2035a16b405601ab0354063cdc7808d051a01f08b11a189430005418a01120400480000000 0x17e46c01ebc5f55d2e6ac95b47c02e3204ad100f4901594802c245ed5b8078d203c61bc22a81e9640b0b20482d02c1504a0980904a0d81e02c0900f582f2af803d7002e3e00f1e2948e803c70bc23200f9f00bcf005e7401f385d91b0078c012b7c0653e01e9c0090f805870095a200f18007ac17026c0853006e1b00b0c170260085b006e98007adc05d6901eb101758407ac17445e01e2cdcd148078a37236eb89b104ad342568b6f26e03d34db89880f4c36d06e02c348161880b0c20482d02c155a80980904a0d81e02c095ac982d204005c5e02e2e84ad36d268a0495a024ac812558092a20794a034a481e5200928c069410349f01e4c81d09a0e84502eb70175b4258bb6a45502534812984094b204a51024b50125a4092cc0496103cad01a5640f2b004956034a881a5380f2840492e02c968120b8090520482206c10da00800bade05d6e02eb6e151bf088db8146b01e34dfd19ea08cb7c46301e30de9176ee8b775457b622a84adbc116da12b67045b284ad5c2569e12b47025358129a4194ce07a630253081e96c0f4b20ca5703d2883293c0f4960ca4703d2181e8ec1946e0d96b04cb483658c132c20d95b06ca583650c1b2760c92b03c918161ac0b0d20486702c318161840b0b6058590242b8161440909e0584b0242381610c0b07604837024178120b40b0560582a02413d9c0980904a058230240f8360780b02605812b1abc529592ca8c94f464b1b3e5759d296adb48565a52335751940b8b405c56045a6822d140749a07a4901d2281e904132920994101c268161240708a05841 15 32767 7 127 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9443488360480f8147749b7291b900d78a6bc03403d8040a7b15007a1accda666b04354099a20cb046384249a924009102342908a303a140f1c07010380014100a00000a 0x684db3406c00ea6ccf9305481b00b0c005e7ca42be5d91f0156f9a536cd19b00129c2b04d9a2260cf0b80161c2a20d80586001f3f00f9f407ad203d61d9a3f03f1f7648f80fc75d8a3904b174258abae37e035be832df00f6f206b75d61b901edc40f6e00da7906d38ea85f8092fa0497c02cbc8125d40b2e40597102cb80124f40b2758d1360249a8364b80b245a707e02c3ee981f00b0f40587902c3c6741d80b0eb5007402c390161c40b0e00586d02c355d41980b0cb6c06401c2f01616a8c0ac0385202c2502a1180907c0483d06c170160880b03c0581d0249e8164e81f26c0493506c97016488070bc0385a01c2b00e1481f09c0584a044230161080907c0483d06c170160880b03c0581d01eb280f178078b403c5601e29022d341168a04a4a02524826524132820584a02c248120b40b05412826024128360780b02403e7501eb703f157368a807b5903dac01ad54196a80da590ad2c0165640b2b004955024aa0124f40b274129360249a8364b80b2440386e01c3500e198070c40585902c2c016157340a80584a054230120f80907a0d82e02c110160780b03a0fc7c035be01edc0092f805970cc03e0161e2880e80587004422659174078b34445501e288129640f4720995904ca88161640905a0582a07c130120941b03c0581201eb4e5d5941f8bc07b69035b281ed241b4d205969024b28125140927a0593a07c9b0124d41b25c0592202c348161a00b0cb9506401c2f01616a860ac0385202c228221100907c0483d06c170160880b03c0581d0debe80f5e41faea03d7107e2b03edf80d6fa0cb7c03dbc81add41f6e407b7103db80369e41b4e20497d02cbc8125d40b2e20493d02c9d03e4d80926a0d92e02c9103e1f80b0fa1687c02c3d0161e40b0f00887602c3a8221d00b0e40587102c380161a8250cc0385e02c2d508158070a40483e0241e8360b80b0440581e02c0e84b1a8258cc03c5a07db700ed580749a04a4901d2280e904132920994101c268161240708a0384101f3d04b9d807af412d7607e3f00f198078ac03b5d01dad01ed640f6b003b56035aa832d50076a20da5901d2880e5740b2b20495501ca88124f40b2740f9360249a8364b80b2440587a0943b00e1b8070d40386601c3100e178070ba0385c01c2d0161640b0b00385602c2ae48150070a40385101c280120f80907a0d82e02c110160780b03a12e7a07f3b04b5e825aec0fc7601e3700f1780d6da07b69035b281ed840f6920da6906d308125b40b2d20496502cb08125140927a0593a07c9b0124d41b25c0592202c3d04a1d81f0dc0586d0bc360161a80b0d20586804433016194110c80586202c30816180070bc0585a9f82b00e1480b08a088440241f0120f41b05c0582202c0f016074074b803a50c60986240f2d60c80fc7c025be638dc00d4f807a70c58985a81931007803a4c01d2003edb00d4d807a60b482a04b17f188b78b4570962983ed7c1f6ae0fb4f07da381a97c0d4b607a5a0352b81a9580d4a606a4f0352701a92c0d48e06a4303d2101a8ec0d46e0e95f04cad83a55c132a60e94f04ca583a51c132860993b0749b8164ac0b24e0592302c2f81616c0b0b405857b402b01614c0b09e0584b02c2381610c0b07605837024178120b80905a0581f02c0b81604c1f6d812c5fc4a2de2115c258a60fb5f07dab83ed3c1f68e0ba5f05d2d82e95c174a60ba4f05d2582e91c174860ba3b05d1b81a57c0d2b606957034a981a53c0d29606947034a181a4ec0d26e0492f0249581249c092460d85b06c2983612c1b0860d83b05c1582e08c0d03606813096b7e3d5af1aace12d6307e3783f19c1f8be0fc57025b7812dac096ce04b63025af812d6c096ae04b53025a5812d1c0d4de06a6b03d3501a99c0d4cc06a630352f81a9780d4b606a570352981e9480d49606a470251f8128f80b47a0d96b06cb183656c1b2a60d94b0249f0124ec0927204933024990364c7142600692b034918161bc0b0d60586a02c33d9c1980b0c60585f02c2d81615c0b0a60584b02c238120fc0907c0583dc381e0120bc0905c0482d02c0f81604c07af805d68c1a3c5711d2e88c805d6a02eb35e51aaec8cd5c456a522a822d74116aa07a5903d28826564132a20585902c28df915306af803d70a523a60919007cf98057cae2365f5180256f80ca7c025380565c0090f805870 17 131071 7 127 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcb6d196baae994371cf699059a05980548a4b9232b22e0923161e0a1e001d8119881901148914801088108010800e8405920384038001840003000000000000 0x4b17fa48b7d04570962983ed7c1f6ae0fb4f07da381a97c174b7cf25a0352bf38958174a606a4f05d2581a91c174860ba3b0351b84a57c132b7cc15704ca9f2053c13297bf14704ca18264ec1f26e0592b0349382648c090be0485bde02d01215c090ac048530242781212c0908e048430241d8120dc0905e0482e0241581209c090478a0220240f81205c090260fc5d07e2a84ada8196cc06b5d035aa812958094aa08a4a045230168e80b46c0992904c90812198090ca0585d02c2a8161340b08a0582d02c1284b16c258ae0fb5707da783ed1c174b612a5a0352b8329580d49e0ba4b0352382e90c1747606a3704cad84a55c2b29e0994b0aca382650c132760f93702c9581649c0b246048570242b0121540b09e0584b02c2381610c0b07a0583b02c1b8160d40b05e0782e02c1581609c0b0460582202c0f81605c0b02612d6b096b383f19c1f8be0fc57025b5812d9c096be04b5bde9ad012d5c096ac04b53025a582ad280968e04b4605d3584a9a80d4ce0ca660352f82e96c0d4ae0ba5305d2581a91c0947e04a3e02d1e8365ac1b2b60d95306ca58124f80927604939024998124c81b263bc1300349582e48c090ce048660243281617c0b0b60585702c298161340b0960584702c228120fc0907c0583d02c1781e0b80b0560582902c1381608c0b0440582102c0f81604c25adff556bf8ab384b58c1f8de0fc6707e2f83f15c096de04b6bf81b5012d9c096cc04b63025af80ed78096b7e835a025ab812d58096a603b52025a5f9cd280968e04b460353782e9afca4d406a67f193302e98c0d4be0ba5b0352b82e94c1749606a470251f8128f80b47a0e96b074b183a56c1d2a60e94b0249f0124ec0927204933024997504c77c2600692b05c918121bc090d7bb06a02433812198090c60485f0242d81215c090a60484b024238120fc0907c0483d024178120b8090560482902411e18088090420481f02409817174078b34a45501e28822d74116aa04a5904cac8265440b0b20482d02c1504a0980904a0d81e02c0900f5e76caca0fc6503db481ad941b4d205969024b28124f40b274129360249a8364b80b24405875bd03a0161a40b0d005865dc83200e1780b0b54905601c290161281508c0483e0241e8360b80b0440581e02c0e83f1f00d6f807b70024be0165c36e0f805878a503a0161c2f00c803d6d01eb28171aa948cc03c5a01e2b022d341168a03a4d0252480e914074820994904ca080e1340b0920384501c2080f9f407cebb657601eba80f1b4258ca03c5d07e2a80ed740f6b206b5501da8836964074a20395d02cac812554072a20493d02c9d63c4d80926a0d92e02c910161eaee0ec0386e01c3500e198070c40385e01c2e80e170070b40585902c2c00e1580b0abb505401c2900e144070a00584a054230120f80907a0d82e02c110160780b03bb037cd69b803e5f00b2e1a907c02c3c6941d00b0e1720540249e8164e81f26c0493506c97016488110dc0586a07c330161880b0b41285601c2701612a8e08c038420241f0120f41b05c0582202c0f0160741f8f9af37c085b806e5f00b2e1a807c02c3c68c1d00b0e171064b802a01f9f3606f9af370d58be0165c00b0f158074b782a0120d35a8f810c70035be02e5f00b2e005878d103a5b81900906805e7c07dbe06edc3564f80ba7002c3c5441d2da0a805e7c01eb66a4df3506e003d6d01eb280f1a4078c208b6d045b281a9b4094d206a65025308265a4132c20486d02c348121940b0c20d81e02c090435b0094c1a116002c30690db0094c1a016002c300329b33e2c005860 16 65535 7 127 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb395b380ac8eac80aa84aa80aa80aa80a9829e967c457b026d1c6d005d9f47ac302f300024182400240024001818160414831480148014801303120211810023 0x35b301ad94134d409a5a04d290269281347407a3204cad758558112940894604c9d0124b41b0d4048660241f01e0c80905a048210240e8275b813adbdd46d01e34f69194078c208b6d045b281a9b4092c40496004ca50264e8090da08b6c03536012580090d9d725c024a876d5abb4acdd946aec233027178138ba08b5d045aaf589a81d4cc0ea5e0352e8265a8092a40495001ca101a4a81b0d4048660242f0121740902212d6ff0ab5f7d59c25ac60fc6f07e3383f17c1f8ae06b6f05db5f78da80d6ce0eb6605db181ad7c176b606b5705da982ed2c0d68e09a6a04d31026968134a409a4a0351d0268c8132de0996b04cb502659fb82cc0996304caf80e578132b60995a04cabf54558132a60395204ca58225281328e0894602c9d8164e80925a0486f024358361a8090ce048660243181217c090b6048570242981212c0908e0483f0241f0120ec090660d832024168120840903e0481d0352601213007ada03d650963300f194076ba0fb5501da683ed14254d412a6601d2681e9240d48a03a4101caef145540729a09949e98a280e504250d40486601c268121240908a038410241763008807adc03d6d01e2c80f144256dc0fb6d07db603ed94376c40fb4d07da281a9b40f4d206a6503d3084a968254add116d04cb4f18594132c3cb14de20a28121b4090d2048650243084a168090ac0482ec581104b16c258ae0fb5707da783ed1c0d4ae06a560352a82e93c0f4960ba4703d2181e8ec1746e0995b094abf2453c13297c214704ca18264ec1f26e0992b05c9381e48c090b61285a0242b8121580909e0484b0242381210c0907604837024178120b809056048270241181e0880903e048170240981b17c0d8bc0bc5d035af81ad6c0d6ae06b53095a584ad1c0d4be06a5e0352b81a9481f48e0fa3f07d1b81a57c0b2b606957034a982652c1d28e0e93f04c9d83a4dc132660992b0749381217c090bc0485b0242b81214c0d0a40484b0642501211c0908c0483f0241d8120dc090660482b0241381207c0902e0481304eb70275b79a8da03c69e323280f1841f6da0fb650353681a994254b40ea5604cac82654413295c014604c9d03e4d8090da048650942d0121580905c0e82201eb572d598078d5ca46601e2f00f1740769a0fb45e493503a9980749a06a4501cad026564072ac0395101ca30265142b0d40486601c268121140905c0e8220352601e900090980584007db601a9b0090d9c325c03d280121700d4b80485c0963071d5ab8cacdc546ae2233027178138ba0fb5d07daaf089a81d4cc0ea5e0352e81a9700d4abc125204cb5700598072bc0395d01ca7026524072840994102c9501a4982b0d4048660242f012174090b8048550ac290120b81d04404811 16 65535 7 127 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd882ec4036201ae06c3286042ac6793e4a998b45ede290d1303830d3a4e99084c60462022e6556f08b7805bc02b25903ac62be2c4a0e1045a2c09c704808142009020009 0x1ff5780175a00bd640161a0048640175e005d747f55a1fc37c01a9f00ba7002f5bc0bd6b8015a80bd6702f5980bd637f91bc03c6b7ed19c03c6301717c05c5e0171741cb6f072d9c0bb5f022d740bb57022d5403b4f072d1c06a6f02e9ac06a6702e98c06a5f0129740ba5b00e96404a5701295403a5300e94403a4f01a9340ba4b01a91c06a4500e90c0ba3b01a8dc0d96b03658c0b95b0265640b9530265440d94b00e50c0d93b01a4ac0b9230121bc0586b0161a80486702e1980586300e17c0385d01616c0585901215c0385501614c0585100e13c0584b0161240484700e10c058410160ec048370120bc0582b01209c0582301207c0581302ada80ab66022d5808b5501a8d4099390264c40586a02a1980583902b5bc0ad6b02b59c0ad630231bc08c6b02b1a808c6702319808c6302317c03c5e02316df945a02315c08c5602314c03c52022db808b56016d3806a6f02a9ac06a6702a98c06a5f02e96c06a5702e94c04a4701291406a3502a5ac0a96303656c0d95302252c0894902250c0994101a4ac0b9230121bc0586b0161a80486702a1980586301217c0585b01215c0585301612c058490160e40482f01209c0582301207c058138995be2456b85159e125638411be0f46783917e0d45701adbc0bb6b01ad9c0bb6301ad7c0bb5b01ad5c0bb5302ed2c06b470369ac0da6303696c0da5303692c06a3b02e8cc0496f0165ac0596a01259e0a16601658c0495f01656c0495701654c0594b01251c0493f81c4f80493d0124dc049350164cc059320124bc059230161bc0586b0161a8058678041980586301617c0385e01616c0585a01615dfa05601614c0385201612c0584a01611df80460120dc048360120d40582f0360b8058230160880581f0160780581d00f1740fc5504ada812b6604a9a804a6600e96803a5602292808a4600e8f805a3a00e8d803a320264a40992104a1a8048660120b40382900e0940382100f9f403e7504b5d803d7500f1b40fc6500f1740fc5504ade804b7600edb803b6a00ed9803b6200ed7803b5d00ed7003b5a012d65f635800ed5804b55012d5003b5200ed4403b5002ad2804b4604a9e812a7600e97407a5901a95403a510128f805a3d03a564039510124f8049390124c9e11317484c01287a0121d80385d0121640485500e1440483e0120f40482e0120a58f02201208412c7c06f1c004a747a899012a5402a91012c7c06f1c004a7c03f1740fc5504ada812b6600e9a803a6600e97803a5202292808a4601e8f805a3a0168d807a320264a40992104a1a8048660120f8048396380c8048310120b4048290120940482100f9f803e7d00f5a403d6104b1f80fc7d03f1f00fc7506f1c80fc5d03f15404b7e012df404b7c7d0de804b797b4de004b76012dd404b747ccdc804b717c8dc012b6a012d9803b5e7bcd6804b5600ed480ab4a012d1806a7d01e9e406a7501e9c412a6a04a99804a3e0168f40e97903a5c40493e0124e40493277c4c5d01300121f4048790121d40487104a1a8048660120f80483d0120b8048296340880482104b5ac12d6703f19c0fc5f03f15c06b6d02edac06b6701ad9406b5f02ed6c06b5702ed4c0bb4b01ad1c04a6701299804a6504a97c03a5e04a96ded25a04a95c12a5604a94c03a5203e92c08a4a03e91c08a460168ec05a3a01a8dc05a3602e8cc0e96b03a56c0e95303a52c0693b02e4cc0e92b0264a40e9230264840486d0121ac048670121940485f01216c0485701214c0484b01211c0483f0120ec048370120cc0482f0120b4048270120940482301207c0481303f1f004a780129d1ea26404adf1eb37404a9900fa5403f1740fc5504a999eb26504a95812a5506e93408a4a02291812a4502291007a3e0168e805a3601e8c8099290264840482d0120a40482501208404d7c04b5b1eb26804a981eb56e04b5b404c6e0131b404c6c01319412c5d7a915408b6d022d940fb4d03ed1406a6d00e9a406a6500e984099690265840486d00e1a40486500e18412d6f04b5b803d6b7bd59c03d6304b5880fc6f03f19c03c5f03f1740fc5703f15406b6f02edade636a01ad9de436602ed8c03b5f01ad740bb5b01ad5c06b5500ed4c0bb4b01ad1c12a6f7b89aded26a7b099de926604a98c04a5701295804a5503e92c08a4a03e91c08a4600e8fc03a3e0168ec05a3a01a8dc05a3602e8cc03a3203a5ac0e96303a56c0395303a52c0693b02e4cc0e92b0264a40e9230264840486f0121adbd06a01219c0486601218c0385f0121740485b01215c0485500e14c0484b01211c0483f0120ec048370120cc0482f0120b40382b00e0a4048270120940482300e0840481f01204c0ad6f02b5ac0ad6702b58c08c6e02315806b6f02adac0ab6a01ad9c0ab6602ad8c06b5f02ed6c06b5702ed4c06b450229bc08a6b0229a808a6702a99808a6302297c03a5e02296c08a5a02295c1ba5602294c03a5201291405a3b0168e80a96b02a58c0e95b03a54c0693b02e4cc0892b0264a4089230224840486f0121ac0a86a01219c0486601218c0485f01216c0485701214c048450120fc0483b0120cc0482f0120b40481f01204c0fc5d03f15404b56012d5408b4a022d1806a6601a9940ba5d02e9540ba3d02e8d4099390264c41286a0121980485d0121540483d0120d412d6b04b59c0fc6703f17c0fc57012dac04b67012d7c04b5b798d6804b57012d5804b53012d2c0ab4a012d1c04b4601a99c06a6601a9940ba5f01e96c0ba5701e94c07a4b02e91c04a3f0128f80ba3d03a5ac0e95b03a54c0e94b0124f80493b0124e4049330124c9de13173c4c00b92b01e48c0486b04a1a8048670121980485f01216c0485701214c0484b01211c0483f0120f80483d0120bc0482e0120ac0482901209c0482301e0880482101207c0481301b5b80bd6d01b1b806c6201adb806b6203ed340fb4501a9b806a6201291804a450228e808a360264a40992103216804856012134048450120b40482501b5bc06d6e02f5b406c6f01b1ac06c6701b18c12c5b04b15c06b6f01adb806b6701ad880fb5703ed3c0fb470129ac04a6901299c04a6301298404a5b01296404a5701294404a4f01292de424a01291c04a4601290c04a3b02a8e804a370128d80696b01a58c0e95b03a52c0e94303a4ec0492e0124ac0492901248c0492203a485ce1200121bc0486e0121ac0486901219c0486301a1880486101216c0c85a01215c0485601213c0484b01211c048430120ec048370120bc0482e0120b40481f01204c0394002696003a5000e5b1d916400e57009958788550039500125a00fc7c0269e009a707805f0099787685d00997000e571d8154 17 131071 7 127 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f4347a02380b1c008d41c6a02330519808c80c5225f072ef126f11368219440b1b14c199faccfb047b052e9e17204b5083b3f19880cc00600c2f8115848251000240000 0x7e7c880df21f3700161e2160740121921d47c0431c006b7c0161e00b8740179f21b37c072dc21956c0129b21756c0179f1fd57c80d1f00ab7c860db01cb600129f21626c02e98003e7e00f9f403d6900f5862347e03f1f62247c03f1d62147204b17412c55878df806b7d01adf007b7901add61c37201edc40bb700369e40da710125f4059790125d4059710165aa0b1668204f80493d0124d4059328681f80587d02e1f00587a0161e4058788541d80587502e1d0058720161c4058700161aa0206600e1780585a7ec158038520161280a8460120d8048350360b8058220160780581d03e4f80493d0124d40593200e1780385a00e1580385203e1380584a022118058420120d8048350360b8058220160780581d00f9d403d6e03f1561345401ed640bb5801ad5406b540369640ea58016564059580125540495404a4f80493d0124d40593200e1b80386a00e19803862016164058580161540b8540161280a8460120d8048350360b8058220160780581d03f1f006b7c01edc00b87c0161e00b8740161c00884400f5a61156503f17807b6901ad940bb490369a4059690165a0049650125900494503e4f80493d0124d4059320161a4058680161940b86400e1780585a07215803852016114088440120d8048350360b8058220160780581d06f5f403d7903f5d403d7103f1580fb7e01adf406b7c01ede406b7503edc807b7102edc00da790369c40497d0165e4049750165c40596a03e5980f93e0124f4049350164c80f87e0161f40b87c0161e8058790161e0088760161d4088740161c8058710161c00586a04a1980385e0161681c85600e148048360120d40d82e0160880581e01607403e7a04b9d803d7a04b5d80fc7e00f19803c5600ed7403b5a01ed640bb5800ed5806b5501ad5003b5103696403a510165e80f97600e574059590125540395103e4f80493d0124d4059320161e81287600e1b80386a00e1980386200e1780385d00e1700385a0161640585800e1580585502e1500385200e144038500120d8048350360b8058220160780581d04b9e80fe7604b5e812d7603f1d803c6e00f17806b6d01eda406b6501ed840bb490369a40da610165e80f9760125b405969012594059610125140f93e0124f4049350164c80587a04a1d80f86e0161b40b86c0161a8058690161a00886601619408864016188058610161800385e0161681c85600e14805845022110048360120d40d82e0160880581e0160740584802e1100fb7c01a9f00ba7002e1f0058700135bc04d6e0175b404c6f0131ac04c6701318e0c45b82d15c04b6f012d9c0fb5703ed3c0fb470129bc04a6b0129a404a6701298c07a6102e96c06a5701a93c0ba4b01a91c0ba4302e8ec06a370125b80496b01258c0496203656c0d94b03650c0d93b01a4ac0b9230121bc0486e0161b40585b01615c0584f01612c0584a01611c0b84601610c0583b0160e80583702a0d8048270120980482501607c0b81e01604c058126240900fc7c02e1f00587062009012d6f8255ae0856704b58c0fc6f03f19c0fc5f03f15c06b6f01adac06b6701ad8c06b5f01ad6c06b5701ad4c06b4b01ad1c04a6f0129ac04a6a01299c0ca6601298c04a5f01296c04a5701294c04a4b01291c04a3f0168f804a3d0365ac0d96303656c0d95303652c0693b01a4cc0492b01248c0586f0161ac0586701618c0585f01616c0585701614c0584b01611c048370120d80483501209c048260160958702401607c0b81e01604c058120175a805d668151aa0346602f1580bc55022d7408b5501a97406a5502e9240ba4102656409951016164058518155f003d700171f003c7802f1d003c7002e98003e7c0179e005e7400f9c20346c00f18012b7c01a9f00ba700175bc05d6e0175b40bc6f8191b40bc6b00f1a40bc6702f1940bc6300f1860445b80915c0bb6f022db40bb67022d9412b5704ad3c12b4701a9bc04a6d02e9ac04a6701299406a5d02e96c06a5701a95406a4f02e92c06a4702e90c0ba3b01a8dc0b96b0265a40b9630265840d95b03652c0d9430364ec0692b02e48c0586b0161a40486701618c0586101616c0585901215c0585101213c0584b01211c058430160ec048370120bc0482d0160ac048270120940582301207c058137fd5b5fd56502f1980bc6501716805c56022d3408b4501a93403a4901a91403a410265240994100e1340584900e11405841 17 131071 7 127 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xfac3f70cfab1bbc33cda1604d2ff077b09bc42d6cee74851b3e8354b8925b224d9006b0333c394ea0893c4342a0a20c87a3e4c178f0ae1c25640f86024b0041c01020001 0x1ed2006b440225501194c01a5201194401a50013d7a0135d803d6e8f95a804d6600f58813c7e04f19804c5e02ede80cb76032db80bb62012d7806b5d01ad7004b59012d5404b5201ed4411b500569a80ba320325e81397600e5b80c96a07a598039620125780c95d0465700495a01256404958012558049550125500495201a544069500325140894402e4b40c87a0121d8048490120740481901205404811012d5804b5501a8f406a350264e40993101219804865016174058550161140583d0160d40ad6b02b59c04c6701317c04c5b8f116804c5701315804c5302ad5804b4e02a9ac0aa6703297c0ba5b03295c0ba5301293c0ca4d01292c04a4701291404a4302a5ac0d95b03654c0494b012524049430365040c92b02e48c048670121980486501617c0585b01615c0585301213c0484e016134058350160bc0582b01609c0582301607c0d81e01604c0581202b5be8d56ba2559c0ad630131bc04c6ba211a804c6701319804c6301317c03c5e01316e7c45a01315c04c5601314c03c529e4dba78356012d380aa6f02e9ae6f26702a98e6525f02e96e5825702e94c04a4f95493404a4b01292404a4701291404a4390c9041396b02a58e4215b90054c0494b012524049438fc5063d12b02e48c0486f0121ae3b06a01219c0486601218c0485f01216c0485701214c048390120bc0482b01209c0482301207c0481e01204cc601200f9f403e7504b5d803d7500f1b40fc6500f1740fc5504ade812b7600ed7407b5901ad5403b510129e812a7600e9b803a6a00e99803a6200e97803a5d00e97003a5a01296404a5800e95804a5503295003a5200e94403a500129280aa460168f804a3d03a564039518a84a40492100e17404859012154038518240e8048390120d80483101209804825012078c50120139f012b7c06edc004e7c8bd5f012c7c02adf012b6c06ed800487c0121b00c86004b1f01bc700129e00ca740121f003e7e00f9f403d6900f58412c7e03f1f40fc7c03f1d41bc7203f1740fc5501adf407b7901add407b7104ada812b668e09f804a7d0329f004a7a0129e404a788dc9d804a750329d004a720129c404a700129a812a6600e97804a5a8b895803a520129280aa460168f804a3d03a5e40e9718a44a4049210121f80487d0121f0048790121d6360720121c4058708200e8048390120d80483101209804825012078c301204b5ac12d6703f19c0fc5f03f15c04b6d012dac04b67012d9404b5f012d6c04b5a012d5e2d356012d4c04b4b012d2804b4702ad1807a6703299807a6501e97c07a5b01e95c07a5301e92c07a470128ec04a3a0128dc04a360128cc1196b04656c1195303e52c0493b0464e4049330124c40792b01e48c0486b01219c0485f01216c0485701214c0484b01211c048370120d8048350120bc0482b01e0a80482901209c0482601208c0482101207c0481e01204c1181201f5bc07d6e01f5b40cc6f01b1ac06c6703318c12c5b04b15c0cb6f032db806b67032d880fb5703ed3c0fb470129bc0ca6e0129b404a5b01295c04a4f01292c04a4a01291c0ca4601290c04a3b0128e804a3702a8d80696b03258c0e95b03a52c0e94303a4ec0492b0324a4049230124840486f0121ac0486901219c048630121840485b01215c0484f01212c0484701210c0483b0120dc048270120980482501207c0481e01204c0c81201316c04c5702ad6c0ab57022d3c08b4b022d1c08b4301e96c0aa5701e92c08a4701e90c0ca3f01e8ec0ca3701e8cc0a95b02252c0894304e4ec139330324ac0792301216c0485701213c0484b01211c0483f0120ec048370120cc0482f0120ac0482701208c0481f0120780481303204804d6f0135b804d6d0331bc12c6d0331ac03c6903319c0cc6503318c03c6104b16c12c57032dbc0cb6e022db63236c032d9c08b65032d880fb5703ed3c0fb470169ac05a6903299c07a6301698407a5b01e9640ca5701e9440ca4f01e92c0ca4701e90c07a3b0328dc0c96b0265a40c9630265841295b08252c2094303e4ec0c92b01e48c0486f0121b40486b01219c048650121740485b01215c0485501213c0484b01211c048430120ec048370120bc0482b0320a8048270120980482301207c0481e01204c0c81204b5b62f5650331980cc6501316804c56022d3408b4500e93407a4900e91407a410265240994101213403849012114038410135e004d748bd5a00fb7c0121f00587001317804c5d022d7408b5503299807a6501e97407a550265640995101217404855012134048450335bc0cd6b8c15a80cd670335980cd6304b1bc03c6b8b919c03c6301317c04c5e0131740fb6f03ed9c0cb5f022d740cb57022d5403b4f03ed1c0ca6f01e9ae2d26a03299c0ca6601e98c03a5f00e97405a5b0169640ca5700e95407a5301694403a4f01e92c07a4903291c03a4301e90407a3b0328dc2096b04a58c0c95b0265640c9530265442094b00e50c0f93b0324ac079230121bc0486b01219c0486301217c0485d01216c0385901215c0485500e14c0385100e13c0484d01212c04847012114038430120ec048370120bc0482b01209c0482301207c0481302b5bc0ad6b02b59c0ad630231bc08c6b02b1a808c6702319808c6302317c03c5e02316c10c5a02315c08c5602314c03c52012d380aa6f01e9ac0aa6a02a99c0aa6601e98c0ca5f01e96c0ca5701e94c05a4b01692407a3902a5ac0a96304e56c1395302252c0894902250c099410324ac079230121bc0486b01219c0486301217c0485b01215c0485301211c048450120d40482b01209c0482301207c0481e01204c0c8120269600395c0265601195400e5400fc7c0269c01197c0265e0119740265c00487c0161c012d6f8a95ae2956704b58c0fc6f03f19c0fc5f03f15c0cb6f01edac11b6a032d9c0cb6601ed8c0cb5f01ed6c0cb5701ed4c07b4b032d1c09a6202696809a4a01e8c80996f0265ac0996a02659c1196602658c0995f00e5780995b026568099570465580995300e5480994b02252809947022518059330164c80492d0121bc0486b01219c0486301217c0485b01215c0485301212c048470120ec048370120cc0482d01207c0481d04b5be3956b8d559c12d6303f1bc0fc6703f17c0fc57032dbc07b6b8d0da80cb678ccd9807b63032d7c07b5b032d5c07b5301ed2c0cb470129bc04a6b0129a804a678c499804a6301297c03a5e01296c04a5a01295e2c25601294c03a5201292c04a4a01291e2b2460128fc05a3e0128f42096b04a58c2095b08254c0f94b0324ec079330124ae2812901248c049210121bc0486b01219c0486301217c0485b01215c0485301212c048470120ee0703a0120e4048370120d8048330120c4048270120980482501207c0481e01204cc201200f5e62556503f19407b6901ad940da690165a4059680125940496404a4f80493d0124d4059320161a4058680161940b86400e1780585a7f8158038520161280a8460120d8048350360b8058220160780581d03f1f006b7c01edc00b87c0161e00b8740161c003e7d00f9d62557600f5d403c6d04b19403c5d03f15403b5d01ed6406b5500ed440da5900e9440597a8305d80395d0165640495500e5460913e0124f4049350164c80587a8101d80386e00e1a80386600e1880385e00e1740385c00e16805859016160038560161540b85400e1480385100e1400584a02a118048360120d40d82e0160880581e0160762037c874dc21b07c0161e2180740161c00595a03e5580f93e0124f4049350164c80886e0161a80f8660161880585a04a1580384e016129fc04600e108048360120d40d82e0160880581e0160740fc7c87cdf010b700721f0058780721d00587001219004864 17 131071 7 127 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa91f688f680f386f301ef08d23acf06cb87abc0ab80a788a780a309a3009c8d9196918091018910890088028702781e780076046e104d4235302f8b1aaa0035 0x9711ba5a456980daa5f36600ed7807b5a012d5803b5200e8f404a3900e8d404a310264e4099310120e40481e03204804b6c012da004b6401ed8007a3801a8d00486c01618005b68012d725c3509348c00485c01614003b4000ed8004b5c968d4003b4000e9024c2300121700585098d9e80ce7602f5b80bd6d9851e804c760131b804c6d0131b006c6a0131a406c6801319804c650131900cc620131865e46000f17a5d45a01315803c5296cdfa59356012d380ba7a0329d803a6e00e9b403a5e02e96403a5202e94404a4e01a93406a4c01292404a4501290807a4192c9000c9690565840494903a5040c87a0121d80486e0121b40486c0121a40486503218804861016180048390120780c81200ed7006b5802ed5003b5002e96006a540231f00bb7c01ade00bb7401adc006a7c02e9c00ad6f95d5ae5656702b58c06b6f01adac06b6a01ad9c0bb6601ad8c06b5f00ed7806b5b01ad6806b5702ed5806b5300ed4806a6f01a9b806a6b01a99c06a6302a98806a5f01a96c0ba5a01a95c06a5601a94c04a370128d804a3503a5ac0a96303a56c0e95301a4ec0993901a4cc0693101a4ac0692901a48c0b9210121bc0486b0321a8048670121980486301217c0485b01215c048530120ec048390120bc0482d01209c0482501208c0481f01204c0ac6402315007b58032d5003a5c01e9625425400e94008c7c02b1500cb7c01edc25227c01e9e24527401e9c24926494115407b4a934d1803a4e00e90804a3e0128f41193901e4c40483d0120d40481e0460480ac6a02b1980ab6e01ed8807b5a022d5807b4a930d1807a6a02a99808a5e01e94803a4e00e90804a3e0128f41193901e4c40483d0120d40481e04604803a3001f17807c5d934dba4c34601e9aa4826603297807a5d00e93803a4203256411951012174048550120780c81200f5800ab4402b18003b6001f5b807d6d9291b403c6991519403c6102b1764945502adb80ab460129a404a6201298404a6001e96407a5101e92a482460265a4099610464a4079210121b404869012194048610120b40482501207811812022db004a60026580058609195aa4556601f17807c5d00e97404a5900e95404a5101e92407a4102656409951012174048590121540485102b5be5356b94559c0ad6393d1ba4e45601edbc0ab6e01edac07b6701ed8c07b6201ed7c07b5b01ed6807b5792cd5807b5301e9bc07a6b01e9a807a6791c99807a6301e97c03a5e01e96c07a5a01e95e4425601e94c03a520128fc04a3e0128f41196b02a58c1195b04654c0793b0464e40793301e4c40792b0264a40792301e4840486f0121ac0486701218c0485f01216c0485701214c0483f0120f40483b0120dc048350120ac0482901207c0481e01204c1181204f5e804d7600f5b817d6a01359803d6204f1f813c660131780eb5d012d6404b55046d4413a7a00e98804a5202694015a3a04e5e8139760125781595d05e5700495a0125640495801255804955012550049520265440995004e5140894402e4f80c93a0324d80b93200e4b40d87a0121d804849012084c7020012074048190120540481104eda813b6600ed5806a3d01e8e406a3501e8c40395a0361a80486600e0e413d7a0135d803d6e00f5a803d6600f58813c7e00f19804c5e03ad7404b59012d5411b5100e9a80397a04e5d80495e00e5764115c00e5680395900e5600495600e5540495400e5480395100e540039450225100b93e00e4e80c93600e4c80392d0361e8048760121240381d0120640481500e0440ad6f04f5ac13d6702b58c0ab6f02edac0eb6702ad8c0eb5f02ed6c0eb5702ed4c09a6202696809a320265bc0996b0265a80996704e5980996302657c0395e02656c0995a02655c1395602654c039520264fc0793e0264ec0693a0264dc069360264cc079320124b40486f0121ac0d86a01219c0486601218c0485f01216c0485701214c0483f0120ec048370120cc0482d 16 65535 7 127 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd381d203b43cb400ae0c9aa76ed86e016a876a015d1a5c815c805c8058093bb93b80390536063581348228192781270125040b340b0007080681028802010004 0x2690009a4804e5900595402b5bc0ad6e00f5ae8756700f58c0ad6202adbe8636ba14daa84367a04d980ab63012d5c04b56012d540aa6f02e9ae7026702a98c03a5f02e96e5d25700e94e8023f01a8f40ba3b01e8e67f23701a8d40ba3301e8c41396b02a58c1795b00e54e7e13b0264e67d1330264c63e12b02e48c0486f0121ae3c06a01219c0486601218c0385f012174048570121540385300e0ec038390120bc0482b01209c0482301207c04813012db804b699ecd8804b6100ed3803b420128e6502310121a404861012078138129e915404b69012d6405b58012d3c03b4e012d2c04b47012d0c03b4299893c0ba4b96c91c0ba430128fc04a3b0128e404a370128ce4f23104e52c139430124ec0493304e4ac0b9230121640484f01212c0484701210c0482f0120ac0482701208c0481f0120780481304e04808d6f0235ac08d6702358c0ac6f00f1ac0ac6a02b19c0ac6600f18c04b6f012dac0ab6a012d9c04b66012d8c03b5f00ed7804b5b012d6404b57012d4c03b52012d4403b5000ed3c03b4e012d2c04b49012d1c03b4300ed0804b4100ed000aa6f02a9ac0aa6702a98c08a5f02296c08a5702294c03a4f02e92e5924700e90c04a3f0128ec04a390128dc04a339388c40a96b02a58c0895b02254c1394b00e50c0493b0124cc1392b02e48c0486f0121ac0a86a01219c0486601218c0485f0121780485b0121640485701214c088520121440384f01212c0484700e10c0482f0120ac0482701208c0481f0120780481304e04805b440131b277468013192714609cd16003c50022db00585002b15807b6a012d9803b5e9c4d6a7535600ed4805b4902e9680ca560128e804a390128d804a310264e4099310324a40b92102a1a804866012124048390120b4048250120780c812012d527357c00f5c008c7c9c8df006b7801add27137001e8e006a3402f9f80ae7d9d95f403d790335d403d710131f804c7d0131f006c7a0131e406c780131d804c750131d00cc720131c67447002b1a804c6600f17a7045a01315803c5202adf808b7c02ad5804b4e02e9a40aa6102e9680ca5601a93404a4a01292404a4801291804a4501291007a410325e4139710125240e9410324a40b9210121f4048790121d40487102a1a8048660120e40482d0120940481e03204804c7c9ad1e004c749b91c008b7c02315003b5c9acd600ab5400ed4005b44016d1004c6c0129826746e00f15a6b36a9a8d9803b5e00ed6803b5600ed4805b4900e96803a5601a8f404a390128d404a310264e4099310324a40b9210321a804866012124038390120780c812032da00cb589a119005b6899cd2004b4400f5ea6d57600f5b803d6d9b11e804c7600f1b803c6a00f19803c6200f17803c5d00f17003c5a0131666945800f15804c5501315003c5200f14403c50998df803b6600ed5808b54012d3803a6a02e9a403a6600e98403a5602e95406a4d01292404a4501e9041595900e5440494903a5040c92902e4840c87a0121d80385d0121640485500e144048390120780c8129891e004c5c99116004c5498114008b5401217005850012d526267802adb006b6801ad9260360016d1006a3c01e8c005b4400f18004a6002658005860 16 65535 7 127 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe782f34138825bc10ca285b736af5940ae988fc5cd1f96adf3b609e2dc5132787940394696ac0b00a568326898d4c0346c18040b0203e341b080d8006c001248040a0004 0x29f36801ad9008b4802e9a006a6401adf008b7801add016b7001adb406b6501a99806a6500e97803a5a00e95803a5202292808a4600e8e803a360264a4099210120b4058290120940582100ed6803b56022d2806b4601a99806a6500e97803a5201a8f80ba3d01a4e4099310120f4048350160a40582100f5bc03d6b00f59c03d63a791be9d46700f17c03c5701adbc06b6ba70da806b6701ad9806b6300ed7c03b5e00ed6c03b5a00ed5c03b5600ed4c03b5201ad2c08b4a01ad1c06b4601a9bc06a6ba6c9a806a6701a99806a6300e97c03a5e00e96c03a5700e94c03a5201a92c06a4700e8fc03a3e00e8f40d96b03658c0395b00e54c0d94b01a4ec0693901a4cc0993101a4ac069230121bc0586b01219c0586300e17c0385b00e15c0385301612c048470120fc0483d0160ec058390120dc048350160cc058310120bc0582b0160a40482701608c0582101207c0581300f5bc03d6b00f59c03d63abd1beae46700f17c03c57032dbeac36b032d9eaa36300ed7c03b5b00ed5c03b53aa0d2c0cb470369ac0da6300e96c03a5303692c0ca3b0368cc0496f0165ac0496701658c0395f00e5740395b00e5680395700e5580495501652c049470124fc0593b0124dc059330124bc0d92e01648c0592200e1bc0386b00e1a803867a901980386300e17c0385e00e1740384d00e12c0384a00e11ea304600e116a104400e0fea003e00e0ec0383a00e0de9a03600e0cc0383200e0bc0d82e00e08c0382200e07c0581e00e07403e7d00f9d40ad7600f5d403b5d02ed640cb5500ed440da5900e9440597a02a5d80395d0165640495500e544049450364b8059220161e80a87600e1b80386a00e1980386200e1780385d00e1700385a0161640585800e1580585506e1500385200e144038500121141b83e0160e81b8360160c80d82e01608803e7e00f9f403d6900f5840ac7e0231f00cb7d02ede40cb7502edc40da790369c40497d0165e4049750165c40596a02a598049450364b80592206e1f80587d06e1f00587a0161e40587806e1d80587506e1d0058720161c4058700161a80a86600e1780585a06e158038520121141b83e0160e81b8360160c80d82e0160880ac5b02b15c0aa5b02a95c0ca4f02e92c0ca4702e90c0595b01655c1594f02652c1594702650c0b92f0264ac0c92702648c0585b01613c0584b01611c058430120d40582f0160ac0582701608c0581f01605c058130135bc04d6e0175b404c6f0131ac04c6701318c0ac5b02b15c04a6f0129ac04a6701298c0aa5b02a95c0ca4f02e92c0ca4702e90c0496e0125ac0496901258c049620365869616002a56c0d94b03650c0c92b02e48c0486f0121b80586d01616c0584f01612c0584a01611c1b84601610c048350160bc0582b0160a80582706e0980582301607c0d81e01604c058120175bc05d6e0175b40ac6f02b1b40ac6b00f1a40ac6706f1940ac6300f1840ac5b02b15c0aa6f01a9b40aa6b01e9a40aa6701a9940aa6301e9840aa5d02a96c0aa570329540ca4f07292c0ca4707290c0a96b0265a40a9630265840a95b03652c0d9430324ac0d92301616c058590161440484f01612c0484701610c0482f0160ac0482701608c0481f036078058130160480ad6f06f5ac1bd6a06f59c1bd6602b58c0ac6f00f1ac1bc6700f18c05c5f01717805c5d02a9bc1ba6b03299c0aa6303297c06a5d06e96c07a5903295c06a5506e94c07a5100e93c1ca4b03291c03a430365ac0a96303656c0995903654c0995103652c039430324ac0d9230121bc0586b0161a80486706e1980586300e17c0385d00e13c0584b01612403843016104048350120bc0582b01209c0582301207c0581302b5bc1bd6b06f59c0ad6301edbc07b6b01eda807b67032d9807b6301ed7c07b5b01ed5c07b5301e9bc07a6b01e9a807a6703299807a6301e97c03a5e01e96c07a5a01e95c0ca5601e94c03a520168fc05a3e0168f40d96b02a58c0d95b03654c0793b01e4cc0792b0264a40792301e4840486f0161ac0486701618c0485f01616c0485701614c0583b0160e4048370160cc0583101209c0482501207c0b81e01604c0581206eda806b6601ad7406b5506e9a81ba6601a95806a5500e8f805a3a0168d803a320264a4099210161a81b8660120b4058290120940582102b5bc1bd6b06f59c0ad6301adbc06b6b06eda806b6701ad9806b6301ad7c03b5e01ad6e9135a01ad5c06b5601ad4c03b5201a9bc06a6b06e9a806a6701a99806a6301a97c06a5b01a95c06a530168fc05a3e0168f40d96b02a58c0d95b03654c0693b01a4e4069330264c40692b01a48c0486f0161ac0586a01219c1b86601618c0485f01616c0485701614c0483f0120f40482f0160ac0582901608c0582101207c0581302b5be9856ba5d59c0ad6302adbc1cb6b032d9c0ab63032d7c1cb5b032d5c1cb530369ac0aa6303696c0da530328ec0da330125bc0596b0165a804967a545980596301257c0595b01255c059530125140493f0164ec049370164cc0492f0364b8059230164880586f0161ac0586a01619e9406601618c0585f00e1780585b01616805857a4c1580585300e148048450160fe9203e0160ec0583a0160de900360160cc058320160bc0d82e01608c0582202ada804b6600ed6803b5601a8f407a3901a8d407a310264e40993102a1a80486600e0e403e7d00f9d40ad7600f5d40ac7a0131d803c6e00f1a803c6600f18803c5e00f17403c5c00f16804c59a3916003c5601315404c5400f14803c5100f14003b6602ad9003b56022d5004b4e00e9740ba5903295403a5195c93404a490129165324104e564039510125241394102a1e80487600e17404859012154038510120e40481e04e0480ac7c012dd28236402ad5005b4402b1f00ac54012df00ac5602b15003b6a00ed9803b5e00ed4805b4901a8f407a3901a8d407a310264e40993102a1a804866012124048390120781381200f9f803e7d00f5a403d610131f804c7d0131f28c47a0131e6854780131d804c750131d28b4720131c68a47002b1a804c6600f17a8745a01315803c5202adf808b7c02ad580ab54012d380ca7d02e9e40ca7502e9c65624d01292404a459449041397904e5c40494904e5040487d0121e4048750121c40a86a012198048390120781381202b5ac0ad6702b15804b67012d9804b6502ad7c03b5e02ad6e8535a02ad5c0ab5602ad4c03b5202ad1405b4402a9ac0aa679b097c0ba5b98495c0ba5302a8fc06a3d02a8ec07a3902a8dc06a3502a8cc07a3102a5ac1395b04e54c0a93b0264e40a9330264c41392b02e48c0486d01219c0486501217c0485b01215c048530120bc0482b01209c0482301207c0481e01204c138120231f004b78012dd28236402b1f28347402ad9005b5402ad9a8336502ad580ab5502ad1405b4401a8f407a3901a8d407a310264e4099310120e404d7c02b5b28336802ad828356e02b5b404c6e0131b404c6c0131940ac5da0915406a6d01e9a406a6501e984099690265840486d00e1a40486500e1840bb6401ed300ba4801a9100583802316007b4c01a8f00ba30 17 131071 7 127 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9c3772bbb111d18ed91febe1734579706cb806541321137635ac1e4cd2a56211b2080d9be249b27ed1105fd1ad84d3a649b044c032521ce1905041210e0a4c800a40000 0x4d6c0175a004d640175800486c01618012e7a0139d804d6e0175b40ac6d0131940eb6d012da404b65046d8415a5a03e9280496e04e5b41396c0125a8049690125a00496601259404964012588099610265800395e05656abe15600e5480f94a03e5180b93e0324e80c93602e4c80d87a0121d80386e00e1b40385e012164038520121440481d012064048150120440fc7c0269c01397c0165e00d9740265c00487c0161c009d6e0275b48146d022db408b6501a9b407a6901a99407a61012588049600265280993a0121b412d6f00f5aebc56700f58c0fc6f03f19c03c5f03f15c0eb6f02edac0eb6702ed8c03b5f02ed6c0eb5700ed4c0bb4b03ad1c09a6202696809a4a0268c80996f0265ac0996a02659ebb16602658c0595b0165680994b022528099470225180993f01e4f80993b01a4e80993701a4d80993301e4c80492d0121bc0486b0361a8048670121980486300e17c0385e01216c0385300e1480484b01211c0483f0120ec048370120cc0482d00e07c0381d0269400d95c02656012954016542b967a0139d804d6e00f5b413c6d0131940eb6d012da404b65046d8415a7a01298809a6000e94815a3a0565e817976012588059610165800f94a03e5180b93e0324e80c93602e4c80392d0361e80487600e1b80386d00e1780485900e148038510120840d81a01206405818012058048150120500481101ad7007b5004657006958046550069500135f011d780135d2b65700135b005d6801359005d6001a97011a500121b00586000e102b767a0139d804d6e0175b413c6d0131940bb7a032dd804b6e01adb406b6c012da404b65012d8807b61046d8003b5e00ed4815a5a02e8c80c97aad45d80496e0325b41196c0125a8049690125a004966012594049640125880696101a5800395e03256ab415600e5480c94a03e5180b92d0321e80487600e1b80386d00e1780485900e1480485101207404819012054048110135ac04d6700f1ac12c6701317c04c5e0171740fb67012d7c0ab5d012d5c04b5500ed3c0fb4702e9ac0ca6701297c0ca5d01296c04a5701295404a5300e93c0ba4b03291c03a4302e8ec0ca370365ac0495b012564049530365440d94b00e50c0d93b0324ac0b92301219c048660121940485f0121780585d00e13c0384e01612c0584700e10c038420160f40583b0160dc058350160bc0582b01609c0582301607c058130135bc04d6bb4d5a804d6701359804d6304b1bc03c6bb3d19c03c6301317c04c5e0171740fb6f03ed9c04b5fb38d7404b57012d5403b4f03ed1c12a6f02e9aecb26702e98c04a5fb2497404a5b01296404a5701295404a53b1494403a4f02e92ebf24700e90c0ba3b03e8debd16b04a58c0495b01256404953ae8546b814b00e50c0f93bacc4ac0b9230121bc0486bac81a8048670121980486300e17c0385e00e1740384f00e1380484b0121240384300e108048410120ec048370120bc0482b01209c0482301207c0481300f1640fb5600ed3806a5d01e96406a5501e9440fa39026564099510161640384a00e118048350360780581200f5a403d6500f1780bb69032d940fb490369a4059690125940395d00e56803956012554049450364b80592200e1a40386800e196b006400e1780385d00e114088440420f80383aa780d8038320360b8038220160780381d03f5f803d7d06f5f003d7900f5d403d7200f5c403d7000f1580cb7d02ede40cb7502edc40da790369c40497d0165e4049750165c40395d00e568039560125540d92e0164880f87e00e1f41687c00e1e80387900e1e00887600e1d40887400e1c80387100e1c00386a04a1980385e00e174038450221101083e00e0ea9d03600e0c80d82e00e0880581e00e0740bb6d02ed9403a6a01a99803a5e00e96803a5600e94808a4a02291803a3a00e8d8099290264840482d0160a4048250160840bc7d02f1d403c6a00f1980bc5a0331580cb7602edd403b6e00eda803b6600ed880bb5a03ed580ca4902e9040da3902e8c40396d00e5a8039660125940494d0125140493d0164e4049350164c40b92e0164880387aa941d80386e00e1b40385d00e1680a85600e156a205401e1380384d01e1300384a01a11803845a6c1100384201e0f80383d01e0f00383a00e0e40383802e0d803835ab40d00383200e0c4038300360b8038220160780381d02ed9403a5e02292808a4601e8f803a3a00e8d803a320264a40992100e168038560160a80582902e0780581202f1d403b6e00ed980fb5602ed380da3900e5b40396a00e598049650164e4059380124d40493402e4b80592200e1b80386d00e1740385a02a1580385502a1500784e00e1280684600e1080383900e0e003835aac0d00d82e00e0880581e00e0740fc6e00f1580bb6a032d980bb4504a9a812a6600e97803a5a00e95803a5203291403a3a0264a4099210120b4058290120940582103f5f803d6602f1e80cc7602f1540bb7a04add803b6e00eda803b6600ed880bb550368e40ba3100e5b40396a00e598049650124f4059390124d40593102e4b80592200e1e81287600e1b80386d00e1540885401e1380384a01a1180384201e0f80383d01e0f00383a00e0e40383802e0d803835aa40d00383200e0c4038300360b8038220160780381d032df007b7001a9d00ca6401ede00cb74032d9006a7c00e9900582801adf007b7000e9f003a7801a9d003a7003299003d6f00f5b803d6d00f1ac03c6900f19c03c6300f18403c5b00f16403c5700f14412b6f022db412b67022d9412b5700ed3c03b470329bc06a6da9c9ac07a6903299c06a65a9898c07a61032976a525b03295c0ca5500e93c03a4b00e91c03a4304a8ec0ca370365ac0996903658c0996103656c0394b00e50c0d93b0324ac0d9230161ac0586901219c058630161840585b016164048570161440384f00e12c0384a00e11c0384600e10c0583b0120dc0482f0160ac0482701608c0481f0360780581301604803d6f00f5ac03d6700f58c08c6f0231ac0ac6a02319c08c6602318c03c5f00f17808b6e022d9803b5e00ed5803b4e02a9bc0aa6b02a99c0aa6300e97c03a5b00e95c03a5302293c06a4d02292c07a4902291c06a4502290c07a410228e408a3502a5ac0a96300e56c0395302252c0894902250c099410224e40c92b03648c0486f0161ac0486701618c0385f00e16c0385701612c058490160e4048350120bc0582b01209c0582301207c0d81e01604c0581202adb40bb6500ed6803b56022d2808b4602a9980ba6500e97803a5a00e95803a5202a93808a4a0229180aa420324e40b9310364a40b9210120f4048350120b4058290120940582102e0780581200f17c03c5b00f15c03c53022d7c0ab5b022d5c0ab5300ed3c03b4700ed0c0aa5fa8896c0ca5702a94c03a4f00e92c03a4700e90c0ca3f0228ec08a3705e8cc0d95b02a54c0394b00e50c0893b0364cc0c92b03648c0485f01616c0485701614c0384f00e12c0384700e10c0583b0120dc058330120bc0582b01209c0582301207c0d81e01604c0581200f5bc03d6b00f59c03d630431bc10c6700f17c03c5701edbc07b6b01eda807b67032d9807b6300ed7c03b5e00ed6c03b5700ed4c03b5201ed2c07b4701e9bc07a6b01e9a807a6703299807a6300e97c03a5e00e96c03a5a00e95c03a5600e94c03a5201e92c07a4a01e91c08a4600e8fc03a3e00e8f40d96b03658c0395b00e54c0d94b01e4ec0793301e4ac0992901e48c079210121bc0586b01219c0586300e17c0385b00e15c0385301612c048470120fc0583b0160e4048370160cc058310120bc0482d0160ac0582901209c0482501608c0582101207c0b81e01604c05812 17 131071 7 127 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4426961b352d9a01c80a6400320018810be8b54d525c950d428405420020a0ce9b7661daf081701098bf4a839a958d40065892b0f8b150580029061303094083c1c003c 0x6b7c022de006b7405adc006b6c022da004b64042d8004b58022d2006b6d01ad96d935a01ad5806a6601a99403a5e04a96812a5600e94808a4a02291805a3a0168d8069390364c4099290264840482d0160a40482501608405850012d6804b56022d2806b4601a99806a6502e96adb25601a8f80ba3d01a4e4099310364a40b9210161a80b8660120f4048350160a405821b64da806b6600ed7803b5202e9aad826600e95806a5501a8f80ba3d0364a40b9210161a80b8660160a4058210135b805d6d0129b804a6201292804a460228e806a360125b80496202e5680695602e528069460164b80592d0121b80486201a0a40982101a0640b811b915bc03d6bb8559c03d63b7d1bede46700f17edd45701adbc06b6bb70da806b6701ad9806b6300ed7c03b5e01ad6c04b5a012d5c04b5600ed4c03b5201ad2c08b4a01ad1c06b4601a9bc06a6bb689a806a6701a99806a6300e97c06a5bb5c96806a5701a95803a5301a92c06a470168fc05a3e0168f40d96b03658c0d95b00e54c0d94b01a4ec0693901a4cc0993101a4ac0692901a48c0d9210121bc0586b0161a804867b581980586300e17c0585b01215c0385301612c048470120fc0483d00e0ec038390120dc048350160cc038310120bc0582b0160a40482701608c0582101207c05813c495bc03d6bc3559c03d63c291bf0946700f17f08457032dbf0536b032d9f0236300ed7eff35b032d5c03b53bf0d2c0cb470369ac0da6303696c03a5303692c0ca3b0368cc0496f0165ac0596a01259efa16601658c0395f00e5780495d01255c0495500e54c0395201652c049470124fc0593b0124dc059330124bc059230161bc0586b0161a805867bac1980586301215c048560121540584b01612805847ba81180583fb980f80583b0160e805837b540d8058330160c80582f0360b8058230160880381f00e0780381d04b5b403d6b04b59ed256501319c04c6601319405c5b01716812c5701715803c5303ed9c03b5f03ed5c0fb4f022d340fb47022d140ba6b04a99c03a5f02e96ec225700e94c12a4f01a9340ba4b01e92412a4701a9140ba4301e9040ba3b03e8dc1296bae456c0395304a52c0994904a50c0994103e4eeb712b02e48c0486d0121ac048670121940385f01216c0485700e14c0384f00e1340484700e114048430120ec048370120bc0482b01209c0482301207c0481301319412c5504adb81bb6200ed740fb550121b80486d012196d10620175e004d74b455a012b7c06edc00487c00f9f803e7d0175e804d790175e004d760135d404d740135c412d6a0135a6d256801359804d6100f1a403c6101317803c5d04adf80fb7d03edf00fb7506edc80ab5d012d5403b4d03ed140ca7d02e9e40ca7502e9c6ca25d01296404a55b1c944159790565c404959af05440487e0121f40487c0121e404875b401c8048710161c01286a0121980385e00e1740384e0121240384200e1040ad6f00f5ac0ad6700f58c08c6f0231ac08c6a02319c0ac6602318c05c5b01716808b6e022d5804b4602a9bc0aa6b02a99c0aa6300e97c0ba5b07295c03a5302293c06a4d02292c07a4902291c06a4502290c07a4102a5ac0a96304e56c0395302252c0994902250c0894104e4ac0b9230121bc0486b02a1a8048670121980486300e17c0485b00e14c0384f00e134048350120bc0482b01209c0482301207c0481301f1a804c6600f17805c5a01715803c52022d3408b4502e9680ca5601292804a4901291804a4102e8e80ca36026524099410324a40b9210321a80486600e1780485900e1480485100e1340484900e114048410120b4048250135b005d6801359005d60017170058680121900384002f9f80be7d0135f804d7d0135f006d7a0135e406d780135d804d750135d00cd720135c6cd57004b5a804d66b311f403c790331d403c7101317805c5d032df80fb7d03edf00cb75032dc80ab5d012d540ba6902e98406a5d01296804a5901296004a5601295404a5401e9440ba4a0329180ba3a0328d80c9790565c40495903a5440c92902e4840487d0121e4048750121c40c86a0121980385e00e1740384e012124038420121040482d0120940bc7c0171e00bc7401b1c00fb7c01a9f00ba7004b5bc03d6bb2959c03d6301b1bc06c6b01b1a806c6702f19806c6300f17c03c5e01716c05c5a01b15c05c5600f14c03c5203edbc0fb6700ed7c0fb5701ad3c06b4d01ad1c08b4501a9bc06a6e01a9ac06a6701a98c0ba6200e97c06a5b02e96806a5701a95803a5301291c04a4601291406a3b02e8e806a3701a8d80e96b03a58c0e95b00e54c0694b0265240694301a5040e93b01a4ac0692901a48c0b9210121bc0486b0321a8048670121980486300e17c0485b01215c0385300e13c0384d01212c0484901211c0384501210c048410120ec048370120bc0482d0120ac048270120940482301207c0481303f1f00cb7c01edc2c827c0169e14a27401e9c00487c0161c007d6e01f5b55b46d00f1a54a46500f18412b6e022db408b6c022d9410b620129a404a6201298404a6001e96407a5101e92ac124601e8e80fa360265a4099610464a4079210121b404869012194048610120b40482504b5bc03d6bb1d59c03d6303f1bc0fc6700f17c0fc5701edbc12b6e01edac07b6701ed8c07b6200ed7c07b5b01ed6807b57b00d5803b5301ed2c07b4a01ed1c0fb4601e9bc07a6b01e9a807a67b1899807a6300e97c03a5e01696c05a5a01e95c05a5600e94c03a5201e92c07a4a01e91c08a460128fc04a3e0128f41196b04658c1195b00e54c0f94b01e4ec1193901e4cc0793101e4ac0992901e48c079210121bc0486b01219c0486300e17c0485b01215c0385301212c048470120fc0483d0120ec048370120d40483300e0bc0382d0120ac0482901209c0382501208c0482101207c04813b111b004c680131914d4600121300584004b1b005c6801b1914d46001a93007a4004b18003b6001f17803c5d03ed740cb5501e9aac126603297807a5d00e93803a420325641195101217404855b0d9e80ce76b095e804d760135b804d6d0135b005d6a0135a405d6801359804d650135900cd6201358405d6002f1b803c6d01317803c5d03edb40cb65072d7404b5502e9e80ca7600e9b803a6d01297806a5d01a97004a5901295404a5201e946c025000e9380ba4900e90803a410325a4159610125640e9510321e8048760121b80486d0121b0048690121940c8620121840586000e1780385d00e1380484900e10803841 17 131071 7 127 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd086c713af30ad048f3c8d838d808c038a048a008a0089818980848a820580047d067d00788957c23a3b3804380033890ad20a80070707000700038703800007 0x496c0165800486c0161a0048640161800fc6e03f1580bb6a032d9812a6a04a99803a5e01296804a5600e94805a3a0264a4099210161a80b8660120b4038290120940382103f5f80fd6602f1e80cc7602f1540bb7a04add803b6e02edaafe36600ed880bb550368e40ba310165e80b97600e5b80496d012594039620124f4059390124d4059310161e8128760121980486501e1380584a01a1180584201e0f80583d01e0f00583a0160e40583802e0d805835bf40d0058320160c4058300360b80582200e0780381d00f9f003e7000f1800fb7c0135bc04d6e0175b404c6f00f1ac03c6901319c03c6300f18403c5bbed15c04b6f012d9c0fb5700ed3c0fb470129bc04a6b01299c04a6302e96c0ca5700e93c0ba4b03291c03a4302e8ec0ca370125b80496b01258c0496203656c0d94b00e50c0d93b0324ac0b9230121bc0486e0161b40585b01615c04847012118048450160ec0583a0160dc0a8360160bc0582b0160a805827b580980582301607c0d81e01604c058120175a004c74bd5192f856e00f1540585900f9d012b7c0121f00587001618005d69bd517af436ebccd8803b4d04ad16f206e0161a4058620161840cb7c01edc006a740329901592801ede00cb7401a9f00582801adf007b700169f005a7801a9d005a700135f007b7801add2ed27c0129e012a7401e9c00582801209005d6f0175b805d6dbe51bc04c6d00f1ac04c67013196f745d00f16ef6457bc515412b6f022db412b67022d9412b5700ed3c12b470329bc06a6dbc09ac07a6903299c06a65bbc98c07a61bb896c0ca5700e93eec24b03291c03a4304a8ec0ca370365ac0996903658c0996103656c0d94b00e50c0d93b0324ac0d92300e1ac0386901219c0586300e1840585b016164048570161440384f01612c0484700e10c0583b0120dc0482f0160ac0482701608c0481f01604c0ad6f00f5ac0ad6700f58c08c6f0231ac0ac6a02319c08c6602318c04c5701315808b6e022d5805b4e02a9bc0aa6b02a99c0aa6300e97c1ca5b03295c03a5302293c06a4d02292c07a4902291c06a4502290c07a4102a5ac0a96303656c0395302252c0894902250c099410324ac0d9230121bc0586b0161a80486702a1980586300e17c0485700e14c0384b00e124058390120bc0582b01209c0582301207c0581301eda00cb6401e9a00ca64ba11f007b78032dd00ca7c0129e00ca7401e9c00487c0161c2e956f00f5aee756700f58c10c6f04319c03c5f04315c07b6f01edac07b6a01ed9c0cb6601ed8c03b5f01ed6c07b5a01ed5c0cb5600ed4c07b4b01ed1c07a6f01e9ac07a6a01e99c0ca6601e98c03a5f00e97804a5b01296807a5701295803a5300e94807a4b01e92807a4702291805a3f0168f805a3d0365ac0d96303656c0395303652c0793b0324e40793301e4c40792b0264a40792301e4840486f0161ac0486701618c0385f01616c0485700e14c0584b01211c0483f0160ec058390120dc058330160c40482f0120b40582b00e0a4048270120940382300e0840481f01604ee536801ad9004b5802e9a006a640161a004864b8d1f006b7c04ade004b74b88dc00ba7801a9d2e036801ad9008b4802e9a006a640161a004864 16 65535 7 127 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xefca74e6355a582d0b5d7530fe6861318598c04bc162d62f04d6f9137215a42acf0666032c2dd5c0aaa084d10206c4d45e66082d8b0f4f07706350d130f0920c40120040 0x7d6e01f5b403c6900f1840cb6e032d880ca6e01e9b403a4a00e91807a3a0228d80992901e4840486d0121940482d0120940481e03204807d6e01f5b403c6d00f1a403c6500f18403c5d00f15408b6d022d9403a6900e98407a5901e944099690265840486d0121a4048650121840482d0120940481e04604803d6f00f5ac03d6700f58c0fc6f03f19c03c5f00f15c07b6f01edac07b6a01ed9f1e36601ed8c03b5f00ed7803b5b00ed5c03b5300ed4807b4b01ed1c07a6f01e9ac07a6a01e99f1d26601e98c03a5f00e97803a5b00e96803a5700e95803a5300e94807a4b01e92807a4702291803a3f00e8f803a3d0465ac1196300e56c0395303e52c0793b01e4cc0792b0264a40792301e4840486f0121ac0486701218c0385f00e16c0385700e14c0484b01211c0483f0120f40483b0120dc048350120cc0482f0120b40482b0120a404827012094048230120840481f0120780481304604806d6f01b5ac0bd6a01b59c06d6601b58c03c6f00f1ac03c6700f18c03c5f00f17403c5b00f16403c5700f15403c5300f1440fb6f03ed9c06b5f022d7406b5701ad5403b4f00ed1c06a6f01a9ac0ba6a01a99c06a6601a98c03a5f00e97803a5d00e93c03a4e00e92c03a4700e90c03a4201a8ec06a3703a5ac0e96301a56c0695901a54c0995100e52c0394303a4ec0692b01a48c0486f0121ac0486701218c0485f0121740485b01216404857012154048530121440384f00e12c0384700e10c0483b0120dc0482f0120b40482b01209c0482501208c0481f01204c03d7a04b5d803d6e00f5b403c5d02b15403b5d046d640eb5500ed4403a6a00e96809a5803e9280396e00e5a80396600e5880395e00e5740395c00e568099590265600395604e5541395400e5480395100e5400f94a03e5180b93e0324e80c93602e4c80386a0121a40386600e184038560121540481d0120640481501204403d6f00f5ac03d6700f58c0fc6f03f19c03c5f00f15c0eb6f02edac0eb6702ed8c03b5f00ed6c03b5700ed4c0bb4b03ad1c09a6a02698803a5a00e94809a4a0268e809a320265bc0996b0265a80996705e5980996300e54c0395202652c0894a02651c089460264fc0793e0264ec0693a0264dc069360264cc0793200e4b40486f0121ac0486701218c0385b00e15c0385301212c048470120fc0483b0120dc048330120b40482101207c0481d00f17c03c5b00f15c03c5303ed7c0fb5700ed3c03b4703a97c0ba5b03a95c0ba5300e93c03a4b00e91c03a4302e8ec0ea3704a57c0995b05e55c0995300e53c0394b00e50c0993b03e4dc0b92f0264ac0e92702648c0485f01216c0485701214c0384f00e12c0384700e10c0483b0120dc0482f0120ac0482701208c0481f01205c0481304f1f01197c01a5e01197401a5c31647c00f1e011c7400f1c00994800f5eb1757600f5b803d6d00f17413c5502ede80cb7600edb803b6200ed7407b5901ad5403b5100e9a803a5a0269600ba320325eb1517600e5b80396a00e5980396200e5780395d00e5700395a01a5640695800e5580c9550465500395200e544039500325280f94602e4b40386a0121a40386600e184038560121540481d0120640481501204403d6f00f5ac03d6700f58c03c6f00f1ac03c6a00f19f2246600f18c03c5f00f17803c5d03edbc0fb6700ed7c03b5700ed3c03b4d00ed1f2134504a9bc0ba6bc7c99c0ba6300e97c03a5b00e95c03a5300e93c03a4d00e92f1c24900e91f1b24500e90c03a4102e8ec0fa37c685ac1296300e56c0395300e52c0394ac645271814800e5180394300e5040f93bc504ac0b9230121bc0486b01219c0486300e16c0385a0121640385700e1580385300e1440384700e118048450120ec048370120bc0482b01209c0482301207c0481e01204cc801200f5e403d6503f1940bb69032d970135900ed440da690165a4059680125940496400e5780395d012554039520161d6f70740161a4058680121940486400e158048550161280a846ba40f80583ab900d8058320360b80582200e0780381d03e5f0059700161e004874bd01500595a03e5580394e00e5340494500e5080886e0161a80f8660161681285600e11804845ba00f80583ab8c0d8058320360b80582200e0780381d03f1f01b97c0165c0058780121d2f30640179f00fb7c06edc0048780121d2f205400f9f803e7d00f5a403d61c451f80fc7dc411f00fc75c3d1c803c5d04b1540cb7d02ede40cb7502edc40da790369c70e17e0125f40497c0165e4049750165c8059710165c00596abec5980395e00e5740495500e5480487d0161e8058790161e0048760121d4048740161b40586abd819805865bc4190038560121540584a02a11ae703e0160eae10360160c80d82e0160880381e00e07403c7c0125f0059700121d00884401315406a5d01e96406a5501e944099590265440385900f5a70c56500f1780bb69032d940fb490369a4059690165a0049650125900395e0125740495500e548049450161a4058680161970b06401215804855016114088440420f80583ab7c0d8058320360b80582200e0780381d03f5f81bd7d06f5f003d7903f5d40fd7200f5c403d7003f1580cb7d02ede40cb7502edc40da790369c40497d0165e4049750165c40596a03e5980395e0125740495500e5480f87e0161f41687c0161e8058790161e0088760161d4088740161c8058710161c00586a04a198048560121541083e0160eade0360160c80d82e0160880381e00e07412e7a03f9d803d7a04b5d80fc7600f1b803c5e032db40bb69032d940bb61072d6403b5103ed240da690369840597a03e5d80f96e0125b40496c012594059620165840596000e5780395d012554039520125140587a04a1d8048660121940486400e15804855016114088440420f80583ab740d8058320360b80582200e0780381d0125b0059600121b0058680121900586001e0f2db03402ed680cb560169a806a6600e97804a5a01295803a5202292808a460168e805a360324e40b9310264a4099210161a80b8660120b4038290120940382102f1f40bc7502f1a80cc6602f1680cc56032dd80bb7500edb80bb6ac1cd9803b6202ed680fb560329240ba410368e40ba310165e80b97600e5b80496d01259403962012534049450124f4059390124d4059310161eaee076012198048650161680a85601e1380584d01e1300584a01a11805845b681100584201e0f80583d01e0f00583a0160e40583802e0d805835c180d0058320160c4058300360b80582200e0780381d0125b00596001219004a5602292808a4601e8f805a3a0168d805a320264a40992100e1780385200e0a80382902f1d403b6ec10d980fb5602ed380da3900e5b80496d012594039620164e4059380124d404934012198048650161680a85601e1380584a01a118058420160e4058380160d7030340360b80582200e0780381d032d90048640120d00cd7c0165e00497404a1f00587804a1d00587001e0f2d8034c059f803e7200f5b41cd6502f1e80cc7600f1b803c6d02f19403c6202edeb0037600ed980bb6502ed680fb5600ed3803b4d0368e40ba310165e80b97600e5b80396d012594039620124f40593a0164e40593802e4d8049350124d0059310161eaec07600e198048650161681c85601e1380584d01e1300584a01a11805845b5c110058420120f80483d0120f00583a0160e40583802e0d8048350120d0058320160c4058300360b80582200e0780381d 17 131071 7 127 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe49bf102b810fc080e000eee273e737b48ba46d967abb214c23a5025220e8e072cb58bd53e4f5d932e4906ec73504d6b7aad90518aa5a650a4670a926248b8f0462c0046 0x4e7e0179f403d7d00f5e403d7500f5c413c7d0131d40eb7d012de404b75046dc404a720269c003a5a0125f80397dd045f00397a00e5e4039780125d8039750125d00397200e5c40397000e5b40396ad0059803965cfc5900394a02a5180b93e00e4e80c93600e4c80392d0121a40486100e16803856036128048460360e80483600e0740381a0120640581800e058048150120500381101eda006b6402ed4009a600465b0069680465900696000e5733a1540139f005e780139d005e700265800487c0161c004c580475f004d780135d33b570ce91f003c700265c00485c01614004e7e0179f73d57d00f5e404d7500f5c413c7d0131d406b7d012de404b7501edc40bb6a032d980cb5e02ed4804a720269c015a5a02e8c80497e0325f41197c0125e8049790125e0049760125d4049740125c80697101a5c00c96acf05980395e03256b3915600e5480a94a02a5180b92d0121a404861032168048560321280484601a0e8048360120780481d0120700481901205406812012044058100135bc04d6e0175b404c6fded1b404c6b00f1a404c6701319404c6300f1877945bdd115c04b6fdccdb404b67012d940fb5703ed3c0fb470129bf7026d0129ac04a6901299c04a6501298f6a26102e96f61257d7093c0ba4bd6091c0ba4302e8ec0fa370125b80496b0125a40496301258b52161d1c5834515bd0852f3e14303e4ef3812b02e48c0485b0121640485101213c0484bbe812804847012118048430120ee9503a0120dc048360120bc0482b8280a8048270120980482301207c0481e01204cca01200ed7803b5201a95808a4a02291803a3e00e8f4099290264840482d0160a40482501608403c6e02f1b40bc6500f1880cb6602ed940ab5a02ad5803b4e00ed340da3902e8c4049750124f4059390124d40593100e1bb300660721580784e01e13006846ca81100783e01e0f00b836cd80d00d82e01607803b5a00ed5803a5e02292808a4601e8f80ba3d0324e40b9310264a4099210121940382d0160a40382500e08403c6d00f1a803c6602f19403b6e00edb403b5a02ad580bb4e00ed340ca4902e90403a3a0368e415a3800e8d803a310125d40393d0164e40493500e4c40386e00e1981c85601e1380784c01a11b2904400e0f80383c00e0db340340360b80581e032db007b6001a9900ca5401eda00cb6401a9b006b6c01ed8006a6402ad7c08b5d02ad5c08b5500ed3c0ab4d02ad1c0ab4503297c06a5dcc896c07a5903295c06a55cc494c07a5100e93f3024b03291c03a4302a8ec0aa3703656c0995903654c0995103652c0394302a4ec0c92b03648c0385f00e1740585b0161640485700e154058530161440384f01612c0584901211c038430161040583b0120dc0482f0160ac0482701608c0481f01604c08c5f00f17808c5b05b16808c5702315808c5300f14808b5603297c1ca5b03295c1ca5302293c06a4d02292c07a4902291c06a4502290c07a4103656c0d95302252c0894902250c099410324ac0d92301217c0585b01215c0585301612c058490160e40482f0160ac0482701608c0481f01604c0ac5f02b15c07b5f032d7807b5b01ed6807b57032d5807b5301ed4807b4b01ed2807b4702ad1807a5f00e97807a5b01e96807a5703295807a5300e94807a4b01e92807a470229180d95b03654c0a94b01e4ec0c93901e4cc0793101e4ac0992901e48c0792101217c0585b01215c0585301612c048470120fc0483d0160ec058390120dc048350160cc058310120bc0482d0160ac0582901209c0482501608c0582101207c0581302ad3c0ab4703293c07a4b03291c07a4301e8ec0aa3703652c0d94302a4ec0c92b01e48c0484f01612c0484701610c0583b0120dc0482f0160ac0482701608c0481f01604c03b5e01ad7406b5500ed4806a5601a95408a4a02291803a3e00e8f4099290264840482d0160a40482501608403b5e00ed4806a5601a9540aa4a02a91806a3e02e8f40d92902e4840482d0160a40482501608403b5a00ed5803a5e00e97403a4a02a91806a3e00e8f4069390264c40392a0364a40e92800e4980392100e0b4058290120940382102b17c0ac5701ad7c03b5e01ad6f2b35a01ad5c06b5601ad4c03b5201ad2c08b4a01ad1c06b4601a97c06a5e01a96f2a25a01a95c06a5601a94f2925201a92c0aa4a01a91c06a4603656c0d95302a52c0693b01a4e4069330264c40692b01a4a4069230364840485f01616c0485701614c0584b01211c0483f0120f40583b0160e4048370120d4058330160c40482f0120b40582b0160a404827012094058230160840481f01604c03b5e01ad7406b5500ed4806a5601a9540aa4a02a91803a3e00e8f40d9290364840482d0160a40482501608403b5d00ed6803b5601ad5403a5e00e97403a4a02a91806a3e00e8f4069390364c40392a0364a40e92800e4980392100e0b4058290120940382102ad3c0ab4701a93f2724b01a91f2624302a8ec06a3703652c0d94302a4ec0692b03648c0484f01612c0484701610c0583b0120dc0482f0160ac0482701608c0481f01604c0ac5f02b15c0cb5fcd4d6c0cb57cccd4c0ab4b02ad1c0da5b03694c0aa4b0328ec0da330125940495f01656c0495701654c0594b01251c0493f0164ec049370164cc0492f01648c0385ecbc15b2e046cb40fb2c03cca00db250340360b80581e00f17c03c5700ed6c03b5700ed4c03b4b00ed1c08a5f02296c08a5702294c0aa4b02a91c03a3f00e8ec03a3700e8cc0895b02254c0a94b00e4ec0393304e4ac0b92301217c0485b01215c0484b01211c0383f00e0ec0383700e0cc0482f0120ac0482701208c0481f0120780481304e04803d6f00f5b803d6d00f1ac03c6900f19c03c6300f18403c5b00f16403c5700f1440fb6f04adb808b6dc8cdb00fb67022d9412b6203ed5c03b4f00ed1c12a6f01a9b40ba6b01e9a412a6701a9940ba6301e9840ba5b04a95c03a4f00e92c03a4700e90c0ba3b03e8dc1296b0265a4129630265841295b00e52c0394303e4ef1712b02e48c0486f0121b40486b01219c048650121740485b01215c0485500e13c0384b00e1280384700e118038430120ec048370120bc0482b01209c0482301207c0481e01204cc90120235bc08d6b02b5a808d6702359808d6300f1bc03c6b00f19c03c6300f16c03c59022d9803b5e00ed380aa6f02a9ac0aa6702a98c08a5f01a97408a5b01e96408a5701a95408a5301e94403a4f00e92c03a4700e90c08a3902a5ac0a96302256c0895902254c0995100e52c0394304e4ac0b9230121bc0486b01219c0486301215c0485500e12c0384700e10c048350120bc0482b01209c0482301207c0481e01204c1381201f5a803d6600f17403c5900f15403c51022d7408b5500e96403a51026564099510121740485901215404851012124038410120b4048250120780c81202f9f80be7d00f5f403d7900f5d403d710331f803c7dc811f003c7a00f1e403c7801b1d803c7501b1d003c7200f1c403c7000f1a812c6600f17803c5d032df80fb7d03edf00cb75032dc803b4d02ad140ba6902e98403a5a00e95803a4d00e92807a49c7892003a4601a91406a4400e9040ba3a0328d80c9790565c40394a03a5240e94800e518039410324a40b9210121f80487d0121f0048790121d40c8720121c40587000e1680485900e1580385100e118048450120b4048250120780c812 17 131071 7 127 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x97c049a4a078cf3a07803bb021997ecb03640330e258406b6974d1ca620d1d288e8046819fc70fb06729639401c40cc0444ba924828d0a866042f8709dc03434130e0013 0x3c6ad7919803c5e00f17403b4a00ed1803a5a00e95803a4601e9140992901e4840384d0121140682a0120980481e03204804e7e0179f403d7d00f5e403d7500f5c404c7e00f1f76047c00f1e803c7900f1e004c7600f1d404c7400f1c803c7100f1c003c6ad7d19803c5e00f1741cb7d012dd403b4d00ed2803b4602ad140fb440129f806a7d01a9f004a790129d404a7201e9c75d27000e9680ba5900e95803a5100e9180ba450125f8049790125c80e97103a5c01594900e5040c92902e484048690121840385a00e1580384d00e12804849016120038460121140484400e1040c83a0120d80682a0120980481e03204805c6a01719803c5e01f16804c5600f14808b4d022d140ba6a03299803a5e02e96403a5202e94403a4d01292403a45012904099490265040c85a0121580684a012124048460121040c83a0120d80682a0120980481e03204805c7c0131e004c740171c00e970016120048440135b004d6801359007d6002f17007a6801a99003a400139f805e7d0135f806d7d01b5f004d7a0135e404d780135d804d750135d004d720335c75b570d695a80cd66d651f403c790131d403c7102f1780bc5d072df404b7502ad740ab5501a9f404a790129d407a7102e9a80ca6600e97803a5d00e9380ba4900e9080ba410125f8049790125c80e97103a5c00c959056544048690121840485d01a1680485901616004856012154048540121440c84a0121180c83a0120d80682a0120980481e03204806a4c01e9000394002696003a5000e57009958d5c5500395003f1f009a780269c01797c0165e00d9740265c00487c0161c006a5c0125400485c1cd5a809c5e02717408b5d022d540ea5e01a97406a5c01e96406a55d5094807a5101e9400ea4d03a9140996a0125480495000e5080992a0121780485d0120475656bd5559c0fc6703f17c0fc5702edac0eb6703ad7c0bb5b03ad5c0bb5302ed2c0eb470269a809a5a02694809a4a0268e809a320165ac0596a02657c0395e02656c0995a02655f5315602654c0395202652c0894a02651c089460264fc0793e0264ec0693a0264dc069360264cc079320124b40486b01217c0485b01215c0485301212c0d84a01211c048460120fc0483b0120dc048330120b4048210329300ba4001213003d6500f19403b5d02ad5403b4d02ad1403a4d02e9240ca4500e9040394d0265275114500e5040384d0121240484500e1040a83a0120d812b6c06ed800486c00f5b803c5904adb80ab6d03edb00ab6506ed880ab4d02ad140ca6d02e9a40ca6502e9874f16d0165a497165026584951550121b80486d0121b0048690121974e0620121840586002a0e80483602adb00486c01618003c6ad3119803c5e00f17403b4d02ad1403a5d03a95403a4d02e9240ca4500e9040395a0265640395600e544039460265140384d0121141583a0120d80ca5c01217015850d295a89756602717809c5d02ad740ab5503a9780ca5d03a9700ba590329574925202e9440ba5003a9340ea450165a89316600e5780395d00e5380994900e508099410264a80e9260121780485d012170048550561481583a0120d804811d4116f4d45703ed5c0fb4f03ed1c0ba5b03a95c0ea4f02e92c0ea4702e90c0ba3b03a8dc0595b24855f4b14f02652f4814702650c0993b03e4dc0b92f0264ac0e92702648c0485b01215c0484f01212c0484701210c0483ba580e8048370120d80482f0120ac0482701208c0481701204c09a600365b00996804e590059600139fb4657d00f5e404d7500f5c40ac7d0131d40eb7d012de404b75046dc404a720269c015a5a02a928049720165c40597000e5781595a04e5580395202a5280a94602e4f80c93a0324d80b9320121a40d85a0121580a84a0121180d83a0120d80d81a0120640581801205804815012050048110269a0049680139f005e780139d005e700265800487c0161c004e7e0179f74457d00f5e404d7500f5c413c7d0131d40eb7d012de404b75046dc404a720269c015a6a00e94815a3a0125f81597d05e5f00497a0125e4049780125d8049750125d0049720265c4099700565ab4316602a5280a94602e4f80c93a0324d80b93200e4b4048690121840d85a0121580d84a0121180d83a0120d80482132c0800481e0120740481c012064048150260480481101604005d6a00f59803c55022d7408b5501a97407a5901a95407a510565480394a00e1640385100f9f005e7800f9d003e700265800487c0161c003d6e0135a403d6200f58403d6000f16403c510125480394a0121b8048690361880486100e128038460360e8048360360a804826 17 131071 7 127 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d80cea067305184389c4bd4f5e40ceb8d7580b9e1d8e82acb554c32981d09868401408320400f8146f9925a492a048b14450122408fe287b083c8219c903f20092c0009 0x9a6002e90009a68df455005d6b0175aaf956701759803c6bde91ab78467ddd19804c5701315804c5503ed9c0fb5f022d740fb57022d5403b4f03ed1c0ba6bd9499f8025f01a9740ba5b01e9677f25701a9540ba5301e94403a4f02e92c0ba49d6491c03a4302e9040ba3b03e8df4616bdf856c09959df054c09951d1052c0394303e4ef3d12b02e48c0486b01219c0385b00e1640485701214c0385100e13c0484d01212c04847012114038430120ec048370120bc0482b01209c0482301207c0481300f19412c5600f15408b5d022d540ba4900e9040384d01211404e7e0135f803d7dde95f003d7900f5d403d7200f5c403d7000f59404c7e00f1f405c7c00f1e803c7900f1e004c7600f1d404c7400f1c803c7100f1c003c6502adf404b7500ed740ab5500ed340ab45dc89f404a790129d76e27100e9340ba4903291403a410125f8049790125cb56171d405c01594900e5040486900e1680385600e1340384a0121240584800e118048450121100384102a0e8048368300a804826012078ce01200f5d003d6400f1a00fb7c0121f00587000f5b804c65bd515412b6e06ed8808b4d022d140ba6902e9840486e0121b404865dd81881bb600179e004e74dd91b012b7c06edc34e1600121f003e7e00f9f403e7c0179e804e790179e004e760139d404e7400f9c804e7100f9c003d7e0135b804c6ede11b77746c00f1a404c6501318803c6100f18003c5904adf80ab7d03edf00ab7506edc80ab6d012d940ab4d02ad140ca7d02e9e40ca7502e9c77126d0129a404a65db0987642550565e4159710125b80496901258b55161d345800487e0121f40487c0121e404875dd41c8048710161c004859bec1280484602a0e80483682c0a804826012078cc0120175ac05d6a02b1ac0ac6702317c08c5d02316c03c5902315c1bc5502314c03c51022d9804b56022d380aa6b02a99c08a5f01a97408a5b01e96408a5701a95408a5301e9441ca4f02e92c1ca4702e90c08a3902a5ac0895b026564089530225441394b04e50c1392b02e48c0486b01213c0484b01211c048430120d40482f0120ac0482701208c0481f0120780481304e04806c6c00f1a00bc6400f18003a4c00e9000bd7c0175e00bd7401b5c00fb7c01a9f00ba700175ac05d6a01b59c05d66dc91af7146701b17c06c5d01b16c03c5901b15c0bc5501b14c03c5103ed9c06b5f01ad7406b57022d540fb4f03ed1c06a6b02e9a806a6701a99804a5701295804a5501a93c06a4e01a92c06a4701a90c0ba4201a8ec06a3703a5ac0695b0265640695301a5440e94b03a50c0e93b01a4ac069230121ac0486701216c0485901215c048530121440484f01212c0484701210c0483b0120dc0482f0120b40482b01209c0482501208c0481f01204c03a4000ed7003b5000e97007a58dbc95003a5003f1f00cb7c01edc36d27c0169e14a27401e9c005a640121f0058705355a94a56601f17807c5d022d7408b5501e9ab6326600e97803a5d01296403a5501294804a5101294003a4e01e92403a4201e904099590265440485d012164048550121476e56bdb159c0fc6703f17c0fc5701edac07b6a01ed9f6236601ed7f5d35e01ed6c07b5701ed4c07b5201ed2c07b470169ac05a6a01e99c05a6601e97c03a5e01e96c07a5a01e95f6b25601e94c03a5201e92c07a4a01e91c08a460128fc04a3e0128f41196b04656c1195303e52c0793b01e4cc0792b0264a40792301e4840486b01219c0485f01216c0485701214c0484b01211c0483f0120f40483b01e0e8048370120d8048350120cc0482b01e0a80482901209c0482601208c0482101207c0481e01204c11812022d136957c0135e004d7456d5c36647c00f1c00e97001217005850032120099480131536757c0175e006d7456d5c36647c00f1c00fb7c01a97007a5002e92003e7000f5c005d6001209012c6000ed8007d6e00f1a403c61032db80cb620329b807a6d01e92b6324601e8e808a360264a4079210121b40486501a0a80481e03204804e7e0139f404e7c0179e804e790179e004e760139d404e740339c804e710179c00bd7e0135bb6847d00f1e40cc7500f1c76546d00f1a404c6500f18764455032df80ab7d03edf00ab75032dc80ab6d012d9404a6e01a9b406a6c0129a404a6501298807a61d889800ba5902e9280ca4602a8e80aa360325e4159710125b8049690125880e96103a5800c92902e4840487e0121f40487c0121e4048750321c8048710161c0048590321280484602a0e8048360120b40682a012098048250120900481e03204805d6a00f59803c5d00f16403c5500f14408b5d022d5406a5d01296404a550129440ba4900e904099590265440385900e1440682a0120980481e03204803e7c0179e003e7400f9c006a6cd789800e9600121f005870 17 131071 7 127 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd383e1513030f623faec4cf30a7111184188083cee5d328dd98688cb1a558d00b99a5cc02e6015934ab8255c02707d37029b8046ce1e4a4ab8e4a96152081920070a0007 0x59680125901286c0161a0128640161839004402f1d40bc6a0331980ac5a02b1580bb7500edb80bb6ae78d9803b6202ad680ab560329240ba410368e40ba310125d40596a02e5980595a02a5580494d0165280b946012514129440124f40593a0164e40593802e4d8049350124d00593102e4b8059220121d40386e0161a81286600e1880585d0161680a8560161578f05401e1380584d01e1300584a01a1180584504a110058420120f80483d0120f00583a0160e40583802e0d8048350120d0058320160c4058300360b8058220125f0059700121f0058780121d005870e381100bc7a0331d803c6e02f1b40bc6500f1880bb7ae70dd80cb6602ed940ab5a02ad5803b4e00ed340da3902e8c40497d0125d40596a02e5980595a02e5580594a02e5180493d0164e8059390164e00b9360124d4049340164c40b92e016488048760121d40386e0161ab9806600e1880585d0161681c8560161578c05401e1380584a01a1180584201e0f80583d01e0f00583a0160e40583802e0d80583504a0d0058320160c4058300360b80582202b1f00497c0165c00387c00e1e00487400e1c004864e2c11003c6d00f1a803c6602f19403b7ae68dd803b6e00edb403b5a02ad580bb4e00ed340ca4902e90403a3a0368e415a3800e8d803a310125f40497500e5a8039660165680b9560165280b94600e4f40393a0164e40593800e4d8049350124d00393102e4b8059220121d80487500e1b80386a00e198038620161740585a07215805855e241500784e016128068460161080383e00e0f40383c00e0e8058390160e0038360160d41283400e0c80383100e0c00d82e01608806b6c01ed8005a6c0169a006a640169800582801209012d6b0135a804d6701359803c6b04b1a812c6704b19805c5f01717805c5d04ad9c12b5f022d7412b57022d5403b4f04ad1c12a6b03299c0ca5f01a97412a5b01e9640ca5701a95412a5301e94403a4fe6092c0ca4700e90c12a3b0328dc0d96b03656c0995903654c0995103652c039430364ec0c92b03648c0586b01219c0385f00e1740485700e1540585300e13c0584b0161240484700e10c058410160ec048370120bc0582b01209c0582301207c0581302319803c5e02ad9808b56022d5405b45016d1008a4901a8f407a3901a8d407a310264e4099310121140583902b5ac0ad6701319c04c6602317c03c5e02316f9645a02315c08c5602314c03c52022d9808b5e022d5805b4e02a9ac0aa6703297c1ca5b03295c1ca5302293c06a4d02292c07a4902291c06a4502290c07a410228e408a3502a5ac0d95b03654c0894b02252408943026504089390324ac0d92301219c0485f01616c0485701614c058390120d40482f0160ac0482701608c0481f0360780581301604803d6500f19403b5d022d5403b4d02ad2408b4500ed0403a4d02e9240ca4500e9040d94900e5040384d0161240484500e1040d81e01604803d6e00f1640ab6e022db408b6c02ada404b6505ed880ab6105ed8008b4d022d140ca6d02e9a40ca6502e9840d9690365840486d0161a4048650161840d81e0160480ac6a01319803c5e02317408c5500f1480ab6a02ad9808b56022d5403b4e00ed3408a49e209040ca3d02e8e40ca3502e8c40d9390364c4048450160e4058310360780581200f17403c5a00f15808c5502315003b6a02ad9803b5e00ed7408b4e00ed3403a3d02e8e40ca3500e8c40d93900e4c40583900e0c40d81e0160480bb6502ed680cb56022d2808b4602e99403a5e02e96b9025600e9480aa4e01292808a4602a9080c93902e4c40d92902e4840483d0120d40482d0160a4048250160840b81e0160480bb6a032d9803b5e02ed740bb5500ed480cb4e02ed080ba6ae389980ca5602e9578d24e02292808a4602e90803a3e00e8f40d92902e4840482d0160a4048250160840b81e01604808b6c042d8003b5d00ed6803b5602ed5403a6ae2c99803a5e00e9778a24e00e92808a4600e9080ba3e00e8f40c93902e4c40392a0364a41592800e4980392100e0b40382a0160a40582800e098048250120900382102e078058120329138845a0231580bb5a032d580bb4d022d2808b46022d140aa6a02a99803a5e02e96b8725600e94808a4e02e93408a3e0228f40c93902e4c40d92902e4840483d0120d4058290160840b81e01604b9445be4d15c0ab5b012d5c08b4fe48d2c08b47e44d0f8f25b03295c0ca4fe3092c0ca47e2490c0ca3f0228ec08a37e188cc0d95b03652c0d9430224ec0d9330324ac0d92301616c0485701213c0584b01211c058430120dc058330120bc0582b01209c0582301207c0d81e01604c0581204b5ac12d6704319c10c5f04315c07b6b01eda807b67032d9807b5f01ed6c07b5701ed4c07b4b01ed1c04a6b0129a807a6701299807a5f00e97807a5b01e96807a5703295807a5300e94807a4b01e92807a4702291805a3f0168f805a3d0365ac0d95b03654c0d94b01e4ec0793301e4ac0992901e48c079210161ac0486701217c0585b01215c0585301612c048470120fc0583b0160e8058390120dc078360160cc058310120bc0482d0160ac0582a01209c078260120940481f02e0780581301604812c5d04b15412b6a01ad9806b5d01ad5412a6a04a99806a5601a95408a4a02291803a3e0168e805a3600e8c8099290264840482d0160a40482501608412d6b04b59c12c6704b17c12c5701adac04b6a012d9c04b6601ad7c03b5e01ad6f8335a01ad5c06b5601ad4c03b5201ad2c08b4a01ad1c06b4601a9ac12a6a01a99c06a6601a97c06a5b01a95c06a5301a92c06a470168fc05a3e0168f40d96b03656c0d95303652c0693b01a4e4069330264c40692b01a48c0586b01219c0485f01616c0485701614c0584b01211c0483f0120f4048370120d4058330120bc0582b0160a40482701608c0582101207c05813e815af9f56704b19c12c5f04b15f9d36b032d9c0cb5fe6cd6c0cb57e64d4c12b4b032d1c0da6b03696c0da5303692c0ca3b0368cc0496d01259c0496501257c0595b01656804957ac85580595301652c0594a01251e3b1460124fc0593b0164e8049376ec4d8059330124bc0d92e01648c0592201219c048660121940585f00e1780585b01616805857e5c1580585300e1480584d01612c0584a01611f95046016117850440160ff8403e0160ec0583a0160df820360160cc058320160bc0d82e01608c0582201f5b00bc5402e9a006a6402e90007d6c0131b003c6003edb006a5c02e9400ba48 17 131071 7 127 11 2047 22 4194303
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc880e2246cd894641a241d061a80073f81929ac40aa131aed39685cb26397242b40a58c2aae31354484ac42009dc68e80c6e8b310c97c18be005d04278e0fa84407a0040 0x465b1dfa353be46600f8bc01f17403d35006a660074bc00e93803524803a4200d48201a534034a280b84d01708a01606402c08bc756f78aad6f0d59de02b1810c6f0218ce04317c0862b806b6f00d6d601eda8035b3806b6600d6c601ad7c035af006b5b00d6ae01ad4c03da9006b4b00d68e01a9bc03535806a6700d4c601a97c0352d806a5700d4a601a92c0352380796f00f2d601e59c03cb180795f00f2b601e56803cabbbd15600f2a601e52c03ca380b86f0170d602e19c05c3180b85f0170b602e15c05c2980b84b01708e01a0fc0341d80683700d06601a0bc0341580582900d04e01a08c02c1080781f00f03601e05c03c09c9256f91cad71b959e34ab1c6446f8c28cf17d17e2f22b80eb6f00f6d7164da8075b3c5436600f6c603ad7e291af007b5b01d6ae01ed4e279a9007b4b01d68eef08ea268b780796b88c2d511059e1b8b300796385c2be00e57803cadc2415a8342aef3055803ca980395200f296f24528084a3bc814677825a02e1bc06c3580b86701b0c602e17c06c2d80b85701b0a603612c05c2380783f01707602e0dc03c198d002100f03e01207405c0d80581901702e01205403c0980581100fcf802e9e00353a007e7c0178f801a9b005d3000487c00b0e00269c009caa00a9440134f002adbc045b680ab670116ca00ed3c055a680ab4701568aee89bc0353680ba6b00f4d2ee499c0353280ba6300f4c200e93c05d25bae24700748602a8ec0551bbb816b0132d2edc58c04cb0baa14b00728602a4edd289580b9230090de0121b4024358038690090ce01219401c3180386100709e0121340242580484700908a00e10c0241d80483700905e0120ac0241380482300903e01204c04637816c6d0118d600f1a404633808c650118c600f184045a3008a6f00d4da0229ac03d34808a6700d4ca02298c03d3081ca4f01749607291c05d2180896b0112d202258c04cb081394b02728604e4ac05c918048670090ca01213c024258048470090860120d40241780482b00904e01208c0240f80481300f8bc01f174045ae808b550074ba01e92403d208099590132a20121740242c8048550090a202b17c0562b807b5f00f6b601ed6803dabbad35600f6a601ed2c03da5007b4701568c01e97c01d2f007a5b00f4b401e95dda12b007a530074a401e92c03d25007a4701148c04656c08ca980a94b00f2760464e403c9980793100f2560264a403c918079210090be01216c0242b80485300909601211c0241f80483d0090760120dc0241a80483300905e0120b40241580482900904e0120940241180482100903e01204c0363780bc6d00d8d600f1a403633806c6500d8c600f184035b7808b6d00d6ce01ad94055a780ab4700d49e01a92c05d25006a4700d48c01a90c0351d80aa3a00d46e01a8d8034b580696900d2c6026584074a580e94301527601a4ac034948069230172420121bc0243680486b0090d201219c024328048630090c201213c024258048470090860120ec0241b80482f00905a0120ac0241380482500904601207c02409803c690116da022d9403532803a4a00748c0265a404cb080c92901724200e1b401c348048650070c200f5a401eb2803c690078d000f195d8a32003c5e0078ba072d9401da6803b4a00768c02ad14055a2007a6900d4ca00e96805d2c803a560074a200e91805d2280e96902b29200e5040649480b9210090f201219401c2680484900908a00e10403e2d008b4d01168a00e93404ca480994100909a0121240242280484100faf001a9f003d3800485c00b0a001f17803e2e80ab5d0156aa03297803d2e803a4e00748403256408ca880485d0090aa0335a5d7ab4006d6500dac800f1a5d723280bc5e0178ba072d94055ae80ab5500f4d2eb49a003532806a640074bc00e97401d2700ba4900748402e904074b480c95902b2a20121e40243280485e0090ba0121700242c8048550190a401214402c2800ac5f0158ae03ad7c05dad80eb570176a602ad2c055a3809a5a0134940268c804caf80395e0132b602656804cab8139560132a600e54804ca580894a01328e02251804c9f80793e01327601a4e804c9b80693601326601e4c80242f80485b0090ae01214c0242580484700907e0120ec0241b80483300905a01207c0240e809a70007ad2ea959409e32811b6901d6ca0269a001d29015a3a0132d20265a00acb281796401529402a51805c9f00c93a01926c02e4c801c968048790090ca0120840240e80481900902a0120440aeb7003c590072940121a4024308048550116da022d9403536807a6900d4ca01e98401ca500386d0070d201219401c30803d69007aca04f19408db480eb650074b400e5d5d40ba0039690072d000e595d38b200394a01528c02e4f801c9d00c93600726400e4b40243c80486500703a0120640240a80381100d6f801edc008cbe0069780232e801a5c1d22b4011d640234d001a99001eb4ba55650278ca01eda408db4006b6500d6c8032d7805da9015a5a01746401a5a4034b400c9650232c800e578064ad3a31560072a402a528054a300b92d0090f20121940240e80481900902a01204401e2cbb645576a6aa02ad3c055a3bb32597644aaec093c05d25bac24701748602a8ec0551bbab159752296e9850c0549dba212b0172460121a40242a80484f00909601211c0242180483b00906e0120bc0241580482700904601207c02409803e75007aea00f1b405632803c5d0158aa00ed7405dac80cb550076a203696401d288049750072d400e59801cae80395a00b2b201656001cab0049550092a800e54402ca500a94600b27404a4d806c970059220090ea00e1b801c3680386c0070d400e19802c328128640070c400e17801c2e80385c0070b401616402c2c0038560090aa01215001c290038510070a001613402c2500a84600b08ae501100941f00583a02506c0160c806c17005822007cfc00f5a40963f00ac7d0258f802b1d40de3900ac5d0158aa032df405dbc80cb750176e20369e406d3881297e0092fa0125f002cbc80497500b2e40165c402cb800496500b2b404a55802ca500a94600b27404a4d806c970059220070fc0121f401c3e00587a00b0f20161e00243b0048750090e800e1c801c388038700090ca00e17802c2e80385c00b0b404a15802c2a8128540070a401613402c2500a84600b08ae4c1100941f00583a02506c0160c806c17005822 17 131071 7 127 11 2047 23 8388607
def cc_33_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb015af02ae02a199a180a1019f839f809f809d059c8199079900990098029800918d80235e44509b431b263a0b360a020a000785078004860480048000090000 0x3e146a7c08cc01f17803e2e808b5d0116aa03a99803d32bdf25e00f4ba00e93803d24803a4200f48200e90003c9500485d0090aa02e13405c2280b8110078c000ed8001eb0013b5000fadc01f5b407637003c6901d8c405f18409e3000eb6e0076d203ad8801db0803b607ba6b4f70d5803da7007b4d01d4dc03a98804526808a4500909a01211405c1e80b835019022f68951e913200ea4c007480f5cdb1eb1360099600170d8036181e892a3d43447a04c800e9200752200994801b09002e111e891a00b8340078bc00f174075ac80eb517a4692f40d05e792f010a5202149a04291405c2680b845017022f6517dec22dbd54577a68a6042d7c085ab810b4f02168e00e97c01d2d803a5a0074aef3895801d29803a4f01d49c00e93401d1d803a3700725402e17c05c2d80b8570170a602e13c05c2580b84701708602e0ec05c1b80382f00705600e09c01c1180b811830adf0595ae0aab5412567806accff958dfe237803c6b7f28d4fd519df5233003c6300f8be01f17803e2ebe636f7c86cef8cd7c045aebe23570116aa00ed3c0bda380ea6f00f4d6f789a807533bdb26600f4c600e97c01d2f003a5d00749e00e93803d25807a4900748600e90803d20bcd24000f47603a8ddde89500b86f01b0d602e19c06c3180b85f0090ba03616c02c2c80b8570090aa03614c02c2880384f01709a03612c05c2380b8450070860360ec05c1b80782f01705602e09c03c118d1011015ad402b5980563700ac6a0158cc02b18803e2f007c5d00f4d402a99801d2e807a590074aa01e94403d26807a4900f48a01e9040242e8058590090aa01614405c2680b84901708a02e10404c0880ac5f0158b602b15c05629807a5f00f4b601e96803d2b80aa5600f4a601e93c03d25807a4700f48602a17c0542d80a8570150a602e13c05c2580b84701708601e0bc03c1580782700f046026044056b780ad6b015ace02b58c03db7807b6b00f6d401ed9c055b3007b6300f6be01ed6c03dab807b5300f2de01e5ac03cb50079670152cc01e58c03caf80395e00f2ba00e57003cad80795a00f2aef2c55803caabca15400f2a600e54803ca280793f00f27c01e4f403c9680a86f0150d602a19c0543180b85f0170b602e15c05c2980783f00f07601e0dc03c1980982100f03e01207403c0d80581900f02e01205403c09805811015ade02b5ac056b380ad630118de0231ac05635008c670118cc02318c0462f803c5e0118b60431680462b808c560118a600f148045b3008b5e00f69c02a9bc03d3580aa6a0154ce02a99803d3180ea5f00f4b603a95c03d29807a390150de02a1ac0543380a8630170be03616c05c2b80d85301109e0121340442580584901108e0121140442180584101106a01e0bc05c1580b82700f04603e04403db4006b640076b800ed41df8b200795878c2a8f111f0035be007b700234f801a9c1df0aa3c245400f6b001ad500352c011a5400f2b0f045500642c00b854 16 65535 7 127 11 2047 23 8388607
def cc_33_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4cd40c67c41c219f296496094180a8008007e17837807427407027006e14174003843612682221280e2064041021001 0x200b3a3f35748008d800f17003e2a3ff3447a64a001e92001d2200994801b09002e111feabc007d687f0ac8fed19003d3400ea6400748001e98003d243fb4660078cafe917801e2e808b5d0116aaf849a9ee933003a5e00749c01e92401d21003a41007480efc4a801c268048451a8022022db0034b000486c00b0c000e8c003ebc3f85747eead000f1a1fb1be00ea7c00f4e000e93001d200099707dc4c0fc09b0085303ec16000fad8fc0981f71b6010b607d86c000f5b801eb6807c6900f8c2fd1165f9a28bf236e7e26c4022d34045a2bef26e00f4d2fb498803d30807a607c04b4f7095801d273eb16277c2540121b4024328d20110116d801a5800243600586000f4c0fa55a1f42b2003c687ce8c8022d7003d3400ea6402148001f16003d2c016d7c011af00235d00b6b83e547c0078e0022d5008520008b640214a00431b0045ae00ea6c02148000e90001d30003b4c 12 4095 5 31 11 2047 23 8388607
def cc_33_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9702407900220858c15c152154414920e503804dc12e24b802e00b802b0c9c42508940250080520007041c00700171409502000410100001 0x10795e00beb43f85640078d106519007532007a40007af0fe15d009eb841c5688288f800f1c003d34007a40846cf50859da102bd41f57600fadc01f5b408636810c6500f6f403add801db7003b6d0076d800ed7803dac803b5200f6a201ed4003d1d41d17e00f2f506c5d803cb900396e0072da00e5b001caf00795a00f2b201e56001ca900795100f2a001e528084a300792d77a2580121b402c3480486500b0c202e17405c2a80982100f03a02e06405c0a80781100f4c105d5e1fc2b241946401d4c8f649020123241767c822ce8fd15d003e2c003c507b04a000e93003d203fd56d7eeacafe119a08a32807c5a00f8ac022d34045a2803a4d00f49200e91403d2080484d00b09201211402c20807a587ae4610455a200ab041447c8266f803a9f1ea9200099700170f80361c2058b000f86c80c0c0022db2050b001b86c80a0c001a5800643040b36c8146c001a9b20403600c86000bad803e9b00dd3040806080c6d9014d800653600c9600090d90455ba002b6c1046e81e8db038db8045b6808b6c0116cb034d8a06137006a6d8122c401a5820383700486d0090d80161a402432c0406200b0c2016182012363d4240 14 16383 6 63 11 2047 23 8388607
def cc_33_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa380a301a085a0809d869d80988a7f337c8578887880788076057600760073065d2c5a065a0059025489548054804b9240962ca80c4108870880058603050006 0x10f91b001ebc43d57481e8f801e92004ca443b57c007ae001f1f001e3c3f84740078e000f9f003f3c3f8674007ce10e51b001e30013b7c01d4f801e9c004cb8007d6f00fadc01f5b621a37c4246d8808d600f1a61fa33c034658788c600f1861d22dc384570276de022db409db3808b650276ae04ed3c09da3807a5b00f4b201e94407527807a4b01d48e01e90c03d1d80ea370170de0121b406c358058690170ce01219406c318058610170ba03616c05c2b80b85501709e03612c05c2380d84301b07602e0dc03c1780b82b01704e01e08c03db8009a7000f2f001e5c1fd8aa006b7c00f6e00269c2110be0079787f02e90cc5b2180b2003d68868ac90cd1d001e34422464862af800f5c009e3e003c787f08e90c119001f3d436676007af50d55d801eb7003d6d0078ba04315403dbd00eb7600f6d200ed8801db0803b6000d6aa01e8ea190bf00797a85e2ec01e5c801cb500796900f2d000e59801cb10039610072c000e55803caac2615400f29404251803c9680386d0170ca00e17402c2c8048550070a202608403c0e80b81901702a01e04403db400eb648522e801e5a2078b200a9440112d90b059215a3e00eb7c00f6e00269c003cbc3f81748502c8fec550054a2007d6e00fadb03d1b5fc232c2945d8508aa022db4045b2807a6900f4c201e96403d2880486d00b0d201219402c3080b85d0170ab0015a9fc2b3003c6a7f68cc022d74045aa807a6a01d4cc00e97801d2e803a4e00748400e90401d2000792a0090ba0161640242a80585100709a02e11404c0880ac5f0078b602b15c01e29808b5f0116b6022d5c045a9803b4f011696022d1c03d2f807a5b00f4b401e95c0552b007a5300749e01e91c01d21807a3b00f46e01e8cc0542f80a85b0150ae02a14c01c2780b84b01708e00e10c0441f80883b01106e0220cc03c1780782b00f04e01e08c04c08c2d56f007ad70a959c01eb1810c6f0218ce00f17c0862b807b6f00f6d601eda803db380eb6600f6c600ed7c01daf007b570076a600ed4803da5807b4700f47401e5bc03cb580796a00f2cf09c59803cb180795784c2ac01e55403ca680794b00f29401e51c044a300794584a28801e4fc03c9f00793d00f25a02e1bc05c3580b8670170c600e17c05c2d80b8570070a602e12c05c2380783f00f07601e0dc03c1980982100f03e01207403c0d80581900f02e01205403c098058110076b801ed420f0be41c1740072b805e55003ca8013c7c00d6f801a9c2110be00487c00b0e000ed4001cb60079580072a0efc4b003db8009a7000f2f001e5c001cae3be12c 16 65535 7 127 11 2047 23 8388607
def cc_33_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf665ec03cc37980ef11accb560e946d2819d22d3a568f91ef22061aab5786594ae75503278a499693012409f9425e645183f30703071c0d041220009 0x9f3d013e76027af404f5d809e3b003c6e0078bc042de809dbb013b6e00d6da03adb003db4806b650216c401ed8403db0003b5e0076a401ed240851d01097a0272ec04e5b8084b681796c0112d401e5a403cb40089660212ca022590084b100796100f2c000e578084ad0179560072a40424b4024368058690090ca01618405c2281c82100903a0160640240a8058110076d800ed7001da83e116400f2b117455009e3e003b7c0076e000ed7004d3845b17c00f2e0f805522e2b5c5a5670218ce04317c0862b807b6701d6cc01ed9403daf803b5e00f6b601ed5c03da9803b5200f69601ed1c03d1d00796d00f2ce01e59403caf80795b00f2b401e55def0ab00795300f29601e52803ca380a94600f25a02e1ac05c3380b85f0170b602e15c05c2980b84b01708e01e0fc03c1d80783700f06602e08403c0f80481d00f03601e05c0240a8078130078c000f5c001e3c003c707ba2a801e5222c0a2003e7c007ce000f18009dbe009a708ac2f801e5c1ee0a2007d6f00fadc01f5b407637806c6b0078d201b19c07631803c618ae8b715515c075b780eb6e00d6ce03ad8809dab813b4f02768e03a5bc074b700e96d00f2b603a53c03ca580e94a01d28ef6c51803ca180793b01527403a4dc0549b00692d0170de01a1ac0343380c8630190b602e15c05c2780c84b01708e03210c0641d80b83701904201e07c0240e80b81b01702e01205403c09803d6e007ada00f1a401e30803c590078a203a988074b680e96501d2ba03a55401ca500394600d25a03208401eb7803d6b007ace00f58c01e37803c6b0078d400f19e29a33003c630078be00f17801e2e817b6f02f6ce00ed7c01dab803b4f00769400ed1c01da300e96f00f2d603a59c03cb180395b0072b400e55c01cab00395300728e00e518074a280793b01d26e01a4b405c3780c86b0170ce03218c01c2f80385b0070ae00e14c01c2780384b00708e00e10c0641d80b83701904201e07c05c0d80b81700f026f3c4d001eb7003d6d0078d200f18401e2c803c518a26dc042d88085ae810b5500f2da01e59401ca680394a00728c01e515e70a200792d0170ba02e15405c10803d6f007ad600f59c01eb1810c6f0218ce00f17c01e2b803b6f0076d600eda801db3c503660076c600ed7c01daf003b5d00769600ed1c01d1d00796f00f2d601e59c03cb180395f0072ba00e56c01cad0039570072ac01e555e68aa00794b00f28e00e4ec01c9d00792d0170de02e1ac05c3380b8630070be00e16c01c2b80385301709602e11c01c1f80383b00706e00e0cc05c1080781f00f03601e05c03c09813c7c00d6f801edc004d3842217c00f2f0fe05d001cb843415c8322a800f5a6272b2810c6500f6f201ede0035b280eb6401d6bc01ed4803d1d00797900f2f001e596250b243215e00f2b507455803ca900794a01528c01e4b405c3a8058690090ca02608403c0e80b81901702a01e04401cb64491640072b801e562000aa0039500278f803adf003db8009a700072f801e5e1fc0ba0039700072b912055207a36803c697f08ca00f184045b6808b650090da0161a4024328058610170aa01e982002b53f85668928d512119803e2f007c5d0116ba022d5401d2e807a590074aa01e94403d24807a410090ba0161640242a80585101709a02e116262b5c4b5670218ce04317c0862b807b6700f6be01ed6c03dab807b5300f69601ed1c03cb3c4a16600f2ca01e57c01caf00795b00f2b401e55e238ab0079530072a401e52c03ca500794701128c01e4fc03c9f00793d00f25a02e1ac05c3380b85f0170b602e15c05c2980b84b01708e01e0fc03c1d80783700f06601e07c0240e80781b00b03201e05c0240a80781300b02201eda001cb401396400f2c10c45720a0aa007e7e00fcfb1155f401ebcc21575007ae20431f40863a807b6a00f6d201eda003db080eb5e00f6a401e8e803cb500796900f2d001e58403cb042f15e00f2b506c55803ca900794a02128c01e4b40243e8058790090ea0161c405c3680b86501304201e07405c0c80b81500f02200f5f220a3c41047400fad401f59a1da354394668208acfe1154045ae808b5500f4b201e9440242e8058590090aa0161461f22a44157c007ae0fe11d218232003e7c838af90411b21ea30013b7c01d4f80265c005c3e00d870 15 32767 6 63 11 2047 23 8388607
def cc_33_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xad054c3a960d0899f093e027424dc39b8137026e04cc4988525324a0484472f8d445a413480619ea381460264a4c808e2ce4e1c8035103eb05c8002e 0xd4e0fe05d001eb6803d650078d200f184045b6808b6500d4cb16c96a2b12b00486d00b0d201219402c308db0118f22c91f11f00863800eb7c00f6e00269c1fc0ba4281648902a802a510086b64761600090d80161823c9b64751600090d80161800753647416000b0c11d8db23a9b0006a6c8e84c00465b002c30007e7c7eeaf90e51f0055be47a36c8f06c10309b23b9304731708e42c00121f002c3847047c0218e10885f001cae003e7e007cfa00f5a401eb0c8d47e0278fb2311f009e3ac8b4720278ba04f156441bf006b7d01d6f801ede4035bac8637200f6e201edc22d1b54553660076bc00ed4a41139009a707864751fc5fa3f0bec7d17c8f62f401e5e403cbc4711768422eb00c5d2378b900797100f2e112c5aa1c0b300395e86c2ba00e572150ad3f515683e2aafa855001ca900a94a01528cf0c4b40243e8058790090ea0161c46c81080481d00b03201205402c08803b5e0076a4f088e801caf00395a0072ac00e54809ca700894a01128c04e509e10968d802100903a0160640240a80581100d4b0f044b001e2f003c5a0078ac00f148045a6808b450074bc00e94a358a53c112a00909a016124024228058411ae02200f9d401eb7013c558da8a800edb801db1007b5900f6b001ad54075aa009a5878047400e5b801cb50039660072c401e56403cac46c1558d42a802a528054a33c012d00b0b20361600242a80b8541aa04201207402c0c80481500b02204f1f0035be007b700134e11a05f003cbc3e817400f2e000e571f38aa46645d0078b2fa115401e28813b4e00f47201217402c2c80485500b0a202e0d401eb4c675650278bc01eda403db4006b6501d6c805ed78085a9007b4902147401e5a403cb40109658ca2c800e578084ad3e61560072a40424b402c3480486501708a0720840240e80581900902a01604403db4006b6402d2d801e5a2318b20079600072b8f94552312be803d79027aea00f5c409e2b006b7d00f6f201add403db8810b6a0276cc05ed78085a9010a3a0272fc0425f40b4be00897a00f2f201e5e0044bb0109750112e80425c803cb88079700212d404e59801caf01095a7c82ac00e548084a280894402125a0121f402c3c80487500b0e20720840240e80581900902a01604401eb5013d660278d404f19801e2d010a6a0274cc00e97801d29003a4d02125401213402c2480484500b08207204401f3d013e76007af404f5d809e3f003c660078ac042de809dbb003b6e0076c400ed7403dac806b550076a20428e8084bd0139760072dc00e5a801cb30039620072bc00e57401cae00395a00f2b201e56001cab0109558c02a800e54801ca880395002128a0225100849680385d00b0b201215401c2881c82100903a0160640240a805811 15 32767 6 63 11 2047 23 8388607
def cc_33_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe685e680e680e386dc8ebe3da3b59d8c833562c162805d8a4f9c4a8a4903401224b720091595108a108010010c870c0108870801070206810288028002010004 0x24fabc006d68023ac80469a003532006d78023ae92755a24e1be006a7c0234e001b5b808eb6806c620238c200eda401db0806b4e00d69a01a9b803531008a4d01148a01213402422811d6f023ad72815a808eb3811d66023ac72791bc01e35c9b4670078c601b17c0362f006c5d03d6de07ad9c08daf808b5d0236ae022d5401da7817b4700d4de0469ac08d35006a679344cc04698c01d29803a520074a200e93c01d27006a4d00d48e01a91401d21803a4202347601a8ddd183780c86b6720ce03218c08c2f80485d0190b601616408c2b8048550190a601614401c2780c84b56808e00e10c0641d81e83701905e01a0ac0341380c823015ade02b5ac056b380ad6300d6de01adac055b5006b6700d6cc01ad8c035af806b5b00d6ae01ad4c034b780696b00d2d401a59c054b300696300d2be00e578034ad80695a00d2ae07a558034a980395200d28a01a4dc0349b00693500d25a02a1bc0543580a8670150c603217c0642d80c8570190a601a0fc0341d80683700d06601a07c0240e80681b00b03201a05c0240a80681300b02202ada8055b3008b560116aa02a9a805533006a3501108a0120f402c1c80483500b06202b5bc056b580ad67015ac60231bc0463580ac6a0118ce02319804631808c5f0078bc02316e4ba2d008c570118ac02314c01e29008b6e0116ac01ad380353780aa6b0154d401a99c0553300aa6300d4be04296c0352b810a5300d46a02a1bc0543580a8670150c603e17c0642d80f8570190a602213c0242680884b00b09202211c0242280884300b0820220d40641780682b00d04e03208e772b7cec56b9aaacf34958e68237cce46799a8bf33115c035b7811b6b9926d401ad9e631b3011b6300d6bf310d7808dad806b570236a7304d4808da5806b479744b4ef08c808cb780696b9662d404659e560b30069630232be00e578034adca115a0232af264558034a980395200d29726052808ca3c9614677825ae881bc06435b380670190c6c5017c0642dab30570190a603212d1e82380c83f00d07601a0dc0641980681f00903a03206c02c0c80c81700902a01a04c02c08c0f45d0078b2fe115401e28808b5d0116aa01217402c2c80485500b0a200f5e648ab2813c6500f6d201eda0035b280eb640076bc00ed49e391d00796900f2d1250596498b200395e85a2b4ff055801ca900a94a01528cf1c4b402c348048651be04201207402c0c80481500b02204f1f0035be007b700134e10885f003cbc3f817400f2e000e571fd8aa003b5c0072b8f184b2002353f84660078b400f158045a6808b458ba4d516099801d2f003a5200749c00e935e309500484d00b09201211402c208de011007cfa00f9d648abb003d750078da04f19401e2e813c558b86f515cdd801db7003b620076bc00ed7401dae007b5900d6aa00ed4801da8803b5078a4751305ea1d0bb00396e0072da00e5b001cb50039668402cafe459001cb100395e0072ba00e57001cad00795900f2b000e55a480aac8f1540072a400e54401ca800a94a01528cf144b401c2e8058590090aa00e1446e81080481d00b03201205402c08c8a37c90e6e12149c2408be47c1788f42e91c05c001ca63f21440276b404ed5801da7003b427884740225b809cb50139660112c404e56809cab00394e856294fd851801ca13c412d1b804201207402c0c80481500b02204f1f2449be010b709084e12005f0084bc4781740212e000e571f88aa3f014400fcf9228df2449b800ea7001d2f10305d1f78a23ee14490e8f80431c0035be48327000f2f11dc5d1f68aa4761247d82a91d44923a09248547c9088e003adf2419b80099788e42e8fac55239892003c6000fcf800f182409be480370 16 65535 7 127 11 2047 23 8388607
def cc_33_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xde86dc05db81d58cab55a708a20aa200a2009814891e6db765906580620761815d09580a3f323c063c0039063900368534842e0d2e002e002610083c00100000 0x12fd1f0035be011b700234f801a9c001c92011b6800d6c801a9a008d3200392400724801ad98035b2803b5e0076a402697404d2a811a3601346a0264f404c9a80792a00f24d3015bc01eb5cbe567007ac72f51be5e233803c5f02f8ae01adbc075b5cbb36a00d6ce03ad98075b1803b5f0076bc03ad6c035ab803b530076a403ad2c035a3809a6f00d4d60269a804d33cad26600d4c600e97c01d2f009a5d00d4b602695c04d2a803a530074a401a92c04d2380996f0132d602659c04cb180994b01328e0264fc03c9f00993d00d27601a4dc04c9a80993300f26400e4bc01c9680992b00f25402649c04c9300392500724801a48c0ac3780c86b02b0ce03218c01c2f80c85b02b0ae00e14c0642581584701907e01a0ec0341b80c83300d05e0260ac02c1480982700d04601608404c0f80981b01302e02604c04d2c00396c96e2c800e570034ac0119540072a002a51009e3e006b7c0236e000e5f0034bc0119740072e000e5725b0aa00a944023ad404759a5ba354b646600d8bc01b174045ae808b5500d4ba00e9640352a803a5100d49a01a9140242e8058590090aa0161440642480c8410158b602b15c045ad808b5701169e022d2c045a3808b4300d4b601a93c03525806a4700d48601a8fc0351d806a370150b602a15c0642780c84b01908e03210c0441f80883b01106e0220cc0341780682b00d04e01a08e5cab5cb85670278ce04f17c09e2b806b6b00d6be01ad6c035ab806b5300d69601ad1c04d2d0069670232cc01a594034af80395e00d2b601a568034abcb515600d2a600e548034a680694b00d29401a51c044a300694596828801a4dc0349b00693500d25a0321ac0643380c85f0190b603215c0642980c84b01908e01a0fc0341d80683700d06601a07c0240e80681b00b03201a05c0240a80681300b02201b5a8036b34b146a95e8cc04715808e2a808b5d0116aa01a9740352a811a4902348201217402c2c80485500b0a32c55f001eb8006c7c0078f00471d001e380099480234c000f9f00373c011e74007ce12bd1b001e30013b7c00d4f80469c0036b7006d6d0078d200f1840352e806a550132da02659402c3480586100dade01b5b8036b6811c6f9648da0471ac01e34811c670238ca04718c01e30cb045b95c8ae046dbc045b6811b670116ca04ed5c09da7813b4700d4ba01a95c0352a806a4f02349601a91c08d21811a3b00d46f2b452808c3780486d0190d60161a408c338048650190c60161840642db3c05762a09e03212d5a82380c84301907604e0dc0641780682b00d04e03208c08db4006b640076a12905d0034b40119649548f801adf008db80069780232e928c59008db4006b6400d2d12a0590044a201697c00d2f00225d0034b8006b6600d6ca00ed7801da901195600d2aa01a528044a301193600d26a01a4b40240e80481500dadc01b5b408e36811c659488bb28d154045b6808b6500d4da01a9940352e806a550090da0161a402432805861956ade00f5ae54ab3803d6394e8df29919c01e2f817c5700d6de01adae529b5006b6700d6cc01ad8c01daf803b5e00d6b600ed4c01da9006b4b00d68e01a5bc034b580696a00d2cf288598034b18069570232ac01a554034a580694a00d28e0225180349b80693600d26a01a4b40643780c86b0190ce03218c01c2f80c85b0190ae00e14c0642580c84700d07e01a0ec0341b80683300d03e0120740340d80581900d02e0120540340980581193eadb27559408e33011c6500d8b401b158045a6808b4500d49a00e92403522803a4100909a01612402422805841 16 65535 7 127 11 2047 23 8388607
def cc_33_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x93cb93c0938193809341914891409140908383367ed17b0f73207108699e68065daa522e45344386420635b23406328625b4228c147914400f5401f600460001 0x270a3e4e047000d6f937cdc008cba4a316496c2a802a512398960058180090293755b26dab6006e7c93aaf92bd1f0055be4dc36c03d6c13689b008d304d847c9ae8e00465f001f3f003e7d007ad200f58675a3f013c7d9d48f804f1d674a39013c5d0278ab398df8035be806b7c00f6f201add6721b9007b710236e1328daa639b3003b5e0076a52f8969e19194e217e0232fa0465f26f0bd00697900d2f13645d808cba8119749ac2e401a5c4034b84b816a95c2cc00e57a548ad49b1560072a402a528054a33c312d0090fa0161e40243a80587100903a0160640240a8058110076bc00ed4801d2d3c22320072bc00e56801cab00395202729c022528044a301394278425a01207402c0c80481500b02200e97801d2900395a01724400e17801c2d0038560070a40121380242500484600908402a0e80541b00b81d007cea00f5b809e2acd44540076dc00ed8803dac811b5800d6aa01ad5001d35009a5878046400e5b801cb50039660072c401a564034ac0119550232a802a528054a33c012d00b0b20321600242acd305400903a0160640240a8058110278f801adf003db801197c00d2f00465d0034b8008944007ad334559409e2f007b690236d001ad94035b2017b5e02f6a4046d265e92d010a3200d2d201a5a008cb28119640072bd29c5680f4ab00395202328a022510084968058690090ca04e1140240e80581900902a01604403db4006b640232d801a5a008cb200696099eafa00f5e409eba803d710278ac01adf403dbc806b7500f6e204eda809db3017b5e02f6a52f09680851901397e0232fa0465f0044bd00697900d2f00225d808cba8089740272e401a5c4034b801396a0272cc00e57a530ad01e9560072a40424b40243e8058790090ea0161c40240e80581900902a01604401f3d013e76007af404f5d809e3f003c660078ac04ede809dbb003b6e0076c400ed7403dac806b550076a200e9a801d2d009a5802146404e5e809cbb00396e0072d400e59801cb100395e0072ba00e57001cad00695900d2b000e55808caa8119540072a400e54401ca801092d0070ba0161640242a80385100903a0160640240a805811027cf404f9d809ebd013d760278ec00f1b801e2f013b7a0276ec04edb8035b6806b6c00f6d201ad9409db1007b610236c000ed7801da9011b4902f4b40428c809cbd0139760272dc0465b408cb600896a00d2d201a5a0044b30119650112c804e588034b08069600072bc05e5680bcab00395202328a0225100849680486d00b0d201219402c3081384500903a0160640240a8058110076d800ed7001da8009a5800d2b004655009e3e003b7c0076e000ed7008cbe006970996ad732959c09e33813c5f0278ae01ad9c035b3006b650236be00ed7803dad811b5700f6a600ed4803da5810b479764b401a5ac08caf80695b94a2b404655c08cab00695300d29602a52808ca380a94602326e0464d808c9a80792d0190d602e19c05c2f80c85b0170ae03214c0642580b84700f07e02e0ec05c1b80783300d03e0120740640d80b81700902a01a04c01eb8003c780078e0026920034a4011944007cf800f9c001e30013b7c0232f801a5c0036b7806d6e023ada01b1bc03635803c6900d8ce01b18c01e30cc845b98e8ae01adbc035b7006b6700d6c404ed5c09da7813b4700d4c403a928034ae80695700d2aa01a53c034a580694a00d28f268518034a180693b00d27401a4dc0549b00692d00d0de01a1ac034338068630190b603215c0642780c84b01908e03210c0641d80c83700d03e0120740340d80681700902a01a04c01eb7003d6d0078d200f18401e2c803c5100749401a5b4034b280394a00728c01a4b401eb7803d6b007ace00f58c01e37803c6b0078d400f19e62a33003c630078be00f17801e2e817b6f02f6ce00ed7c01dab803b4f00769400ed1c01da3003a5a00749401a5bc034b580696700d2c600e57c01cae80395b0072b400e55c01cab00695500729600e5280349d80693700d25a0321bc0643580c8670190c600e17c01c2d8038570070a600e13c01c258038470070860320ec0641b80681f00d03601a05c03409803d6e007ada00f1a401e30803c590078a330cdb80bdb1017b5d02f6aa00e92808cb68119650232ba04655401ca500394600f25a02e17405c2a803d6f007ad600f59c01eb1817c6f02f8ce00f17c01e2b803b6f0076d600eda801db3cc23660076c600ed7c01daf003b5d00769600ed1c01d2d003a3a0232de01a5ac08cb38069630072b600e56801cab8039560072a601a52c08ca380393700726c0464d403c9680b86f0190d602e19c0643180385f0070b600e15c01c2980c84b01708e00e0fc01c1d80383700706601a07c0640d80b81700d026046da0035b2003b5000d4d004699001c92003924 16 65535 6 63 11 2047 23 8388607
def cc_33_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0ceb1bda2bc982a8bb287127b6f702d62f55f4e5d87507543743f5032b324b81d9c1bc70eb50d0607d506070600060004c504c00385038002c301c400c40003 0x3b5a01169401ad1803533006a650074bc00e9480351f011a3d0072b40120f40241a80482d00904a00f5bc01eb5803d67007ac74051be80233803c5f0078ae01adbc035b5cff36a00d6ce01ad98035b1803b5b0076b401ad2c045a5006b4700d68c01a9bc03535cfe26a00d4ce01a99803531803a5f0074bc00e96c01d29803a5200d49601a91c01d1f803a3e00747a00e5680643780c86b0190ce03218c01c2f80385b0070ae00e14c0642580c84700d07e0120f40341d80583900d06e0120d40341980583100d05e0320b40341580682700d04a01a08c01eb7803d6b007ace00f58e89a37d124670078be00f15c075b7d1036b01d6cf434d8c01daf803b5b0076ae00ed4e859a580eb470074b400e5bc01cb580396a0072cf41459801cb180394b00729400e51e820a300393fa0627c00e4ec01c9d0039379fa26c00e4cc01c9900392d74c0de0361ad9f03380d8630070be00e16c01c2b80385301b09690011c1041f80d83b01d06e0360cc01c0f80381d00703601606401c0b80481500702600e04401f3f003e7d007ad200f5840563f008c7c01d6fa042de4075ba810b710154d405e5f8054be81797c0152f40225e4044bc0179760152ea05e5d0054b90089710112e002a5a8054b300395e0152b405e55801ca901793e01527405e4d80549900487d00b0f20121d402c3881282100903a0160640240a805811015ad602b59c055b580ab6701d6be03ad6c075ab80eb530134da02699c04d32809a5f0114b602696804d2bcf42560114a60268fc0451d809a3701146602657c04cad8099570132a602651404c9f80993b01326e0264cc0543580a86701f0be03616c07c2b80d85301d07e0360ec0741b80d83301105e0260ac04c1380882301303e02606c02c0c809817013026016044056b500ad660158d402b1980462f008c5d00d4ba01e9640352a807a5101d49a03a9140242e8058590090aa01614406c2480d841015ad602b59c055b580ab6701d6be03ad6c075ab80eb530112ce02a598044b280895f0072bc02256c044ad0089579f22ac02254c01ca900894501127e01e4f80449d80693a01126e01a4d80449980793201125a02a1ac0543380f85f01b0b603e15c06c2980e83f01b07603a0dc06c1980881f00903a02206c02c0c80881700902a02204c02c08808d6f011adc0235b40563780ac6d0158d600f1a405633817c650158c600f1840562d80ac570154de01a9b405535807a690154ce01a99405531807a610154b602a95c07527817a4b01d48e05e90c0543780486d0150d60161a4054338048650150c60161840542d80a85701f09e03612c07c2380d84301f05e0360ac0741380d823015ade00f5ac056b3803d630156de02adac055b380ab630076be03ad6c075ab803b530134d40225bc044b580896a0112ce02a598044b180895702f2ac022554044a280893f00f27c0224ec0349d00893700d26c0224cc03c9900892d0150de02a1ac0543380a8630070be03616c07c2b80385301d07e0360ec0741b80d83301304202207c0240e80881b00b03202205c0240a80881300b02202b5b40beb280ac6602f8ca0231680462b006a4d00f49201a91403d2080484d00b09201211402c20808c5e0118ba03a9340752280995d00b032016044056b7817d6b9eaad405f59c0beb300ad630158de00f1ac0be33803c630118be0231780462e80aa6f03d4d603a99c0553180ea5f00d4ba05e96c03d2c80ea5700d4aa05e94c03d28803a4f01d49a05e92c0752380ea450074873d05a80543780d86b01f0ce02a18c07c2f80485d01b0b601616407c2b80485501b0a601614401c2780d84b01f08e00e10c07c1780d82b01d04e03608c7080880ad6f02fad605f59c056b1807b6f00f6d601ed9c03db1807b5f00f6b601ed6803dab80eb5600f6a601e9bc03d35807a6a00f4ce03a99803d31807a5f0074bc01e96c03d2d007a5701d4ac01e94c01d29007a3f00f47c01e8f40543780b86b0170ce02a18c05c2f80b85b0170ae02e14c03c1f80783b00f06e01e0cc03c1780482d00f0560160a403c1380482500f04601608405c08806b6d00d6ca05ed68035ab006a6600d4ca00e9780bd2d017a560074a401a8e80351b00482d00b05201209402c1080ad6f02fad605f59c056b1806b6f00d6d73c4da8035b3806b6600d6c601ad7c01daf006b5b02f6b401ad5c035ab006b530076a401a9bc03535806a6700d4c601a97c0352d817a5a00d4ae01a95803529806a3f00d47c01a8f40543780c86b0190ce02a18c0642f80c85b0190ae03214c0341f80483d00d0760160e40341b80483500d0660160c40341780682b00d04e01a08c056b7817d6b9f6ace02b58c055b781eb6b01d6ce02ad8c075af81eb5b01d6ae05ed4e7d13500a96f0112d73e05a8054b3cf71660112c605e57c01caf00895b9ec2b405e55e798ab0089530072a403a4fe7909f00893b93027403a4de7809b00893379226402a1bc06c3580f8670150c603e17c06c2d80f85701b0a603e0fc06c1d80e83701b0663800840440f80481d01b03601606407c0b80481501102601604401ebcced5650278ca01eda408db4006b6500d6c800ed7801da94c025a78e46401a5a4034b40119650232c800e57a558ad49e1560072a402a528054a33c712d00b0d20121940240e80581900902a01604409e3e006b7c00f6e00465f0034bc01197400d2e000f9f401f3aced576007aea00f1b409e32803c5d0278ab32cdea641bb003b6e0076c400ed7801dae803b5c00f6b201ad5401da9003b510076a000e9a801d2d009a5878a4652e45ea580bb00396e0072d400e59801cb100395e0072ba00e57001cad00695900d2b000e55808caa8119540072a400e54401ca800a94a01528cf144b401c2e8058590090aa00e1440240e80581900902a016046741be4e53709c62f93845e26e0ba4d81700276b404ed5801da7003b4297e494f108c8044b701396a0272cc02258809cad01395600729d2a852a4e0a300394278825a01207402c0c80481500b02204f1f2739be010b7003d2f93805e00f4ba4d717000fcf93a0df2739b80069789b42e93951f008638006b7c9be2f00465d00373e4e337c03d6e007a5923b0960058180090293745123a89600581800902936c4d23a096005818 16 65535 6 63 11 2047 23 8388607
def cc_33_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3a26607afa6d7987b098d1ad651791f9281dc390fdbc18d2975f93ae0393e64998b4986a1a6502166c2a35021a20ccb0c6305304291ad05a660f3c078003214130c0013 0x1eb5d1f5670278ce00f17c09e2b80eb6b01d6ce00ed7c075ad80eb570076a603ad2c075a3809a6d0134d602699c04d32809a4b01349402691c05523009a3f0134760268dc04d1980395f0072bc02657404cad8099570132aa00e54c01ca900994b01328e0264fc04c9d80993a01326e03a4d804c9980392b00725402649c01c9300992301b0d605619c01c2f80d85b02b0ae00e14c06c2581384701d07e0360ec0741b80d83301305e0260ac04c1380982301303e02606c02c0c80981701302601604401e2d808b5b0116ae00ed3c045a5808b470154b602a95c01d2780ea4b01d48e00e90c0451f808a3b01146e0228cc0542d80a85700709e03612c07c2380384301107e0220ec0441b80883301d05e0360ac0741380d823007ad604f19c01e2f813c5701d6d603ad9c01daf80eb5b01d6ae00ed4c075a580eb470132ce05e59804cb28099570272ac02655404ca680994b01129402651c044a3009945a3a2880264fc03c9f00993b00d2740264dc0349b00993300f2640264b406c358158670070be03616c0ac2b80385301b09604e11c0741f80d83b01d06e0360cc04c0f80481d01303601606404c0b804815013026016044035be007b7000d4f801e9e00353a007a700132500275bc04eb7009d6d02f8ba05f15c0be2a813b6f0116da04ed9c045b2813b5700769e04ed1c07537806a6d02f4d601e9a407533806a6502f4c601e9868d92d80ea5700749e05e92c07523803a4302747603a8dc0bc3780486d01b0d60161a40bc3380486501b0c601618406c2db4305700709e03612c0bc2380384301b07604e0dc1041780d82b01d04e03608c056b7803d6b015ace00f58c04637808c6b0158d402319c04633008c630116dc022d58045a700aa6f0154d602a99c05531803a5f02f4b603a95c01d29808a4f00d49a02292c03d24808a4700d48a02290c03d20808a350152d402a1bc0543580a8670150c600e17c06c2d80f8570070a602213c0242680884b00b09202211c0242280884300b0820220d407c1780d82b01d04e03608c07c08817d6f007ad605f59c01eb1810c6f0218ce00f17c0862b807b6f00f6d601ed9c03db1803b5f00f6b601ed6803dab80eb5600f69601ed1c03d37807a6b00f4d401e99c07533007a630074be00e97803d25807a4a00f48e02291803d1f807a3e00f47a01e4e803c950039280170de02e1ac05c3380b8630070be02e16c05c2b80385301709602e11c03c1f80783b00f06e01e0cc03c1780482d00f0560160a403c1380482500f04601608405c08806b6d00d6ca05ed68035ab006a6600d4ca00e97809d2d013a560074a402292804523006a3a00d46c0120b402c1480482500b04205f5bc01eb5817d67007ac605f1bc0be33803c5f02f8ae01adbc035b5d1736a00d6ce01ad98035b1803b530076a401ad2c045a5006b4700d68c01a9bc03535806a6700d4c601a96c0bd2d006a5700d4ac00e94c03525806a4700d47e01a8f80351e80c86f0190d603219c0643180385f0190b603215c01c2980c84b01908e01a0fc0241e80683b00b07201a0dc0241a80683300b06201a0bc0341580682700d0474c15bc01eb5d2b567007ac74a91be94a33803c5f02f8ae03adbe939b580eb67a486c600ed7e909ad80eb570076a7480d2c075a3d1e26a0074a52e88e80bcb780996ba382d405e59e8d0b30099630132973d85280bca3d1914601d27f4604f804c9dca113a01d26f4584d804c99c2413200725aea41bc06c35b4206701b0c600e17c06c2dab80570070a603612d2102382083f01b07603a0dc06c198e202101303e01207406c0d80581902b02e01205404c0980581100769c01a97403d2c806a5500f4a204e8e401ca500485d00b0b201215402c28813835007ad200f59401e2f011b6901d6ca04ed2401d2d0039690072d000e5968a0b201093e0072754044d801c9900392d00b0d201219409c2280381d00b03201205401c08803d7d007af200f5d401eb8803c5601d6fa046de4075ba811b710074b404e5f801cbe81697c0072f400e5e401cbc0089760072ea0225d001cb90039710072e000e5a809cb30039450112880424f801c9d50013600726400e4b40243e8058790090ea0161c401c0e80581900902a00e04401d35006a660074b402292804523003a3a00746c00e56808c1e80e83500905a0160a40241280582101d8fa03b1d401e35003c660238b403b158075bb00eb750076dc00eda801db3003b620236b404ed5801d3500397aa102ec00e568054ab00794e00729a01e53001ca500694600728b3f851001ca100793e00727a01e4f001c9d0039390072700464d801c9ad1113400726400e4c401c9800392d02309a03a1140241e80583900906a0160c401c0e80581900902a00e04404525008a4600f47c00e8e801d1b003a320072b40120b402c1480482500b04200e5680249100384a01508c01e0f801c1d0068360070640120b801c1500482600704400e0740763a803b6e0076cc04ed58075a7003a6a0072b402a55803ca700394a00d28c00e50801c9c80393800726b43c4d001c9680583901b0700120d68701a00381d00b03201205401c08811b6a01d6cc04e9a809d33003a5a00747400e5680241680582900904a01608409ebf003d660238f403b1d80762a811b7a0276ec00edb801db5003b660076c403ad5401d3500397a0272ec00e554044aa00794e00729401a51801ca100793e00727a01e4f001c9d0039390072700464d801c9ad0c13400726400e4c401c9800392d00907a0160e40241a80583100703a0160640240a80381101d6f801edc00353a00ea6400f6f003add00353e006b7c00f6e000e9f001d3c006a740074e00179f001eb600d8780090e801215002f3e015d7c0132e00121b006c30003d6f007adc00f5b401e2d803c590078a204edbc045b6813b670116ca04ed5c01da7803b4701d4de01a9b685135807a6901d4ce01a99684931807a61a104b603a95c01d27803a4b00748e00e90c09d1d80ea3700729541c1bc0243680d86b00b0d341819c0243280d86300b0c2ea017406c2db4005767e0aa00e13c01c258038470070860360ec09c1b82082f01b05603a09c06c11803d6f007ad600f59c01eb1808c6f0118d602b1a804633808c660118c6022d9801daf003b4e0154de02a9ac0553380aa630074be00e96c01d2b803a5301149e01a93404525807a4901148e01a91404521807a4101147202a1bc0543580a8670150c600e17c01c2d8038570070a602213c0242680884b00b09202211c0242280884300b0820220d407c1780d82b01d04e03608c01eb7803d6b007ace00f58c08637810c670078be00f15c03db7807b6b00f6d401ed9c075b3007b630076be00ed7801dab803b530076a401ed2c03da3807a6f00f4d601e9a803d3380ea6600f4c600e95c01d2b007a4b00f49401e91c04523003a3f00747c00e8f405c3780b86b0170ce02e18c01c2f80385b0070ae00e14c05c2580b84700f07e01e0f403c1d80783701706a01e0cc03c1780482d00f0560160a403c1380482500f046016086811b4006b640116900469a003532006b7c0116f001add00b5b8006a7c0234e001adb4035b2806a6600d4ca00e97801d2d003a560074a402292804523003a3a00746c00e5680641e80683500905a0160a402412805821 17 131071 7 127 11 2047 23 8388607
def cc_33_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa68a9f9c9c0e951c940492869184866d7c68712d6e4b6bca60ec5a5a535c52c24e914e804dc343e83cdc32e8324224782401208e199c194117c60c2f00ed0003 0x1d6ba03ad540352b008a4a01148c00e8f80241680582900904a01608401e3700ec6d01d8ca00f188075b300eb650156b402ad5801da7003b4d0072dd4e05980f4ab00794e00f29801a51a998a200793e00f2780464da9f09a00483d00b0720120d402c1880e82100b03201205401dae803b5a0076ac03ad5401d2f008a4a01148c01e8f80749500482d00b05201209402c1080e8110078da00f1a801e3300ec650076dc00edb401dad00ab5601d69c00ed3401d1d009a380072dc00e5980bcab00794e00d28c00e4f801c9e003936a7826800e0f402c1c80483500706203a08402c0c80481501d6d801ed800353200ea5400f6d003ad90075aa006a6c0074b80264a0035b6007b6000d4c803a950055af808b5d0156ae022d5401da780ab4d01568e02ad140752f806a5da744b601e9640752b806a55a724a601e94401d2780ea4da7049603a91c07522803a4301547602a8dc0942f80485d01b0b60161640942b80485501b0a601614401c2781284d01b09604a11c0942280384301507602a0dc0941780d82b01d04e03608c76008808c5f0078bc02316c0b62d008c570118ac02314c01e29008b5601d4be07a96c0752b817a5301149e01a93404525807a4901148e01a91404521807a4101146a03e17c06c2d80f85701b0a602213c0242680884b00b09202211c0242280884300b0820220d407c1780d82b01d04e03608c07c0880ac5f0158ae01ed7c03dad807b5a00f6ae03ad5803da9807b4b00f69401ed1c055a3007a5f0074bc01e96c03d2d007a5701d4ac01e94c01d29007a4b00f49401e91c0452300b85f0170b602e15c05c2980a84b01508e01e0fc03c1e80783b00f06e02e0d403c1980782f00905a01e0ac02c1480782700904a01e08c02c1080b81100d6ba01ad540352b006a5501149402291801d1f00482d00b05201209402c10803b5e0076a401a9580352a80aa4a01548c01a8f808d1e80482d00904a02b17c0562b806b5f0076bc01ad6e9a1ad006b5700d6ac01ad4c01da9006b4b01169401ad1c035a3006a5f00d4b74cc9680352b806a5600d4a601a92c05525006a4700d48c03217c0642d80c8570190a602a12c0542380683f00907a01a0ec02c1c80683700906a01a0cc02c1880682f01905a01a0ac0341380682500d04602b17c0562b80eb5fa7a6b603ad5e9d9a980ab4b01568e00e57a9b8ab536146a6a27d4c84d80942f80d85b0250ae03614c0542580a84702507e0360ec0741b80d8331d60420160640240a803d79007aca04f19408db480eb65a466b200ed4404d34003a5298047405e5d40bcba0099690132d002a528054a301793e95627405e4da1689900392d00b0d20121947481080481d00b03201205402c08d2d27002f2a804e96801d214bf23a0112dc04e5a809cb301395602f27d2a84e80bc9b42b13200725a3a00840240e80581900902a01604696a3e017c7002f4c800f9f801f3e803d69007ac34bd1f809e3ed2e47c0278ea05f1c801e2e813c5501d6fa046de4075ba811b71a584e40269c28f935003a5297c47405e5b40bcb301796502f2c802a528054a301793e95227405e4da1509900392d0090fa0161e40243a8058711cc04201207402c0c80481500b02200f5a40beb2803c5e0236d203ad9409da4809a680074a52f48e804cb480996802f2ca05e59009ca280894402127d29c4e80bc9b01093200725a0161a4024328138451c804201207402c0c80481500b02205f5f401ebc813d75007ae204f158075be811b7901d6ea046dc409d35003a5297847404e5f80bcbe81697c0112f40265e4044bc0089760272ea0225d009cb90099710132e004e5a809cb301093e94c27405e4d80849900392d0090fa0161e40243a8058711c604201207402c0c80481500b02202698003cb000ec7d01d8ea0471a807633011c5a01d8ac03add8075ba803b6e0236d54a0d9801db1011b5a0276ac03a9e801d3100ea4a97649003a8e804d1c00e97aa362ec02a568054ab00794e00d294026526528a400694600f28402650403ca000793e01d27a01e4f00749d0099390132700464d80749a81793400f2640264c403c9800392d02309a03a1140241e80583900906a0160c40741080481d00b03201205402c08809a600072a403a4e80249100a84a01508c01e0f80341d00683600f0640120b80241500482600904400e0740763a803b6ea4c6cc04ed58075a7003a6201d4940268e0054ad00a95600f29c01a528034a30079420132720264e00749a81793400725a0160e406c1c004835a4a06803a0840240e80581900902a016044075b200ed7c0134f004e5f0034bc0139740132e148d9f801f39003d6d02faca0471e80763b003c6e0078da03b19401e31011b7aa446ec00ed98075b2811b5a0276ac00ed3801da680ea7a0074c403a9280751d009a3801d2f405e5d8074ad01795600f29c03a53403ca600694a00d28c03a5140bca200693a01327201a4e001c9680483d00b0720120d402c1880e82100903a0160640240a805811027afc04f59808e3d00ec7601d8aa046de809dbb003b6e0236d405ed9801db100eb5501d4f400e9880752500ea3a01347003a5e809cbb00794e00d29401a51803ca100793e01d27a01e4f00749d0099390132700464d80749a81793400f2640264c403c9800392d00907a0160e40241a80583101d04201207402c0c80481500b02204f1f001cb800395c 16 65535 6 63 11 2047 23 8388607
def cc_33_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa51f6ad3b00bd800e8086caef2a777dafbc45584be828127b3845f3d699e50cf2017841b70a5b30ac4aa61c12b2b95606942e48831e0c8df22582f1f990d45037660037 0x118b602ad6c055ab808b4f011696022d1c045a1806a5b00d47e01a8ec0351b806a330152b602252c044a180e93b01d26601a4ac0349180a85b0150ae02213c044258088470110860320fc0641d80c83701906601a0bc0341580682700d04603207c06409806d6f00dadc02b5b403637d5f46d00d8d600f1a403633806c6500d8c600f1840562d80ac5700d6dd578db003537806a6e00d4da01a96c03527806a4b00d48e01a90c034b580696900d2c6026584054ad80e94b01d28601a4ac0349180686f0090da01a1ac02c348068670090ca01a18c02c3080a85b0150ae03213c0642580c84701908601a0bc0341580682700d04603207c06409803d600118f802ade0035ba55b364021adc02b5b403636806c650158bb56d15403536803a6900d4ca00e98404cb48099610090da0161a402432805861015ade00f5aeae2b3803d630156de042dac085b5010b67ab46cc02ad8c035ab806b5600d6aa01a9bc08535810a6a00d4cf55899805531803a5f00d4ba01a95c0352a803a5302149200e8ec01d1c80e96b0152c603a56c01ca980e93b01327203a4cc04c9880692b01d24602a1bc0643580f8670150c600e17c0642d80f8570070a603e0fc0241e80c83b00b07203e0dc0241a80c83300b0620320bc0341580682701904603a07c06409806d6f00dad602b5a8036b3806d6600dac602b1bc01e3580ac670078c601b17c0362f010c5d00d6bc01a9bc0353580aa6a00d4ce01a99803531806a5f00d4bc01a97401d27806a4b00748601a8e4054b580a96300d2b601a564034a980995101d29600e50c034958069230150de02a1ac0543380a86300d0be0121740342d80585900d0ae0121540342980585100709e03212c0642380384300d05e01a0ac0341380682301903e03204c056b580ad6700d8ce01b17c0562d810c5a00d8ae02b15805629807b4e00d4ce01a99803532810a5f00f4b604295c03d2980aa4f01549c042934054b580e95b01d2a601a52c054a480a94302128203a4ac03c9180a86b0150ce02e17c0642d80b8570190a602a13c0242680684b00d08e0121140542180782f01705602e09c03c1180b81f01902601b5b8056b6806b6e00d4dc01a918035228099290132420120b402412806d6f00dadc02b5b403637806c6b00d8ce01b18c0562d80ac5700d6b601ad64035a8806b4f00d697558d28035a3806b4600d68601a9b80351f00696b00d2c602a56c074a580e94300d27601a4e40349980e93100d0de01a1ac034338068630150b602a15c0642780c84b01908e03210c0341f80483d00d07601a0dc0241a80683301903e03204c056b780ad6b015ace02b58c03637806c6b00d8ce01b18c0362f806c5b0218b401b15c0362b006c5300d6de01adac03db5006b6700d6cc01ad8c035af806b5b00d6ae01ad4c03d37807a6b00f4ce01e98c03d2f807a5b00f4ae01e94c054b580a96301d2b603a54c034a580694300d27601a4cc03c958079230150de02a1ac0543380a8630170be02e16c05c2b80b85300d09e01a12c0342380684300d07e01a0ec0341b80683300f05e01e0ac03c1380782301703e02e04c056b7813d6b027ace02b58c035b780eb6b0216d401ad9c075b300ab6300d6be03ad6c035ab80eb5300d4740265bc04cb580996a0132ce04e59804cb180995f0072bc02656c04cad0099570272ac02654c01ca900692d0150de0321ac07c3380a86301f0be03216c07c2b80c85301907e01a0ec0341b80c83301304202607c0240e80981b00b03202605c0240a80981300b02202b5beb22b5d61567015ac601b1bc05635d6046a00d8cf57519805631806c5f0078bc04316eaca2d006c57ab08ac04314c01e2955434e00d4de0429aeab935006a67aaa4cc02a98c0352f810a5b00d4ae04294eaa11c80e96b0152c603a56c074a980694b93029203a50ea98a080692b01d24602a1bc0643580f8670150c603e17c0642d80f8570190a603213c0242680684b00b09201a11c0242280c84300b0820320bc0341580682701904603a07c06409803e75007aea00f1b405632803c5d0158aa00ed7408dac80eb550076a200e9a801d2d009a5801549400e5b801cb680396c0072d400e59809cb28139640072b402656404cac00a94a01528c04e4fa5c89d01393689826400e17402c2c8048550070a201207402c0c80481500b02200f9f00563e54f2700072e000e57009caa013a540278f953d1c009d2a003e7e007ad204f1f80563e813c7c0158eb5411c80562e80ac5501d6fa046de4075ba811b71a9c4e40269c28f92d00aa4a0072e400e5c401cb800395e0272ba00e57009cab0139550272a800e548054a500a94602727d2e04e809c9b44b1320090fa0161e40243a80587100903a0160640240a8058110134d004e5b0034b40139640132c003b1d408e3500ec660158b402b158075ba803b6e0236d5530d9801db100ab5a0156ac03a9a80552d00ea3a01347000e5b8074b50139660072c402a568054ab00794e01d29a01e530034a500694601d28a04e5100349d00993900d2700461340742280483d00b0720120d402c1880481d00b03201205402c08809a7000f2e00471e80763b003c6e01d8da03b19401e31011b7aa946ec03ad98075b280ab5a0156ac00ed3801da680ea6a01d4b400e5b8074b55461660072c403a5680f4ab00794e00d29401a51803ca100793e01d27a01e4f00749d0099390132700464d80749a81393400f2640264c403c9800483d00b0720120d402c1880481d00b03201205402c0880ac7c0134e000e5c001e36803c6a0078cc03b19401dbd5483760076dc00edb401dad00ab5601d69c00ed3401d3500ea5a0074740268e001cb700396a0072cc00e588074ad01795600f29c01a528034a300794200727c00e4f401c9e00393a0132720264e001c9b00e93502726800e4c801c9880393000707a0160e40241a80383100903a0160640240a80581100d6d801ed8003536007a6800d4c801e98001e35813c6a0278ce04f19804e2f809c5e0138ba04ed9c09daf808b5d0276ae022d5401da7813b470274d603a99c0752f806a5d0274b601e9640752b806a550274a601e94401d27d4624b01d48e00e90c09d1d80ea3701b0d604e19c09c2f80485d01b0b601616409c2b80485501b0a601614401c2780d84b57c08e00e10c06c1d81383704105e0360ac0741380d8230118cc00f178055b3008b560116aa022d14045a2008a4900d47a01e8e40351a807a3101108a0120f402c1c80483500b06202b5ac056b3808c5f0078bc02316ea222d008c570118ac02314c01e29008b660116bc022d380553580aa6701d4be07a96c0752b817a5301149e01a93404525807a4901148e01a91404521807a4101147202a1ac0543380f85f01b0b603e15c06c2980884f00909a02212c02c2480884700908a02210c02c2080883501f05e0360ac0741380d823027ad604f59c08633810c5f0218ae01edac03db5007b6701d6cc01ed7c03dad807b5700f6a601ed2c03da3807a5f0074bc01e96c03d2d007a5701d4ac01e94c01d29007a4b00f49401e91c04523007a3f00f47c01e8f405c3580b8670170be02e16c05c2b80b85301709602e11c03c1f80783b00f06e01e0cc03c1780482d00f0560160a403c1380482500f04601608409e2e813c550276d401ad98035ae806b550274d404e9980352b006a5501149402291801d1f006a3a00d46c00e8c80241680582900904a01608409eb5813d670278ce04f17c09e2b806b5f0076bc01ad6ea09ad006b5700d6ac01ad4c01da9006b4b01169401ad1c035a3006a6b0274d401a99c03533006a5f00d4b601a95c03529806a4b00d48e01a8fc0351f006a3d01d2b40321ac0643380c85f0190b603215c0642980c84b01908e01a0fc0241e80683b00b07201a0dc0241a80683300b06201a0bc0341580682700d0475455aea6ab3813c670278be04f15ea59b580eb6701d6bf524d6c075abd4735302769603ad1e8f12d4fa24a0272be00e57804cadd1c15a0272af51455804ca98039520132973e052809ca3d4314601d27f5084f804c9dcb313a01d26f5004d804c99c4613201b0d6d1419d8d02f80d85b57a0ae03614c06c2581384704107e0360ec0741b80d83301303e01207406c0d80581902702e01205404c09805811 17 131071 7 127 11 2047 23 8388607
def cc_33_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c83478da1255030c731d344a9a004c8106302318017f1abf805ec22e4257200b4895a402d2015c1aad025640aaa1151088bba3919949007a543a851cc108eb016620016 0x2faf001b5d0056b857f56800d6f801e9a003eb7807d6e00fada02b1bc0563680ac6b0078d202b19eba23280ac630078c202b16c0562b80ab6eabc6d802ad1803d2d807a5900f4a360093c03d25d7e24700f48602a5ac04cb480a9630132c202a56c09ca581394302325601e48c0543780486d0150d60161a4054338048650150c60161840542e80a85b0150ae02e15405c2781284b01708e04a10c03c1780b82b01704e01e08c05c0f812813007af402b5d801eb7003d6d0118fc00f19804632003c560118a801ede8055bb007b690076c201ad5403da280aa7e00f4f402a9d803d39003a6a00f4d201e9a001d33003a620074c200e98001d2b007a55af64a801e914074ac80395102325201e48401c2e8058590090aa00e14403c1680b82901704a01e084056b500ad6600f4d402a99801d2e803a410132b20265440242e8058590090aa016144056b7803d6b015ace00f58c03db7807b6b00f6d401ed9c055b3007b630076be01ed5c01da9807a6f00f4d601e9a803d3380aa6600f4c601e95ebd92b007a5500f48a01e8fc03d1f007a3d0152d602a58c08cad80395300f27601e4cc03c9580992900f24601e4840543780a86b0150ce02a18c01c2f80b85b0170ae00e14c03c1f80783b00f06e01e0cc03c1780482d00f0560160a403c1380482500f04601608405c0f80b813015cf402b9d803eb7007d6d0118fc02319803632008c560118a801ede8055bb003b6d00f6b201ed4403da280aa7e00f4f402a9d803d39003a6e0074da00e9b001d2f007a5a00f4b201e96001d29007a5100f4a001e914074b480e96102325201e484024368058690090ca01618403c1680b82901704a01e0840573e575674015adb5cd5940563357546500f8b401f15801d26807a4900748a01e90404ca480994100909a01612402422805841aeaad002b5800563e008b7caeaadc02b5b40563700ac6d0156dc01adb0035368099690132c20121b402c3480486500b0c201f5e0056ba5735680116f801f17803e2e80aa6600f4ca01e97404cac8099510090ba0121540b6be003d7800dae805b5c2b823e003c700116f801e9a003d24007d6e00fada05b1b80b63156e36eada6c401ed3803da680aa6e013292026504024268048450134c004655004d3400b96c00b2c001219005c2a0059680172c80121b00442200ad6faf0ad75dd5aabb2b3d74566015ac602b1bc01e35d724670078c601f17c03e2f007c5d0154de01e9aeb893556f267ad84cc01e98c01d2f803a5d00749e01e92c03d24803a4300f48204e5ac054b1d6b15b0132b35a854c04ca881794b0072860464ac03c9180a86f0250d602e19c0543180b85f0090bb5a416c02c2c80b8570090ab5a014c02c2880384f5fc09602e11c01c2180782f01705602e09c03c1180b81f1e002602b5bc09eb5813d67015ac602adbc03db5811b6a01d6ce03ad9803db180eb5f00f6b603ad5c03da9809a5a00f4640265bc04cb580996a0132ce04659804cb180995f0072bc02656c04cad0099570232ac02654c01ca900792d0150de0361ac05c3380a8630170be03616c05c2b80d85300f07e02e0ec05c1b80783301303e01207404c0d80581901302e01205404c09805811015adf67d5aecdab380ad63b308dd65d158055b7807b6bb2c6d5650d9ec89b3007b63b126be01ed6ec29ab807b53aa868a02a9bc03d35d8326a0154cf5f499803d31d7c25f0074bc01e96ebd12d579257ace4ac01e94c01d295542450272d602a58e900add0b15302327601e4cc08c95d6612900f246f244840543781286b0170ce02a18c05c2fafc05b0170aeaa014c03c1f80b83b01706e01e0cc03c1780482d0170560160a405c1380482500f04601608405c0f8ed013007cfa00f9d4056bb003d750158f402b1d801e37003c6a0078cc00f18801e2f003c5d0078b800f1680562c810c580078ac01b1540362a003c520078a200f140055a700aa7a0154ec00e97403d2c806a550074a202a8e4074ac80395101529204e50401c2e8058590090aa00e1440242680584900908a0161040563e006b74ab66c802ad50055a200ac7c00d6f800f9f801f3e803d69007ac202b1f80363e806c7cac68f402b1e40863c00ac7600d8ea01b1d2b123900ac710218e002b1a805633003c5eab88b402b15801e2900ab7e0116f802ad380353e807a7900d4ea01e9c40553500aa6601547203a5e4074b880a9490272820121f402c3c80487500b0e201213402c2480484500b08202b5ac056b3806b6700d6cc01ad94055af803b5e0156b6042d68055ab80ab560156a600ed4803536806a6700d4ca01a97c0852d806a570214a602a5ac074ad80e9530152760264e40549980993100d25603a48c0543580a86701f0be03216c07c2b80c85301507e0120f40541d80583901506e0120d40541980583101905e01a0ac0341380c82301d03e03204c056b500ad660158d402b1980362b006c5500d4ba00e9640352a803a5100d49a01a91404cac80995101d29203a5040242e8058590090aa0161440642480c841 17 131071 7 127 11 2047 23 8388607
def cc_33_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d01c48421f0af8ae7c403ce29c24ab6d54f5826c1d085c82043f8319ac4cd00638631809860cc30061012bc990aa87f0c3d051d8209e9c3b2803b4018080c00000c0000 0x1f9f0055be00ab44007ada00f59401e34803c610156dc02ad180353280aa5a0154ac02a8d404cb48099610090da0161a40243280586100fcf95cd5f00563e00ab7c0156d800f9f801f3e803d69007ac202b1f80463e00ac560158a801adf403dbc806b7500f6e202ada8055b300ab45b3c4fc02a9f6ce93e00aa7a00f4f201e9e2ce13b00aa75ae84e802a9c803d38807a700154d402a99801d2f00aa5aae44ac00e9480552280e97901d2e204e4a40549080487d00b0f20121d402c3880482d00b05201209402c10806b6d00d6cb6689b804536808a650114c400e93801d2100482d00904b665154035aad8d34f00f69761cd1c03da1808a650114ab57895004527803a4e00f49602291c03d21803a4202729604e50c08c9d80793301125601e48c05c2780f84b01708e03e10c03c1f80b83b01706e01e0cc03c1780482d01105602209c0241280782301703e03e04c046b7808d6b011ace02358c05637803c6b0158d402b19c05633003c630156de01edac055b500ab670156cc01ed8c045af808b5e00d6ba01ed6c045ab806b5500f6a6022d4801da7807b4bb0c68e00ed0c04537807a6b0114d402299c05533007a630114be00e9780452e803a5c00f4b602295c0352a803a530074a400e93c01d27008a4d00f49602291c04522803a4300748402a5ac054b180895b0112a604e52c01ca181193b00f2660224ac03c9180a86f0150d602a19c0543180885f0110b602215c0442980384f01f09602e11c01c2180783f01707602e0dc03c1980782f00905a0220ac0441380482500f04602e07c07c0980ad6b015ace02b15803db6807b6700f6ca01ed7c03dad807b5a00f6af5c4d5803da9807b4500f4ce02a99803d32807a5f00f4b601e95c03d29807a450152d604656c08ca980793b02327201e4cc03c9880792b00f24602a1ac0543380b85f0170b602e15c05c2980783f00907a01e0ec03c1b80483500f06601e0bc03c1580782700f04602e07c05c09808c6c02d4d800e9a00b532007a600074b95c09500373f007e7db2aafa00f5e4036ba803d7100d8fc0231f00562b007b6a00d6d201eda0035b0806b5e00f6b401ad5803da9006b4500d68801a9f803d3e816a7c00f4d400e97803d2d56f2560074a401a914034bc80e97100d27201e4c4074948079210090fa0161e40243a80587100f07a01a0e40341a80783100905a0160a4024128058210116b805a97003d2856e24400dae8022d12b692a007a4802d48803a52003eb7807d6e00fadb64d1bc03635806c67b248c602b16c0562b80ab6e01568c02a9bc0b53700aa6d00f4b602a93c03d2580aa4a01548f5b091803d21806a3500d2d603a58c054ad80e94b01d28602a4ac0749480792301524202e1bc034358068670190c602a16c0542b80b84f01909602e11c0642180782f00905a02a0ac0541380482500f04602e07c06409808c7c00d6c96409f003d3c582274b024c801a992c7232006a64b1648801b152c62b55825660078bb62cdb8035ab003b4600f4d401a99803524803a4100d46a02656404ca880485d00b0b201215402c2880682900f04200f5eac7abb003d6e007adb6351f801e33003c560118a801ede8035bb003b6a00d6d200ed9801db0803b5600d6aa01ad1403d3d5802760074d400e99801d31003a5600f4ab6289500352280e9590072a201a4e403c9880e92900f24200e17402c2c8048550070a201a0e403c1880482d00b05201209402c10808c5400d6e95fc9d00bd2e017a5400f4a001b590035b2007b4000d4c805e970035b6003b400074d805e972c433d006e7600dadc01f5b6c3a3f006c6600d8c961915803dbd006b760076dc00edb401daf006b590076a401ad4403da8006b4500f4f55f89d803537007a6d02f4d800e97803d2d003a5200d48a01a5a4074b080e92900f2420121b402c3480486500b0c20120b402c1480482500b04202b5a8056b300ac6a0158cc01f17803e2e803a5d00f4b200e95403d28807a4900f48202656404ca880485d00b0b201215402c2880b84901708202b5ac056b3808c5600f6ce01ed7c03dad807b5700f6a601e99c05533007a6500f4be00e97803d2d807a5a00f4af61095803d29803a5200f48a01e8fc03d1f007a3d0152d604656c08ca980793b00f26601e4ac04c9480792300f24202a1ac0543380b85f0170b602e15c05c2980783f00f07601e0dc03c1980782f00905a01e0ac02c1480782700904a01e08c02c1080b81f01702601adb00563e003c78b048e9605190035be008b44 17 131071 7 127 11 2047 23 8388607
def cc_33_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x97d3cb80e5c01211a8d864680a3401138d8980c4412210310808702c380219070c0185c0c201e0f0303886ea6b00e97020af1245251aafcc9185c112218077342e1a002e 0x1e2d803c570076b600ed5c01da5803b4700768601e96c0552b807a4b01148e01e90c01d1f803a3b00746e00e8cc054ad80894b01128600e4ec01c9981192b00f24602a16c0542b80884f01109602211c0442180383f00707600e0dc01c1980782f01705602e09c03c1180b81f01f0260435f2de1be008b6c007adc00f5b401e34803c650078c200f16401e28dbc36e0116d801e9a408532807a6100f4b201e94401d25003a4602f2d205e5840bc948109210170da0721a405c3281c8610170ba02e154086b7003c590076dc00ed3803d2c803a4a00748c01e8e40bc948109210090aa02e0d401f3c008b6c007ad200f1a401e30db835e00768c01e9a403d30803a4a00748c05e4a40849080486d0090ca01f18003f3e007d7cb6c6f802adb00bcaa5b447c02f8e00269c008cb25b3144b628f805f1c004d3c01b8540116d96bd1f00e63800b97c00b2e00121d005c325ae0440070c96b11f00e6380059780172e802e5900243e00386400f07800f5bc01eb7003d6d0078d600f1a401e33803c630078c200f16c01e2c803c570078a3700dbedf9b7008b6db7c6d96f4d9c045b2dbb362b746bb6e4d5edb9aa803b4f00768e01e9ac03d34db526700f4c601e98403d2d807a59b6a4ae01e94401d27803a4b00749400e91c01d23003a4300f4760428ded90b5809969b602c6026586a40ad80394b00728605e4ec08c95cc212900f24714048405c3780486db5a0d60161a405c33804865b560c601618405c2eb9a05b0170ae02e15401c2780384b00708e00e10c0e41d80b83700f05e02e0ac05c1380782301703e3d404c01eb7803d6b007ace00f58c04637808c6b0158d402319c04633008c630078be00f178045b3003b5e00769c02a9bc03d3580aa6700f4c600e97c01d2d803a5700f49601e92403d1c80a96b0152c600e56c01ca980894b01129202250c04ca081092b00f24602a1bc0543580a8670150c600e17c01c2d8038570070a602213c0242680884b00b09202211c0242280884300b0820220d403c1780b82b01704e01e08c05c0f80f81300dadc01f5b401e34803c6100d6dc01ad8803537007a6d00748c01a91403d1d008a3601325201e4840241680482500fadc01f5b401e36803c650078ba00f154045b6808b650074d200e98403d2c807a510132d2026584024368058690090ca01618401eb7803d6b007ace00f58c08637810c670078be00f15c035b7807b6b00f6d401ad9ed41b3007b630076be00ed7801dae803b5700d6aa00ed4c01da9007b4b00d68e01e9bc03d35807a6a00f4cf69c99803d31803a570074ac01a95403d25807a4a00f48e02291801d1f803a3e00747a03a5ac074b180395b0072a603a52c0349d80793300f2560264a403c918079210170de02e1ac05c3380b8630070be00e16c01c2b80385301709602e11c03c1f80683b00d06e01e0cc03c1780482d00f0560160a403c1380482500f04601608405c0f80b813007ade00f5ac01eb3803d6302f8de05f19c01e2f803c5701d6de01edac075b3807b630076be00ed6c01dab807b4b01d68e0269a804d31003a5a0074a402692804d1d007a320132de0265ac04cb50099670232cc02658c01ca980395201329602252804ca380894600f26601e4c801c9680b86f01b0d602e19c06c3180385f0070b600e15c01c2980d84b01708e01e0fc05c1d80b83700f0660260b404c1080981f00903a02606c02c0c80981700902a02604c02c08803c590078aa00ed3803d2c806a5500f47202656408caa81193500b0b201215405c1a803c6d0078d200f19401e30803b4600d4da01e9a403532807a610232da0265a408cb28099610090da0161a4024328058610078be00f16c01e2b803c53b486bf68cd5c01da7803b4701d4be01e96c0752b807a5300749e00e92c01d23803a4300f47603a8dc08caf80995b0232ae02654c01ca780394b0072860264ec08c9b80792f01325601e48c05c2f81585b0170ae05614c01c2780384b00708e00e10c0ac1d80b83700f05e02e0ac05c1380782301303e04606c05c0b809813007ade00f5ac01eb3803d63b9e8df73919c01e2f803c57b986de01edaee41b3807b630076be00ed7401dad803b5a0076ae00ed5ae09aa807b4b02168e00e9bc01d35803a6a0074cf6a899801d31803a5f0074bc00e97401d25803a4a00748f6a491801d1fda623e00747b51c5ae9d8b180395b0072a605e52c08c9dcc113900f26713c4c401c9580392ab4a2536884a001c9300392300724202e1bdcc83580b8676660c600e17c01c2d8038570070a607212c05c2380783f01707602e0dc03c1980382f00705a00e0ac02c1480382700904a00e08c01c1080b81f1e402602b1a805633003c5a0078ac02a9a805533003a4d0132920265040242680584900908a01610401f3e803e75015aec00f5d401e3300ac640078ac023150055bd00ab760076ba01ed64035aa803b5101568a02a9e80553b003a6e0074d400e99801d31003a5e0074ba00e97001d2d007a5900f4b000e9580552ada02540074a400e94401d2800aa4501d2b200e54409c9480a9210070ba0161640242a80385100905a0160a402412805821 17 131071 7 127 11 2047 23 8388607
def cc_33_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xacc350aba4b7525809182c8c023e111f008e824681a251f0a90759fb19297b22ab25485aa1854ea447500348c180488e64470023801160c8a02440217d483d041a08001a 0x3d74007ae177d5a00363e003a7800f4d178d9e80373b5e257e007af57815d801eb9010c6d00d8ca00f1740862a807b7a00d6ec00edb801db6803b6c0076bc00ed7401dae003b520076a200ed4003d3d5de27600f49404291801d1f003a3d00747801a5a4074b080e9590072a203a4a403c9080486d00b0d201219402c3080385d0170b202e15401c2880482d00b05201209402c10806d6f00dad601b59c036b1810c6f0218ce01b17c0362b806b6f00d6d601eda8035b3806b6600d6c600ed7c01daf003b5d00d69601ad1c03d37807a6b00f4ce01e98c01d2f807a4b00f48e00e8fc01d1f003a3d01d2d603a58c034ad80695301d29601a4ec0349980792b00f24602e1bc05c3580b8670170c601a17c0342d80685700d0a602e12c05c2380683f00d07601a0dc0341980782f00f05601e09c03c1180b81f017026046da0035b2003b500132d176c592eca3e006b7c0236e00269c009cbe0079787f02e80265c008db4006b640132d175c59004d3801697c0112f00225d004cb800894400d6cc01ad9401daf003b520134b402692804d1d00795a01129402251804c9d00692d0130420120740240a809d6e013adb03d1b4045b6808b6500d4da026588034b000994a0132740121b402c3480486500b0c20561740ac2adda56f007ad776159c01eb1dd646fbaa8ce00f17c0be2b806b6f01d6d7750da8035b380eb6601d6c600ed7c01daf00eb5b0076a600ed48075a5806b470134c402696804d25006a3a0132de0265ac04cb5009967ba62cc02658c04cad80795a01329602252804ca380894600727600e4e80349681586f0190d605619c0643180385f0190b605615c01c2980c84b02b08e0320fc0341d80683701906602608404c0f80481d01303601606404c0b804815013026016044036b7e5d56bcaaad401b59f28ab364b563c868de00f1af0e233803c63bba8bf77117ad322ee1636fc206cf828d7f049ae806b57ab06aa00ed3eff9a3806a6fbf64d77b89a803533de9266bc84c600e97c01d2f003a5d00749e00e93aee925ddc24900748600e90ae0920d8523b00d46e03a5ac074b180695b9422b203a54ee90a880e94b00728603a4ec0349580e9237580de0321adac03380c8630190be0121740342d80585900d0ae0121540642980585100709e03212d5f8238038430190769600dc0641780682b00d04e03208c0740f80c8130078b200ed7801dae003b4e00f4b200e92801d23007a390132b20265440bc948109210090ba0161640242a80585101706a00f5a401eb2803c5e00f6d201ad9401dae803b5a0076ac042d5403da4803a75b744e800e9a401d34003a65ba04c800e97801d2e803a490074900428f801d1e80e96902f2720424c401c95017929b4825000e49801c908058690090ca02e11401c1680582900904a00e08401ebe803d79007aea00f5c401e2b006b7d00f6f201add403db8803b5d0076b400ed58085aa816a7e0074fa05a9f001d3d003a790074f00229d801d3a808a740074e400e9c401d38003a6d0074d56e499801d32db72640074bc00e97401d22808a4402147c00e8f4074bc80e97102f2720424c401c95017929b4625000e49801c9080487d00b0f20121d402c3880382d00b05201209401c10803c590116ba022d5403534803a5a0074b200e93401d25003a4600d48a01a91004cac80995100d25201e4840242e8058590090aa01614403414807821007ad200f59408632806b7900d6ca00ed7401dad003b5600d6aa01ad5001d32dcd2640074bc00e97401d2500aa4600d47c00e8f4074b480693900f26200e4a80749480e92800724c00e48402c3480486500d07201e0c401c1680582900904a00e08401da6803b4a00768c01ad1401d355b62660114bd72c95801d29003a4e00749a01a8f801d1e80693900f26200e4a80749480e92800724c00e48401c1680582900904a00e08403eb6803d650078da00f194045b6808b650074d200e9840352c806a5100749a01a91404cb48099610090da0161a40243280586100dcfc01f9f401ebe803d79007aea00f5c40363f010c7db948f801b1d403639006b6900d6c200ed7401dad003b5600d6aa01ed28035a3006a7e0074fb7249f001d355b52660074bc00e97401d2500aa4600d47c00e8f6d411e00697901d2e201a4e403c9880392a01d25203a4a001c930039210090fa0161e40243a80587100f07a01a0d401c1680582900904a00e086e31a2007a4800748803a5800642400b844b8e8bf71516ee222bdc34530216be042d5c085a7810b4700d4be01a96c0352b806a5300749e00e92c01d23803a4300d47601a8dc074ad80e95301d29603a50c0749d80692b00d24602e17c05c2d80b8570170a602e13c05c2580b84701708602e0ec05c1b80682f00d05601a09c0341180b81f01702601b5bc036b5806d6700dac60431bc08633806c5f00d8ae01adbc035b7006b6b00d6ce01ad8c03db1003b5f0076bc00ed74035a5807b4a00d68e01ad1801d37803a6b0074ce00e98c01d2f806a5e0074bb70897001d25803a4700747e01a8f801d1e80e96b01d2c601a56c034a980e94b00d27601a4cc01c9580392a00724c00e48c05c3780b86b0170ce02e18c0342f80685b00d0ae01a14c05c2580b84700d07e01a0ec0341b80683300705e00e0ac01c1380382301703e02e04c01eb4008b740076d96e0d9001eb7003d6d0078b200f14401db4803b650076c200ed6401da8807a690154ca01e98403d2c807a5100747400e8dada0b4db116198625314448405c36daf0690170cb6b018405c2e80b855 17 131071 7 127 11 2047 23 8388607
def cc_33_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb402a61ca4838c318a838a808884878287018485838283807d0d751075007304563a5581538452034f852e43278d25841f0d1612071e04060185018000030000 0x353a003a5c007ad400f59801e2c803c510116ba022d5403536807a6a00d4cc01a99401d2e807a5a00d4ac00e95403d25006a4900d48c01a90404cac80995100d25201e4840242e8058590090aa0161440341480782100f8d800e97001d205fe67a00dcec01b5b803eb680ac6d00d8ca01adf4035bb006b7500d6e800edb801db6803b5e00f6b401ad6403dac003b5200d6a201ed28035a3006a7600d4ea01a9b803d36dfd26c0074bc01e96afe12b003a5200f494042918034b480e96100d27201e4c4074948079210090da0161a40243280586100f07a01a0e40341a80783100905a0160a40241280582100d4e97cc9b001d265f937c0074f800e9c001d26006d7c02dae001ad9003eb4008b5c02f4d801e98001d20007c6c00d4e97cd5a8036b3003c6a0078cc01f174035af007b5d00769200ed04034ac80e95100d0b2032144045ae808b5500d4cc01a9940352b003a5500f4957c091804cac80995101d25201e4840242e80485501705201e08403e365f026c0074b800e902fd2b5806d670078d77e119c03e2f807c5e00f8bb7dcd9efb1af80ab5d00d6ae02ad5401da7df534700d4ce01a99803532df425fbe44bd7c497401d27803a4e00f4977bc91c01d21803a4200f4760428dc074b580695b94a2b203a54eea0a880e94b00728603a4ec074958079230190d602e19c05c2f80485d00d0b601a15c0242a80c85300709e03212c05c2380384301907602e0dc03c1780b82b01704e01e08c05c0f80c8130074a000f9f001f38003b60bda4f801b1f00b638003b6000daf005f5c003e2c003b7001149801b5bc036b75e656d0078d600f1a403633806c630078c201b16c0362c806c5700d8a201adbc035b7003b6b0076d201ad9c01db1806b620076c200ed8001daddec35700d69e01ad3ad41a6806a6f00d4dc01a99c035315eb25700d49e02a93403523806a4500747f7a88dc034b580696301d2b601a52c034a480694301d28203a4ec01c9980e92b00d0de01a1ac034338068630190b603215c0342780484d00d09601a11c0242280684300707e0320ec0641b80383301905603209c0640f80c81300f8ba022d74045aa806a650074ba01a924035208099590132a201217402c2c80485500b0a201f5b003e36003a5c0074a001b17803e2e80ab5d00d6aa01a9940352f007a5d00749c00e908034ac80e9510090ba0121540362f007c5d0156ba01ad5401d2f003a5d00749c01a92401d21006a410092ba012564024aa80495100d0b203a1440240f00481200dadc01f5b405636806c6500d6ea00edb801db6803b5e00d6b200ed48035a8807b5000d4dd7a09b001d2f5e725602148c01a8faf311e00696901d2c203a4a4024368058690090ca01618402c1480c82800904b79409003eb2006b740076b977c9d001d2a003a5000fad001eda0035b2006a640074797851f0035be007b70 16 65535 7 127 11 2047 23 8388607
def cc_33_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7015d464dbc9418e911816300438a7740ed05d613ac0730adf1d656ab845682ad01541a9c341c848ec90010471d8c3b006c28d801986300c5c1002e 0x310ab561f56600f8bc00f17401da6810b450074d400e99b0f12f007a5d00749c00e90801d208119590232a201616402c28803e7e007cfb9015e803ebc807d78c74aec01b5d4036ba5e7571c7ead58f95a71e2b463a566c70ac200f1a401e30de045e0078bb8d4dfb1a1bee2e37cc0e6eb8a8dc8055ae80ab5500769b808d171293f006a7d00d4f801e9e40353ae2227200f4e38749c2fc1355ec2660074bc00e97401d275e024900748400e904074bc80e9719522b37605440243e8058790090ea0161c40242e8058590090aa01614401d26007c5a00749a02652404ca080484d00b09201211402c20807d780076f8022d700353e007a7000f8bc01f1770c12f007a5d00749c00e90808cac8119510090ba0121570dab4e1a56800daca01b59001e34e194650218bc043177059af008b5c00769c01e9a70b934006a6500d4c800e97801d2e803a4e02149200e90808520d8723901d2d329c566eb0a88058690090ca01217402c2c80485500b0a296c0d404636006c740116880239f0045be6131700090f80161c0036b6007d6800dac801f58003d34006a6400748005b5f8036be806d7c011af58395e4046bc008d7600daea01b5d00b6b961557102dae18515ab092b361147d0078f381d1d401e38810c5e0218bb804d180353e807a7900d4ea01e9c6fb9355eb2660074bc00e97401d27010a49007484042904074bc80e97194c2b37545440243e8058790090ea0161c40242e8058590090aa01614706aba008b4400d4e802a9000b63660d568015ac001adf0036b2006b6400d4c801b9fb07b3d006e76015ce401b5b8086b6e0e47ac188ec01f16b059bf006b6600d6c9800d58035a35f627a00d4ec00e9b801d36803a5e00d4b200e94803528803a4d00d46a01a5a4074b080e94901d2820321b4034348068650190c201213402c2480484500b08202b5bc01eb580ad67007ac60231bc04635808c6a0118ce02b19804631808c5b00f8b4022db8045ab006b4600d4de02a9ac05535006a670154cc02a98c01d2f810a5b0074a600e93c01d26806a350152d602a58c074ad803953011296026524044a180894100d25603a48c0543780a86b0150ce02a18c01c2f80c85b01f0ae00e14c0442780484d011096016124044238048450110860161040641780682b00d04e03208c0740f80c81300daf801f5e0036ba007d70c106f801a9f003d3860357402d8d801f1a004632016c600116980235f0045be6051700090f80161c301a34008b4c0214e00231e00b638003a3000d4d800e9000bf3d607676c0caf58115d8046b5007d6900fad000f1eb0123b010c5e0078bb804dd801db760035e0116b800ed3afa93d5ea27602f4dc01a9b403536007a6902f4c401e9840bd30003a5e0074ba00e93808524803a4200748200e902c311c80e96901d2c205e5640bca880486d00b0d201219402c3080485d00b0b201215402c28a59035 15 32767 6 63 11 2047 23 8388607
def cc_33_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2ae09aa9a086a8608228018007656c56c06c06636605e43553402c42c02061e11e01e01e0126120120066060060003 0x6e7400d4f801b1971ea2ae3636ec566c400ed77019aae2826e00d4da01a99712131007e7cc72af98ed1f0055be62f36c00d4d987c982398b800487c00b0e18e51b00353e62d264c6e8f18bd1d31b22c62727cc464e00435e0036ba008d700116b8022d53190b000486c00b0c00435b23b0b000486c00b0c18cd1ab18a33008c62c608b58bd15af09a7003b4dbf24b57b495801d27003a4d00747d7848e401d19003a319542937645040242680584900908a016107169b64751600090d8016180086bc62c574c56ad1820df31313e010a70c404c801f9f314a3c006c74c508b189c9f313138007d78c3eae98915a3119be010b7000d4f98809b23a0b0005860 12 4095 5 31 11 2047 23 8388607
def cc_33_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xe582cdb0cd80cb84ca03c902c881c605c483a3c29896852771a74fc44f804b09448d43823a9229232783278026031f8d1d051d00170c06a10680060102080004 0x8b6c00d49801b9f40373e006e7600dcea01b9d3252bee3e57500dadd78d5b40363b006c7500f8b57f115801e2960f36d00d6cb838d372f1a2806a7dbf44f401a9d80353a806a740074dc00e9b401d2f006a590074a401a94401d27003a4d00749800e916fd121006a41bcc48001a5a4074b080e94901d2820321b4034348068650190c201213402c2480484500b08201f592ef93a65c244c4247801b9d31eaba007c58c1a8e8022d50045a600cc7400b8b803a5200642c00485400b8b80121300642064856d007ad78fd59f1e2b2806c6700d8cc01b1972da2d807c5acb48af91d15801e29e143670076bf818d5f2c9a7808b4dcb068e022d1403536dfe26b00d4ce01a99401d2fde325b00d4ae00e94c01d27803a4d00d48e00e916ff121d8823b00d46e03a5ac074ad80395301d296026524074a180994101d27601a4ac0749180c86b6b40ce00e17c0642dac30570070a795c13c0242680c84b00b09395811c0242280c84300b0820320ed3181b80c82f00d05601a09c0641180e81f01902601f5a801eb3003c6ac768cc01b15801e2a808b5d0116aa00e96401d28803a4d00d48a02656404ca880e94900728201217402c2c80485500b0a203212401c20808c5f0118ae022d7c045ab803b5300769602ad1c0352f806a5700d4a601a92c03523803a3f00d47601a8dc01d1980895b0112a602a52c0749d80393300d25601a48c0442f80885b0110ae02214c0542580a84700707e0320ec0641b80383300d05e01a0ac0341380682301903e03204c01e2dc73457c266ae00ed3f029a3806a5b00d4ae00e93c03525806a4700748601a8ec0351b80995b0132ae02652c04ca38039430132760264dc0349580692700d24603216c0642b80384f01909603211c01c2180c83b01906e01a0bc0341580682700d04602607c04c0d80981701302601b5bc036b764e56d00d8de01b1bb2a236803c5bc748ae01adbc035b7008b6dca66d801ad9c035b2806b62c246ae00ed3f021a3806a6f00d4dc01a9b40352d806a5700749e01a92c03523803a4300d47601a8dc034b700696b00d2d201a58c034b1009961ca42c003a56c074a580394301d27601a4ac0349180686f00d0dc0121b40243600686b00b0d201a19c0243280686300d0c401618402c3000c85b0190ae00e13c0642580c8470070860320ec0641b80682f00d05601a09c0341180c81f01902601f590035ba007b580076a99409d003d2c003a540190b002e1531cab2806c6500f8b4022d34045a2806a6500749a02652404ca080484d00b09201211402c20808c6c0116d801b17805e2e804b5d0096b2012d54025a880aa5d00d4aa00e57801cae80394e00d29200e508034a080685901d0a20120f802419006e7500dce98e15d4036b764f56d00d8dd9391b001e2f5e74560156da01ad97269a2806a7500d4e800e9b801d36803a5e00d4b200e94803528806a49bcc49000e91401d2200696901d2c203a5240643680686900d0ca03218402c2480c84800908b9301100373a006a740074a000f59724a32806a6500f8bc00f174045ae808b550074ba01e92401d208099590132a201217402c2c80485500b0a201b5b0046b4006d64021ac000e90003e2f003c5d0156ba02ad572292f007a5d00749c00e90808cac8119510090ba012157252bce48578bf8ad391d5a0036b2806d640078f200f196f122f003c5dc8c6ca02ad74055aa807a69c884d001a99403532003a5e0074ba00e93af1124803a4200748200e900074b4cab159bb42a20161a40243280485d00b0b201215402c28807a60c6e8f80431c3149be007b7000d4e99089932092a00aa440078f18c0df00353e621270 16 65535 7 127 11 2047 23 8388607
def cc_33_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xc580c580c384c380c380c301c300c281bd8abd01bc02bb02bb00b806b800b683b582b501b500b285b0848fc28f808d058b04664a48bb468446804307253c004a 0xf9d33f1be67d27c00f4e0042980085b0007d69cf68bd9e8dbb3c9b1003b4dce468b9e09b803d34e7726200f4c2022dd0086be008b6c00fcf0022db0046be016d7800dae805b5c339232008b74007cf801f5f3381be009a700232c80269e005cbe0059700090e802e193360220059780172e80121f003c1e007d6f00fadc01f5b742a37e5446d0078d7a0519c03632e7f45d0078b79f115f3b22ae7536f0116db9d0d9c045b2e7335700769f9c4d1c01d35803a69cde4ce01e98c01d30807a5b00f4b39bc95c03d28803a4f00f49777891c01d21807a3b02146f9b85ac04cb4e6d1630132c352856e910a580394303d2760464ac03c9180b86f0090db9ac1ac02c3480b8670090cb9a818c02c30b9c05b0170ae00e13d8002580b8470070860720ec05c1b80782f01705602e09c03c1180b81f1f40279a15a0036b2008b5c00f4d001a990036be008d7800dae805b5c0036b7806d6bc9cad401b59c036b3006d630078de00f1ac01e33803c630078be01b17801e2ee6736fccc6ce01ad7c045ae806b5700d6aa00ed3c01da3806a6f00d4d77989a803533806a6600d4c600e97c01d2f003a5d00749e00e93801d25806a4900748600e90801d20806a3b00d46e03a5ac074b180695b00d2b201a54c04ca880394b00728603a4ec034958069230170de0321ac05c3380c86300d0be0121740342d80585900d0ae0121540342980585100709e00e12c01c2380384301907602e0dc0341780682b00d04e01a08c05c0f80c813015ade00f5ac056b3803d630118de0231ac05635008c670118cc02318c0462b806c560116dc022d5803da700aa6f00f4d602a9a80553380aa6600f4c600e97c0852b803a5300749600e92403d1c80a96b0152c604e56c01ca980894b01129202250c04ca081092b00f24602a1bc0543580a8670150c600e17c07c2d80b8570070a602213c0242680884b00b09202211c0242280884300b08201e0bc05c1580b82700f04602e07c07c09807b6801d6c80265a008cb266247c01d6f801edc008cbe0069780232e80265c331ab7803d6bcc2ace00f58c0f63781ec670078be05f15c075b7807b6b0236d403ad9c075b3007b630076be00ed78075ab803b530076a401ed2c075a3809a5a00f4640265bc04cb580996a0132ce04659804cb180995b00d2b402652c044a500994701128c00e4cc01c9900792d0170de0361ac05c3380d8630070be03616c05c2b80385301b09602e11c03c1f80b83b01706e01e0cc04c0f80481d01303601606404c0b80481501302601604761ab7803d6bd68ace00f58f58237eae4670078bfaa515f541b7807b6bd4a6d5a88d9f4a1b3007b630076be00ed7b499aeddd357bb86aa00ed4c01da9007b4b02168fa389bc03d35e8c26ad0c4cf9a499803d31ddd257cca4ad77095403d25d7a24a02148f99091801d1f803a3e00747b5245ae9e8b1d2115b0072a607a52c08c9d8079330232579804a403c91c241210170dee6c1ac05c33b350630070bebfc16c05c2b80385303909602e11c03c1f80b83b01706e01e0cc03c1780482d0170560160a405c1380482500f04601608405c0f8f7013 16 65535 7 127 11 2047 23 8388607
def cc_33_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xce078e3afe7df42bc897806e825d00b125543a31e36fd6c84d511aa033485642859c91e9182220442088400fc307e00c0c18002c10502031c0600003 0x229700451c008a3400dadc01f5b401db4803b6100d4dda649b404527008a4200d46c01a8d40749480e92100905a012094036b7007d6d0078d200f184035b7006a6e0214da01a9180352280e92901d24201a1a40643080482d00904a05a9f003d38006d7802fae001a9500451a006a3400fcf9a64df0085b8006a4400dadc01f5b401e37007c6dd2e6da01ad9403537006a6201149a022914034b480e9610132920265040343480c86100909a01211401eb5003d660078b200f14403d3568826600d4ac01a91803522806a4401d25201e48405c1480782100fade01f5b803eb6ea146f0078d600f1a403633803c630078c200f16f4fa2be9e36fd3a6dc01ad9f4e1b169b35700769fa68d1f4c137e9626ed2a4da01e96f4392b806a4700d48c01a91403d1d80aa3a02146e02a8d8034b580e96301d2b603a52c01ca180e93b01d25603a4a403c9180e9210170de01a1ac0343380c8630190b602e15c01c2780c84b01708e00e10c0641d80b83700f05e0120b405c1580b82700904a01e08c05c0f80c813007ade00f5ac01eb3803d630218de04319c01e2f803c5a0078ae00f158035b7806b6b00d6ce01ad8c01dab803b5600d6aa01ad2c035a3807a6f00f4d601e99c03d31803a570074ac01e956e112a007a4b00f48e00e8fc01d1f003a3d01d2d603a58c01cad80395301d29601a4ec0349980792b00f24602e1bc05c3580b8670170c600e17c01c2d8038570070a602e12c05c2380683f00d07601a0dc0341980782f00f05601e09c03c1180b81f01702601edc321132003b7c0076e001a9d00352a690578007ad001b59003632007a780074d001a99001d20692575007ad3a4559408632807b7900f6f000eda401db4006b65b506c800ed7803dae807b550076a401e9e403d3c007a65b4e4c9a3c95803d2a807a4a01548c00e8f801d1e80e96902325201e48402c3480486500f05a02e0a405c128078210078b602b15c045ad808b5700769e022d2c045a3807a5b00f4ae00e93c03d25807a4700748601e8ec03d1b807a330152b604652c01ca180893b01126601e4ac03c9180a85b0150ae00e13c05c2580b8470070860220fc0441d80883701106601e0bc03c1580782700f04602e07c05c09803d6bc80ace04319c01e2f810c5700f6d601ed9c01daf807b5b00f6ae00ed4c03da5807b4700f4cf69c99803d32807a57c8e4ac01e95403d26807a4b00f49401e91c04523007a45d1a48801e8fc03d1f007a3d0232d604656c01ca981094b00f27601e4cc03c9580992900f24601e48405c3580b8670070be02e16c05c2b80385301709602e11c03c1f80783b00f06e01e0cc03c1780482d00f0560160a403c1380482500f04601608405c0f80b8130076d001a95003db4007a6800f6e001e9e001f3e007d7cd104f801f9f803f3ee8b57d007af201b5d7452b6e895650218fa0431d401dbd003b790076f1a1cdd8035bada83740076e201eda803db4807b68d0e6cc01ed8401daf007b5d00f6aa00ed4803d35007a6900f4d001e98403d305de25600f4aa01e92808523003a3e00747a03a5e4074b881192900f2420121f402c3c80487500b0e201e0b405c1480b82500f04201f5a00363a67b46400d8d801b1b2efabe006c6cd086f99f49f3418b800b87cd040e1a015b801e2a807a59 15 32767 6 63 11 2047 23 8388607
def cc_33_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xe200d795d486d480d480d186d180ca8eca80c786ac37a985a40b9f898fa08c86762d760072877182708258314a9b4a80488428c028801d9603b4020302000004 0xd4e6b5a80d5801da7003b4dbc268a00ed08045376bf26ad7c4cd8dc96b3f12b003a46bc248a00e8f801d1ee621298562420120b402c1480482500b043ab51f35d1be010b700214f18b09d33c932007e7cd766f9ae8dc31493c006a74cf04a800f5b401eb2803c690078c201a99b5c132e2925acfa4ac00e9180352280e92901d2420160a402c10eb647c0218e001ede30f9ba67736400d4f800f9f801f3e803d69007ac3b091fb6023eebd47cd588ebaf11c801e2eeab455d726fc01adf75b9be007b7900d6ebad4dc803db8807b70d4c6d5a7cd9801daf003b5dbc06aa00ed4b4893ee4027a00f4f201e9e31d13b006a7500d4e9a489b72013567c266d124cb9d899001d2b5e025501549402a91801d1f003a3d01d2f203a5c730894c2a1210090fa0161e40243a80587100905a0160a4024128058210078f801adf003db8006a7401148800f16401e28806b5e00d4bc04297403523006a4501d25203a4840241680482500d8aa00e96403d1c8099590132a201217402c2c80485500b0a200f5a759ab2803c5e00f6d201eda0035b2eb23640076bc042d74085aa803b5200f69201e9a403d34010a65d624c999c9580852a810a4501148800e8f801d1e80e96903d25204248402c3480486501708a0120b402c1480482500b04201eda0035b2006a6c00f4d001a99003d306af57d007af3ab15d401eb8eaa45600d6fa01ede4035ba807b710216d5a6cd9801daf010b5d0216aa00ed480b53f010a7d02d4f80229e803d3c807a780114ec0429d40453a010a7200f4e201e9c008535673266ccc4ac04295401d1f003a3d01d2f203a5c40f4948109210090fa0161e40243a80587100905a0160a402412805821d5a8f801adf003db8006a7c00f4f001a9d003d3867226401148805a9f00453a017e7ad58cec00f5eb55abb6aa4760078dc00f178085bd69a37602f6dc01adb40bdb6006b650216c401ed8403db0003b5e0076ba042d5401da9007b490214f59c49d804533006a6500d4c800e9580852a810a4501148800e8f801d1e80e96901d2c205e56401ca88179290212420121b402c3480486500b0c207216401c2880b84500905a0160a402412805821007ad3a4559408632806b7900d6cb6a0d9001daf006b5d00d6aa00ed4803d32dc926400d4ac01a95403d2500aa4600747c00e8f4074b480e92900f2420161a40243280482d00b05201209402c10ea747c0074f800e9c001d2e003d6bd4cace04319c01e2f810c5700f6da01edac03db3807b6500f6af798d5803daa807b4b00f69401ed1c055a3007a67b504cc01e99401d2f803a5e00f4ba01e96c03d2b807a550074a600e94803d25807a4700747600e8e803d1b803a3600f4660465ac08cad80395302129601e4ec08c9c80793300f26201e4ac03c9180b86b0170ce00e17c05c2d80b8570070a602e12c05c2380783f00907a01e0ec03c1b80483500f06601e0bc03c1580782700f04602e07c05c09807b6a00d6cc01ad5801da7006b4d00d68a00ed0803d356702660114bda9095803d29006a4600d48a00e8f801d1e80e92900f2420120b402c1480482500b04201b9f803f3ee8b57d007af201b5d401eb8806c7e0218fba8d1f00363a806c7200f6d401ada403db4006b610076bc01ad74035ab006b5500d6a800ed4803da5006b4600d4fc01e9f6e693e007a6acde4cc01a9580352a807a4a01548c00e8f801d1e80697901d2e201a4e403c9880e92900f2420121f402c3c80487500b0e201e0f40341c80683500f0620120b402c1480482500b04200f5f34b93e006a44007cf800f9c001e306a037c 16 65535 7 127 11 2047 23 8388607
def cc_33_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcddd90aeaf334a1b9c51ce0066e0535839903c3d1a1e0107107b903d809bd5ebf3f5398298093332822f3acc9908c8e7420cd0f4207a002f1c05a4018280a04000a0000 0x562f80ac5700d6ca01ad7c03dad807b5a00d6af798d5803da9807b4b00f69401ad1c055a3006a6500f4be00e97803d2d807a5a00f4af91c95803d29803a5200f49601e92803d23808a4601d2b603a54c054a580693b02327201e4cc03c9880792b01325201e48c03c9080b85f0170b602e15c05c2980a84b01508e01e0fc03c1e80683b00d06e02e0d403c1980782f00905a01e0ac02c1480782700904a01e08c02c1080b81f01702602b17c0562b80eb5f00f6b603ad5c03da9807b4b01568e02696804d25007a320132be00e57804cad80995a0132ae04655804ca980395201329602252804ca380894600f26601e4c805c2f80d85b0170ae03614c0542580a84700f07e02e0ec05c1b80783301303e01207404c0d80581901302e01205404c0980581101569e02ad1c06527807a4b01948e01e90c03d1d80aa3701b29603650c0549d80c92b00f24601613c02c2580584700b0860160ec02c1b80582f00b05601609c02c1180581f00b02602ad3c055a3eca24f00f49779491c03d21807a3b01546e01253c024a58049470092860124ec0249b80492f00925601249c02491d2504ba1c08602a0ec08c1580782300903c01206c024098048120158be02b15f729b2ec935f00f6b7790d5c03da9807b4b01568e00e97b7012b6df246dbc47d49056e868a980a94b02327601e4cf6e89480b85f6040b602e15d5502980a84b01508e01e0fc05c1d80b83700f0660160a76e014004825db604802e07c7e009808b7402faf8022db002f3e00c8780090e80179f0066be006a7c6bc4e003a5c00243600c860007ade00f5b801eb6803c6b0078d200f19c01e31803c610078b600f16401e2b803c51db26de022db76c1b3808b65da26ae00ed3c01da3806a6f00d4dbb349ac03533806a6500d4bbb3496c0352b806a5500749e00e92c01d25003a4700748c00e90ec791d806a3701d2d60265a4074b180996101d2b600e52c01ca180e93b00d2573144a407491c53121dae0de0121b406435805869dac0ce012194064318058610190b6d7c15c01c2780384b00708e00e10c0641da6d03701905e01a0ac0341380c82301d03e03204c01e34ed436600769c01a99401d25003a46b1c4720265a404cb081792902f2420121b402c3480486500b0c29a00d401eb4803d650078d200f1a001e32ed34640078bc00f17401daf003b4601168801e9a403532803a5a0214b200e95801d28803a46cce48b6348e4074b481794900728205e4a40bc908058690090ca00e13402c248048450070829980d401f3e008b7c007afa00f5e401eba803d7102d8fc00f1f40b63e003c7a0078f200f1e00463b003c750118e800f1c801e38803c700078d5b4519801e2f003c5d0076ac00ed18045a2006a7d00f4f201a9d403d38803a5a0214b200e95801d28803a46ccc48a03a5e4074b881794900728205e4a40bc9080487d00b0f20121d402c3880384d00b09201211401c20808d6f011ad602b5a8046b3808d66011ac600f1bc01e35803c670078c600f16c01e2c808b6e0116cc00ed7801da7003b4600d4de02a9ac0353380aa6300d4ae01a95401d25803a470074860228e40351a80a96b0152c602256c044ac8089530132a200e52c01ca180893900d25603a48c0543780a86b0150ce02a18c0442f80485d0110b60161640442b8048550110a601614401c2780384b00708e00e10c0441c80883501905e01a0ac0341380c82301d03e03204c0462f80ac5b0118ae02b14c01daf803b5b0076ae00ed4c01da5803b4700768601a97f6612d806a570154a601a93c04525806a4700747e00e8ec01d1b803a3301d2b602a54c044a580e94300727600e4cc0349580e9230150be03216c07c2b80a85301f09e02212c0442380c84300707e00e0ec01c1b80383301905e01a0ac0341380c82301d03e03204c0353a006a6400d6da01ad9403dad006b5600769400ed1803533006a650154bc01e9680452b003a4e00749400e91801d2100693900f26203a4a403c9080783d00d06a0120b402c1480482500b04200f5eb66abb003d6e007ada00f17401e2d003c560158abb31150035be806b750076d401ada401db3003b610076ac01ad56f31aa007b4a00d68c01a9d80353a803a6e0074d400e99801d31003a5600f4ab7a095003d25010a4601d2b200e5440349c80793101d25201e48401c2e8058590090aa00e14403c1e80683500905a0160a4024128058210078bc00f17401da6803b4a00768c02ad14055a2003a5a00d4b200e95801d28803a4600d48a00e534024a48049450072820124a40249080e84900708201a0a403c1080481e00902400f5b801eb6803c5d0078b400f1580562a80ac5400d6ea00eda8035b4803b660076c200ed58035aa803a6e0074cc00e95afe92a010a4600d47c03a56401ca880693900f26203a4a401c2e8058590090aa00e1440341c80783100b0520320a002412eca024007ade00f5ac01eb3803d6302f8de05f19c01e2f803c5700d6de03adac035b380eb630076b600ed5c01da980eb4b00d68e0269a801d29006a3a0132de0265ac04cb500996702f2cc02658c01ca980395201329602252804ca380894600d27601a4e801c9681586f0190d605619c0643180385f0070b600e15c01c2980c84b02b08e0320fc0341d80683701906602608404c0f80481d01303601606404c0b80481501302601604401eb7803d6b007ace00f58c01e37803c6b0078d400f19f6aa33003c630078be00f17801e2eed236fda06ce00ed7c01dab803b4f00769a00ed2801da3803b46d9e68bb38d1003537ecb26b00d4cfb2498c01d2d803a5ad264b200e95c01d2b003a530074a200e91c01d23665245b1247601a8dc074b580e9630072b600e54c01ca5ec814900728600e5040749d80692b98825203a48e29090bb006f0190d6d7019c0643180385f0070b600e15c01c2980384f00709a00e12c02c2480384700908a00e10c01c2080c83b4ca06e0320bc0341580682701904603a07c06409816a6c00f4d002299003d30003c590078a201ad78035a9006a5ed8a4ba00e9180352280aa3a01546c03a4a40749080482d00904a00f5e401eb2ec646500f6d201eda0035b2ec43640076bc00ed76f11aa803b52d144eb9fc9d003d34807a68d164cb95099001d2b5e225501549402a91801d1f003a3d01d2d348c56401ca8e6312985a2420161a402432b010590070a20120b402c1480482500b043aecdf35b1b8637278c5e4e99e8950035b6008a7c00f4f1b049d004524008a44 17 131071 7 127 11 2047 23 8388607
def cc_33_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x89c244a09eb74f30578823c401dd0ae513728039401c40ccda9581daba0d580aa808538126e5d04665e482f0017604b9045c0124d28d2a86704330118820be0c2a6a002a 0x231f0055be007a4801547001b590045b2010e7e015cfa02b5f8046be808d7c00daf402b5e4036bc006d76011aea01b5d37f2b900ad7102fae002b5a8056b36fd47d0078f38111d401e3880ac6a0158cc02adf8045be00ab660076bc00ed380853480aa6100d4ba02296803d2c80aa580114ac01a9540352a007a51d344957a89180551c80aa380272f204e5c4054ac80e95102725204e4840243e8058790090ea0161c40242e8058590090aa0161440541a80f82d01f04a01f9d0035aa003a680074b9bd895003ebe007b5800d6a801a95001f386f947c00d6f801edc001d3e007d6500d6ca01ed28035a3006a6500749c01e92b7a923003a4200d27201e4c40749480792100f07a01a0d40241680582900904a01608401ebc006d68dec8f800f1c37a9be007a48df6afa00f5e4036ba803d71df4ad3be15940363f00ac7ddee8f801b1d403639010c6500f6b401ad5803da5006b460074bc01e96b7a12b003a5200f49402a918034bc80e97101d2d201a4e403c9880e92900f2420121f402c3c80487500b0e202e1a405c3280783d00d06a0120b402c1480482500b04201b5bc036b5806d6700dac601b1bc03637006c6700d8c404317c0862b806b5f00d6b601ed68035ab806b5600d6a601ad2c03da5006b4700d68c01e97c03d2d807a5700f4a601e92c03d2380696b00d2c603a56c074a980e94b00d27601a4e40349980793100f25601e48c0343780686b00d0ce01a18c05c2f80b85b0170ae02e14c05c2580b84700d07e01e0f40341d80683700d06a01a0cc03c1780782b00f04e01e08c05c0f80b81300728001213002c20003a500072b8026563788aa0039500278f801adf008db8009a7002f2f801e5e1fc0ba00997000b8b8026142002b5009c5e0138ba022d74045aa80ea5e00d4ba0265a804ca900695000728401a4ab7702f00485d0090b80161640242a81585200b0a20161400ac26815845013023bc15af77ab3813c670278be04f15c075b5806b5f01d6b601ad5c075a980eb4b00d68e0269a804d29006a3a0132d601e5a804caf80395e0132b602656804cabeed1560132a600e54804ca580894a01328e0225180349680c86b02b0ce05617c0642d8158570190a603212c09c2380c83f00d07601a0dc0641980982101303e01207404c0d80581901302e01205404c09805811de6adfbc95bb6f2b6f5846fea28da01b1ac01e34806c67ca28cbd3918c01e30f4845be5e8afca4dbf8a9b771336de1c6d801ad9eae9b2f06362e066afbfcd3f7e1a3ef325bde44b3b9494403527ea224bd2849401a91ef49235c8243b284776448e80351bd5523600d2d72cc5a4074b1eec16101d2b603a52c074a180e93b00d2573184a407491c541210190de0121b40343580586900d0ce012194064318058610190b6d8415d8f82780c84b59608e03210c0641da6f03701905e8cc0b4034158068273c604a03208c0740f80c81301568802e1b00643000e948dd48bfba516f7422bee74530156be02ad5c055a780ab4700d49e01a92c03523806a4300d47601a8dc074ad80e95301d29603a50c0549d80692b00d24602e17c05c2d80b8570170a602e13c05c2580b84701708602a0ec0541b80682f00d05601a09c0341180b81f01702601b5bc036b5806d6700dac601b1bc03637006c6700d8c402b17c0562b806b5f00d6b601ad5c035a9806b4b00d68e01a9bb73136006a3e00d2d601a58c074ad80e95301529601a4ec0349980686f00d0d601a19c0343180b85f0170b602e15c05c2980a84b01508e01a0fc0341d80683700d06602e07c05c09809a600232a80269a005cb60059600090c802e15002cb400b9640090d802ad7c045ae80ab570116aa00ed3c055a680ab4701568a00e97c01d2e807a5b00f4b379c95c01d2a807a5300f4a200e93c03d25807a49bce48e00e90c03d20807a3b01546fb9056c04cacee31530132a349852c01ca180a93b02325601e48c05c2f80485ddc40b601616405c2b804855dc20a601614401c27b0404b01708e00e10c0541d80a83700f05e02e0ac05c1380782301703e3fc04c0462f803c5e0118b60431680462b808c560118a600f148045ab010a5f00f4b604295c03d29807a4b00f49201e8e409cad813953011296022524044a180994102125601e48c05c2f80f85b0170ae03e14c0442780484d0110960161240442380484501108601610403c1780b82b01704e01e08c05c0f80f813 17 131071 7 127 11 2047 23 8388607
def cc_33_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x804540202010100807e83bf401fa00fd007cc3b5b199d20b337550927c592c248a973b939b450da00688934009a000cc08610a225c9081482042c2a154188c3c36200036 0xf9f003f3c006e74b6cce1c8d1f00563872136ce406c001a9f38f93871d47c0078e1c70df001dbc006b74e366c801a8d001f3e006e74e32ce1c60db38b9b0006a7c01548001b5bc036b76f756d0158b602b15c035b7f2836d00d6d601ada4035b3806b6500d6c7c9cd87921adf1e35701569fc68d2f8b1a380ab4300d4b601a96403528806a4700d48602a9080351f806a3bd3a47401a8dc0351b006a3300d2d601a5a4034b180e96101d2b603a52c054a180e93b01d26601a4ac0349480692301d24201a1bc0643680686b00d0d201a19c034328068630190c203216c0642b80a84f01909603211c0542180c83f0190760320dc0641980682f01905a01a0ac0341380682500d04603207c0640980ad6d0118dc0231b4045b7006b6c0116ac00ed3803536808a390132d2026584024368058690090ca0161840441a808d6b00fad402b1ac05633808c5f0118ba02316c01e2c808c57e288aa02314c01e28808b6600d6ac022d38045a300aa6b00d49e04292c03523810a4301147201a8d4054b580895b0132b202254c044a880e94b01d2860224e40349580e9230150d602a19c0442f80485d0110b60161640442b8048550110a601614407c2780c84b01f08e03210c0441c80883501905e01a0ac0341380c82301d03e03204c01e32808c5e0078a400ed94045af003b5a0156ac00ed4801d1e807a3900d46a00e8c40749c80393100707a0160e40241a803831007adc05f1b805636817c6c00f8d202b19405631008c610118c000ed64045a7008b4200d4da01e9a403532807a6101d2d203a584024368058690090ca0161840462f003c5d0078aa00f14801db500ab660116ac00ed5401da7003b4d00747a01a8d40749c80393100707a0160e40241a803831015ada02b59401e37003c6d0118b402b158045b7008b6d01169c00ed24045a1003b4100d4da01a9940452080e96901d2c20121b402c3480486500b0c202213407c22808c5b0158afc48d6f889ab808b4fe20697c3cd1c045a1ef725b00d4ae01a91c04521806a3fd4647601a8dee511980e95b01d29602250c0749d80e93300d25603a48c0642d80f85701109e03212c07c2380884301f07e0320ec07c1b80c83301905e01a0ac0341380c82301d03e03204c03eb5010d66e188d5c291980362b006c550074b201a94403526806a4501d2b203a544074a480e9410090ba0161640242a805851019092032107862be003d700218f800f1e00363a003c700156f80429200352270936c015ad0023583849ae017b50007cf801f9e00373a010e70e148d805f183841be00ab6c00d4f80429c0036b7806d6e021ada01b1bf86a36806c6b00d8d201b19c03632806c6302f8c3c2d16f83a2b806b6eabc6d801a96c0352c806a5100d49e01a92f4e125006a4700d48c01a90c034b580696900d2c603a584074ad80e94b01d28601a4ac0349480692301d24201a1bc0643680686b00d0d201a19c034328068630190c203216c0642b80c84f01909603211c0642180682f01905a01a0ac0341380682500d04603207c06409816d7c00faf00235d00b6b8008b5c007ae002ad100473d007e7900fcf00435b80b63e803c790158ea00f1c782a36803c69c248ca00f1878222a80ab6e0116d802ad180553f006a7d00d4f801e9e405539007a7102d4e00429674d9255eb2460152f203a5c409cb481396102725204e4840243e8058790090ea0161c4024368058690090ca01618407c1680f825007af802adf001d28007d6a007acc00f1a805633003c550156bc00ed1801d2c803a510132b20265440242e8058590090aa01614403eb7007d6d0078d200f184055b7008b6c00768c02a9b803d36803a4601325201e48402c3480586100905a0120940873f00ae7d007afa00f5e401eba803d71007ad402b59b8123f003c7de028f800f1e801e3c803c7800d8ec00f1d40363a003c720078e200f1c001e3500ac660156fc022df001dab003b460214d202a98401d2d003a5600749a00e92803d24f0024800748c01a91403522003a410272f204e5c4074a480394102725204e4840243e8058790090ea0161c401c2680584900908a00e10407c1680f825 17 131071 7 127 11 2047 23 8388607
def cc_33_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xf801e813a857500ea01d207a407401e20dc403840ed86db01b603288c442830af81df003e00750e92b0c0c86a30d001a001440103020002040008000 0x158d80231839c136010a60007cf80439e31633a003e70e7c8d800f180055be73d36ce6e4f80429c39d22c73825c00fcf98a55e0036ba73b35ce724f9cdc9c0086b4007e78c3ece9cd51b39a1be010b7000d4f801f5bb99236e1f465e3e6dc042d8b98937007a6d00f4740228d808cb481196101325201e48402c3480586100905a01209401f3f003e7d007cf99019e803f3c807e78c74cec01b9d40373a003e72b6ace200f9c001ebf6f856ee8e8ddd191b7a2a36003c69c748cbd1118801e30803c600078b3d04df8055bef3f37c0156ebcf0dcb8f1b700ab6de226d802ad97839b170435501569a02ad179b13f006a7d00d4f801e9e40353af3327200f4e3cc09c37c12ce9f24abd848c02a8e80551b00e97901d2e32e05a7778b0cc71298aa2420121f402c3c80487500b0e20121b402c3480486500b0c2d9015409416812825007ad800f1a396232008b5c0116a800f5a395ab2008c6c007698022d100352a00e948007cf9cb11b395a30006b7c0116d801a9f00551c006e7e015cfa01f5ab9723e806c7900d8ebcb51c40562e803c59e548aa00f144035bb006b740156cc01ad58055a700ab4600d4d201a9874f125006a4600d47202a8e00351a806a3400d2f203a5c4074ac80a95101527201a4a40749080c87d00d0f201a1d40643880485d00b0b201215402c2880a83901506a0320b403412807c6ace08cc00f17b8e22b008c52e4c6d5c84d9b8e9ad71835600d68c01ad1401d24806a4100d47a01a8d4074a480e94101d27203a4c40242680584900908a0161040641c80c8310078d5c8119801e2d7174560076d56d8d98045af7193560076a400ed3801da6803a4d00749400e91803522806a4400747401a8e401d1b003a3101d29200e50401c9d00e93901d27000e4d801c9880692901d24203212401c2080383d00b0720120d401c18f2647c0078e19c0df001dbc006b740076e1c948e00351a72246c02f8c0042db391236017c6c 15 32767 7 127 11 2047 23 8388607
def cc_33_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e60c0cce010afc887199b03154676a3005082280093f029d054cc39dd14ee0073872a1f94418a0044a8b254010e384a7a22060f8305e3c290c13030980038281c00001c 0x32d2b5e4e56aee6ace01b59801e35f7146aedc8cfda119803e2f807c5e00f8bbd9cd9fb31af808b5deca6ae022d5401da7f6434700f4d7bd099c01d2f803a5dbf84ae00e95403d29803a4f00f49601e926fe123803a4300f48201e8ec0851bd4c16bec62b6026567b10a9809951a5029600e50c0f49d81192b00f246e781ac05c3380b85f0090bbd8416c02c2c80b8570090abd7c14c02c2880384f60e09602e11c01c2181c83b01706e01e0bc05c1580b82700f04602e07c8200980ad6b015ace02319c03633008c5f0078bc02316c0862d008c570118ac02314c01e29008b660116bc01ed3805533810a5f00f4b604295c03d29807a390152d604e56c09ca980894b01129202250c04ca081092b00f24602a1ac0543380b85f01f0b602e15c07c2980884f00909a02212c02c2480884700908a02210c02c2080883500f05e02e0ac05c1380782301703e03e04c04d2c00395c0132b004655001ca8013c7c01d6f801edc004d3c01197c00d2f00465d004cb875c56beb6ace04f19c09e2f813c5701d6ce03ad7c03dad80eb5700f6a601ed2c075a3809a6a0134b401e8c804cb580696a0132be00e57804cad80995a0132ae04655804ca980395201329602252804ca380894600f25a0361ac05c3380b85f01b0b602e15c06c2980d84b01708e01e0fc05c1d80b83700f06602608404c0f80481d01303601606404c0b804815013026016047c9ab5f88567f0e8cfe1117fc1a2bf8236dde66cfbc8d97659af807b5bd4a6b57ecd5ef71ab007b5300f697658d28085a3d57346de64cfe0499b79132f7a25f0074bc01e96f4612d777257ebc4ac01e94c01d29007a4bb0649404291fae92354b16ba4e2b744054c0f4a581193b99227201e4ce2c89881192beb425201e48e23090b9d06b0170ce02e17d8282d80b8575580a607212c05c2380783f46807a02e0ec05c1b9e503500f06601e0bc0241680b82b00b05202e09c0241280782300b04202e07c80809806e7edf6cfa00f5f801ebe803d7c00fad59bd5980363d003c7900d8f001b1d80363a806c740078e3d351aba3a33006c5600d8aa01adfb971bef2837c00d6ea01adcb869b800ab5d0156aa01a9a403530803a59d424a401a946d4128006a4dd4249401a91803522806a44b2647401a8d8034bc80e97101d2b203a544074a480e94100d25203a4840643e80687900d0ea0321c40242e8058590090aa0161440642480c84101905a01a09403f3a6f6254eae489cc88f39622a008b640116b80175b00662a00c8680090c803210002eb6006c6c0078c003a5800242e00c850019091d595ac03eb5685567b4eacc00f1afa5a35746467e8a8cc01b15c0362b006c55e0a6cfd54d7c045aef543570116aa00ed3f7e9a3efb26b00d4ce00e96c01d2c806a57d164a600e94401d27806a4dd1649601a91c03522803a43b2a47601a8dc074b580e95b0132b203a54c04ca880e94b01d29200e50c074a080e93b00d25603a48c06435b68067ea60be0121740642d805859ea40ae0121540642980585100709e03212c06424acc0470070860321040641da7603701905e01a0ac0341380c82301d03e03204c03eba006b6400f6b000e9b3a8132007a5801d2b001b9fba7b3e803d7d007af400f5e401ebc006d76007aea01b5d001eb574456600d8fc00f1f72a23e003c6ab6a8cc00f17801e2e806b7ee5a6fbc9cdf0035ba806b7202f6e000ed34055a2806a6900d4c200e97401d2d003a5600d4aa01a95001d25006a49b5049000e91801d20d9223a00d46c01a5e4074b880e9590072a200e528074a480e94800728c00e5040349480e9210190fa01a1e40343a80c8710190b200e14401c2680584900908a00e10406416806825007af800f1e00363a72637ce186e001a910074b00058600078cbd3115801e2a808b5d0116aa00e9340352280e94900728201612401c20807d6e0078d200f187929b7010b62e944dc01e9b401d23007a3a01146c0264a403c9080482d00904bbe99fba6abf003d7de96af800f5e401eba803d72007ae200f5c001eb2e6f47e0078fb69d1f001e3d003c790078f001b1d801e3a806c740078e400f1c401e38003c65e486fc02adf7891be00ab75e166e400ed74055aa803b4d01568bbe89a401d2d003a5600749a00e92803d24f4924800748c01a91403522003a4101547402a8da5c8bcef017101d29200e50664094c571210090fa0161e40243a80587100709a0161240242280384102505a04a09401f3e006e740078d9c84db3851b0006a7c007ae800f59001e3474037c00d4f9cc89c001eb7006c65cf68abd08dbb9f1b1008b4d01168bcec9b803536806a65e6a4c403a5a4074b080586900b0c200f9f001f3a63b46ce406d805ed800353e016b6ce744d804298001ebe637578c5eae800f5c3a1ab400ad60e846b800ed439c93e734270007adc02b5a8086b4810d68015acc023588056b0808d60df28bdd00d7401dace2f3550076a20229b8045316f9249d404757b48d809cac81395102725204e4840242e8058590090aa01614407c1680f825 17 131071 7 127 11 2047 23 8388607
def cc_33_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xb702dc0b606b8877ddcc46f10f333c00f003c00d473404b472d00b40271898125049012400882163044510043820c0828209041050400004 0x1df4d53bf2be003d7000d8e801b193be1be00ab4400f4b001a91001f3d780676007af5b355d801eb7003d6d0078ba00f16801e2b00ac55efe8a801edf403dba803b6a00f6d201eda001db3003b610076ba00ed6801dab006b55bcc6a801ed28085a377b27600f4ea00e9a803d34807a680074cc00e98801d30803a600074ac01e9572392a007a4a02148c03a56401ca881193900f2620464a403c9080385d00b0b201215401c2880783d01706a01e0b405c1480b82500f04201ed6001d36007a580074a001edc003d3c003a700074b97f99e80373b77957aef0aec01f5b803eb680ac6d0158ca01edf403dba803b6dbde6cc01ad96f31b2007b5a00f6b201ed62f79ab007b5100f694042d1b7a13b007a750074dc00e9b401d36003a5e00f4b401e96403d2c003a5200f4a201e94003d25010a4601d2d203a58408c9c80793102325201e484024368058690090ca01618403c1e80b83500f05a02e0a405c1280782100dad1bd91f3bb1be76f27ceea2e002e1f3ba038007a480078cbdc917801e2e808b5d0116aa01e92401d20803d78007ad000f1a3b81be76f27c00f4e1da898008530007d6ced46d8042d8001eb7007c69c7a8b3db4dbbb61b1008b4d01168bdac9b803d34f6926200f4c201e9800b6be008d7800dae805b5c0045aa008b640218d8022d7003eb4008b5c0134c004655004d3400b96c00b2c001219005c2a2db03400b2d002e59002436760044 14 16383 6 63 11 2047 23 8388607
def cc_33_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xdbdeeb25b1f7577b0aba0cf2d64f5511ac8090c0401f618de3a6d04338619312c98064c031a198c02be8f5f00aec19397a882940c69ec34c06c433a1794040f81b0a001b 0xdade01b5ac036b5006d67f3eacc01b58c05637803c6b02f8ce00f18c01e2d803c5900d6ac00ed5003537806a6b00d4ce01a98c0352b806a5600d4aa01a92c0bd25006a4700d48c00e90c0351c80e96b0152c601a56c04cac80695300d2a203a52c01ca180692b00d25201a48c0749080a86f0190d603219c0543180685f0090ba01a16c02c2c8068570090aa01a14c02c2880384f01909603211c01c2180682f00d05601a09c0341180c81f01902601f5b803eb6816c6d0078d205b19401e3080ab6e0116d801e9a403d30807a5900f4a201e9280bd230099690132c20464a403c9080486d00b0d201219402c3080ad6f007ad605f59c01eb1807b6f00f6d601ed9c03db1803b5f00f6b601ed6803dab817b5600f4de01e9ac03d35007a67f3a4cc01e98c01d2f803a5e00f47e01e8f803d1e81196b0152c604656c01ca980793b02327201e4cc03c9880792b01325201e48c03c9080a86f0170d602e19c0543180385f0170b602e15c01c2980783f00f07601e0dc03c1980782f00905a01e0ac02c1480782700904a01e08c02c1080b81f01702602b5bc01eb5813d67007ac602adbc075b580eb670156c600ed7c075ad80eb570076a602696804cb780996b0132d402659c09cb300996301327e01e4f804c9d80693a01326e01a4d804c9980793201125a02a1bc06c3580f8670150c600e17c06c2d80f8570070a603a0fc06c1d80e83701b06602607c0240e80981b00b03202605c0240a80981300b0220235bc056b5fb156a011acfebd598056b180ac6f0078d7eb91abd6233fa24660078c7e80d9801daf003b4e0154dfe0c9af7e13380aa6302f4bfe789740452dd7a2590114af5609540bd29f9c25100749faa492eff923803a43b2e47204e5ac054b180895b9ec2b204e54fcd8a881794b0072873304ae2f09180a86f0250d603e19c0543180f85f0090ba02216c02c2c8088570090aa03e14c02c2880384f61009603e11c01c21a7803501f05e8340ac07c1399002301f03e41804c055b7808b6d0156ce022d9401da780ab4d01568e02ad1403537806a6dd224d600e9a403533806a650074c600e98401d27806a4dd2249601a91c03522803a4301547601a8dc074b580996901d2c6026584074a580394301527601a4ac0749181286f0090da0321ac02c348128670090ca03218c02c3080384f01909604a11c01c2180a83b01506e0320bc0341580682701904603a07c06409808c6f02d8da0231ac01e34808c670118ca02318c01e30808b4600d4ce01a99403527810a4b00d48e04290c0351a80896b0112d202258c04cb080e94b01d28601a4ac0749180886f0090da0221ac02c348088670090ca02218c02c3080f84f01909603e11c0642180c82f00d05601a09c0641180e81f01902602b17c0562b806b5f01d6b601ad5c075a980ab4b00d68e02696804d25006a3a0132be00e57804cad80995a0132ae04e55804ca980395201329602252804ca380894600d27601a4e80942f80c85b0250ae03214c0542580a84701907e01a0ec0341b80c83301304202607c0240e80981b00b03202605c0240a80981300b02200f167cca2af9835501569e02ad1fc1134f8125500d49faa092c03523dcc24301547601a8dfcb8ac80e94b01d28602a4ec0349580e92300b0b20121540942780c84b02508e03210c0541d80a83701905e01a0ac0341380c82301d03e03204c01e2d008b4d00d68a01a99401d2f003a5200d49de54934034a480994100909a01211401f3a803d750078da02b19401e2e80ac55df46ea00eda801db3003b5d0076b401ed6403dac003b5600d6abe50d5001da880ab4a01568dbe89d401d37003a6d0074d800e9a801d33779265ee24c800e98801d2f003a5d0074b800e96803d2c807a580074ad7f89572712a003a520074a200e9400552500aa4601d2b200e5466589cc5c131eb825313048401c2e8058590090aa00e1440941e81283500905a0160a402412805821f1e6f9e28dc001d3e637278c5e4e800e9c001d2676d2440116dc022d8b7c9aaea734abf268c0229b80553500aa660074c5be495401d2763724aee048c00e90809c9c81393102725204e48407c1e80f83500905a0160a4024128058210158f9e38df0085b8003a7c0214f18b09d001d38003a5ced84a801f9f3c79be78e370c524f001a9d3b592200486c00d6da022d940353378c26500d4ab8a492bb792300996900d2c203a4a40749080486d0090ca0160a402c10f6a344f148f80431c003dbc61f374ed26a801a9f001f3f003d69f248fc02b1f7c8a3e00ac75f208e402b1740562af8d37e00d6fbe2cdf003dbc806b75f126e401edc403db86f8365d4c6b57e0d58055a500ab460074fdb349f401d3e64027a00f4f201e9e31d13b006a7500d4e800e9c801d38803a70df04ca00e97bc012e803a5cc804b5db895bbc12af682540074a402a9280552300e97901d2e33284e62d098f5b1298962420121f402c3c80487500b0e204a0f40941a80482d00b05201209402c10816d7d007af202b5d401eb880ac560156fc01adf40b5be006b750156e401edc403db8010b650216b57dcd580453b006a7500d4e804299401d2f010a5aece4ac00e94805522808a440152f203a5c409c9c8109310272520424840243e8058790090ea0161c407c1e80f83500905a0160a4024128058210078b401a99803532803a5e0074a401a938055268069490132820121340242280582900b04200f5a8056b3003c6a00d8cc00f16801d26803a450132920265040242680584900908a01610401f3d00ae76007af402b5d801e33003c560156fa042dd401db5003b660076ba00ed6803dac807b580076ac01ad57c31aa003b510154ec0429d401d37003a6a0074cc00e98801d2f003a5d0074b800e96803d2c807a580074ac042957c292a003a520074a200e94005522808a4401d2b200e54409c9c81093102725204248401c2e8058590090aa00e14407c1e80f83500905a0160a402412805821015cf402b9d8056bd00ad760158ec00f1b801e2f00ab7d0216ea01adb4045b5007b6900f6d0022d98035b280ab6400f6c2042d6afa9ab007b4901569002a9d80853a80aa6e0214da05e9b004535007a6900f4d002299805532808a640154c401e98403d30003a5e0214b5d9095801d29007a4901149002a5a4074b081393902126204e4a40849080486d00b0d201219402c3080a84501f07a03e0d40241680582900904a0160840562f80ac5700d6ca01ad7c035ad806b5700d6a601ad2c035a3807a65dcc4c801e97c03d2d807a5700f4a601e92c03d2380e95b01d2a602a52c0349d80693300f25601e48c05c2f80b85b0170ae02e14c0542580a84700d07e01a0ec0341b80683300f05e01e0ac03c1380782301703e02e04c036b7006c6fca88da01b1ac01e34806c6700d8ca01b18c01e30806b6f00d6dc022db6af1b6006b6700d6ca01ad88055a780ab4700d4b201a93c03525da824a00d48e01a91803521806a3b01547401a8dc0351b00696b00d2d201a58c04cb080e94b01d28602a4ec0349580692900d24603a4840343780486d00d0d60161a40343380486500d0c601618405c2780c84b01708e03210c0541d80a83700d05e0320b40341580682700d04a01a08c05c0f80c8130158a801edc001d3c003a70c824a800f1a805633007b6d00f6ca01ed68045ab003b4a00768c02a99803d3280aa5e00f4b402295801d27003a4a00748c00e90808c9c80793102325201e48403c1e80b83500f05a02e0a405c12807821 17 131071 7 127 11 2047 23 8388607
def cc_33_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb006540b29037faab2da54e929e134514931f478420078e6b3639fab6cd3846823435d69a610a360510127c193c049d024b07258012c009404490219960b03814880014 0xf7e2c1ef8183de9ba003d6f007adc00f5b401e37816c6e0078da00f16c055b7003b46f904dff149afe0133fbc2630154b602a95c01d27803a4b00748e00e90c09cb58139630152b600e52c01ca181392b02724603e1bc0943580f8670250c602a16c0542b80384f00709600e11c01c2180f82f02505603e09c0941180f81f02502600f5bc01eb7003d6d0078b600f16401e2880ab6ef606d800ed1805537806a6d0154d601e9a405533806a650154c601e9840552d80aa5700749e00e92c01d23803a430152d60265a4054b18099610152b600e52c01ca181392b02724602a1bc0243680a86b00b0d202a19c0243280a86300b0c202a16c0542b80384f00709600e11c01c2180f82f02505603e09c0941180f81f02502600f15401db2803b55f606a800e93c01d25803a4700748600e8fc01d1dfb823900746e00e8cc01d1880394b00728600e4ec01c9981392b02724600e13c01c2580384700708600e0fc01c1e80383b00706e0120d401c1980f82f01f05603e09c07c1180f81f01f02600f15401da7003b4200747c00e8f405c1c80783100905a01209403eb7007d6d0078da00f1a401e32803c610078ba00f154055b7003b460074d200e98403d2c807a510132d2026584024368058690090ca01618401eb7803d6b007ace00f58fdc237003c5600f6de01edac03db5007b67e006cc01ed8c01daf803b5e0076ae00ed4c01da9007a6f00f4d601e9a803d33fb726600f4c600e95c01d2b003a3f00747c00e8f408cb580a9630072b600e54c03c9d80793300f2560264a403c918079210150de02e1ac05c3380a8630070be00e16c01c2b80385300f07e01e0ec05c1c80783700f06601e0c403c1780482d00f0560160a403c1380482500f04601608405c0f80b81300d8cc01b19401e2f003c5a0078ac00f14803536806a6500749a00e91404ca480994100909a01612402422805841007ade00f5ac01eb3803d6300d8de01b1afdaa35006c6700d8cc01b18c01e2d803c5a00d4de01a9afc3135006a6700d4cc01a98c01d2f803a5e0074b600e94c01d29003a4f00749c00e934074b580a9630072b600e54c034a580694900d286026504034958069230150de0321ac0643380a8630070be00e16c01c2b80385300d09e0121340342580584900d08e0121140342180584100d05e01a0ac0341480682700d0460320840640f80c813007ade00f5ac01eb3803d630156de03adac075b380ab630076be00ed6c01dab803b530134d400e94804d1d00996f0132d60265a804cb38139660132c60264fc03c9f00993b00d2740264dc0349b00993300f26400e4b40543780d86b01f0ce02a18c01c2f80385b0070ae00e14c0741f80d83b01d06e0360cc04c1080981f00903a02606c02c0c80981700902a02604c02c08803d6f007ad600f5a801eb3fbb566007ac600f1bc01e35803c6a0078cfee919801e31fb936e0076ac00ed1805537f8426bdfe4ce02a98c01d2f803a5b0074ae00e94c01d27803a4d007497ed892401d23fb424500748600e90409cb580a9630072b600e54c01ca5fb314900728600e50666895c5f1230150de04a1ac07c3380a8630070be00e16c01c2b80385300709e00e13401c2580584900708e01211401c2180384101f05e8380ac07c1399102301f03e41c04c056b680ad6702faca02319c04633008c650154d602a99c01d2f817a5b02f4ae00e94c05527806a4d01549601e92405523806a4501548601e904054b58139690152c204e56c01ca980a94b01329202a50c04ca081392b02724602a1ac0543380385f0250b603e15c01c2980a84f00909a02a12c02c2480a84700908a02a10c02c2080f82f02505603e09c0941180f81f02502600f17c01da5808a5f0114b602295c0452980aa4b01548e00e8ff5691de0823700746602256c044a980a94b02727600e4cc09c958139230110be02216c0442b80885301509602a11c01c1f80f83b01f06e00e0cc07c1780f82b01f04e03e08c07c0f80f813011ade0235b8056b6808c6f0118dc05b1b401e2d808b6ef606d80229bc03536808a6b00f4d202299c03532808a6300f4c202a96c0552b803a4fd5849781c91c01d2180896b0112d202258c04cb080a95b02729600e50c09c958139230110de0121b4044358058690110ce012194044318058610150b602a15c01c2780f84b01f08e00e10c07c1780f82b01f04e03e08c07c0f80f813011ace00f19c05633003c650078be02b17801e2e80ab660076bc00ed380553580aa670154be02296c0452b80aa5300749e00e92c01d23803a4301547202a5ac044ad80a95300729600e50c09c958139230150d602a19c0542f80885b0110ae02a14c01c2780384b00708e00e10c0541a80f82f02505603e09c0941180f81f0250260435e0046ba006d700116e800f9f801f3e80ad6a015ad205f5a0056b0803c6a0078d200f1a001e3080ab7e0116f802ad9801daf003b4e007699eb49f40853ce042750214e205e9740552c80aa5502f4a200e93755924e0224500748202a8e409cbc8139710152b204e54409ca48039410090fa0161e40243a8058710090ba0161640242a80585100709a04a12407c2280384101506a022d9339132008a54011489e98983d293060357c0118f8022df3d21307a917001f0f9ea01c3d30b07a5060f486e802292001eb7803d6e007ada02b16c0562c80ac510156dc02ad5801da77ab26ff544d7e9c99fd193180aa5b0154ae02a93c04525808a4701548602a8e409cb58139630152b602252c054a181392b02724603e1bc0943580f8670250c602a16c0542b80a84f01109602211c0542180a83501f05e04a0ac07c1381282301f03e04a04c0563500ac6600f6d402ad980452f007a5200749c00e90803d1f007a3d01707201e0c4024168048250078d600f1a404633808c630078c202316c0462c808c570118a2022dbc045b7003b6b0076d2022d9c01db1808b620076c200ed6c055ad00ab570156ac0229bc04535808a690114ce02298fd093080aa5b0154ae02293c04525808a4701148600e8ff5511de012370074660225ac044b180a95b01129602250c09c9d80393302725604e48c0443780486d0110d602219c024328088630150b602a15c0442780884b01108e02210c01c1f80f83b01f06e00e0cc07c1780f82b01f04e03e08c07c0f80f81300dadc01b5b40b636803c6902d8ca00f18403536806a6500d4ba01a9540bd25006a460132d20265840349480e9210090da0161a402432805861 17 131071 7 127 11 2047 23 8388607
def cc_33_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c049b829a0698c58e2b8b4b806c7c5070af6765605c53745244496448443f253a922db429121bf510ad0336030003000300024302400240020101c100070000 0x278f80269c009caa0089440278f80269e007e3e00f97c00b2e00121d007c2a00884401f8f80165e007cba00487c011089fbcdbbd81b6003b4efda4de01a9b7f5135807a69fca4ce01a997ef931807a6100749facc92f0c923803a43b32473f785ac04cb4fdd1630132c205e52c01ca1cd112b8ce24603e1bc02436fdc06b00b0d203e19c02432fdb06300b0c200e13d8602580f8470070869e80d407c17a1102b01f04e65c08c07c0f90d01300f8bc01f17401d2e807a4900f48202656404ca880485d00b0b201215402c28807b5f00f6b601ed6803dabe1735600f6a601e97c01d2f007a5b00f4b401e95fec92b007a530074a404656c08ca980793b02327201e4cc03c9880792b01325201e48c03c9080b85f0170b602e15c05c2980783f00f07a01e0ec03c1b80b83500f06601e0bc0241680782b00b05201e09c0241280782300b04202e07c05c09806c5600d8aa00e96403526806a4500d47202656404ca880e94901d28201217402c2c80485500b0a203212406420806c5ffae8ba01b16c01e2c806c5700d8aa01b14c01e28806b5eabc6b801a93c03525eb224a00d48e01a91803521806a3900d2b601a564034a980995101d29603a50c0349580692900d24603a4840342f80485d00d0b60161640342b80485500d0a60161440642780c84b01908e03210c0341780c82d00d05601a09c0341280682301903e03204c075af80eb5b01d6ae03ad4c04d2d00995f0072bc02656c04cad0099570272ac02654c01ca900993f00f27c0264ec0349d00993700d26c0264cc03c9900f85f01b0b603e15c06c2980e83f01b07603a0dc06c1980981f00903a02606c02c0c80981700902a02604c02c08803c59fb48abee4d3bec12cfd6255da449fac092f0b123dcf243b30473f54566950a5d131439a025719048c02c2c80485501f09ec2812c07c23aaf0434f206a03e0bd0801580f82732804603e07c85009803c6b02d8d405b19c0b633008c570118ac0231540b535816a6702d4be01a9740b52d807a5902d4ae01a9540b529807a5100749fabc92f08923803a430272d605a56c04cac8169530132a205e52c01ca1ccf12b8c424604a1ac07c3380f85f0090ba05a16c02c2c80f8570090aa05a14c02c2880384f03709606e12407c2380384303708203e0bc0dc1580f82703704603e07c0dc09806c7c0118f001b1d00863800ad7e007afa05b5f001eba803d72007ae200f5c001eb2808c760078ea0231d001e32803b560156a800ed18045a2016a7d0154f202a9d40b538803a4d021493f4891401d2080a9790272e204e52401ca080487d00b0f20121d402c3880384d00b09201211401c20803e7c021cf00239d003738003e7e007cfa00f9f001ebf00ac6e02d8da05b1b001e3480ac620078c200f18001e2c80ab7e0116f802ad18055a27d027d0214f38489d408538816a6d0154d202a9940b530f042550272f204e5c4054b48139610090fa0161e40243a8058710090da0161a40243280586102dada05b59403637006c6d00d4da00e9a403532803a6102d4b401a95803526806a450132d2026584024368058690090ca01618403637806c6d00d8d600f1a403633fce46500d8c600f1840b62d816c5700d4ce01a99803532806a5b02d4b401a95c0352b006a4f00d49601a91c0352180696b0132d201a58c034b080e95b01d29603a50c0349580692300d0de0121b40343580586900d0ce012194034318058610190b603215c0642780c84b01908e03210c0341780682b00d05201a09c0341180c82101903e03204c0b6b5016d6600f8bc01f17403d35016a660074ba01e96401d2a807a5100f49201e90404cac8099510090ba0161640242a80585102dad605b59fd0a2b007b6b00f6d401ed9c0b5b3007b5f00f6b601ed5c03da9807a5f0074bc01e96c03d2d007a57f984ac01e94c01d29007a3f00f47c01e8f408cb581195b0232a601e4ec03c9980792b01325201e48c03c9080b86b0170ce02e17c05c2d80b8570170a601e0fc03c1d80b83900f06e01e0cc03c1880782f00905a01e0ac02c1480782700904a01e08c02c1080b81f01702604f5ac09eb380eb6b01d6ce03ad7c075ad80eb5701d6a60269a804caf80395e0132b602656804cab8139560132a600e54804c9f80793e01327601a4e804c9b80693601326601e4c80449680d86b01f0ce03e17c06c2d80f85701b0a603a0fc06c1d80e83701b06602608404c0f80481d01303601606404c0b8048150130260160440b637fd346d0118d600f1a404633faf46502d8c600f187e8a2dfcf457f4068c05a9bfe6936808a6bb064d202299eae932816a63f964c3e1c96f8192bed024fd5c49784091ee712180896b9f02d204e58fe50b081395ba5229744850e67095c6112301f0de0121b4044358058690110ce01219407c318058610250b603e15c07c27b0904b01f08eab810c07c17a0f02b01f04e64c08c07c0f909013f8e4c9f18950045227bf260f7c4c1f115f3e1a3e008b7cf7a4c1f085c007c3e7c1070 16 65535 6 63 11 2047 23 8388607
def cc_33_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c542ac9d384d22f614fa90f52f32793d364c954bc8b3e3919164c8649c3200120e090003e141e020e8105c302e0014060a000441810240800040002000100005060005 0x80547c804470004b7c007b78006b74012b70006a7c8032707ff130005830003e7e003e7d003d69003d6181747e012c7d81647c012c75815472814470012c5d012c5500cb7d81237900cb7581137100da7900da7100497d00597a00597900597880d17600497580817400596a37516600595a2d015623613e00593200d92e00592200487e00487d00487c00386a00386600385e00385200584a00a84680603e00583a7fe03600583200d82e00582200581e00581d003d6f003d6e003d6d003c5b003c59003c5197736f97036e96f36d96936c9663677af3659643627cf357003b4f7bb34d7ac3477a234595626f95526d92b26b68c2698b826765126587526387226178825b72f257003a4f6b424b61c247003a4359b23b56123785e16b51c16984d16384c16154d15b52b14b0039434fb13b4d512b46e12384106f00486d82e06b0058698180670048657fd06300586139f05b37405700384f30d04b2cf04700384329703b28903723502f21402b1f102719c02313a01f113013003c5f003c5e003b5e003b56003a5f003a5b003a57003a53008a4f006a4d008a4b007a49008a47006a45008a43007a41008a39008a3500395b00395300894b00894900894300994100893901392b01392300385f00385b00385700385300884f00484d00884b00584900884700484500884300584100883900883500f82f00f82b00f82700f82300f81f00f813003b4f003b47003b43003a4f003a4b003a47003a43016a3f008a3b008a37016a3300394b00394300893b0139334d412b46d12300384f00384b00384700384300f83f00883b00883700f83300f82f21302b00f82719b02300f81f112013003c5f003c57003b5f003b5e003b5b003b5a003b57003b56003b53003b52007b4b007b4a007b4700ab46003a5f003a5e003a5b003a5a003a57003a56003a53003a52007a4b007a4a007a47008a4600395b00395300a94b00793b01193900793300793100792b00992900792300792100385f00385b00385700385300a84b00a84700783f00783d00783b00b83900783700b83500783300783100782f00482d00782b00582900782700482500782300582100b81f00b813003b4f003b47003a4f003a4b003a47003a43007a3b00aa3700394b00394300a93b01192b00792300384f00384b00384700384300a83b00a83700782f00b82b00b82700782300b81f111013003c5f003c5e003c5b003c5a003c57003c56003c53003c52003b5f003b57006b4f008b4d006b47006b45003a5f003a5e003a5b003a5a003a57003a56003a53003a52006a3b00aa3a006a37006a3600395b00395300694b00694900694300994100a93b00692b00692900692300e92100385f00385b00385700385300684f00484d00684b00584900684700484500684300584100a83b00a83700682f00c82d00682b00682900682700682500682300c82100c81f00c813003b4f003b4b003b47003b43003a4f003a4700aa3f006a3700394b00394300693b00e93300a92b00384f00384b00384700384300c83f00683b00683700c83300a82b00a82700e81f00c813003c5f003c57003b5f003b5b003b57003b5300ab4b00ab47003a5a003a52009a4a009a3a009a3200395300395200994b00894a00994700894600993f00793e00993b00693a00993700693600993300793200385f00385b00385700385300a84b00a84700e83f00d83b00e83700d83300982d00982100981f00481d00981b005819009817004815009813005811003b4f003b47003a4f003a4b003a47003a4300aa3b00aa3700394f00394b00394300993b00a93700e92f00992b00e92700992300384f00384b00384700384300a83b00a83701282f00e82b00e82701582300981f01381b012817009813003b4f003b47003a4f003a4b003a47003a4300aa3b00aa3700394b00394300a93b00c92b00d92300384f00384b00384700384300583b00583700582f00582b00582700582300581f005813003b4f003b4b003b47003b43003a4f003a47004a3f004a3700394f00394b00394700394300493f00493b00493700493300a92b00a92700384b00384300483b00483300a82b4d301b00b813003d65003c5e003b5f003b577fb3457fa344003a5f003a5b003a57003a537f92497f82487f72457f624400aa3b00aa3700395b0039537f51497f414800a93b4d212b46912300385f00385b0038570038530058497f30480048457f204400a83b00a83701282f21202b01282719902301281f10f0137ee26d6bf2696312657e42617f0259008a5101396901396100f86d00f86900f86500f86100485d004855007e7c7ee37c008b647ec278006a747e3264007a606bf47c7ec37c007b70006a747eb254008a4463236c006a6c7e22607e736c006a6c7e1260007e7c7e947c008b7c63136c006a6c7e02607e817000f87c7e60707e326c7e21607e10607e447c007b787e0374006a7c008a48 17 131071 7 127 11 2047 24 16777215
def cc_33_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xd91ef9bbb0ecc8b302b8578d9d435c6560444510c13f10d89330cc032e0894925009402500940124c4800a20202060810204001000400004 0xfc7c01bc70009a78009a7000597800487c00d870003d6e003d6d003c59003c51012b6e00fb6d00fb6c00fb6501bb6201bb6000fb4d00fb4500ea6d00ba6900ea6500ba6100596907816500996100486e00486d00486c00486900486580f06200486101586000f944005818004814013c7c00eb7c81c370009a7000597000f944005818004814013c7c00eb7c81a370009a7000d97c004e7e005e7d005e7c004d7e012d7d2d257c003d6e003d6d004c7e37847d37747c003c59003c51004b7e00ab7d82d37c004b75004b72012b6e00fb6d00fb6c00fb6501bb6201bb6000fb4d00fb45004a7e82c27d82b27c004a79004a75004a7282a27182927082526d00ba6981f26500ba6100497e00497900497281e17181d17081b16981916100487e00487d00486e00486d00486c00486980d06200486180806000597801297400487c00596a01296600595a01295600594a01294601293e00593200d92e00592200486e01286600586200385a00385600384e00384280703e00583a80503600583200d82e00582200581e00581d012c7c00597801b97400487c00596a01b96600595a01b95601b93e00593200d92e00592200386a00386600385e00385201083e00583a80403600583200d82e00582200581e00581d005820012b5400493c00593081303400594000593800493400784c80304400483c005838012834005830012b6c01bb6000486c012b6c01bb6000486c012a5c01ba50005e7c2d157c37647c012b6c01bb6081027080f17080e07c00486c004d6e012d6d004c6e80c46d004b6e004b62004a6e004a69004a6280b26180a26000496e00496900496200d96101596000486e00586d80906c80747c010c7000cb7c007b7000ca7c007a78006a74004a7080213000583080113000583080013000583080236c801360006a6c800260 14 16383 6 63 11 2047 24 16777215
def cc_33_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x820ef639d853a04708ed435a8034826900bd557a02cca5980b301640aa883dde6654b8511961d1820683e087c00f801a142a2844408801100182800c 0x12c7c01b97c0059700048742f306401285401284401b86600586501285600585500584500f84401083e00583a83103600583200d82e00582200581e00581d012b5400593800493483705400784c83004400483c005838012834005830836054005848005840828034005e7c012b7c01bb7000487480e0642f205401284400486600586580906401285600585501284600584500583d00583500b82e00582200d81e00581283824c008a44003d6e003d6d003c59003c5100ab6e008b6d008b6c00ab69004b65008b4d008b4500ca6d83726900ca6583626100d96900d96100486d00586900486500586183447c010c70007b7800cb74006a7c004a7800ca74007a7000b87c00587021723c83247c831470006b7c012b78004b74007b70830278006a74003e7e003e7d003d69003d6184047e012c7d83f47c012c7583e47283d470012c5d012c5500cb7d83c37900cb7583b37100da7900da7183a17e00497d83917c0049750059720059710059700048760048750048742f60660058652f106401285600585501285400584d00584a00a84600584583504483303e00583a82f03600583200d82e00582200581e00581d005d6900ad6500ad62008d61008d60003c6e003c6d008b5e008b52003b49003b4182726d00ba6982426500ba6101396901396100486d004869004865004861007e7c005e7800be74006e7000fb7c01bb70006a7c00ba78006a7400ba7000bd6d005d6900bd65006d61003c6e003c6d003b49003b41012a6e00fa6d00fa6c00fa6501ba6201ba6000fa3d00fa3500e96900e96100486d00486900486500486100fc7c010c7082637c007b78823374007b70006a7c005a7814a274007a7000487c80b070003d6e003d6d003c59003c51012b6e00fb6d00fb6c00fb6501bb62010b6000fb4d00fb4582626d005a69157265007a6181c16981a16100486e00486d00486c00486900486581006200486180a060004a3082867c82737c006a7c82627000e970010d6c008d6082216000486c00586000fb6c82116000486c00586082236c006a6c82126000d96c009960004e7c005e78004e7414a67000fb7c82436c006a6c82326082017000e96000487c005870 15 32767 6 63 11 2047 24 16777215
def cc_33_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d551906147c1c37ba0f605e61bb857700e915cc1b8c37084d921b00b5826908ac98f399c0938006b14d601a8130925824a8213c5239015c81e3000f 0x3e7e003e7d003d69003d6187147e013c7d87047c013c7586f47286e470013c5d013c5500eb7d86d37900eb7586b37184e272009a7001796601796501796401395601395501395486a14d00a94a00a94686914586514486313e4de13a85f13647b13284e12d84407d00d87981b07500d87100481d005819004815005811850278013a6a013a5a52d24a48523200395a85613e4d813a85413647013285012d12b02100481d005819004815005811003e7c013c7c84f278003d69003d6154f26a017a5a48423200396a01093e4d713a85313601093284f12d12902100481d005819004815005811006920013b54009a30859134483240009a3800794c85214400693885647c010c7000eb7c007b70006a7447613000483c00583047513000483c00583047413000583085447c853470007b78006a7c85227047313000483c005830017a64013a54013a4485047c84f470017a64013a54003e7e003e7d003d69003d6185d47e013c7d85c47c013c7585b47285a470013c5d013c5500eb7d85837900eb7585737184e27a009a7854e26a52c25a48223200396a00a94a00a94685513e4d613a85113646f13284e12d84307d00d87981907500d87112802100481d005819004815005811003d6b013c67003c5f013c5700eb6b00eb67003b5f00eb5b00eb57003b5300eb4b00eb47009a6a009a5a009a3200396b00396a00994b00894a00994700894600993f00793e00993b00693a00993700693600993300793200992d00d86b01586700385f00d85b01585700385300d84b01384700e83f00d83b00e83700d83300982100981f00481d00981b005819009817004815009813005811004e7c005e781b7674004e70848278006a740058680048641ab02081367c00fb7c84a17000487c005870003d6000fc7c010c7084837c007b701b727c007a78006a74005a70847264007e7c005e78006e7400be7000fb6c01bb60006a6c00ba6000487c00d97400f94400481c005810009a7800597812702000581800481400fc7c01bc70009a7000597001796400395c01395400a944005e7e004e7d005e7c003d7e003d7d003d6d003d65003c69003c61003c59003c51012b7e00fb7d00fb7c00fb7501bb7201bb70004b6d00ab6500fb4d00fb4584b27d00ba7984927500ba71004a6d846269845265004a6184417984317184216900496183a07a00487983907800487600487500487400487100486600486501285a00485630e04a00484600482e1aa02200481e12601201297c00597000487401b8642f405401284401286600586501b86401285600585501284600584583403e00583a83203600583200d82e00582200581e00581d 15 32767 6 63 11 2047 24 16777215
def cc_33_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xe601cc03842ef82df01ba0b5c36b80d30942ca8404e84588aa8111081f062d224e189c011841e0a360c6c00d011a001838300030606000c001408005 0x7e7c87e37c87d370629278006a7461f37462923c87a36476a34487947c010c7061f37467736476935462927c87747c010c70009a70006970003e7e003e7d003d69003d618b747e8b547d8b047c8ae4758ad472010c707bc45d7a345587b37d87837a007b79007b788a137689c37587f37478936a7333666b535a62235687c27e87b27d006a7c003a6a003a66003a5e003a5200aa4a00aa4664023e87823d86b1798571714e413948613187612946f12100b87d83b07900b87581107121c0391ac03100482d00582900482500582187447c007b7861f374006a7c003d6b873567010c67003c5f010c57007b6b007b6a007b67730366003b5f007b5b007b5a007b5761d356003b53007b4b007b47003a6b003a6a007a67003a66003a5f003a5e007a57003a53003a52007a4b007a4a007a47008a46007a3f007a3e007a3d01196b01195b00395301094b00793b01193900793300793100792b00992900792300792100b86b00b86700385f00b85b00b85700385300b84b00b84700783f00783b00b83900783700783300783100782f00482d00782b00582900782700482500782300582100b81f00b81385027001796401795401394401396601796501796401395601795501394601394586413e4e113a86213647c13285012d00481d005819004815005811003e7c013c7c84f270017964013954013944003d69003d6101796601796501395601395501394501394401093e4e013a86113601093284f12d00481d005819004815005811013b54009a3886715400794c8601440069388661544df14800794086c134013c7c009a7001796401395400a944009a7001796401395486824c003d6e003d6d003c59003c51008b4d008b4500ea6d86726900ea6586626100f86d00d86900f86500d86186447c010c70007b7800eb74006a7c0099704db23c86247c861470007b70860278006a74 15 32767 7 127 11 2047 24 16777215
def cc_33_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f0392f20dc5a0f11e20c4159ab0560ac140e80500a0140223440805002003a3740e81d03a0740b9951015 0x8a047c89f27c89e17000b87c89d07089016088606089726c88f16088506089626c88e16088406089726c89626089216c88d16088906c88306047456c89216c00d86089046c88f36c88e36088d26c88806c8820607bf34d7a6345005d6c88916c88806088646c88536c88436088326c00d96c8821607be34d7a534589b56e62156d89a46e73246d89936e8983627bd34d7a434589526e89426d89326c89116e4df16988c16288b16188a16088706e005869881062005861880060 11 2047 5 31 11 2047 24 16777215
def cc_33_69 : Nat → List (Nat × Nat) := unpackCursorV4 0x96024c393024c09109dda41d8f833e00e453900e013800e001f647c01d08644151044411004400f083c00f003030c00300090c0090000000 0x8bb56c8bf26c8be2608bc2448bb23c003d6e003d6d003c59003c518c736e8c636d8c536c8c33658c13628c03607c134d7a83458bd26e006a6d006a6c8ba269006a658a226289d26188026000d96900d96100586d00586900586500586190667e64067d007e7c92a57e63f57d63c57c003d6e003d6d92847e74647d74547c003c59003c5192537e00ab7d92437c00ab7592137291f36e91e36d91936c91736591536290e3607c034d7a734590927e87c27d90926e006a6d006a6c9062698a126289c26187f26090017e4de1798f41728f11718e417000e96900e9618d807e00487d8d707c0058790048758c80720058718b907084906d00c86981f06500c8618793788ac37487e27c007b788b6374006a7c008a48008a448b43448b336a8b236678a35a7343566b634a623346008a6e8b1266008a62003a5a003a56003a4e003a4263723e87923d4e513948713187712947012121d0391ad03100482d00582900482500582187447c8af27c87447c010b788ab37487d27c010d6c8aa26c8a71608a406087a36c8a926c8a61608a30608aa25c8a92508a736c8a6360006a6c8a436c8a3360006a6c007e7c62457c73547c8ac36c8ab3608a827c006a6c8a51708a2070 14 16383 6 63 11 2047 24 16777215
def cc_33_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00b00ac2ac0ac0a448cc6165e15835234c34c04c04064004004003273203202a410d0c20c00c00c0063060003000000 0x8de14c8dd1408db25c8da25000695c888150005e7c00bd7c8e347c8e237c012a7c01ba708e125c8df25000695c8871508dc07c8d9070004d6e004d6a004d66004d62003c5e003c5d003b49003b41012a5e00fa5d00fa5c00fa5501ba5201ba5000fa3d00fa3500695d00b95900695500b95100e85900e8518cf3608d136c8ce3608862608c2560006a6c8852608c236c006a6c8842608d256c8d136c8bf26c00d96c8cb16000486c8cf56c8ce46c8cd36c8be26c00d96c8ca16000486c8cb36c8ca360006a6c8822608ba67c8d657c8d547c8d437c8d33708d036c8cc3608bd27c006a6c88126000d97c8c917000487c8bf26c8a42608c236c006a6c8c42608c236c8be26c8a3260 12 4095 5 31 11 2047 24 16777215
def cc_33_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xa83a239c39c09c09259209209208666ec6e06e06075c25c05c05c05635035005005004a34a046211b100100084080004 0x8fa36c8f7360890260476560006a6c88f26047636c006a6c88e2608fb56c8fa36c8e926c8db06c8cb0608f856c8f746c8f636c8e826c8da06c8ca0608e567c8ff57c8fe47c8fd37c8fc3708f936c8f53608e727c006a6c88c2608d907c8c90708f347c8f2470006b7c88b370009a78009a700079788e926c8a726047636c006a6c8ed26047636c8e826c8a626047456c8e926c8e82608e624447423c003d6e003d6d003c59003c518f036e8ef36d8ee36c8ec3658eb3628ea3607c234d7a93458e726e006a6d006a6c8e5269006a658a526289e26188a26000996940916500996184a06d00c86982006500c861005d6c01cc6c8de06c8db060005d6c8e026c8dd06c8da060 12 4095 5 31 11 2047 24 16777215
def cc_33_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x8433f19f80fc07c133598c6b6859127a93449a04b1258118a8c031a9880b865c02b191a08443851538a805402241100690058001 0x10e7c008b7c008b748ef17000f87c8c6070008b6c90d26c01e96c8fb16001c86c8d20608fa1608d106091d56e91c56d010d6c91b46e63046d91a36e74036d90c26e87e26d90316e4e11698f91628f31618ee1608e106e00486d00f86c0058690048658d00620058618c5060008b6c8ed1608c4060007e7862f37c008b6c006a7c9182708ec16000f86c8c306090b26c87a260010e7c62b57c73e47c91637c62f36c90a26c8ab2608eb17001b87c8c10708f81608cf0608f71608ce06090b26c90216c8f61608e006c8cd06091456e91356d91246e91146d91036e90f36c90a26e87d26d90116e4e01698f51628f21618ea1608df06e00486d01b86c0058690048658cc0620058618c006090d46c8e91608bf06090b26c8e81608be06062967c61f56c62847c73b37c90c26c90a2608e71708bd070008a6c62d264008b6c010b608e616000b86c8bc06090847c62937c90724461f23c8e517000b87c8ba07047656c01ec6c8de06c00d86047556c90226c8dd06c00d86047367c011d7c90547c90437c013a7c017a7090325c90125000695c8911508dc07c00d8708f8360 13 8191 5 31 11 2047 24 16777215
def cc_33_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xb602b88ae02b41ad02b40a912a01a706807a0027c19f02781981a60083560c07d193af42310803630d803600b0a17545c0170030b090c009 0x94147c010c7093f37c007b7093e26493624c93124476923c93c26462d36c93a16000b86c939060007a60007a6063747c93b37c007b7093827493726493625400aa44934264007a6063747c93337c007b70907274932264931254003d6e003d6d003c59003c5100ab6e008b6d008b6c00ab69008b65008b4d008b4592f26d007a69907265007a6101396901396100b86d01286900b86501286192d47c010c7000eb7c007b70009a78006978003e7e003e7d003d69003d6195447e95247d94f47c94d47594c472010c707c545d7aa45594937e94837d94537c906375878372007b71007b7063a276906275006a7467c26694226567626476e25693d25576825493524d00aa4a00aa4693024592e24487323e87823d86d17985817192c12947b12100b87d83c07900b87581207100482d00582900482500582192957c92737c92337091b36c91436062827c006a6c89b26090517c8ff1708e307c8d607092957c92637c92237091a36c91236073b27c006a6c89a26090417c8fe1708e207c8d507090867c62f56092747c92637c006a6c89926001397c8fd17001287c8d4070008d6900ad6500ad62008d61008d60003c6e003c6d008b5e008b52003b49003b41006a6d908269006a658a026100e96900e96100f86d00c86900f86500c861010e7c92357c92247c00ab7c62f36c006a6c89826001797c8fc17001b87c8d3070008b6c90d26c010a6063767c92057c63647c74237c90c26c8ac2608f017001287c8c7070 14 16383 6 63 11 2047 24 16777215
def cc_33_74 : Nat → List (Nat × Nat) := unpackCursorV4 0x800073997282708466946680660163064a3227c5248624012283228021821a0f198117051387128211820e070d020d000b83050d050005000108008100800001 0x8d69960565008d61003c6d003c65003b69003b6190c26662f26595f25a95e25678f24a7392466bb23a6272369591694d81614e812948a12100486d0058690048650058612200291b0021010e7c87e37c010e7c87e37c94a27890a274003d6d003d65003c69003c6190a26662c26578e25a7372566ba24a6262469581694d71614e712948912100486d00586900486500586121f0291af02100395c95947c958470009a7000797000395c01395487367e87b67d007e7c003d7e003d7d003d6d003d65003c69003c61003c59003c5196337e96137d95d37c95c37595b37295a37000ab6d00ab657c834d7ab34594927a948279945278909276006a75006a7487b27190926663a26578d25a7362566b924a62524600e97900e9719571694d61614e612948812184b07d00c87982507500c87100486d00586900486500586121e0291ae021003d6f003d6d006d67003d65003c6b003c69006c67003c63003c61003c5b87c457006b6f006b6d006b67008b657d0357003b4f7ad347006a67006a66006a65006a5b78b25a006a57006a56003a4f006a4b6b724a006a47006a46003a43006a3b006a3700696b00996900696300696100e95b00e94b00394300e93b00692b00692900692300e92100686f00486d00686b00586900686700486500686300586100c85b00c85700384f00c84b00c84700384300c83b00c83700682f00682b00682900682700682300c82100c81f00c81394b37c87937062f27491626467a25476d244006b6c953274008a48008a44008a6c87a23c95126695026590f26467e25694425577024694124587423e87923d92d12947c12100482d005829004825005821008a3463747c94e37c007b70006a74008a4463747c94a37c010b7062c27467926476c2549202448aa26490b2548a926490d234007e7c94b37c94a370006a748a826467825476b24489f27492f24494024493c23c93423494726694626589326467d25694325576f24693f24593b23d93323500e92900e92100582900582194447c010c7094337c007b7093e25493724c93224467723c76a23c940264 16 65535 7 127 11 2047 24 16777215
def cc_33_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xddb3be3fbd81bd01b908b900b606a326a281a280a2019e879e809b867bc0603760005693568056014d1239a73784358424a21d8e043302830280000500000000 0x3d67013c67003c5f003c5700eb6b00eb67003b5f003b5b003b57003b5300eb4b00eb47009a6a003a52009a3a00996b00996a00994b00894a00994700894600993f00793e00993b00693a00993700693600993300793200392d00d86b01586700385f00385b00385700385300d84b01384700e83f00d83b00e83700d83300982100981f00481d00981b005819009817004815009813005811003d6d003d67003d65003c67982466003c657d1367003b5f003b5d003b577ae355003b4f003b4d003b4798134579326b748267003a5f003a5b003a57003a53003a4f003a4d003a4b980249003a4797f245003a43003a4159f23b56423755116b00395b00395300394b97e14900394300394101793b4ec12b48e1233a006b37906700385f00385b00385700385300384f00384d00384b00584900384700484500384300384129803b28d03723902f22402b1f50271b402313b01f13301300ab44007a60008c7c00ac5496237c007b70006a7497c26497b25400aa44007e7897946c008b7c00ab6c006a7c8b6270003d7e003d7d003d6d003c59003c5100ab76008b7400ab6600ab56003b4e00ab4c00ab4600ab4496127d95227991e2758b527100aa6d97a26997826500aa6100aa3900aa3501397901397101396900a96100a93900f87d01287900f87501287100486d00586900486500586100a83900a835003c6c8b426095f37c8b337096027c63727862f27497525497424463767862f6748b167097236c95e27c8b2270003c6f003c6e003c6d003c5f00ac57976357003b5300ab52003b4b003b49003b4196326f95d26d95426b94f26991f2679192658b72638b026100aa5f97325b97125700aa5379224b741247003a3f6c223b635237003a3387116b87016985d16385c16101395b00a95301394b52f13b0039334eb12b48d12301286f00f86d84006b83f06901286700f86581706381606100a85f01285b01285700a85301284b01284700383f31103b01283700383301282f22302b0128271b302301281f131013003d6f003d6d003c5b008b66008b56003b4e008b46008a6f006a6d008a6b007a69008a67006a65008a63007a6100aa5b00aa57003a4f6c024b634247003a43008a39008a3500896b00996900896300896100a95b01394b00394300893901392b01392300886f00486d00886b00586900886700486500886300586100a85b00a85700384f00f84b00f84700384300883900883500f82f00f82b00f82700f82300f81f00f8137f0465008b6e008b6d96b365008b62008a6696b26500aa5a00aa566bf24a96e246008a3e008a3d01392901392100482d005829004825005821008a6c96b56e008d6d00ac6d00ac6596c36d631365008a6e008a6d008a5e96b259008a52008a5101396901396100486d005869004865005861003c5f00ac577ef357003b53003b4b965347008a5f96d25b96a257008a5379124b73f247003a3f6bd23b62e237003a3301395b00895301394b52e13b0039334ea12b48c12300885f00f85b00f85700885301284b00f84700383f31003b00f83700383300f82f22202b00f8271b202300f81f12f013007e78008b6c94e268006a64008c7c007b78918374006a7c00ad7e00ad7d017d7c003d6e003d6d00ac7e016c7d016c7c003c59003c5100ab7e96537c00ab6e008b6c96827d00aa7900aa7596727195c26d94d2699172658ae26100a97901397101396901396100487d00587900487500587100f86d01286900f865012861003c6e003c6d003b49003b4187e26d63726962f26587426101396901396100f86d01286900f865012861003d6f003d6e003d6d003c5b003c59003c5196536e7b036c95b26f95a26d94c26b010a6991526790e2658ad263010a6179025b73c257003a4f6bc24b62a247003a4386f16b86e16985b16385a16155015b01794b0039434e912b48b12301b86f01b86d83e06b83d06901b86701b86581506381406101b85b01b85700384f30f04b01b84700384301b82f22102b01b8271b102301b81f12d01387467c94b27890c274007e78008b7c008b74962268006a64 16 65535 7 127 11 2047 24 16777215
def cc_33_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xf529d8b9ca9cacbc97aa8721810c7e857d037d00790876855ab8413320c10041 0x8c57008c55008b46008a5f006a5d008a5b007a59008a57006a55008a53007a51003a4f6c624b646247003a4300895b00895900895300995101394b00394301392b01392300885f00485d00885b00585900885700485500885300585100384f00f84b00f84700384300f82f00f82b00f82700f82300f81f00f813003c5f00ac57003b5f007b5b007b5a007b57644356003b53007b4b007b4a007b4700ab46003a5f003a5e007a5b007a5a007a57647256003a53003a52007a4b007a4a007a47008a4601195b00395300a94b00793b01193900793300793100792b00992900792300792100385f00b85b00b85700385300a84b00a84700783f00783d00783b00783700b83500783300782f00482d00782b00582900782700482500782300582100b81f00b813008b4f003b4b008b47003b43003a3f006a3b006a37003a3300894b00894300e93b00393300692b00692300884f00884b00884700884300383f00c83b00c83700383300682f00682b00682700682300c81f00c813006c5f65445d003c5b003c59006c57006c55003c53003c51006b5f006b5e008b5d98c35c006b57006b55006b52003b4f00ab47003a4f006a4b6c424a006a47006a46003a43006a3b00aa3a006a37006a3600695b00695900695300995100e94b00394300a93b00692b00692900692300e92100685f00485d00685b00585900685700485500685300585100384f00c84b00c84700384300a83b00a83700682f00c82d00682b00682700682500682300c81f00c813003c5f00ac57003b5f00eb5b00eb57003b5300ab4b00ab47009a5a009a4a00995b00995a00994b00894a00994700894600993f00793e00993b00693a00993700693600993300793200385f00d85b01285700385300a84b00a84700e83f00d83b00e83700d83300981f00481d00981b005819009817004815009813005811003c6998245598e355003b4f00ab4798d25998b255003a4f6c324b643247003a4300aa3b00aa3798a15953014b00394300a93b4ee12b49212300585900485500384f31204b01284700384300a83b00a83701282f22602b0128271b802301281f13701300ab6e008b6c87d26d010a6962c265010a6101796901796101286d01b86901286501b861013c7c017c70009a7001395400a944013c7c017c70009a78012c7c01bc7001297c00597000487498506401285400a844012c7c01bc7000597801297400487c003d6e003c5900ab6f96536e008b6d7b036c00ab67008b65988362003b4f003b4d003b4700ab4587c26f006a6d64026b007a6963a267006a65873263007a61003a4f003a4b003a47003a4300aa3b00aa3798716b00996998616300996100394b00394300a93b4ed12b49112301286f00486d98406b00586901286700486598306300586100384f00384b00384700384300a83b00a83701282f22502b0128271b602301281f135013003d67008c67008c66008b66003b5e003b4e00aa6b00aa67003a5f003a5b003a57003a53008a4f006a4d008a4b007a49008a47006a45008a43007a41008a3900a96b00395b00395300894b00894900894300994101392b01392300a86b00a86700385f00385b00385700385300884f00484d00884b00584900884700484500884300584100883500f82f00f82b00f82700f82300f81f00f813003d6b003d67010c67003c5f003c57007b6b007b6a007b67749366003b5f003b5e003b5b003b57003b53003b52007b4b007b47007a6b007a6a007a675a7266003a5f003a5b003a5a003a57003a56007a4b007a4a007a47008a46003a3f003a3e003a3d01196b00395b00395301094b00793b00793300792b00992900792300792100b86b00b86700385f00385b00385700385300b84b00b84700783f00783b00783700783300782f00482d00782b00582900782700482500782300582100b81f00b813003d6b003d67006c6b64e46a006c67006c66003c5b003c5a003c57003c56003c537d2367003b5f003b57006b4f008b4d006b47006b45006a6b79426a006a67006a66003a5f003a5e003a5b003a57003a53003a52003a4f003a4e003a4d006a3b006a3700e96b00395b00395300694b00694900694300994100e93b00692b00692300c86b00c86700385f00385b00385700385300684f00484d00684b00584900684700484500684300584100c83b00c83700682f00682b00682700682300c81f00c813 16 65535 7 127 11 2047 24 16777215
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_76 (Nat.sub p 2432)) (cc_33_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_33_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_33_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_33_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_33_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_33_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_33_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_33_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_33_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_33_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_33_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_33_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_33_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_33_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_33_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_33_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_33_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_33_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_33_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_33_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_33_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_33_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_33_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_33_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_33_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_33_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_33_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_33_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_33_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_33_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_33_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_33_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_33_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_33_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_33_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_33_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_33_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_33_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_33_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_33_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_33_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_33_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_33_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_33_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_33_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_33_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_33_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x1314d566292ccc635c98a4ab3145640062fcc1b629832d730658e614324c186b9830c72fd19a5f9a2cbf24997e48b2fc5240062dcbda6497b4a92f09a65e6364bc2657fd6df2e2d5e5d12a4ba2449714b72e4db25c52bbfeb6e7fd6db2dc91a5a92dcb5b6d96b4b32d495dff5b64b3a7d9674e2ffad9e595b73feb629576fd2c49a255dbecaf56595e4b52bc95a55dbe4abb759576e52aedc25623e4ac4709572d2ffa9bdff536c9647e9534e92591f6541334a826592c8f929cdf24b23ac9647294a6f9294dc24b1bf49637d9464cd28c9964b1be4a1c7c9436f92589964fa3e4a026493e6f927c9924b12ac9e2649366f92725824e43049b2749364c926c9524b126c9a2649316f92629924c52a49624592f4db2589124b63e4961297fd4d71735fa4a6be45cc7e9268f924cdf22e5bf45cb7c922af92451f22e5b949057c8b96dd172db646ab748d56d91a8dd234dba2e5b648c2708b96cb22cdf22e5b1487d6e90fadb21f1ba43e36c87b6e90f6d9172d824363648526c90b4d92149822e537483c7c9074891729a64063e480b7c9014b92049b24052845c97e8f5af91eb1f23d5be47ab708faad91f4db23d5b647b56c8f68d91ecdb23d5b045c9728f28f91e51c22e4b8c72b6e8e56db1cadb23b530472b658e56c51cad823a1364742608e54dd1cc91239534c5c9708d98f91b2df23652e47026c8d94a11ba532374a046c87c8da4b91b49423643845c87e8b90f91935f23263e464b7c8c96e11a35b2345b6464b6c8cdad919b1b2335b6464b608ca6d9194d82324b845c8728ba6dd174db62e9b64622608ba6cb184db22e9b145d3608be4d917c9822e93745da448bb4791749a62e4383fea678768fd16cdd21da3ec5a3448b16d5162d9a2c53343b47c8af4f90ed1d61da3945136c8a26c11529722a52845127c8a66d914cd82288b8451b6c8a36c11441c21d9bb44ec7c89d4f913a5c22743843b375880add1011ba201b74403628964d912c9822013744026d8804d91245b2200b7446c6c88d6d911ad82235364401628802c3100582220b64440608800dd1051b2209b64413608824d9104582200314400608766e90fadf21f5b843b27e8764fb0f4d921e63e43b23d8778f90ec4a5ff531c3a47c873aceffa98617e3f42fc7c85f8e50bf1c217dbcc3613485f6e30be53617ca2c3424c8664d30cc98617ca243247c85f27d0c11f21823843027885f26cffa5ae13a3f42747c84e8e509d1c21649a42737984e6e30ad1f21389f42947c8528e10a49c21389b427c7c84f8e109c4b5ff4b1bfe9618424fb0945c21093ac23b7c8474c90849a610932c211798422e30845a5ff437c17c7e82f8f905f1ca0be38417b7982f6e305e5fa0bcbe41c24c8364d306c9860bc2241a47c82f07d0611f20c23841827882f06cffa1ae065be40ca7d8194f90329c60653841367c8266f904c9c206536c1036c8204c1042db2085304101708194cb0325c6064b840e3708192d3034dc2064b0bfe8677fe8fcffd1f1ffa393ff470813068ffcde5ff9b8c0727080e2e101c1f1ff8bb404c6d8094c3012982024363ff1748078f8ffc0f9ffe3e3ffc707ff4e1000db2001b04002607ff260ffc0d9ff431800c577f268afe4d11fc924bf92487f248afe4911fc8a4bf91487f2090fe411000629bf82597db6dcfdcdf1f6d37bf5b7c7eb4a8fb69adf9a3e3f31707e76d8fcc1c1f6d33bf047c7e14d8fc2581f84303f03747db4c6fb65adf6cb1bed86b7db0c6fab155f652b3eaa597d78bafaa955f54ac800b5f7ca8dafa4915f2a2dbe827d7ca8aef9d195f2936be62567ca4c2f94584005abbde26f7c64c8f8c951ef135be0d7c7c18f8f825c1f04383de2677be2c0f7c181ef5ba3de2637b3accf67199ecdb73dbc6e7b74ccf66925ed6353d9a457b3292002d3de6eb53d836c79baccf371a9eb53ebcdc677a34def469adea0b83d40707a34cef4a581e94303d23747a34c6f37199e8530bcdb6679faccf36975e75333cda5179b2a2002d1de5e2abcbb557972b200297de5526bca35475aad6f131f9e263e3c4c7278e6f8f1cdc1e25bf3c62657896f8f151f1e25b93ad56775a8cef0ad51e152a3ad45f75a8aeeb4db5d69333bde7677b8a8ef95f1df5aa3be37c77b4eceb497dde2bd3bc57675a4aeee8df1dd0b83ba07075faceee5179d7e353b7b7c76f4f8ebf19dda5b73b4b627694dced4db1da5313afc6675f6ceebed7dd7dabbafb4775f2b6ebe54dd7c2dbb004475f0a6eb4959d69233add6b75baceeb44a40052db7646f757488ea55add49afba93577520beea415dbb236ba826474fcfadd918dd26bf3a6456749af8e949b9d252437645b7308dce611b5cc236398462742ad0e84d71cc1bf3a035d7306f8e7b1b1cf5b63983727376b8e75161cdd3e39c25c7374e0e609f9cd23639a37c7304e4e631b5cc5373982706ec8aee551f5caa38b95c6c72b8c0e55155bb1b7b8b36d7166c2e4b1f1c951c38b35b71f8f8e451b1c7db638fb6071f4e0e2cd5dc6e3e38db7c71b6c8e2cd2dc5f3838bb6c7176c0e2cd1dbb1b738a4556ec6dae1ed6dc3dabb87b4b70f68edd8db1c1e36b8657c7078b6e111b1c25ae38437c7078aedd8d89c1236b824556ec6aee011f9c023e3802486ec69edfb5c9bf63eb763476f4afade95a5be63e37a5656f48f8deb1f1bd5be37a2566ec4b6dd8965bc4aa376d6b6edaceddc179bb4ab3761610014aedcf17db9e2db73c576e78a6dcc9b1b6db2b7095b6e12a6dc216db8429b6da566db48cdb68f9b6c94b6d8286db04800294db59b7b6b3676d60dedac19db223336a3666d38c8d90dbdb46333643676c868ad90d11b32bb3664546c84d6d94091b2131b6414900149ed89195b152eb62364660aded6b1f9b053a35ac7d6be4d4d7c999ad63e35ac726ba6f8d74dc1ad5bf35c2656b56f8d6d1f1ad5b93305676b1acad62d91ac53233046f6afafacc119dab63e3556766aaaecd551d99822bb3036f6a78f8d4d59d981b53522566a38f8cc0d9da5637b5037c6958aed2adbda55b734ab626956aed2ad1da65be34aa6f6976dad2a9b9a5536b303666606bad1f5d5a3eb2b4857868f4accc09bda352233026a687afad0f5b5a1eb2b4427c6876cccc099d9aa37b4137c6822e0d041c19aa33b4056e66a8bacfadf19f53e3354576778bcceedb99ddb133ba6e6774c4cd51559a9b7b3536766a6aece51919a9a3b3837c66a4aecd45ad9a8b1b3604466a0d6cd418d981333345686666decccd9d9812b330246661adecc51f1986b3b30129001496cbcd1574ab5b2e2446568b6cad15d959a7b2b34765609ecac11d74ab532946d6526d8ca458174ab332827464cadac991b1931a2b260445d2ac6c895e592632b22578644ad0c88d959152f3222685d28dec829919052a30ed7a61dad4c3b5a58f62ab0ed6863b8f8c3b5998e63630ed616368f0c6d161875bf30eb7d62f8d4c645818be33317c5a62f8acc3adf18b5b6315d7462bad0c3adc989a3c3134586264f8c4c9c18753f311d686236f8c3a9c987ab531026c61eaccc3c979875382e9467617ad2c2f5a185e32b0c25e6174d0ba4dbd846b8b08d6a6132e0c235998463eae936760bcf4c171e9836b4305c7660b6fcba4d7d749aeb0437c600cecc015e9814b83005766038d0c011d9801bb30035e5d268ebf99e97f1362fe2565d24d6bdf5ad7e5be2f7c675ef6cebded7d7bda3af7a5f5f3ad4bde9797bd2eaf826c5ef48eba49a97b53e2f53575ea4aebd48dd749332f2a6c5e54acbca8f1794122e92635decf4bbd5f97863e2ef5765dfad0bbc9d974925ae92495db2c8ba75bd7663e2e9d675d72c8ba71bd74e33ae9b6a5d32ccba454400523ae82645a28deb4519d735322d136f5cb4acb931f17253e2d13675c38beb8cd1170e2dae1c575c38a6b84971689aaad5b6f5ab6dcb56db16adb3ade36e5ab6c4b56d756adabadc35e5ab6aab6cdf16ad2bad9c7c5b3288b565ad6c63e2d59635ae8f8b5c1116ac35ad647c5ab0c6b44999689232d3b665a74ccb448f968894ad1b5f5a36aeb444a000521ad0254566ad6b389f96713e2ce276566aceb349b96662aab346e5668acaccda9656beab33675928deb2518d599b32c827c58aaecb1d19162a3f2c5d6a58b6dcb14951599afac367a5868fcb0d159599abac22565664d4b031d1606322bf24f57fad0afc91d599332b325f57b4acacc9695992bab456b568ad4ad159d5d6b72b4566573ad0ad119d5a1352b847c5684ceadadb95b5b12b42665682b6ad054d5a02dab40535664acacc4a40051daa9d6b5628f4ac51c954eb3aa9c6a55e8daabcdb154e332ad56755b8aaab4d9954e2d2a9c565534d4aacd2954d332a9a395532820028dd502b5aa747254f8e0a9c9c9502b3aa63665406d6a94dd9501adaa43765406a6a8c92d500ab2a245a54028ca804f9505ad2a01360012b6a7c4d14c9ada9e1345326a6a7096d4e129a9c24b5322aca645194c89f299b5a5334b4a644d8004a9a8b56f52c8fca591f14b63e296272516acea2d1bd45a33a943665166d6a4ad994941a28b363522cfca44dd9459ada8b34b51facea2c9a9474a228b16a51b4b6a2c599458a328b13e5176d4a2c4d8004a5a8a1644fd8de9fb19d4449a27eb6b50e268a1c0d13f5b1a861344fd696a0c9ad41931a8325b5060dea0c19d3f4b327e9464fd27ca04da13fa37a7f4674fe6d49fc9a93f49b0009434f0ace9e09a93e4ab27816a4f02cc9e05693d2b527a16a4f02ac9e04f93c5b527813600127692d5bd3b6bb24b56b4d68fc9ad1f135a39273b7c4e76e09acdf93963e26b3724e36f89ac5f937e3e26fc704df6e09ac5e9376b626d36c4dbad89b49b1358bb26bc7c4d78e09ac5c925ab3a69c544d30a892d58d346b2a4b46f4cfafa92d19d25a2fa4b4574caad699559d259b5263c5b4c78ae92cd993163324b35e4c36dc984d99259a925dd6f4bf8f897759d2ee37a5dc674bb6d492c9692d2b5a5a5674b68d496d1992d0ab25a1444962d495b1b52c6be256c5b4af8d895b15d2b4a524b1664a2ade9551f128ab3a541644a28de94519d289b5251c5d4a38aa944599258ad24d56a49faf09351bd272b424e37c49a8ce934999258ab24b14a4978b492c51800495a499654932c87795bd23ebb24795548f2a87795ad1be3f237c7c46f8e4912df1225b8237b7e4878f88dedc920e3e241c704836e08de9c9201be24037046f2fc8de5f51bcbe23e47c46f2f48e4db11e5b62393604724c08e8db11d1b023a2604722e08e45811bcbb23847c46f2e477959d1aa2a23515546b2948d4550ef2b1a3417c465aca8cd175194b21de46f4632c88c55f4ef233a301543bc8be77915d174aa22d56b45b2f88b559cef1b522c1444558b68ac5f11562b9de3664538cc778d79145b72283663bc6a489d594ef0b7a23d6b447ace88e599122352244664472ac7785a9116be9de1674388de8711b5106be21c46b4388ce87d1b10f6ba21c46343baf887116d0e63621c4573bc2cc85f9d90bebb219d644338e885e5f90c2be21846442f2ec77857d096b7a1616442b8f884b59d0a22ea144554252cc84a559094a21de15a41bcf48445f106f3b20dd7a41baec83d5e106cbf20e56841b2ec77855d066321e6d6f417cf879b5acf36b5209c7c4136f879b59d012b720246e4048da808db9011b120226e40a6d8814d81010b12040604040dc80adb1015b02020623cdacc8051b0fff3a1ffc6c3ff68879b58cff6bc1e6c6f3fa8cc7f5178f36351fb5743f6ad07ecdf0f36339f5c593eb8a27d6db8fadb11f82603eb4dc7dcdb0fad311f63603eb2c479b198f9eb41f3d643e78c879adbcf963e1e6b673cd6be79ad5cf7e351efc663df4bc79a9a8f71ad1ee3563cd4cc7b4950f3a2f9e745b3d66d87ac9b0f3a2b9ea3443ce8a679ed24f451a1e7b413cf4bc79c958f35201de1563ca2ac794550ef0a51de1463bdade78c550ef6b59e247c3bdace783150f04aa1ded633be8d477d198ef4ab1de12d00124676e9bcedd339db96b3b72c6745154e89aa9da2563a24b2744954ec6321d124f3adad075b194eb5341d12473a22b2755594e88a59d39743a72c874450ce8eb29d25683a32ac7444ac0042f9c156b382ace73cd98e09b59ce3763826b6734dd8e09a99cc24b3820ac72d168e08231c345b3868ae70cd2ce19a19c82563864b671a998e35271c324b38a4cc714938e19219c3c5a3874ac70c8cce08221c103e3836b47040d80042d9be25f37c4ae6f856cdf4aa1be1533388da6f55f0ce22d9bac6d3758d86ed1b0dd43919c4573386da6e31acdc63399c26d36f4a86d75acdb53e1b5d6736b4ac670984da6be1b147d366af86cd1f0d8a369b145536348c6c4980ce12b9aec7c35d8cc6bd198d753819c24f359ae06b35a8d663e99c2473572a86a75acd4eb39aa2523532ac670584d44a29a445b34e2da69c188d222b9a646634829e6935a8d25291a41473382c068d5f4ce0ad9a1d7d3432cc67052ccfcbe19f96633f2c867050cce6be99c96633aae06751f0ce4ab19c12b0010ae66c0d0c95ad99a0343256a666096ccc12999824b3250ac64a118c941f19283c3296b4652968ca52919283632649664c90cc941a0008533236d8629198c51a299047c3144ce63ad98c753318a24931448a6285acc50a498a148315aec62d1f0c54bb18a12b00109e5ab5bcc3a3f18747c30e8e461c5f8b56b3985d6530b0c85ab1bcb563396ac573066cc60c0d0b55b5981b663030685aad8cc033f1803762d56b65fad98bf41a16ab4b2fb8ae5aa598bb23797c56e2ec8ba5d915cbca2f17936e2f26c45e41b8bb22a97626b2ec4c65d896cbb53e17624b2d50cc5aa118b9eb797447c2e7ace5aa0f8b95b416b56f2e28f85c4dc0b5ab39703682d68de5ad19cb5a2b96b36a2db4ac5ac9a8b61b516c2662d64b45ac198b541b00084b2b2ad45a15a0b46b41680722b28ce564d74b32b816647d2b24ce59559cac92e96427c2c6ace58c998ac92896246c2c0cf45815e8b05331602502b248e57c558ac8b595dd672bb2cc564544ae73d15914b2b4cf456d5c0ad0bb15a1562b22565641a80042395806429a8de53519cab41a14d36b2ab068534d8caa41a14d34b2a54d654a98ca952d94d06629a08c54496ca682214d03e29f6d05371bca6e3394db6a29b4d45340d80042194856b290ace52c580a40b31480662900ac5200f8a45ad14803600107651d1608eeb594547a28a8e45151c08eeb391dc6a27dace4fadac9f5b513eb67282adc5051549f5b313ea3f27d46e4fa4ec9f49991dc5a27b6c44f51548edb711db562778d04e15f49d5ab138470271af84e2df09c5b813845a23b4ce4dd1c099abb13347a26a6d44d4d9899a2c133c642676904ccdf88ed2f932458259cf44c59e09663d12fb6a25f6cc4b31809662d12e3502596fc4b4d40965ab11da57256ad64ad59c8ed2692a254244ad64a49f0912b39284552448dc489158931b71263462446ac4911b49222a9242462444cc48b5a8916b312225623b48247656c904ae11d95323b28247d5a88ec9591e45a23b0d40020dc8a2b591b27e2364ec46c1c88a2b391436a2286cc464db08a133116d6a22fad045b19c8b53511425622848c4535ac8a6b391412900105e3f15bc896bb0fc56b2158fc42b1f08563910fb7c21f6e042adf88763e10ab7221b6f842a1f8866b610b36c217ad842c9b08543b0fc5672138a83f158c846b28fc46f1f88ce3f117c7e22b905c5b20b8ae3f0598822b59045671f827c4051b4816be10145b2038d840515c7e0330fdd6a1ffaf03f71bc7f2b40fe37c1fb8ce3f01587e62d0fc0460010563ecd606eeb58f937a1f26e43e4dc06eeb38ddb6a1e9ace3d29ac7a5350f4a671eaadc3d51547a5330ddb5a1bb6943ccd686ed350f224a1bb4cc3c4550756b58f017c1d5ace3aada8776368ea9661d6ad43ad59875a350eb4661d74b83ac9a8754ab0dd9311d328a37f16c744b68dfc571bf4b437e958736368df9571c9acc393198725350df94f1c0ad4381598702350e04661c34b83809a8701290e01661bf28e3764c06f1ad0de1301bb0d400209c6e43209ed6f1b70f836b5d86d42a09ed6b19d8fc33b1f0676390d7b7c1af6e033adf86b63e0ceb721ab4f833a5f86a1be0d437019d0fc33a1f0679b60d236c19e6c033c98067db60cfb6019f4c033c5c06743b09ed6719a8a83341504f6b18cc07c195aca32d1746543209ec6f13d8ce3241504f62f89ec57187ad631cdc061eb38c5c5b18b8ae30e4c06222d8c445718707827a4d859e378b3c6d182af830519059e358c057c1678ce2fd1b05f6ba0b3c6317badc2cf1745e2be0bc4641678b62ed1b059e2b8b6c5e16d8a42dadb85b5b10b826016d4dc2da9885b4370b3c5516b4c02d11545a5a28b402016704c27a1985963209fd6f163cf827f5ac4feb50afc7c15f6f827f59c546b70a8c6e1518da2a2db8545b10a8a6e1514c42a8db0551b00aa2601512c42a41805443709fd6614f8d829b9d05363609fd6314aaf02955904fe378a3d681476f827f19c512b40a256413f6de27ed9c4fdaf89fb5713f68e27a1584f42300082313aad627559c0040f89c064002ade26c1f04d2bb09a054002ad62641904523f0980641148f825c110452390960641298f82541104a63808a2721272e02285f8491be0923701140fc242db8485b108a07c11fad822adb0475b608ab6011a4d82349804553e08c36c1154e022c980454b008a076002ace221150441ac088054002ac621c1f042eb288645d10b0c80051bc00a338840540028be00515c414360813661034b42040d0009b588006c0fd6cc1fc9683f41a0013630fb0f81f0dd83e53507c0340026b61ec1f03cdbb07a26a0f3068004d4c3c4360773660ef4b41dc0d0009a58762560024c41d419038eb7873c7c0e70f81c759c39432071c6f0e38ce0049683852b00124a0d1ade1bc950346b586d47c0da4f81b41f0346b386b4540d64a81ac150346b186946a0d30d81a51983452b0012320cf08819716c3343e065c570cb2940045983263300115e0c72b400451830eb586207c0c3ace0044f823a3784746d0beaf817d19023a3585dd7c0bb4e011d19c2e23605c2600b6ae816c92023a3185a56e08e8ba1635f02c63204745b0af8d811d15c2a22f0544520a86dc150d882a0b105406e08e8aa11c9ac2393184725b0a0af81409f02813a05026408e4961375f026d3e04da7409b4c811c90c24e36849c690938ca12718424e2a84a36009328c11c58823e2e847c5508f2dc11c52800833046464043ade1159f010eb5821d6a0858f810adf021538021d67077adc0ef1b81de3683bb6e0776c40fa9b01f53003ba6e07a8d80f4db01dd3103b9620770dc0875981d636038e740718d80e2d101c524021d6306eaf00dd59010e37835c6606b8bc0871a81a2b403437c0438ce0bd16417a2882f36e05e6c40c2db0185b002f16205f0c00bc1b810e3302d56805aac80b519010db7821b670436be0ad1b010dab82926c0524c80a495010d3582726c04e4c809c95010d31821a5b0434a608692c11d36023a640474a80868ec111ad0223560430cc0041581062d00104602d8b607ad880f5b0016c5702d69605ad0c0e52b016a5b0364cc06c9380b52581a3600324cc0649380b521817c5a02f4ac05a8cc0b42b001044026ade04d5ac0a63e0135670278a804d58c0081f012368003ade044d6000eb580fc7c01f6e000759c0722a00e358003ac6034da000e37801c670176b000717c00e2b80a2560036d40195b80462a00656200c8ba019154031350062660036b4012d680252b001a6a0066d400c99800d2d00224a0030cc0040d80040980003f 12 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 2447 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_57 : treeBlockF 1824 1856 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_58 : treeBlockF 1856 1888 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_59 : treeBlockF 1888 1920 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_60 : treeBlockF 1920 1952 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_61 : treeBlockF 1952 1984 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_62 : treeBlockF 1984 2016 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_63 : treeBlockF 2016 2048 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_64 : treeBlockF 2048 2080 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_65 : treeBlockF 2080 2112 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_66 : treeBlockF 2112 2144 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_67 : treeBlockF 2144 2176 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_68 : treeBlockF 2176 2208 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_69 : treeBlockF 2208 2240 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_70 : treeBlockF 2240 2272 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_71 : treeBlockF 2272 2304 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_72 : treeBlockF 2304 2336 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_73 : treeBlockF 2336 2368 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_74 : treeBlockF 2368 2400 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_75 : treeBlockF 2400 2432 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_76 : treeBlockF 2432 2447 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nj_33_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_29 (fun _ h1 h2 => treeBlockF_at nb_33_30 h1 h2)
theorem nj_33_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_30 (fun _ h1 h2 => treeBlockF_at nb_33_31 h1 h2)
theorem nj_33_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_31 (fun _ h1 h2 => treeBlockF_at nb_33_32 h1 h2)
theorem nj_33_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_32 (fun _ h1 h2 => treeBlockF_at nb_33_33 h1 h2)
theorem nj_33_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_33 (fun _ h1 h2 => treeBlockF_at nb_33_34 h1 h2)
theorem nj_33_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_34 (fun _ h1 h2 => treeBlockF_at nb_33_35 h1 h2)
theorem nj_33_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_35 (fun _ h1 h2 => treeBlockF_at nb_33_36 h1 h2)
theorem nj_33_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_36 (fun _ h1 h2 => treeBlockF_at nb_33_37 h1 h2)
theorem nj_33_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_37 (fun _ h1 h2 => treeBlockF_at nb_33_38 h1 h2)
theorem nj_33_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_38 (fun _ h1 h2 => treeBlockF_at nb_33_39 h1 h2)
theorem nj_33_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_39 (fun _ h1 h2 => treeBlockF_at nb_33_40 h1 h2)
theorem nj_33_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_40 (fun _ h1 h2 => treeBlockF_at nb_33_41 h1 h2)
theorem nj_33_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_41 (fun _ h1 h2 => treeBlockF_at nb_33_42 h1 h2)
theorem nj_33_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_42 (fun _ h1 h2 => treeBlockF_at nb_33_43 h1 h2)
theorem nj_33_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_43 (fun _ h1 h2 => treeBlockF_at nb_33_44 h1 h2)
theorem nj_33_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_44 (fun _ h1 h2 => treeBlockF_at nb_33_45 h1 h2)
theorem nj_33_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_45 (fun _ h1 h2 => treeBlockF_at nb_33_46 h1 h2)
theorem nj_33_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_46 (fun _ h1 h2 => treeBlockF_at nb_33_47 h1 h2)
theorem nj_33_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_47 (fun _ h1 h2 => treeBlockF_at nb_33_48 h1 h2)
theorem nj_33_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_48 (fun _ h1 h2 => treeBlockF_at nb_33_49 h1 h2)
theorem nj_33_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_49 (fun _ h1 h2 => treeBlockF_at nb_33_50 h1 h2)
theorem nj_33_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_50 (fun _ h1 h2 => treeBlockF_at nb_33_51 h1 h2)
theorem nj_33_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_51 (fun _ h1 h2 => treeBlockF_at nb_33_52 h1 h2)
theorem nj_33_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_52 (fun _ h1 h2 => treeBlockF_at nb_33_53 h1 h2)
theorem nj_33_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_53 (fun _ h1 h2 => treeBlockF_at nb_33_54 h1 h2)
theorem nj_33_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_54 (fun _ h1 h2 => treeBlockF_at nb_33_55 h1 h2)
theorem nj_33_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_55 (fun _ h1 h2 => treeBlockF_at nb_33_56 h1 h2)
theorem nj_33_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_56 (fun _ h1 h2 => treeBlockF_at nb_33_57 h1 h2)
theorem nj_33_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_57 (fun _ h1 h2 => treeBlockF_at nb_33_58 h1 h2)
theorem nj_33_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_58 (fun _ h1 h2 => treeBlockF_at nb_33_59 h1 h2)
theorem nj_33_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_59 (fun _ h1 h2 => treeBlockF_at nb_33_60 h1 h2)
theorem nj_33_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_60 (fun _ h1 h2 => treeBlockF_at nb_33_61 h1 h2)
theorem nj_33_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_61 (fun _ h1 h2 => treeBlockF_at nb_33_62 h1 h2)
theorem nj_33_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_62 (fun _ h1 h2 => treeBlockF_at nb_33_63 h1 h2)
theorem nj_33_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_63 (fun _ h1 h2 => treeBlockF_at nb_33_64 h1 h2)
theorem nj_33_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_64 (fun _ h1 h2 => treeBlockF_at nb_33_65 h1 h2)
theorem nj_33_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_65 (fun _ h1 h2 => treeBlockF_at nb_33_66 h1 h2)
theorem nj_33_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_66 (fun _ h1 h2 => treeBlockF_at nb_33_67 h1 h2)
theorem nj_33_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_67 (fun _ h1 h2 => treeBlockF_at nb_33_68 h1 h2)
theorem nj_33_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_68 (fun _ h1 h2 => treeBlockF_at nb_33_69 h1 h2)
theorem nj_33_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_69 (fun _ h1 h2 => treeBlockF_at nb_33_70 h1 h2)
theorem nj_33_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_70 (fun _ h1 h2 => treeBlockF_at nb_33_71 h1 h2)
theorem nj_33_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_71 (fun _ h1 h2 => treeBlockF_at nb_33_72 h1 h2)
theorem nj_33_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_72 (fun _ h1 h2 => treeBlockF_at nb_33_73 h1 h2)
theorem nj_33_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_73 (fun _ h1 h2 => treeBlockF_at nb_33_74 h1 h2)
theorem nj_33_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_74 (fun _ h1 h2 => treeBlockF_at nb_33_75 h1 h2)
theorem nj_33_76 : ∀ i, 0 ≤ i → i < 2447 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_75 (fun _ h1 h2 => treeBlockF_at nb_33_76 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 2447 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 2447 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_76
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3939010560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132968 * 2 ^ 32 + 3939010560)) (12 - 1) := by
  rw [show canon fullMask (3941132968 * 2 ^ 32 + 3939010560) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_87799

theorem PEqualNP.Outside.L_meta_87799 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3939010560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3939010560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87799.table2_from_lowerBin (3941132968 * 2 ^ 32 + 3939010560) 12 PEqualNP.Outside.L_meta_87799.root_lb PEqualNP.Outside.L_meta_87799.wg 17 rfl PEqualNP.Outside.L_meta_87799.wfits PEqualNP.Outside.L_meta_87799.weval
