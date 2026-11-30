import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87897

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

def m_0 : Nat := 0x4040404040404040
def s_0 : List Nat := [0x40004000400040, 0x404000004040, 0x40404040]
def g_0 : Nat := 0x4000404040
def ep_0 : Nat := 0x40400000000040000040000000004000400000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4040404040404040 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4040404040404040 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaa00aa
def s_1 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_1 : Nat := 0x2002a
def ep_1 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa00aa g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcc00cc00000000
def s_2 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_2 : Nat := 0x4004c00000000
def ep_2 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_2 : ep_2 = edgePack 0xcc00cc00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f000000000
def s_3 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_3 : Nat := 0x10007000000000
def ep_3 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_3 : ep_3 = edgePack 0xf000f000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcccc00000000
def s_4 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_4 : Nat := 0x44c00000000
def ep_4 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_4 : ep_4 = edgePack 0xcccc00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf0f000000000
def s_5 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_5 : Nat := 0x107000000000
def ep_5 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_5 : ep_5 = edgePack 0xf0f000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x4444444444444444
def s_6 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_6 : Nat := 0x404044404444444
def ep_6 : Nat := 0x40400000000040000040000000004000400000040404000400000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x5050505050505050
def s_7 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_7 : Nat := 0x1010105010505050
def ep_7 : Nat := 0x40400000000040000040000000004000400000000000000000000010101000100000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x5050505050505050 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c0
def s_8 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_8 : Nat := 0x4000404040
def ep_8 : Nat := 0x40400000000040000040000000004000400000000000000000000000000000000000000000004000404040
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaa00aa00aa00aa
def s_9 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_9 : Nat := 0x2a0002002a
def ep_9 : Nat := 0x200000000002a000000280000000000000000000000080002000800000020000200200000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc
def s_10 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_10 : Nat := 0x4004c0044004c
def ep_10 : Nat := 0x40000000000048000000080000000000000000000400080000000800000000000000000004004000440040
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f0
def s_11 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_11 : Nat := 0x10007000500070
def ep_11 : Nat := 0x40000000000060000000200000000000000000000000000000000000100020000000200010004000500040
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_12 : Nat := 0x44c0000444c
def ep_12 : Nat := 0x400000000000000000000000004800000008000004080000000800000000000000000000044000004440
theorem epk_12 : ep_12 = edgePack 0xcccc0000cccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f00000f0f0
def s_13 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_13 : Nat := 0x107000005070
def ep_13 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000ff0000
def s_14 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_14 : Nat := 0x15000000570000
def ep_14 : Nat := 0x42000000000000000000000000000000000000000400000002000000100000000200000015000000540000
theorem epk_14 : ep_14 = edgePack 0xff000000ff0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_14_2 (Nat.sub p 64)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 64 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := nj_14_1
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaaaaaa
def s_15 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_15 : Nat := 0x2002a
def ep_15 : Nat := 0x28000000000002002a000000000002000800000000000200200000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaaaaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc
def s_16 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_16 : Nat := 0x444444c
def ep_16 : Nat := 0x40080000000000400008000000000400000800000000000000000000000004444440
theorem epk_16 : ep_16 = edgePack 0xcccccccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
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

def m_17 : Nat := 0xcccccccc00000000
def s_17 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_17 : Nat := 0x404044c00000000
def ep_17 : Nat := 0x48000000000000004800000000040404080000000000000000000000000404044000000000
theorem epk_17 : ep_17 = edgePack 0xcccccccc00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f0
def s_18 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_18 : Nat := 0x10505070
def ep_18 : Nat := 0x40200000000000400020000000000000000000000000100000200000000010505040
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f0 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0xf0f0f0f000000000
def s_19 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_19 : Nat := 0x1010107000000000
def ep_19 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff
def s_20 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_20 : Nat := 0x57007f
def ep_20 : Nat := 0x280000000000000000000000000002000800000000000200200000000000540040
theorem epk_20 : ep_20 = edgePack 0xff00ff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00000000
def s_21 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_21 : Nat := 0x15007f00000000
def ep_21 : Nat := 0x6a000000000000000000000000000400080000000000100020000000000015004000000000
theorem epk_21 : ep_21 = edgePack 0xff00ff00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000
def s_22 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_22 : Nat := 0x15570000
def ep_22 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_22 : ep_22 = edgePack 0xffff0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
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

def m_23 : Nat := 0xffff00000000
def s_23 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_23 : Nat := 0x157f00000000
def ep_23 : Nat := 0x6a00000000000004080000000000001020000000000000154000000000
theorem epk_23 : ep_23 = edgePack 0xffff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5555555555555555
def s_24 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_24 : Nat := 0x1515155515555555
def ep_24 : Nat := 0x40400000000040000040000000004000400000040404000400000010101000100000000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0x2a0002002a
def ep_25 : Nat := 0x200000000002a000000280000002a0002002a000000080002000800000020000200200000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_15
  · exact lb_1
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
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
def g_26 : Nat := 0x404044c0444444c
def ep_26 : Nat := 0x40400000000048000040080000004800400008040404080400000800000000000000000404044004444440
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_6, s_6, 5, g_6), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_8
  · exact lb_10
  · exact lb_12
  · exact lb_6
  · exact lb_0
  · exact lb_17
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_26 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 21 bds_26 (dagTraceF m_26 s_26 7 f_26) (cur_26 0) s_26 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 21 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 21 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 21 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f0
def s_27 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_27 : Nat := 0x1010107010505070
def ep_27 : Nat := 0x40400000000060000040200000006000400020000000000000000010101020100000201010104010505040
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f0 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_8
  · exact lb_11
  · exact lb_13
  · exact lb_7
  · exact lb_0
  · exact lb_19
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_27 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 21 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 21 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 21 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 21 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff
def s_28 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_28 : Nat := 0x15007f0057007f
def ep_28 : Nat := 0x4200000000006a000000280000000000000000000400080002000800100020000200200015004000540040
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_21, s_21, 5, g_21), (m_20, s_20, 5, g_20), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_10
  · exact lb_11
  · exact lb_21
  · exact lb_20
  · exact lb_9
  · exact lb_1
  · exact lb_2
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xec2deb41fe7c1f070db1684ec07401 0x5b5e5b4ea25d42553235685e485d485c385948557852385138504835835d43555a5e5a4e2236685e485d485c385948558852385138504825515c485c3850385038505c5e645a44565c5233562256484d384948453841383938295b4f93475a4f72471237484f384b48473843383b4837382b4827001f 10 1023 4 15 11 2047 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0x149745a3c35d148e51694ae145626ac495851b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 11 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 11 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff
def s_29 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_29 : Nat := 0x157f0000557f
def ep_29 : Nat := 0x400000000000000000000000006a0000002a000004080000000800001020000000200000154000005540
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_23, s_23, 5, g_23)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_13
  · exact lb_23
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x1515000015570000
def ep_30 : Nat := 0x42000000000000000000000000000000420000040400000402000010100000100200001515000015540000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14), (m_22, s_22, 6, g_22)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_14
  · exact lb_22
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 6 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x1557557f
def ep_31 : Nat := 0x4028000000000042002a000000000402000800000000100200200000000015545540
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16), (m_18, s_18, 6, g_18), (m_22, s_22, 6, g_22), (m_20, s_20, 5, g_20), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_18
  · exact lb_22
  · exact lb_20
  · exact lb_15
  · exact lb_1
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9902640960e5809602541950254095025409502540940650094020535d917405d0170153254c0530114e450114044051003638522014c001 0x1e1400741301303806894013244012d7804b52088d282134607c9581c24606c568191560604f80393d00e4d4171320584a41505a0501581204a0441180383504009405c5f27515c05b5f264d5c9534700e97c05a5b25096803a5724895805a5324492c03a472408ec03a3701657c0495e23856c8a15a22055c8415601654c0495220052c6a14a1a451c5f14616c4ec4213a1044dc361360161782304603c0d80382600e0580514800e9700425800e9500d2500249200623800e5700c15002c17005c5e024d1405a5a00e95803a450125780595a0165580495200e5140413a0204d80585600e0b805014016d780634601696803a5600e8d40495e016568059560125480414a00c518039350161580382e01717c05c57016d7c05b57028d1c03a5f00e97803a5b01696803a5700e95803a5301294803a4b01c92803a4700e91803a3b0088e803a3700e8d80395f00e56c0595a00e55c0395600e54c0394b00e51c0393b00e4dc0585600e0b80381ef34d3fb6347ec493f97247d088df3114fcb852f0f147b9850eb113bab04de5c12b95c49e4b04f87811d7903728409c0e01f00405c0001f 14 16383 6 63 11 2047 22 4194303
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4148280d009c3382704e06d8d81a0b40680d0171ae05c0b05602c0580b01602c0580a855005308008410001 0x4a507625812d7a01ad3f356096a4f8d29e9a33c2567447ce4569c0ab371294808cd417190a03104c4c050b8d41311a04c5e098a4d0d599926a12456046abc56968ab2c14e0729a0e51558a12a139520b4a01581c22a70354a054900981c262005c 11 2047 5 31 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1706e0544a4338a704a2941282314608c100e00400746e81c0b80700d09a03405c6b81702a212208c10001 0x1da3474912f154ba4f2e0144c0d25a4409492c15c944d2b144aa4b28144a44d22814a051279340a052392c9652a51468e911da3488092284c880b2d346b296aba560957aa15aa65582552a2536714a9a51a614592511d135904ba312d4a11a1816744e01c44200d01c5c 11 2047 5 31 10 1023 18 262143
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590301600c0170ae05c0ac7582a0d40a8140a80500947282504624a278cf01c1342680c0980300600c000c 0xe646812493e8ae72124f6269e84b3b8a24f134da029bc4b398a572146ca489bc8d360126d03cd8059fcd17f12d7c256092bde456bc0ab04952c828bd84f6709d75136e826bc44d380976e12d2406dac05b20a4038544e0880e17025a86512c098bda116b3a2b04c52cc6ad90d3b1926bd245c42b58455b009c91026 11 2047 5 31 11 2047 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e67e41e21e01d27ce2c83c80b2b9309206d36636036005465405405403ad3812a72a02a02a00cf0c00a10a0024001 0x3854a016c79168671649f160661449e06c340442002404934038549c16c541683f1649b1603c1349a06c1f034320441e03403844310341d02403a5c982509715c4e1583d154961507f1485a13821054300441c03404a5e05a5d8925504a527e24a622465923a3923603956039550492d0485e2f0461b036038260581603c5e05c5d03b5e03b5203a5e03a520395e9315d0494e049427c13a611365712a381260385e0484e2d0361902603816602542a0548101437244160445c01405a6c872648f13c0492c038240581405956871557914a8d1465413a8c1360592e8b12d0485e2904615036038260581603824892580496c87158059500386c0585c038148745e05c5d8635d673558525d3f2550395d05949059410585e0385c0484e2803614026038166524464254831448213c8101413034 12 4095 5 31 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00ce0a7013809814c02601300960cb025812819404a024832407a63d01d84ec0701b801c00d826c03601b00cc34878288082001 0xb1124580922f8141766a0b62545b8202d010162080b834a5b1a32d49296648cb214a580a32900e55e062130295681089806552022ad244530942a04c156078a40285491a2a04e14c280a504c5201c311169848acc03565f92d2f495978472ba1565c8a72b84d024092ac0415501c8940a54e042a3019b9a2fdc115eda6be04b5eb59add98d6ac06af4c356a29a9812d4a886973f34a9e1a3cc0d1a504ad1c2468b0afc5456e1e2af09153818a5bf451df627e0393d7a89d9084e5e426e0393577899b7c4c5a4252c50565102303c0786a06804944 13 8191 6 63 11 2047 21 2097151
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc190720640c4388310620c4180700600766e81d03a0740e05c0380700d0990b206023c4608a10c418011001 0x75336d285204404ebc09d4b79a56eb46dc4b5b495b651f01e3d03c6bb08cb5cad6b156d5295a85180e9ae3056a308c2c0bb4c0b02750ca6a1669500e9e6385cd16bb84d54132f0264ed04920990b3d20e723acd46d9857b2ca364936150b3901440e1681c25c60336a512d09a59934c30a182942d8aa59234 11 2047 5 31 10 1023 19 524287
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x800de5b83165e4bc1692c15629592825040a800f89a53045c4b81702e04d098112220440880f21e03c07080e 0x8135c01f5801f5480b50803487fa5c01d3c731307f05c7e2542424c7d14801d446c9380c01c7c944789247c93c239301d920221307d24c232407c15401d447b9347b0147034c7a24c01d3c781307984c7893c23248782446c23801d4c0b82c74238548342c1447624475a342a9247502474344540447235c2a950281447734676a5e74a5273a4a732460255e7295a71956025527114a709467012e2312d53846 11 2047 4 15 10 1023 20 1048575
def cc_31_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa554237c608c110a20440790ca9903205e6bc17824b444881089f23a45249890320034c6802b02204000800 0x2bc1103c0592745a92a2b48cd5a444b5202568f91cb545263c283071392d094bb8485920ad1d04e5701a07007a346b80395c01dae46cd62326a803b508c12a00e4f1da261170542c92400e911b84700594c2a0a4016511ca280d71380d816054071b6270039240d00e4511b2266d803b6801db2448d82224d85713801c9a3684a2200d81901c01c9e3b04c0aa2600392c7589000e4f1d426003a4c749204385521a29804948860a2012502162690a01401ca63a08c20c2781301c831a200e9115608908454839aa00e931ce4810514c270a4410511c4280d51385502a048070a06885024c 11 2047 4 15 11 2047 21 2097151
def cc_31_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8341e80d01a0340680bcb706e05c0b81701d8ba0740e81d03816c2d80a8921202308600820c210401000 0x4d0d227c4b93d05c9d1ae4e4970072b9381509b82e012d40098bd3b45a9b22b01314a6a6ad3434e9592b4cc9380729a4e14901ca2cc850610272dd1296682b4c41384203c04b5001d1e4bcd764a6aa04a5e025274b8924094852d2419611d4ac8d9ae2b32a15101c9680e496520bccb0465d01b07c07970088b7034930a82d80d2484a0b30545901a2c4092422a0b0024 11 2047 5 31 11 2047 21 2097151
def cc_31_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8828808807e57e07a27a07a07437407407406a56a06626606606223d33c03a13a03a03a03a02a82432212202011e100f 0x2b02b9551509d1ae568972ae2b954150a782e568942a62a05545cac12e55c942aa6b954350a992e00e5729c0b9212365f01b53c9429c0a15f45ea422ed78d7aba6bb5c35c9b1aad6cd4ab24bd20236ab0af00e574072b85415901caad4854aa22a350150a682f2f40da964b804c6ca52324b4d92924a94824ca38945184919e0c9344548f9aa2f0152744893a35c280a250d17a586ac04a5ea112d504958094a534245800a2b784e40725b4012901c92b884859c0ac2201e 12 4095 5 31 11 2047 21 2097151
def cc_31_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd816b07581a81b28b789b80dc0681b401a00b475a02a0d0928404201c14d82585261930098048110508004002001000800010000 0x5fcd40b015400e5317c05c012d7804b4e614d2404b42610d058325e6089198115d2f45558013d3344d57e1250a41657d05100e0f4038355ec0a61b45f01317a1945b85116a0e4577e9159f3453013149ed35679c97de425778c93ddd24d76891d302457388d5c815f71c56dc11576ec54db914f00e535b314b1a8525b014700e515ad143684505961396344ad861275e8158a202608c0793a34c00e53177140012d71783585d8d5004b5050cd21752545d015124344012910c10445c8db1423684d8d91713604d4d112526448c910c20643001116c368012d816a3545bc9516e05452c9516c46c57d1912e364012930d00644e8d700395c15454168144488d196a25657c9554224a5a49180392d59c4a403925394484bf0465951b004b6c57cd614a3505909b16316c5885816106c 13 8191 6 63 11 2047 22 4194303
def cc_31_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc190720640c81903206407e6e0dc0342680b8d702e05825aca0940280484901200120000000000000000000 0x678d40098bc04c52d01a6c20d173e4b59d256ce12700e9340748b9b242cd0ad6645580728b8e13acc09b5ec1595406c2a02ecb80b6508c3242782601cca1a22980d32448803a34528122900d1ba6a99534401d2e64c943222b84e158c80aa63c5431c290a30341280e13c8d09e47003b5cc61ac00ed53166a18a348c492e00e573102a18703c 11 2047 5 31 11 2047 21 2097151
def cc_31_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x845009f13596a0bd9692c1580a8948a364608c0f29e03a2614b11512a0540a8114220440790f01c203800000 0x1c9e6a84c007299a914001ca66a0500074b9a7250e00ae0125637e2a804950df0a26f44d3780287035cdd11a6e0560072a99c1481600e6bc4d36c24865130db0a61bc500d8281b825c3712800e5536e289b5134da00a689173646b80394cd70a06c41735e2986e258d712a66c920072b82b02cca11c2b40d0fa289aa244d491a1e849350049a525c3d0a813c4d35868bab25ed392964c8eb1046c0495ed30ad690558092a58f13ad189b6884b8dc25aac036 11 2047 4 15 11 2047 21 2097151
def cc_31_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0307e084107c6f45e0ba2722e05b1360684d019132047e8c118212420840cc0fa1e030c600c018006c08001 0x4f134f122b012d7bc26b5e0356025a977c97a6646da014901c9ef784e40726b8f131c4892e001586603ddc35c9992676c17170048b7024ec0a82d80916a048b4024ea8a82cc093a64a0b00545781a0c80b3b28b5d7456eb1ad750d5ba44add123ec70a4f40504fe273ac131ca894df815b9e09cae0241800f730970072b803c5ce6a2c72d150078a1ca35401ca66ac503920a87e25801d2a67c9200b2b87915802caa698543342902f02c1480e678520072682e01ce323600f1a0078c9c5460e21b670c9b0f829003944ce89c7081b05a0387a140 11 2047 4 15 11 2047 21 2097151
def cc_31_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629609609226d36c06a16a06a06a06a05a85a05a05a05815803713603603033003002272201c30a9043040040021001 0x1d523530c099fd1507f01420d45e7dd1760c35e82c97a0a25d8249713625581c949d42358105780395d00e5707915900e556001527fc545fe1507ec178c20267e4d7004d6c7e1591f14647dcd71f62347d44e1f413461019003a4c012d7804b4e7c8d2404b427c4d05f025d75c955e223d4d48d59a1597bc5440393d00e4d5ee05e608118c00260d00793925c00e571eb150013171ec4587a915004c507a4d51df24c7a0151d32440128d0bb0247991b1e14684d9191e546075cd912b2447488d0bd0642e809133254744910b90244e497139244 12 4095 5 31 11 2047 22 4194303
def cc_31_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xca2c80c80b45b019c59039009008c164a6406406406406404484403c2342340340340205200200143140140140005000 0x928d7e4735d90cd5dfa355012d3e403478fc97e3c25d8e095d4c25501293e352478c48dc0595f00e5762f15b2285640595700e5562e1538ac5440494f01652c0594701250e2513b0164de1f12b01649c0485e0121397a036314098058168691a004c608611521d354870151f93548695b20d5647c919004b5c6141913925c00e5707a1508584d218356834d55d62457848f61723500e4f61513900e4d5a613131009804c6c835161f845084cdb21226c8445b21016083c1b20825080c5420615c8085420835c4e49720515c804541fd05c1e91720615c8145420335c8089720125000e571fc05c 12 4095 6 63 11 2047 22 4194303
def cc_31_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa614c24d49092120613420840fcdf83f0786ce5982d64ec9c13818f2e2584a894126231c588a112220438807 0x23434d8f8d16372565649180394d8f452403945884506241296040d95325c8ed1b23a36c5649700596c8e45823606c8dc9723606c32c0917f0440120d0ca0248d11b2334684d919232460750d91202643341117e03432409005a6c22c980039648c05500486c0160508b2680169900396c0121b00582401205005a5a0169580395e89c52a2d1468844ea2c1360164b88b12d0121797d0463200d8038260160580481400e5117c03400ed70048140121422a46c8a45b0791688a0592271605ec1122601400e510c702400e970048140121422436c88c5b054168888592211603180d220014 11 2047 4 15 11 2047 22 4194303
def cc_31_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb02fcc9b926c08d3a3407f397625d0144c510114c4501140420d08042010413a1c6a0170c5c0170034a0d003400c041860600180030c003 0x26234698496a6025601257a5f15a88855804952978529901468801585c02e10c07805c5faa115c05b5ea88d1803a5f01696ea025a00e95e9c25601694e9a24b00e91c03a3501657c0495ea6056e9315aa4455e8c15601654c04952a2052e7314a9c451e6714600e4d40585f87c15d8d0473480d49002f00e09e6401f1080766301797405405c5e016d5804a5e01696805a5601294803a450165680395600e514039396281158c02d96c09404b5e016d6805b56012d498c34a964d1805a560165680395600e4a40585e61c1180383600e05805c5f01715c03b5f00ed7803b5b016d6803b5700ed5803b53012d4803b4b968d2803b4700ed1805a5600e8f80395f00e56c0595a00e55c0395600e54c0394b00e51c0392901617c0585761811c0383f9600f40383700e0d40381f00e05c04b5e012d3a5625d9409564f23500e5740595900e554059510164d40484601607a5435d940d5404a5e01293a4e23600e5740595900e55405951016494048460160780395c9445413705c4dcd1004c5c949162504540131424f3549389524d04c012d7c04b57012d3c04b4d012d1e5534501297c04a5701293c04a4d01291e532459308dc0495f01256c0495701254c0494f00e5340494b0165240494700e514049430125040593b0164dc0592b01649c048560121180581e830d900484c60c0d242356830d1a3424d9249140394d9205240394589c5062a13934409a0335c9191b20c35c9149b00596c9105824106c908d724106c6080d159264012130cc024 14 16383 6 63 11 2047 22 4194303
def cc_31_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0188f10620b87702d0da0b41682b1351680b8d702c1542a8140a80500a014010c2003843200300000000000 0x9b49127e2349e40927c1449ec4d0050149e40b27614a9d451a8725aa149580495ea0856a8115601254a6c145a004d67f12e9f44b58e0453540d44e01d9e806a780169dc0567401400ed52723449b052003a5c012d426d12c01317a7045a9bd15804c529b8d5a6c34e9ac56a6a1569a44e66804d640114d4025110092661540dc5126513c10c09003a4434c1104301c 11 2047 5 31 11 2047 22 4194303
def cc_31_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a19a07537406e36e062662062062062048d4613873803803803801af1a01811801040c20c0082080080042040002000 0xa7cd4003c5e01717403b5e00ed4803a5e01293a9e23600e57a9d15d01253804942a144ea6a13600e4940385e00e148da02515c07660015a6d15269254a2c51005a6ca4099003a440165129913c0124b004b5ea5cd1803a3501655a90155a0852a961460164d40592ea544b4d70351500769401500e8d003b6c016d72922580125b29015801654003934a4117805c5da3cd766f35501697803a5c01293a8e23600e5740594901650403925a34176220553580966d2449b09528b144a284f28901401249276024a1857275014a104b2830149f84b27b018 12 4095 5 31 11 2047 22 4194303
def cc_31_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00a432900a3067c49c0e7009c027009c027009031b246c0178e5e0140e2e88b412c04ac1241c90023048c023008c0104c4000040000 0x12d7ac235ab04d5804b52b0095a8023eafc56abe156a2c4a598045af40f5040351b009060154aec512ba13c1ac09003a5465c1506b01cadcd16b625aad49580495ead056a2815601254ab313a4104da260562040b86b01e01717805b5fb88d5edc34500e97c05a5bb6896803a57b5895805a5300e9169a23b00e8dc0595f01257ad415bb3c56acd157b205580595301254803945b144ee7313ab0c4debc13601617e25057658115030372440bc03827ae407c6a01dae005eb201501715804b5e016d6805b56012d4805a5e00e8d80595a00e5580394900e4950203dac00d4ff02501317805c5a01715804c52016d590224dab89140595a00e55803939016178038463f80980381600f17c03c5e00f16c05c5a00f15c03c5600f14c04c52016d5803b4e01697c05a5700e93eaf24d00e91c03a4500e57c0395b0165680395700e5580395300e4e40392b00e49c0585f01615c0384fab41340384700e114fd02700e07c0381700e552a7234012512ab36ca98d12aa16ca085a26f164aa45826e144a9c57004c5e01314aa6356a8496a9e256a9493803a4d00e916a4242a6c8e69715aa38558039459c84d6a304d3741159503516807662015012d7aa134601297805a5da4895404a52a1c92a6b24600e8d40395600e554059350124b4dc0351640b661025 14 16383 6 63 11 2047 22 4194303
def cc_31_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d60b13b009109008e18e06936805c65c05c05c05c042d40132732032032032014f1211200a40a0043040021001000 0x4c5e01314ae0356b6c96ad8256b7c93803a4d00e916de242a6c8e6d315ab2855803945b104d6dd04d420115070351fc076b701501317adb34501297805a5db3895404a5200e9168723aafc8d80395600e554059450124b59f0451f80b6b6025b64d4003c5e01717403b5e012d3803a5e00e94ad823500e57ad715d0125380494200e4d68512aaf84980385e00e1499d0351f0076b50150169b2cc26400e95005954b544f00492c01317ad334500e91405956b3055405945a084ead21360164bad112d6681147901db4005403a4400f1b005c5cb389600496cb305600595000e512cc45e01717405b5e00ed7004b4eb2c976c1255b288d40395d0165240594100e4d6c905d8a0155990359f88d2802449a4552c713cb1805003c54b10d528013800ed7004a50 12 4095 5 31 11 2047 22 4194303
def cc_31_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9806600960a580873e1c0870214285021408309a996a01a805b3d6c0590964059015c257015c05508f190bc42810904201011c0400004000 0x28414000e532fd14000ed7aff34abf8d1804a5e01295afc2460128f80495a012558059390164a403925bec0f50c03542c0940394cbe05000393cbd44c004b4f012d1c03a4f01291c04a43be48eef723700e53c0494b01252803947012518049430164ec039370164ac0392701648c0484f01211dbd037bd80bef402701607c0381701296804a5600e57af214a6fc51af113a4304d80592e012178048566f01190a0360160b8038260120780394cbbc5000394cbb05000393cba44c004b4f012d1c04a4f01291eee23700e53c0494b01252803947012518049430164ec039370164ac0392700e13c0484701210eed03bbac0deea02bba009c0581f00e05c0581301317c04c57012d7c04b57c30d1c03a5f00e97404a5b01296803a5701295803a5501692c03a470168ec03a3700e57c0395e00e5740494d01252c0494a01251f07146012517001440124f40493b0124e804937be84d804935bcc4d00492f0164b80492d01217c048576ec11d090370160bc0382701207c0481d0120680481701205af0015b9c05003944b848d004934b951b2e0344b905b282168b04592e3160b004d2e115c 14 16383 6 63 11 2047 22 4194303
def cc_31_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45e900a10e840a10258b9602580893624089022408902240725cef73710dc02e24b802e00b022c0074f1d007401b086c01b006420064000 0x5b4b016d1c04b4301293c05a47c888ff2123700e53c0394b00e51c0394300e4fc0393700e4cc0392b00e49c0484f01611f2003fc7c0ddc302700e07c03817b6452003934a7c4a31d46c00f1a003c64c711831b36cc689b28514800e512d8138a784a31106c017175c635dc60d551325dc5c9540395d00e1580484e016119c20364400980381e00e05805b4f016d1c04b43c5493f142470128fc05a37c4c53f121470124fc05937c4449c0384f00e11c0384300e0fc0383b00e0dc0383300e0ac0382700e06c0381700f17c03c5e01717403b5f00ed7b2b35dc98d7003b5700ed5403b52012d3c05b4700e97c03a5ec8c9771e25c00e95c03a5500e94804a4f01691f1923700e57c0395e00e5740394f00e5380394b00e524039430125080394100e4eed613a00e4dc0393600e4ae9c12a00e49c0392600e17c0385ec581771005c00e15c0385500e1480484f01611dc103743c09c0381f2480740381700e0570a244bf48d284124bbc09003a5cc389430d15c012562fe15401254309144bf04d2ee01400e5330a14000f17804b5e012d5804b4ec2c936fe245c248d40495a012558059490164e403935c20135bf0456f80d40394cc145000394cc0850003b4f012d1c04b4301293c04a47c188ff0423700e53c0494b01252803947012518049430164ec039370164cc0592b00e49c0484f01211f0303fc040dd0e02701607c03817 14 16383 6 63 11 2047 22 4194303
def cc_31_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb602d80a936a40a9029c2a7029c0a6067889e027809135a6869017ca31b8c40310090d240090024009000d5c3400d0000d00000000000000 0x131673e35dce4d5403a5e01293b3723600e5540494a00e51803925cf4175190554600940395cce81728614400f1733b458ce515003c50ce0d533725400e5333614001317b3434d72cd173324d4649140495a00e558039450121780384e7240d91702600e05803c5f01317803c5d012d7c04b5700ed3c03b4d00ed1f3f34501297c04a5700e93c03a4d00e91f3c245cd48dc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393b00e4dc0392b00e49c0485f01215c0384f00e13403847cc8115c803745809c0381f00e05e8725800e952db248a848e00595ca0856005954cc0542d3148a5c4e004c5f01715c04b5f016d5f2f34700e97c04a5e00e97403a5700e95404a5301294805a4bb6892803a4701691805a3ba808e803a370168d80395700e5580395501652ecf14a01651c059460164ee9313a0164dc059360124bc0492e0124b40485f01615dc70474540dc0582f2500b4038270160940581f2280740581701605405c5a012d7805b5600ed1b1d24dcb49171b23500e5340393900e4d5c604dcb0115c4035016d2c05b47012d0c04a4f01691f2a23fca48dc0394f00e52c0394700e50c0393f00e4dc0393300e4ac0392701213c05847ca00ff2703745009c0381f00e05c05c5ac74d372534501297805a5600e91b1a23600e5340392900e4951304dc9011511025 14 16383 6 63 11 2047 22 4194303
def cc_31_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe806e1b605ac1d40ea03405886c406202e8b740b80d716b81542a80d40231d0c3840c202101041647b201900bc31b10d0068000d 0x9fd1735c15800e552df138a944a35e044d4c513590149b45027e140d6453279140d709727d25000e5535b144d684d358014d391735635cd549700394cd485035314c9f496352254b78922a423800e57284150d4017005014cd897b0e25201257b3015ad3c55804952d384ba7d12d7401151e0352600b40c0252580774d0154c4151cf0344740913705c01405004c5e8cd16b4a45601314b49356d209580394dd1c52403945258506dd139a8c4a64d05e4c41180b016d14d734425c4c41339445f01317b9245be3516b87457dcd15b6c45301314b66356d7c95b3515fcbc56f19157c3054f5d14f00e5375714b9cc5275414700e51751143d30506dc139a884a64c05f8c415f4b04fd18137430474c0115ce0354700949501f02805c04c5900ed7804b4ed0497739255ce08d4039550125280394600e4d74005d72c155ca035 13 8191 6 63 11 2047 22 4194303
def cc_31_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e28e08e08a28a08a08a08a08a08a08055b35a0581580580580580488480480480461460251240240240240221220011 0x1d80354980977d05cdf01437835cddc9737615cdd45413705ce1917b7045de14d7b8425ee0c5780395d00e5728215900e55780152dfc5477e150dec17b7a05dde417136055dd0149d70354940977235c0135b371564da91937035cd909936f138db84d36d03400e93004b5e012d3b6b349012d0b6a341da497b62246b4c5676815100e4f403935a984a76705d7501574903d4d40d52302500e93004b5e012d3b65349012d0b64341d8c97b62246a5c5676115100e4f403935b804a76005d4801574803d4ac0d5d2025 12 4095 5 31 11 2047 22 4194303
def cc_31_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002b15580ac0550678cb625a02d0140a9c14429f0cf807813c01428a005002801400a003081800a084041430a0050000a000 0x798d779e355d808d80395de745640395526c5454d0568d81189a01e5381739b46ce68db23726c0165b399160534173b035feb4d77a9357dccd5404b4fe98d1c04a5e01293b5f23601657c0395de9056e9315901655c03955e8c54fa015101253c0594b01651c04943b884ec059370164979f05fe70177980575301540484f8d411de40374a00949901f01605f9346801318391454e58d5395254dc8d539356ce195936b464012d736526400e572841504dc17390014e44d5b8635500e4f78f13900e4d7301317641163303de380d5270250131b386458dc51438c36ce2c9b38a16ce245838806ce0854378050e0454377050a111737d05cdd81438235ce049700395cdf017375050 13 8191 6 63 11 2047 22 4194303
def cc_31_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00e800a00258a960258095063c66d89b4061318405530d60320cc803200a0a28009c1270084621008401e0c78018184861200480033c003 0x4b5c7ec191ee0345c8977bd255d9c8d40395def05640395527c545fb0569041189e01e7f0173ba46c908db3b926c0165b3b81607ec17004b5e012d3bcc25ff24977c5257dcc95404a4fe9891f6623501657c0395df0c56ecf15901655c03955f0854fbf15101253c0594b01651c049430164d6a812b01649fbe05feec177b70577e81540484f90011ded0355c009c9d01f01605c04b5e012d3804a4600e5740595900e554059510164d405929ed4175ea0557a40d7b334d7a8d1404a5600e5340594900e514059410164a40485e012139e803601605804b5f012d5c04b4f012d3404b47ed0d1404a560129180495f01256c0495701254c0494f00e5340494b0165240494700e514049430125040593b0164dc0592901217c0485701213c0484d01211fb204579c0dc0581f01605f8536401293363234ea0d5b8534600e537af14900e516e3141b944e5e604deb81152f025e08d73ac46ce14d73a726c0165b3ab160ea81b3a835ce9c9b362234012db005a6ca5498003964e9455005934012db29526801699005a3400e5b004934012d7b6134601696805a5600e8d40395eb8c52ba21460164d4049340164ba9512d4a80d49b01de8405404a5c53419129024 14 16383 6 63 11 2047 22 4194303
def cc_31_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x6702d996c09e62f81606b0058022291008414201b18d805461e30f0078000f 0x4b5601297804a4e00e5340594900e514059410164e405925f44135760455d409404b56f3c9357624500e5340594900e514059410164e40485e0121397402601605804b56012d1804a5f01295c04a4f01293404a47f409140495f01256c0495701254c0494f00e5340494b0165240494700e51404943012504059390164ac0592701217c0485701213c0484d01211fce0455cc09c0581f01605c04b5ce1099369234e1095ba724600e577cb15900e556a9151aac4a57205df28155f0035e04973c846cea0db38425c0165b3c7160f181b004c6c0169b2d126000e593c415401651004c6cb449a005a640169100396c01251004c5eda0d1405a5a01695803a4500e57805945012512a913af044d80592eb444b5ef04527c077c0015 13 8191 6 63 11 2047 22 4194303
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_30 (Nat.sub p 960)) (cc_31_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_31_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_31_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_31_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_31_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_31_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_31_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_31_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_31_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_31_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_31_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_31_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_31_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_31_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_31_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_31_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_31_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_31_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_31_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_31_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_31_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_31_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_31_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x3d109be7245f3d26f9c1140169fdba5ff28acf94157b74bbe346cf18b078c1b3b74afe2154edcadf6e54fc026de0015edca8f6e17fbc4abde159edc2ef711b3b84d9dc160edc2b802d1fb50bbd9345ecda6f641140149fcc35feb8a4f5c117986bbd546cea8b07541b3986afd3b5ce9d36730d1fa52a9cc15be60a9f4251ba102bcc151e602ff3ad579d2b3cc05de6636732db3992c1cc05700523f2ad53954a9a1c5fe4eb668716f8e6adc8014e389cf1c0d7438b5c436ce21367105b3882c1c406cd0e2bee917b746bdba25edd0af702d73814b9ba152dd0a8ee85437c0b9be050dd02f6e8177740b9bab5cdd52e6ea573752a1ba052d0e2b6e4d736dac9b6b5cdb49c6da4d36d069a1c53d9da4eced07674bdb3951d9c2ee86d5b60693b0341d812f6c091b602a3b005dd0d2b6bc1134329fac25cd60a26b04d359299ac014d0ca5eaad73554b9a1947d4ca66a495343287a805cd34ab69a4bb4d02ba1941d0c27e8f15b476ada3a56d1ca4e86137446b9a225cd0c238028df404bba005dcc9a2e7ad773d0bb99245cda2c674173368a99b354cd92a66c5033246f99b4dccd26e641140129f98150cbda380252f2c48b96045c41aee4e8ff2746f9383fc9c1be20d732468b92045c412ee3e8ff1f46f8f83fc7c1be209731a8d98d460c69b66349b31046f8bb55c5d2ae201771149f88a47c44a7e2251f1124f8805c004a3e1a9430d2b973b47c2126e145030846b8404db9ca36028ff0528180a37c041fe045030106f73944beda55f6d1afd2817da46bec1edce4daf44777c140bd11bde80bef52617a027b9c9a5e252af127573815bbca05d08dee807776140ba01bdd00aee926174027b9c0a00250ee38d97196cb8cb0564d5ee12b96eb56b75275ba90add09b59345b6da2d6496ad96a16ba35b5caed6495ad52795915bb41a2da04dad025b68015ac8ad59c962b22af64c5eb252ed928d6c90bb59156b189e58c052b227762354ac89bd7ad6abd6ad5ea56af4ad57a55abd07b59136ae8a25744f2b203f59017acda2d6696ab34ad5995aacc9d5640540127758035ab526d5c916ad09a00937aa5b65525b2a92c12ec57a9cae546d5aa349d51a42a8c26cbad1aa168d2ea5aa7da853a8da9d2bb2ea56a6e2a4ba92e992792e95ba51a352851a9425b4a015974ad5249625d2af46c5ea35aed1a8da8d0bb2e956a24a25124f2890292e94b9d12d50c572744ad4192ca0c0a4e856a742ad3a1359d0974fc8d27425b3d9449ec9a4e806a790593a0169d00acea52a7528d3a014974a54e4d125d28f3445a9a22b4d0d5a6d2593434e9a0ad4d055a682733404d974a34ca552652792e81f9740bcbcd1a5e4b52f256978ad4bc52a5d02a0092b96c12cb0d2a5968d2c03d00493cac9764c68b2a35d93122c9b162512a126c54935aa49a9524d0992623700427c3ed7e4848b2414987daec891b2444d92216087dabc82d72410d90fb4787d2fc7ad163d2930fa5d8e636472db2392c10fa578d92e46c1b21f48f1946c8ca344651821f46f1815487cadc3e54e2c28d1613687ca8c4d1b2262d913164898b044c0521f2771036c880b6440592202c11001487c9580211e1c6a90e0545ea2fc355b17a8b70ab568551ac2c4d215272bd45a83db641e9b20f2d90796083c362f515dfb8bcfdb5e7ed2f3f6975fb4b90435c7ed2940a572052a0fd95e805ae402972014a0fd9527eca8bf6541fc2a0fe0507ec2f2f5159f96b8fa5647d1ae3e88d1f4270fa1345ea29bdcd25ee682f725d7b8a8bdc1797a6acf44587aca83d1151e86a8f40545e92fbcb1b1e58c0bd2575e927bbd159de6b4ef3567792f3bc4e57a49aedb5c76c2e2f491dcf8b4ec15073e2b39ed69d52a0e7b5674d2839e959cf47ce794173c272f48d5c98b0e625c7262a392d51c90a8bd15f5e8adb851b1c28c0e136c709363841b17a2aede15c6f0aa378511bc268de0145e8a9b748d17a29eda25c6d0a236c531b4268da0145e8a5b62d71b10b8bd1476bca635c9517a286d13456892f350911a8468d402468929344569a54b8d11566889b3444b97a282cbb4d65d2d33cd41974accba4e65d2132e569972accb93665c0b2f44e58e688ca344639283249118e2b8c7154638a831c5217a256c3b5861da830ed21874b8c395061c1e2f449d7b692bdb415ed2f2f69197b2babd93d5fda82f64957b0a2be05c5ec14af41580106eba3585dca02e8d51744a8ba05428a2fae2db1716c0514575b92a2dc150a26beb646c289adace9596748cb414459c94944d69618d8b0a6c584b62c2581610d8513575362f29ad794d6baa6b5c535a92b49414d4bcaba5c55d2829a579536b8a9b5054d2e29a5494d2a2a69505392829c1414d0bc5135652d2e28d191464a8a324c5189428c490a26a65134b5022f280969404aca0129289a527a9713d0b8513474c62d26ed71374b89b9504dc2e263159316ac98b4e4c5272625053109c513464a5aea529252948294a3a4a51b252545290bc512564762d24c5411d8ac92250475ab23a969212a08ea564751ca3a5051d09c5124645dac234d71176a88ba5445c2a14457ca22b68846c441b6220d81104d88806c288aba145510a298851444289a214050a22a682454411aa20cd110429882144288a59fcd70fe6a07f3483f92e1fc170a228e7e2542889f9ec930f92787b1543d89a1ec050a227679a4c3cc261444dcf127878244288999c0d18e04bc752443a91a1d4090e04a474344381251c0918e02b47235c380ab1c0528e028c7012e288989a6d28d368c69a5a36d281a6958d347c69a3234cad1a6558d32946994634c0b1444a4c66ba632493192098c8e8c646c6315e318a3194d40c626c6305131c2e18c064a20ac51c5a30c28147158c14a051b5628d2d17c140a34ac51a392eda8146558a329c57b4a2dc2015ed18af4945a0402bd2315e528b1080579462bc189464d0ad488518412ac1e1460e4a84685413828c10948500a40985203828c0c9441180104e4f16c278b013c1b00f8ae4d16c268b01341b00f6ae4b250258ae12c5400f68e07a5a24cae81e9580f49607a3b23c9e01e56c8b28c4593622c9681e568894b0079572162f10ad74854ba07956204a21024f0810280794b1ada28d69687d2b835a561e89a0f44b06b2b4359561dca20d64f46b26c359351c8a50e45186b2683592e1bd1a0d64b46c0783602c1ac0b01e5280f28e3045a1822b0c0d58652583034e181268c0568602ac3013903ca30b85505c2782e01403c9d886d18434b42c15c10d2b0aa510552582195a10cab0a44d04329a2794413c9a0865284328c21945128a5094518432882192e11d220864b4440982202c10c0b01e4e80f26e1bb5a0ddab06ed283768c1ba560ec9606e8f8372b41b9560dc9481e4d8350b812356091268625003109812235090ad05cd40242ac1214e090a10484e4240b4120560901a84c8d0240541202603c23020d281068c1005c0412b03a5001d09808246040ad034940102ac0813e040990204a4100b40805604d220201281008c0802503c1b00207c0b4a00595002c2e004d1c0868a0413600925006d18050280194a00ca30048e80102e0001f 10 11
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

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1515157f00000000
def ep_32 : Nat := 0x6a000000000000006a00000000040404080000000010101020000000001515154000000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_19
  · exact lb_21
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x1515157f1557557f
def ep_33 : Nat := 0x4240000000006a000040280000006a0042002a040404080402000810101020100200201515154015545540
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 9, g_31), (m_27, s_27, 8, g_27), (m_28, s_28, 8, g_28), (m_26, s_26, 8, g_26), (m_30, s_30, 7, g_30), (m_29, s_29, 6, g_29), (m_24, s_24, 6, g_24), (m_25, s_25, 6, g_25), (m_14, s_14, 6, g_14), (m_9, s_9, 5, g_9), (m_6, s_6, 5, g_6), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_32, s_32, 6, g_32), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_23, s_23, 5, g_23), (m_21, s_21, 5, g_21), (m_22, s_22, 6, g_22), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2), (m_17, s_17, 5, g_17), (m_18, s_18, 6, g_18), (m_16, s_16, 6, g_16)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_31
  · exact lb_27
  · exact lb_28
  · exact lb_26
  · exact lb_30
  · exact lb_29
  · exact lb_24
  · exact lb_25
  · exact lb_14
  · exact lb_9
  · exact lb_6
  · exact lb_12
  · exact lb_13
  · exact lb_7
  · exact lb_0
  · exact lb_32
  · exact lb_8
  · exact lb_10
  · exact lb_11
  · exact lb_23
  · exact lb_21
  · exact lb_22
  · exact lb_3
  · exact lb_4
  · exact lb_19
  · exact lb_5
  · exact lb_2
  · exact lb_17
  · exact lb_18
  · exact lb_16
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9281240648049009183104e200440086870d0216142427aa8d581a6130526080a9614e1264e4c80864d0c02180408a8004fa1999725381ac002c8001 0x7c60012d802146d05919407b6e012da404b62012d8404b6001ed782035901ed481f351078d281d3460709881b16e0125a4049620125841a062012d80172600125801536005a18003b4c05a0e01856a05959803c6a05119806b6a01ad9803b5e012d6403b5200ed4403b5000ed381334900ed0803b4100ed00049590125440394d0125143b56f00f5ac3856700f58c3646f01f1b83446b01b1a83146701b1982c46301f18803c5f00f1782b45b0a11682645708915803c5300f14819366048d5804b4e0125bc0496b01259c0496300e57c0495b01255c039530124e41585c03e14003d6e00f5b403c6a00f1a409c6600f18409c5600f15409b5d040d540495d012564049550125440985d03e1641585502614403d6e00f5b409c6e00f1b409c5e00f16403c5200f1440e36d018d9403b4d014d140496d0125a4049650125841586e0561b41586c03e1a41586505e1880f86103e1801586c03e18009c5d00f1640c45500f14409b66026d580495d012564049550125440985d03e164158550261440a46d00f1a40646500f18409b6e026d78043460125b404969012594049610561b81586d0561b00f8690561941686203e1840f86001c9800596c0125801586c03e1800f86000f18003b6003e18009d6e0215a80656602758803c6a0151980436600ed7803b4e012574049590125540495100e534049450124d41585d03e1641585503e1440f84900e1040f83903d17c03c5b03515c03c5302cd7c0935700ed3c0334701257c0495b01255c0495300e53c0494b01251c039430124ec0493705617c0f85b05615c0f85300e13c0f84b05611c0384303e0ec158373715bc03d6b32559c03d633151bcb246700f17ca04570129bc9926e0129ac04a6701298c04a6200e97c04a5b01296804a5722c95803a5301292c04a4a01291c7c2460128f40496f1945b80496b0125a804967190598049630125880395f00e5780495b012568049570f45580395300e5480494b012528049470445180493d01206802018db517c03c5bd6115c03c53d44d7f3c35700ed3f15347c4496ee0253aa892c03a439a88ee3e15f8e056e1f15781454c0394f7f052d8114700e50d7813b3d84dce012f00448c0003f 15 32767 6 63 11 2047 22 4194303
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa655a2a033479a04a0e0930407a23c05b8adc06e02e25700b415a02d011947463809c008184001820b045802c00058000000000 0x4456a84acc1b1a8363304c59806cc0ed79f9a704959092a20e534249ae256f0fadd815ac36b55d5670dacd6158c3eb103c6f078d60f1a81e33d1466078c60f17c262f03c5d9e6df30d9e59afc735d8a6ae88d541da783b4d0768ef8d1424b78496b092ce1258c1caf8395d0729e0e52c24a48394307282124ec249b84b500f8d82b1a0563207c60548b00f141e1b2154540f6a812d11d23e06c780d8e8e51c01e2e254542c6e850d50b438354780f8e01b191b9b2303646aaf81b5d1023a07b5c09690cd5f01eb807c7c0d8d0bd18191be0ca70192f85a1c181b607d7c5eae87d1d01db62e3640d6b812d11691c049382d0700f5b122b213464076b812d20b41c06b5454adc0f588f23307b6e0d6d41ad983db103b56486aa124e5481d0f838078d8911601e282736c0f8c01f5b836b506d660fac40f1a92a332445e078ba74d9919af0495d 13 8191 6 63 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60a68a60a41a40a408eb8e08e08e08e08e08c16356015275204c33a93243203013001101000c20c00c0063060022001 0x1f5f036b45b560be8f978df05d380b97c2f0e1711b03f3e5b674acae81b1b01e2e04c54b46896492024a4039442f090131801eb703d6d0f8dc131a4263104c61098c01f17aba2c87c52ac8a354db611b2ca34d4a68b5098a98b704969092c412586903104c600fad8375a06eb207d60078d14119249ae04c54826a81ed1272be06d780dae9355c01e3c424743a6a900d10bc3804c58466c8fcd50bc2406b5407ad5295983e3706c6a0d8cc1f1881e2d4936e076ac8cd181ca6849490728a0e50640250f8488c8d88cd70263043260092c104d80bc3017838 12 4095 5 31 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf133d0ae86b80ae02b809f3e7c09f023528d023408d020ca83020c07539d407309c427101c017001b43622cea80bbc2c007101810018000 0x803607f260069541386003c6a7e46604b5903b510bb4903b410496a0a9660e95e049520394d049450b93e0493d0492d0481a8a56f03d6b8756703d6305c6f09c6e8646b05c678446309c6203c5f0bc5b8245a05c578145603c537d35604b4e0496f0496b0496a049670d966049630395f0495b04957039530494f1294e0494d0492d0481a7b56e07d6d07c6e03c6d07c5e03c5903c5203c517a36d6c36503b4d6a34504969049617906203d6d04d6903d6503d6107c6e03c6d07c5e03c527736d6b36503b4d693450496d049690496504961760620f8607456e07d6d7346d6c46507b6e07b5e6834604969049617206204d697046d03c696b46503c6107b6e07b5e673460496d0496904965049616f0620f8606d260049600596c0f8600f86003c6003b600f86007d7c6c57407d6c0ed686b56407d606a47403c6869464683746736404d6f04d6e04d6d07c6f07c6d03c6b07c677846503c6307c5f07c5d03c5b03c5907c577545503c5303c5107b6f07b6d07b677136507b5f07b5d07b576e35503b4f663470496b0496904967049630496104957049550394f0494b04947039430493b0493704d6f04d6e04d6d06c6f0ac6d03c6b03c6906c6706c6503c6303c6106c5f0ac5d03c5b06c5706c5503c5306b6f0db6d06b6706b6506b5f0db5d06b5706b5503b4f0ab470496f0696e0496d0495f0695e0495b049590495304952049510394f0494b0494a049470a946039430493b0493a049370d9366157807d7006d64634645c4646167c06e745757407c6c04c5803c50 14 16383 6 63 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd36f01bc02f00b61a4658d12340881608681060017a19e416c35b006c01a045b34ca92c18ac12a0490620108001b146810b3c00b0000000 0x4d690cc6d9d46505b6e07b5e9b3460ca62049650495a06956049350492d0481a0e96c05d6c9d5649c4649b3640e95c0495004d6f04d6e04d6d07c6f03c6b09c6703c6305c5f09c5d03c5b09c579f45503c5307b6f09b6705b5f09b5d09b579e35503b4f9a3470496b0496a0496706966049630495709956049550394f0494b04947039430493b049370492d0481a07c6c069740694c0494005e7c972480a974049480a94405d6c07d609135c0a974049680d9648f3548e34405d7c945708d3449327006964138700a96407c6e07c6203c5a9136e03b5605b460ca4a0496a0a9660494d049350492d0481a8f3608e260069541386004c598d36603b5e0cb4e0496a0a9660e95e049520c94e0494d049350492d0481a05d6f09d6e9856b05d679656309d6203c6f03c6b03c6703c6303c5f04c5e03c5d9536f923670cb5f9035d05b578135503b4f03b4d03b478c3450496f0496b0496a049670a966049630495f1195e0495d0394f0394e0394b03943039420493b049370492d0481a05c6c07c60834580a974049680a964804547f35405c7c894707e35488270069641387007b5c069740693c0493005d7c852380d974049380d9340a9648356e03d6207b6e07b6203b5605b550ba3a0496a0a9660395d049550493d039350492d0481a05d6e07d6205c5e03c5d05b5e0496a0a9660595e0495d0492d0481a 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x869b09120e141c07f12fb0df603ec07c06ec31ce2b35a4c6a98011c5220643827938ec19d413498660cc81154f2a805500a0293c127024b0c27c0013 0x4d6905c6d0bc650bb4605a6205966049650495a069560394e039420492d0481a04e7c07b6cb8070168600596c0f86004d694e46d03c69bc46503c61a834604965bb0620f8600696406934b7014b72601396c04960b937013a7c04a70b817c0497806974049707216c069641a14416818b601417b460494a13946138210f81917c5609a6e04a6204a5a13a5604a3d0796e0496a06966049620395e0495a17956039520493d0f8310f829048210481d0481a0f8190f8180481613815b401404811c457d03d79ad57503d7109c7e09c6ea7456c3372c1370bf27e04a7dbe27c04a7904a7504a7204a7104a7009a6e04a6204a5a9225604a3dbd17e0497dba17c0497a04979049780697604975069740497204971049700796e0496d7116c0496a069660496506964049620395e0495a4c1560395204945191440493db5072b30700481a0901804a5805a540396c441640695c04958b11540495018144080186d16c0395c431541714405934070180f860af37005a7c04a70ae17c0497806974049706c16c069640395c421541614413870060187f2440e95c059340f860ac3700ca7c7e244ab17c069746a16c069640e95c251541414416870050188e2440e95c0593403b600f86003d7003c70a93700ba7c8d244a817c069746816c069640e95c1d1540394c40144178700401804d6ca646ca536c0e95c049500f8380f83804d6ca346ca236c09e7eb067aad67609e7203d7aaa576a747603c6e03c5e9a27e04a7204a6d04a6a04a6904a68a426604a658126404a6103a5d03a5a03a5604a558c25404a457d24404a3d6617e0497a0a976049720e96e0496d0e96c0496a0496904968a116604965221640496204961049600395e0395d0395c0395a03956049553e1540395204945121440493d0481a0301804d6903d6105c6e03c6d07c5e03c520bb6d9d36503b4d9c3450ba620396d049650495a069560394d049450492d0481a 15 32767 6 63 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc981c38ca8b6a20d9d899d018f1c8e818b0782917f077e027e00759174037400740072836c0d6906599f39c039013881320d1b2e148d10090f81041703810007 0xf850df36005a6c04a600797c0a974de16c049680a964049603c144138601001803e7e03e7d03d7a03d7909d7603d7109d6603d6509c6ddd46507a7e04a7207a6e04a6d09a6c04a6904a6504a6204a6104a6003a5a03a5604a4a8a24604a3d0797e0497d0797c0497a06976049750a974049720796e0496d0796c0496a049690496809966049650a9640496204961049600395e0395a03956039520494a3b1460493d0481a0f01805a7c04a7004a483a17c049780d974049707a16c069640395c55154049480e01809d7cd727c04a700497806974069645415406934d00701a83009d6e03d6203c5dac45509a6e04a6203a5a03a5604a4a8824604a3d04a3ad923604a350496d0496a06966049650395d0395a03956049550493d0493a0693604935059340481a0592404e7cd7270049780697406954531441387004d6903d6103c6d03c6505b6d0cb6503b4d0cb4505a6205966049650495a069560394a039460492d0481a04e7c03d6c03d6007c6c03c60cf070178600596c0f86003d6d04d6903d6503d6103c6d03c6903c6503c613a36dd336503b4dab345049650394a03946d20620f8600696406934ce014ce2601396c04960d037013a7c04a70cf17c0497806974049707916c069640395c5215417818cd01403b4d16b450493a13936138210f81903c5d16c5509a6e04a6203a5a03a5604a4a13a4604a3d0796e0496a06966049620395e0395a03956039520494a169460493d0f8310f829048210481d0481a0f8190f8180481613815cb0140481103e7e03e7d09d7e03d7d09d6e03d6903d6203d61db47dad47503c5daa455da372d8370d627e04a7dd527c04a7904a7504a7204a7104a7009a6e04a6203a5a03a5604a4a8724604a3dd417e0497dd117c0497a04979049780697604975069740497204971049700796e0496d7816c0496a069660496506964049620395e0395d0395c0395a039560495551154039520494a381460493dcc072ca0700481a0d018059340f860c837005a7c04a70c717c049780d974049700796c0a9640395c50154138700c01809d6d03d69c656503d6109c7609c6607a7e04a7207a6e04a6d09a6c04a6904a6504a6204a6104a6004a5a9525604a3d0797e0497d0797c0497a06976049750d974049720796e0496d0796c0496a049690496809966049650d9640496204961049600395e0495a4f156039520493d0481a0b01805a6c04a6004a587317c069744e16c049680a964049600495803950211440a01809c7cc027c04a700497806974069641c14406934b90701683009c6ea945609a6e04a6204a5a9325604a3d04a3ac223604a350496d0496a06966049650395e03952049450493d0493a0693604935059340481a0592404e7cc02700497806974069541b13413870 16 65535 7 127 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc601c600c3c9bba1b949afe6ac8da2e797ad95c789f087c87af479076f286cc9622b608660415e485cc65a894d3642aa39a4302627a21e2613aa0bdf006e0001 0x7c6003eb701b5a80dacc07d6201e353f9199fa8bc03c5d02caec9d5bc07ad72356701eb1c7915a306c51335a8893781e9ba1c4d606a6a8513381a99a0a4c607a6201d2f80e97a064b70125a7f92bbf0958074a603a5202d1e8165bc092d605967024b180e57c092b60595701ca98164f40b8cc03c5e01e2902e9580949c05949044a08224e4112620ad6f01eb581b59c07ac605c6f03e3701719c1b8c607c6201e2f82f16c1d8b405c570762b00f14c1d6ac04b4e0353582298c114b603a5302d2582290c092ce05966024b280e57c092b60495701ca981253df429c0494d024978224b809246049220240d0171b80f8c40bc5a02e2b02ed580969c06a6a01d29016908092d40594e02ca10164b409ade04d6e026b68171bc078d605c6701e3182b17c078b606c5701e29816dbc0b6dc05b5f02daf016d6c0b6b205b5303da9016d440769e05b4b05da5016d1c0b68c03b4302d3702e9180947c0596b02cb481658df02c20695b06ca982e52c072860593b02c99ddd5bc07ad77156701eb18171bee08dd6e46bb623501719ece8cd65463b1a3100f17c078bc0bc5bb0a2d01715ebe8ac03c5301e29564d580969d5726b9e131cc896c074a605a4b72124ca090df64820596f024b5be45a80b2cef7166024b180e57c092b60595701ca98124e40b25ee112e024919f0488114d805a68045320169800b2d80496009c3000f9f807cfa03d7a01ebc8275d807ae209d6601eb28271b5ea8ca07a7e0353d01a9d80f4e407a6e0453681e9b0134d405a6902d34022998114ca08a6403d310169840b4c003a5e01d2d00e958074a40ba4a045230128f40f2fc0797203cb70165b40b2d80496902cb281e588092c20496001cad00e558112940b946024988229f00b4f008a7402d380229100b2f804970044a400f9f807cfa09d7e01ebe8275b807ad203d6201eb0bcd1f5d68ea03c5d7522a8229f8114fa08a7c0353d0169e40b4f006a760453a81a9d0174e405a7102d3801e9b80d4d406a6603d3100e978074b403a5601d2902e9281148c04a3d05cbf0165f40b2f80497902cba8225c8092e20497004cb7022588072b403956044a502e518092621787209c380229f00b4f008a7402d380165f0092e01387004eb680f5a5e2aca03d6104e3b0271980f4fc06a7a0353b01e9c80f4dc08a6d03d360269a80b4d205a6804533022994114c807a6202d30816980074bc0ca5a0452b00e9480947a0797e03cb901e5b80b2da0596c024b48165940f2c404961024b0022568192ac04931045360169a0114c805a6001d2e0229500b2d804960044ac3bd5f407af2eb57501eb88271f8138dce94560453f0229f4114f806a7a02d3c8169e00d4ec08a750353a0329c80b4e205a7003d3701a9a80d4cc07a6201d2f032968114ac03a520251e8325f80b2fa0597c024bc8165d4112e404971024b80265b8112c40895a064ab0124c4330e4138700352e016960114a805a50024ac01655009468ec3700453e0169e00d4e805a7002cbe0125c0270e005a7802d3802e9200b2f80b94409c3800f5c0078e005a7802d38032920074800597c064a204e1c013cfced67a75b3b0279c807af4ea57674a3b00f1b8078bc08a7e0553d0229d8174e408a6e045368229b0174d405a6902d34022998114ca08a6405d310169840b4c003a5e01d2d016964194b003a5601d2900e944074a005a4905d240128f4172fc0897202cb68225a8092d20496805cb30165940b2c80496101cae80e568072ac05955064aa0165141728804931036b780f5ac0dace03d630363781b19c078be0ac5702d3381a9980b4ca03a5f01d2f01696c0b4b405a570552b00e94c074a405a4b02d2501691c1948c05a3d02cb78165b8092d604963034b100e57c092b60895a02cab816558072a60494b044a501651c0b28c0592702c930164940fade03d6b03eb380f58c0f8de07c6701e2f82f15c0b4de07a6e02d3680e97c074bc05a5b02d2d01695c174ac03a5301d2901692c0b49405a47065230168f4092d605967024b180e57c092b60595701ca981252c0b28e0592702c9301649407ade03d6b01eb380f58c198de0cc6701e2f80f174078ae0cc5502d3781e9b80b4d605a6a02d3381a9980b4c605a6201d2b80e9580b4aa05a4b02d2501691c1948c05a3d02cb78125ac0b2ce0496301caf80e56c072a60494b02ca381649c0b24c0592505eb780f5ac17ace03d6305e2b0169bc0f4dc05a6b02d3501699c0d4cc05a6302d3100e97c074bc05a5b02d2d01695c174ac03a5301d290169140b47a0596f024b581659c092c60395f024ad81655c072a60592702c9301649409ade04d6e026b681f1bc078d609c6701e3181717c0b8ba03c5b02e2b82f154078a607b6f04db3816d7c0b6ba05b57065aa80ed3c1768e05a5a02cb78165b40b2d60596a02cb381a5980b2ca0595b02cad00e53c0b2960594701ca18164ec0b26e0492d02eb78175b80bad605d6702eb1827588078de03c6b01e3380f18c078be04c5e01e2e832dbc196ce05b5f065ae816d5c0b6aa03b4f01da680ed1c1968a05a5202cb78165ac0b2d405967044b301658c072a60395201ca780e5380729a0394702ca280e50c072840593b02c9b8124b417ade03d6b05eb380f58c0b8de05c6e02e3581719c0b8c609c6201e2f81716c178b405c5702e2b00f14c176ac04b4e02d210165bc0b2d60596a02cb38225980b2c60395f02cad81655c072a60593502496bd15bc07ad6f256701eb1bc11bddc8ce03c5f7422b8229bc114dc05a6b7393502299c114cc05a637313100e97c074bc05a5b7292d02295c114ac03a5301d2901692dc849408a47045230128f40b2dee316e024b581659c092c60896201caf81256c112b405957710ab00e54c092960894a02ca3b845180926205934 16 65535 6 63 11 2047 21 2097151
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb3d43d40d21d20d20af2ae09e89e09a27537406a56816615e45e05e05e04aa4a04814804803693032462210ac0a0005 0x1e3548119a3a6c51f35a01da5458d200d4d406a660752f0229480749d0424901d2100e9040748005a3d01ca68165140b27b1c34402d1a0164d2386891d4568a1ad46cd5a3468b1226d0353501a99a164ca05a3d0351d01a8d80b46a05a3402c9e8224ea3226c0593502c9a01a9680d4ac0ea4e0452100e8e80746c0593d02c9a8168d00b2691756e01eb100f15a2c8a91536e8a1b101a9a80d4cc03a5e01d2ec00954074a405a3d01d1d00e8d80746a03a3402c9e8164d6246e005b608813c01e9c00d4c90926402c9a440df00d6e90f24c03d1e4355f007ae10c47c02db842cd800f4f806a68841300165f0270e10926c03dbe420dd0074d9072640252a4189300d4780492809c1402e9300747813828822b200edb1fa6c80ba4c01d1e04e0a00d4a90256e01eb101e9b80d4d406a6603d3100e959fa4aa0ba3d0249485e0a81f05005b68801ac00e9b1fa4b003a50 12 4095 5 31 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd707485a7ae9038e5a38086221808505f487d01e4450a530447151c042150803e10f803e00e061c7050812084800f0c1890600180030c003 0x25a0464d400b2b0079509f0a20124b00fafc06d7a036bb01f5c807add5656aa9ab300f58aa48cc04c5e06dbd4b8d4a306a003a6e9a935534998074c54c25ea592ed1c9700b4b407a5902d2c01695a8c4aa05a549492901e9440f4a1452459f9220368f4112f40d976024a48164b41125404929024944f44980b24a0592402490c5cd40234b9022500563502b198078bc03c52075b503ad48176851634006d350369981749c11a4d08d2602e9141748403a3d044b502e598172bc0895202c968164940b8d93946802e3201f180074d115240024b401659009681143509b92e0169600b4a807a509b1220124a00b2493426405d260168f0290513b67e01f390275f815af40ad7604eb900f5b807ad403d6601eb100f19a748c804c5e075bd00ed88176a5133509c13f0369e81b4ed3527205d2f046974234b805a5a05d2c8169600b4ac0ba5502d2a02e94a664a30125001d1e8225e8172ec0494902c968124a40b24a04921879a44b49f00d4e807a48831a401e9f01b4e806a4802c9e016d600b6a92f34402d1a0164d25a8f007c7002e32016590074d92b2649512e012910092501382802ebf4c55e80baed3057201eb702f5a80bacc03d6205e3301317a5c6e40bb6a02dad016d62584fc0da7a06d3b4a49c8074dc0ba6a05d3300e9880b47a0897a02cbb0125240b27a0593c8a1b045cd600f4d80aa680553201e982044b003a509122a0168d2428a807a54025224811524c6e12527c0353c01a9d2484e003a5c7f12a04e1c2446c12126009c3004ad100746805934 14 16383 6 63 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc01e033b41e91bca11091a0812d28530ea209440228c3a166e0cd809b0034045624a41138226024c009800f871c062a1c5400a01140026044c00013 0x1dad00ed581569c0ab42af11cc848c40d2b40695605ca703a5081725c80122911a0484900fe26003d6e01eb68371641d8a20bb6e05db4836d88176c35d360035ad01ad580769c03b4206d34d70984174732023102cb68165940d2b40695605ca703a5081725c7e12206c3104e180078c003c508f9a004a9500949805a44024940164901dade0ed6b076b383b58c078de03c6b01e3500f19eb68cc03c6302db782edac156d405b67055b302ed8c076be03b5e025ad812d64076ae03b5301da900ed44076a003b4f01da700ed2c1769203b4701da180ed080768203b4007535d4898eb44b60ea5301d25ce89240748603a4102d1d82e8e4174671e23102cb78125ac1d2d40596705cb301258c0b2be0b95e024ad812564072ae04953074a90125440729e0394d01ca580e51c0b28a0394302c9782e4b8092467d122035ae0124e00fafc06d7a036bb01f5c807adc0ed6a076b300f5881d8cc04c5e06db903ada8074dc0da6a0753300e98ab04bc09a5d04d2e0169680d4b205a5802d2b0269540b4a80da520352881a9401b47a0697a034bb0125240d25c0592d02c960124a40b24a0692202490812482844a94924c03d2402e9100f4800492802c920168d00b26806e7803f38554d82a84d805a6802d3201e980074b950254a09220124a00b24803c6001e28474d001d4d94326401d2e5389529449805a44024940164929e8a807b54025a201f1429e6811c23002e365251a00b8c95146001e2e541152866c94e3548d92001ed700969006b4002d2200ed02948ac05b6601daf524d6a906ac03b520249c81ad42544b81485002628468d000f49007a4006d1e0224a27c24804b5003da851116a868ac07b6e03db1508d6a826ac07b4e025a481ed080968204b4006d354bc8c8112d40d966a00a70125241128404941 15 32767 7 127 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc2ec324be14b3e9aae4a0a995ac887588018314830082c180c8756e6b686a0561a25e8c556551114d8e4816419a362e34c52ba526941c6917150caa0a0a0028 0x7cfc03e7d06ebf00f5f41badc03d6901eb100f5841b8fd7f47c045bc822dc4094fa04a790253a8129c4094d406a66025228228f8094640d97e024be8325f0092f404979024bc01a5d8092ea06974024b90125c4092e00796e024b501a598092c40395e01cad00e558072a4049450449f0124c81b0e419870026b78135b809ada0ac6f01e3581719c078c60ac5f01e2d81b15c078a605a6b0453482298c114c206a5b0452982292c074860496f064b70125b4092be0795e024ad81254c092a40394f024a58125280928e0c94601ca18124d40925e0492301eb68135a407aca03d6103e3700f1b40f8bc03c5204534822984092da04969024b2812584092b40795601ca68125141125c04922026b78135b809ada07c6f01e3581f19c078c607c5f03e2e80f16c078b207c57be22a80f14c078a207a6b03d3181e96c114b207a5303d2882292c074860496b024b50125a4092ce07966024b1812584092ae07956024aa80e53c092960494701ca18124bc1125c04923024910135bc09adc04d6d0363782b1b4078d603c690363381b194078c603c610362f80f16c0d8ae03c530353581a9a40d4c608a610352d81a94c1149603a43024b78125b4092be0495b024ac81254c092a20394f024a581251c072860492f024918335bc0fadc0cd6b036b503359c0dacc0cd6303eb100f1bc078d603c6701e3180f17c098bc03c5d0453582298c114b608a59045298229440749603a43024b78125ac092d404967064b301258c072be0395d01ca780e52c092920394301ca08124d40925e0892e0249181248b00ade03d6bbf2b380f58c116d608b63045ad80ed4c094de04a6b0253501299efa4cc04a6301d2f81296c094ae03a53025228128fc1147c04a33025190125bef62dc0496b024b501259ef42cc04963024b100e57c072bc0495b024ad01255ef22ac0395301ca90125140927e0893e024998124c807cfc03e7d01ebd00f5e41baec03d7106eb300f5940f8fc06c7a0363b01f1c80f8dc05c6d02e3602b1a8178d20ac68056330171940b8c807c6205e3081f180078bc03c5a05e2cd89160078ac03c5201e2880f140076ac04b4e07534cd4986764b203a5105d24c9c904152f40a97602cb682a5a8092d204968054b30165940b2c8049610249c82e4b9142455e45406eb700f588078ad5d45402db700eda8076cc03b6201daf00ed68076ac03b52bb11cc908c40d2d406966024a48124e41725c89122025a05711924c6a17425c02d2c016952484a1732444409800f9f807cfa0dd7e01ebe8375b807ad203d6201eb082f1f80b8fa05c7c0363d02f1e40d8f006c7602e3a8171d01b8e40bc71baa3801f1b80d8d406c6603e3100f178078b403c5601e2900ed5ab66a804b4e06d3cdc89c4174932324102cbe8125e40b2ea04971034b501a598092720b92e438910361c8270e005d6f03eb70175b40f8de03c6b03e3380f18c0b8be05c5d01e2d80f1640b8ae0bc5501e2980f1440b6ac07a6b03d3181696c134b205a5302d2882692c074860496b03cb501659c0b2cc0496302cab8165580b2aa0394f024a581651c072860592f02c9701248c132450f35003d28022910092500592402ebf0175f40baf805d7602eba8175d01bae403d6e05eb501759807ac40bc660262f016dd80b6ea03b6e05db502ed98076c405b5e06dae81ed700b4b331251b791c8368c40b2fa0597602cba8165d0092920493902c97218488158ac06b6a02d3500e978154b40aa5601d2901a8f40b25a0492902c928124840dade03d6b036b380f58c158ac05b6702db3016d94076be03b5e035ad81ad680d6ae0ab5601da980ed480d4d606a630552d80e94c0d4776d2390351981a8c40b2de0596d02cb3816594092c60395f024ad81655c072a60493b0249c8164bc0924603c5f0362d81b15c0d8a606a5b0352982a92c154860595f024ad81254c0b29e0394b02ca381250c0b25e049230562b01ada80d6c40ab5a01da901a9a8074bc0aa5a0552b00e9480b47a0593d024988164b40d8be03c5b0362b80f14c1568c06a5b0352b81a94c0749e0aa4b0552380e90c0b2be0495b024a980e53c092960594701ca18164bc0b24e049230362f80f16c0d8ae03c53055a301a96c0d4a60aa4b01d2181657c092b60495301ca781252c0b28e0394302c9781248c0d0b60384f0542582a11c070860f82f07c1181606c0bade05d6e036b68171bc0b8dc0ac6db5a3600f1ac078d205c6702e3280f18c0b8c403c6101e3001b17c078b606c5701e29816db81568c05a6e02d358169a40b4c605a62b5130da49800d4b606a530552580e90c0b2de0596e02cb681657c092b60495301ca781252c0b28e0394302c9781248c0b0c568060831a801a9410a2600592c024900175f80bafa05d7c06ebd0175d80baea05d7401eb702f5a80bacc03d6205e330131780b6fc05b7d01db702eda8176cc03b6202daf036d740d6b805a5998128d988e6524620597d06cbd0165d80b2ea05974024a48364e8092720493802c972104880badc03d6a01eb300f5880f8dc03c6203e2f00f174134b209a5103cb501e5980b2ba0495902caa812544092920394104c970264880fade03d6b03eb380f58c0b6de05b6e02db680ed7c076bc07b5b03dad01ed5ec86ac03b5301da901e9ac0f4c609a5b01d2981e8ec1347207a3303d188165bc0b2da0496b03cb501659c0f2cc0596501caf81256c0b2ae039530249d81e4e8092720592f04c9701248c1324403d6e01eb682edb40d6d406b6605db2816d740d6b406b5602daa816d501747302231054b502a5980b2ba0a95a054ab0165541725c8312201eb7d895b807ad603d6701eb180f588176de07b6e05db581ada8176ce06b6605db181ed88076ae03b5602daa83a9aeac4c603a5b01d2982e8ec174720ba33809188165bc092d60e96a02cb382e598092c60395f01cae80e55c0b2aa0395301c9d80e4e40b25e0b92e02491a0848aaa6c403b5a03d3701a9a80d4cc07a6201d2d0168f40b27a0592d02eb78175b80bad606d6a02eb38175980bac607d6201e3780f1ac078ce03c6301e2f817178078ba05b5e07535d4c98c0b4b605a5902d29d809440749603a4302cb78125ac1d2d40596702cb301258c0b2be0595e02cae80e53c072960394302c978164b80924681122 16 65535 6 63 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf85bb13701edc1d79187a3081db96b701681ad0056cdad815b02a83d482a9015106904d200a20943068604c5282d8f7398d8ad513df443e02780013 0xca4c09c14679593106a80ca4c09c14016d63286918824803db001f1b80d8d406c6603e3100f16b366cd8834e02ca680f5bc07ad603d6701eb1ef11bf708ce03c5f01e2e80f15f668abad36201dad64cd2b564de07a6ed413581a9ab484ce06a66cf93181e988074b603a5ace925e1c92b3848f9a24602d1e8165bc092d605967024b180e57c072b603953024a581651c0b27a0392f01c96e58d40254b98925006e350331981d6d40eb52065a1654d00154d40aa6601d290329382549a12a4c06522832908112d40c966064af0225480729c0394d02c968164940d4b406a56075270229080b27a05935cb23700f15b2a8a99136ec79b100ed68076ac06a6a035336509140b47a0593d02c9a8175b324ad005d6403eb0644940092d00596402d1a0164d0098a18f360c71360169a00b4c807a6001d2e6349500925005924c592a0329300b478148280352a6251b8078ac07a6e0353501a9980f4c403a5e01d2d00e958074a5882450651e80e4b4092520392501c908660a81f05009e7e06f3d0339d813ce404d6e01eb6e611f8078ad97454075bd032d8b266c19027e0553d02a9db184e40ca6e0953684a9b00b4d40ca6902d34016998194ca05a64065316289870e4c003a5e01d2d00e958074a40897a064bb00e5b8072da0395e024ac80e548072a20592d024948164940924203d6a02eb300f1a8078cc04b5e01dae80ed240768203a3d0651a816564112a208949044a08175bc0fadc03d6b02eb382b58c0fac403c6f01e3580f19c078c603c5f0262f00f174156de06b67065af83ad740b6ae0eb5501da780ed340768e0eb450353582298c0b4b608a5301d2580e90c114760496702cb3012594092bf8515e024ae80e53c0729c0394b01ca380e50c072840493b0249b8124bc1125c04923024910120680badc07d620262f00f174196ba05b5501da6832d140d4d405a5201d210125a80b2bc0595201ca700e5080b25a04d6f026b70135b40b8de05c6e01e3580f1a4078ce03c6301e3100f184078c005c5f02e2f01716c0b8b203c5702e2981f1480b8a203b6f02db700edac076d203b6701db180ed88076c203b5f01dad80ed5c076a603b4f025a700ed340b4de05a670552f81a95c0b49e0ca4d02d238169140747e03a3d01d1b8328d40b2d60596902cb1e0c5840d2b60a95302ca581650c0727603933064958175bff6addf956bfbab501759fe4acdf0563f72b100f1bc078d603c6701e3180f17c098bc03c5df69b7f9cd9c196bfe535d02dabd7cd540769e03b4d01da3f7cd17ba4d7c726302d2db949677a4a79925101d2580e90f0c4760596f024b5e105a80b2cf82166024b180e57c072bc0395d01ca780e538072960494901ca180e508072820493b02c9b8164bdc425c049234589100f9f807cfa03d7a01ebc8375d807ae20dd6601eb2822da4116c208b5901da88129e8154ec04a6d025350129a4094d00aa6602532832990094c204a450451f0128c80f2fc0497a034bb0125c80f2dc0496d03cb60125a8092d204968054b3012594152c804962024b0812580072bc0395a01cab00e5480928a0893e024990129b4094d40da66025328129680d4ac08a3e025190125b4092d406966024b2816590092b40695601ca500e5181127c04932 15 32767 6 63 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x851d8645a1d60258015434d213404d012834808e8e370cdc03700d8135047d61f006851904601141050014005000b242c00a042800a0000a 0xe013600e970094a9bf2440249400e4902705005e7ee333d0179db8ace404d6e01eb68331b40b8ca03c5d0662af0cdc80b6d405b6801dad032d2b824fc0aa7a0553b6f89c8074b40ca4a065230168f4112f40597601cb700e5b4072bc0495901ca900e5440b27a0593c01c9700e4b4072598f360cb1a401e9b01b4d00da6403d306249236e8a805a34db22a0129500f489b5454dd9b86e89f00d4f006a74dc93866c910270e1b7360db13004e1802368805934daa3300f17b646c5b435aca9a401a9a80d4cc0ea5e045296789240b47a0594502c9e80e4b76068805a3402c9a6c0d50074b803c5dd922a80ed74076b403b56d89aae3cd2b5e68dac26d0353501a99b4a4ca05a3d0351d01a8d80b46a05a3402c9e8224eb5c26c0593502c9a6b0dc00b6c1aa27803d3801a993464c805934d51be01add35249807a3cd3abe6991f00b6e1a536003d3e01a9a3444c00597c09c3868c9b00f6f9a237401d36012993424a9a024c0351e0124a00724813828 14 16383 6 63 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd30e8f09b224c88e163028c023007f35f037421d007401d005f557c05c0d6c15b016425025382471c4f40f10246090010504000040000000 0xd8d80494801ca201f9f80dcf406e7603f390135b807ada0ec6d0763280f1741d8aa0ab7201dad03ad2bbc4dc09a6d04d360169a80d4d205a6802d330269940b4c80aa620353081a980074bc03a5a01d2b00e948154940ea460551e81a5e80d2ec0396e01cb680e578092b20395201ca881a4b80b25a0592c024948164940d244049210249000e9b3a44c9cf25c03d2c0329500f4a00492802c926c8d401d4d9cd264ec12e016953964880492802c9201f1b0098b003c5001ca600e5000d6a005a5402e3300f178078b403c5601e2900ed77b06abcf34deb9a280e534092920394501ca081ad83804d814860026b06c4d40074d807a5803d2802a8f011251c912403e3701f1880f8bc04c5903e29013144098a1d335de69aaf48d36a068a0aa6ae21210225a8152cdd115e024ac822548092a20394e01ca6f31150096a807b4402628730d0360481cf46c02e340171939c8c003c5ce6a2a504d93966a9af2600262800e5035c6c003a6002cb401e580072b9c91540249601f9f80dcf406e7603f390135b807adbdc46da9a3280f177b68aa0ab7ae19b16b4d83b44ddd926deb1360169a80f4d205a6802d337549940b4c9be26203d3081e980074bc03a5d01d2e00e968074add4255e812a00e94b18495ca2460551e8225e8152ec0396e01cb680e578092b20395201ca88164b41125404929024947204980b24a0592402490ea4d63844f806a7403d2c680d600f4f80aa740352c00e5500b27805b6802db2710d500b46805934e12bc01f5c00bac805964 14 16383 6 63 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3f7c96abbf6b0adaf06a2739e8f9079895c858f7e1e75e1693367c55b33565346fe3ab13a4134d634c03481324926ee219517691740144c13830cdb0b46002d 0x135bc04d6e0135b403c6f00f1b403c6b00f1a403c6700f19403c6300f18403c5f00f17403c5b00f15c03c5500f14c06b6f036db406b6701ad9406b5f01ad5c03b4f00ed1c06a6b01a9a406a6302298406a5b01a94c03a4b00e90c08a3b0125bc0496d00e5ac0396900e59c0396500e58c0396101257c0495b0125640395701254c0495100e53c0394700e50c0493b0124dc0492f01248c03d6f00f5ac03d6700f58c0bc6f01f1b80bc6b01b1a80bc6701b1980bc6301f18803c5700f15803b56012d3808a6b02298c03a5b00e94c08a4b02292408a430229040496f0125ac0496a01259c0b96601258c0395f00e574039570125540395300e52c039490124e40492f0224b80492301248803d6f00f5ac03d6700f58e0446f80919c03c5f00f15c08b6b022d8c03b5b00ed4c08b4b0129bc04a6b0129a804a6780499804a6300e97c03a5e00e97403a5701295403a5300e94804a4b01291c04a3f0228f804a330128c80496f7fc5b80496b0125a8049677f8598049630125880395700e5580495501252c0494a01251dfd1460124fc0893e0124cc0493200e4bc0392e00e4b405d6f01f5b805d6d00f1bc03c6b00f19c03c6300f15c05c5600f15407b6f01ed9c05b5f016d7405b57032d5403b4f00ed1c07a6b01e98c05a5b02696405a5301694403a4b00e90c09a3b00e5bc0496b01e5a8059670165980496301655c059560165540394f00e52c039430124ec059370164bc0592e01248c099226a4d8007a6000e97008a540124a0059240179f805e7d0179f005e760179d405e7402b9c803d7d00f5d404d6e00f5b405c760171d405c6e02b1b407c6c00f17803c5a00f15803c52032db405b6500ed740cb5502ad340cb450169a5c62617e89240aa410165f40397a0165d8059750165d00396e00e5b40395e0125640395200e5440394e00e5340394c0125240394500e5080394100e5000592e26048803c5d03715406b6a0169a803a5e00e96803a5600e9480da4a03691806a3d0164b4049290164940492100f5bc03d6d00f5ac03d6700f59403d6301719c05c6601719403c5f00f17803c5b00f16803c5700f15803c5300f14806b6f01ad9c03b5f00ed7403b57036d5406b4f01ad3406b47036d1406a6b01a98c03a5b00e94c06a4b7e092406a4301a9040da3b0165bc0596d00e5ac059670165940496300e57c0395b00e54c0394f00e5340494b0125240394700e5140394300e5040493b0164dc0592f01248c06c5f01b15c06c5300ed7c03b5700ed4c03b4f00ed2c03b4700ed0c0ca5b03294c06a4b01a90c03a3b00e8cc0595f01655c0495301653c0494b00e51c0494300e4fc0393b00e4cc0592f01248c03c5d03315406b6a01ad8803b5a00ed480cb4a01a9a803a5a0329280ca460168f40593d0124c40592d00f17c03c5b00f15c03c5301ad7c06b5700ed3c03b4d00ed1c0cb4501a96c06a5701a94c03a4b00e91c03a430328ec0ca3701657c0495b00e55c0495300e53c0394b00e50c0493b0164dc0592f01649c0492300f17c03c5b00f15c03c5301ad7c06b5700ed3c03b4d00ed1c0cb4501a96c06a5300e92c03a430328ec0595f01256c0395701254c0394f00e52c039430124ec059370164bc0492301a16c0384b0320ec0c83703e0bc0f82301606c05d6f0175b806d6d00f1bc05c6e00f1b403c5f00f16c03c5700f14c05b6f016db80cb6d7d8db005b67016d9405b6201ad7c06b5700ed3c03b4d00ed1c0cb450169b805a6b0169a405a63016989f52617d098006a5b01a94c03a4b00e90c0ca3b0165bc0596e0165b40595f01256c0395701254c0394f00e52c039430124ec059370164bc04923016189f3060680d8006a6025c4c00592c01248005e7e0179f405e7c02b9e805e760179d405e7400f5f403d750135b803d6d0171f805c7d0171b80ac6d01b1b003c5e00f16803c5600f1480cb6d016d9403b5d032d540cb4d032d1405a69714985f12496f89040597d02a5e8059760165d40597400e5b80396d00e5780495900e5480395100e5340a94a0125240494800e5180394500e510039410164b8961220171b803c5e00f16803c5600f14807b6e00ed5807b4e02692409a4101e5a80796601653404949016514049410124e40992e02648803d6f00f5b403d6b00f59c03d6500f58c05c6f0171b805c6d00f17c03c5e00f16c03c5a00f15c03c5600f14c03c5201edbc07b6700ed7c03b5701ed3c07b4d01ed1def34501e9ac07a6300e96c03a5301e92c09a4901e90c07a410268ec0596f0165b40496b01e5a80596701e5980596500e58c0395f00e56c0395300e53c0394d01252c0794a0125240394700e5180394500e5100394300e5040493b0164dc0592f0264b80492302648807d7e01b5e806d7601f5c807d6e0175b405d6c0375a80cd690375a00cd6601759405d6401f5880cd6101f58003c6d00f1a403c6500f18404c5e00f1740ab7602ad980cb5e798d700ea696309840ca596f09459823902a5e80a9760165b40d96a0125a404968032598059650165900496100e5780395d00e5380494900e508039410324b89512279115005c6e00f17803c5a00f15803c5202adb803b5678cd51ec2496e49040696a01a5980395e0125640395200e5440394d0125240394500e5040c92e25048804c50789151bb3607a89b005a68016991b926000e971e925424c4c00ad7e0175f405d7c01b5e80ad7901b5e006d760175d405d7402b5c80cd717ad5c007d6e01b5a806d6601f58803c7d00f1e403c7500f1c404c5e00f1740ab7e02adb803b46784d100aa797a09c40ca596e09440597d0125e4059750125c40696a01a5980395e00e5740394e0125240394200e5040c92e2484880a87204e1c003c5d00f1540cb6d01ada806b66032d9405b5d01ad6806b56016d5405b540328e58923102a5a80a9660165740d95a032558059550324b89112200f5bc03d6b00f59c03d630331bc07c6e0331ac06c6a03319c06c6603318c07c6200f16c03c5a798db803b56016d180ea6b77098c03a5b00e94c0ca4b0329240ca4361c9040596f0125ac0e96a01659c0c96601258c0395f00e56c0395300e53c0394d0164d40592f0324b8049232404880bb4e02ed09e42396d88c40695a01a5580c94e03a5080393d00e4d40c92e23c489b73406d89008e13000f1a403c6102b1640ec5102adb80ab6902ad880cb6178cd8006b5a01ad580aa697889840ca396d48c40596d0165940695a01a5580c94e03a5080393e00e4f40c92e2344880a86204e181b435001297005a54046910049280164900ed6f03b5ac0ed6703b58c05c6f0331ac0dc6a01719c0cc6603318c04c5b013165e136600ed780cb4e03a9addb26378096c0ea5301692c0ca4903290db324165c8e40596f0125ac0e96a01659c0c96601258c0595f0325780495b0125640495303a5480495100e53c0394e00e534059350164bc0c92e01248c8c122 16 65535 6 63 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc295b869b3d2aba19cfb97178bed802f7f437b117b007a047a007496657d6405618a61806006600060005b145ac153dc49a93cb430ef2c131ff1146e0f93003e 0x3c5d03715404a6d0129a806a6601299408a3e0128c80696e0125b40395e00e5680395600e5480494a0365180893e0124c80492e0124b40b81900f9f803e7d01b5f803d7d01b5b803d6900f58803d610371f406c7500f1740dc5501ade408b710129f404a790129d403a710129b404a6a01a99804a650228f804a3201a5f80497d02e5f00696e0125b40395e00e5680395600e5480494a0365180893e0124c80492e0124b4068728781c00ac560129b404a6a01a99804a650228f804a3201a5b80496d00e5780495a02a558039520224f8049320124b80492d0320640ad7d00f5e406d7500f5c406c7e01b1b80ac5601ade408b710129f404a790129d404a6d0129a806a6601299408a3e0128c80697e0125f40c97c01a5b80496d00e5780495a02a558039520224f8049320124b80492d01a1ca1c07001f9f806e7a01b9d807e7200f5e80dd7602b1d803c6e00f17808b69022d8408b5900ed4408b490129f404a7a02a9d804a7503a9b804a6d03a9b004a6901299404a6201298404a6000e97404a5501291408a3e0128c80b97e0125f40e96e0125b40e96c0125a8049690125a00e96601259609164012588049610125800395e00e5740395c00e568039560125561115400e5480494581c5100893e0124c80492e0124b404c5f01314c0ab5f00ed6c0ab5700ed4c06b4f00ed2c06b4700ed0c0da5f03695c06a4f01a91c03a3f02a8dc0895b02254c0694b01a50c0893b00e4cc0892b0135bc04d6e0135b406c6f00f1ac05c6700f18c06c5f00f16c06c5700f14c06b6f016d9c06b5f01ad5c03b4f02ad1c05a6b01a9a406a6302298406a5b01a94c08a4b00e90c08a3b0125bc0696e0125b61916c01257c0595e0125740394f01252c0494a01251c0a94600e50c0493b0124e8049370364d80492f01248c07c6f00f1ac06c6700f18c05c5f01717403c5b00f16405c5702f15403c5300f14407b6f01ad9c05b5f016d7405b57032d5403b4f02ed1c06a6b01e98c05a5b02296405a5301694408a4b00e90c08a3b0125ac0496a0125a404967016598049570165580495500e53c0494b01251c039430124ec049370124bc0592e01248c049220131620a364848d5007c6e00f1a803c6600f18803c5a00ed5a0a34602292408a410125a80a96600e5340494900e514039410224b8049228511b20a35c02e5b00496001f5b807d6200f1a803c660131640ab6600ed7a1234e02292408a410228e40496a02a5980e95e012564049520125440394d00e514049350224b80492201f5bc05d6e00f5ac03d6a00f59c03d6600f58c03d6200f1bc07c6e00f1ac03c6700f18c03c6200f17c04c5e00f17407b6f02ad9e1635f854d7613357824d5403b4f00ed3403b47844d1408a6b01e98c08a5b02296408a5302294403a4b00e90c08a3b0125bc0496b0125a80496702a5980395f00e5740495b0125640395700e5540395300e5440394f00e52c0494900e51c0394300e5040493b0124dc0492f0224b80492301248803d6c82d5920846400ed7004b4801edb803b5682cd5408a390228c40496a02a598049390224b80492200f1b20b45800f1420d36c0325b0049600175b806d6a01b59805d6282d17803c5d828d7808a590229440496a02a5980e95e0125740495901255404952012544049500224b80492200ed3007d6e01f58803c6a03719803b5e012d6403b5200ed4403b5000ed3a0834900ed0803b4100ed0008a4900e90408a390228c40496a02a5980e95e012564049520125440394d0125140892e01248807d6f00f5ac0dd6700f58c07c6f0171b803c5f00f17a0f45b83916a0c45782515803c5300f14807b6e81cd5804b4e0229ac07a6302296c03a5302292c08a4902290c08a410125bc0496b0125a8049670365980395f01256c0495700e54c0494b012524049390124bc0892e01248c0492201f5bc03d6b87559c03d6301f1be1b46700f17e1a457022dac07b63022d6c03b53022d2c04a6f0129b404a6b0129a804a6786099804a6500e97c04a5b01295c03a5301292c04a470128fc08a3e0128cc04a320125be1716e0125b40395f00e5780495b012568049578405580395300e5480494b012528049478185180493f0224f8049330124c80492f0124b80492d00f5b403d6900f59403d6102b1d80ac66022da408b61022d2404a7a02a9d804a6d0129a804a690129a00da660129940ba6401298403a5e00e97404a5500e94808a3e0128c80797e0125e8069760125c80796e0125b40796c0125a8049690125a00d9660125940b96401258804961012580039560125540893e0124c80392e00e4b404a6a01a99804a5d0129680aa5601295408a3e0128c80496a01a5980495d01256806956012554059540224f80493200e4b80392d02b5f803d7d80d5f003d7900f5d403d7200f5c403d7002b1f80ac6e00f15808b79022dc404a7d0129e404a750129c404a6a01a99803a5e00e97404a5500e94808a3e0128c80a97e0125f40b97c0125e8049790125e0069760125d4069740125c8049710125c00796e0125a806966012588039560125540893e0124c80392e00e4b40a87205e1c004d6f0135b804d6d00f1bc03c6b00f1a403c6700f18c03c6100f17c03c5b00f15c03c5302adbc05b6702ad7c06b5700ed3c03b470169ac08a6902298c08a6101a96c08a5300e92c03a430228ec0496f02a5b80496d01257c0795e01256c0395701254c0495200e51c039460125140493b0124e80493702e4d80492f01248c04d6900f1b403c6900f19403c6101edb807b5e00ed1808a690229840496d0125a4049650125840495a01e558049350224b8049220135bc04d6e0135b403c6f00f1b403c6b00f19c03c6500f18c03c5f00f17403c5b00f16403c5700f15403c5300f14407b6f01ed9c07b5f01ed7407b57800d5403b4f00ed1c07a6b01e98c07a5b02296407a5301e94403a4b00e90c08a3b00e5bc0496b0125a80496901259c0796601258c0496100e57c0395d00e56c0395a00e5640395801255c079560125540395300e5440394f00e51c039430124ec049370124bc0892e01248c04922 16 65535 6 63 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbff4b46ea831997b8fe6876279786b3961a6596158445705540c538253415109466b3e603b4c3b403a443a40368f29f3270b270026432640228f17eb0da90036 0x4d6f0135b804d6d01f1bc03c6b9a119c03c6301717dfb45d00f16c03c5902f15e6745500f14c03c5101edbe65367016d7d7035d032d5e6435500ed3e5f3470269ac07a6302696e5d25901694ce625194092c03a438fc8ec0496b8f45a80496901659e2016601258c0496101655e201568f05540394f01252c0594700e50c0493b0164dc0592f38c4b80492326448804d6f0135b804d6d01b1bc03c6b01b19c03c6301717c07c5d00f16c07c5702b15403c5301adbc06b67016d7c07b5d01ed5c0db5500ed3c0ab4701a9ac06a6301e96c05a5302292c03a430228ec049670165980496501255c079560125561915400e53c0494b01251c039430124ec049370124bc0892e01248c0492201206805c6f02b1b403c6b00f1a405c6701719403c6300f18406c5f00f16c06c5700f14c05b6f032db405b67016d9406b5f01ad5c03b4f02ad1c05a6b0169a405a6302298406a5b01a94c08a4b00e90c08a3b0125bc0596e0125b40495f016578049530125480495100e53c0494b01252804947016518039430124ec0493a0124dc059360124bc0492300f5bc03d6e00f5ac03d6a01b59c05d6600f58c03d6200f1bc03c6b00f1a803c6701b19803c6300f17c04c5e00f1740ab6f01ad9c0ab5f02ad740ab5703ad5403b4f00ed3403b4703ad1406a6b02298c08a5b02296408a5302294403a4b02292403a4300e90408a3b0125bc0496701258c0395f00e5740495b0125640395700e5540395300e5440394f00e52c0494900e51c0394300e5040493b0124dc0492f01248c0ad6f00f5ac06d6700f58c06c6701719803c5f00f1780dc5b0371680dc5703b15803c5300f14806b6603ad5804b4e01a9ac08a6302296c03a5302292c08a4902290c08a410228e40496f01259c0496300e57c0495b01255c0395301252c049490124e40492f01248c0ac5f00f16c06c5700f14c0db5f01ad5c03b4f03ad1c06a5b02294c08a4b00e90c08a3b01257c0495701254c0394f01252c0494700e50c0493b0124dc0492f01248c0685b00e13c0f84b05611c0384303e0ec158370220bc0882301204c0ad6f00f5ac06d6700f58c0dc6f01b19c03c5f03b15c06b6b022d8c08b5b00ed4c08b4b0129be3d26e0129b404a6701299404a6301298803a5f01296c04a5a01295d8425600e94c04a4b01292804a473e491804a3f0128cc049678f05980496500e57c0395e01256c0495a01255e3b15600e54c0395201252c0494a01251e3a1460124fc0893e0124cc049320124bc0492e0124b40481a8e406003d6f00f5b804d6b0135a803d6700f59803d6300f58803c6f00f1ac03c6a00f19c06c6600f18c03c5701715803c5502adbc06b6702ad7c0eb5d02ad5c0ab5500ed3c03b4701a9ac0aa6302a96c0aa5902a94e2825100e92e2c24900e90c03a4103a8ec0596f0125ac0496301657c0595d00e56c0395900e55c0395500e54c0395100e53c0394d00e52c03947016514039430124ec059370164bc049230135ac04d6a02b1bc03c6b01b19c03c6303317c0ec5d00f16c03c5903315c0cc5500f14c03c5101ad9805b5600ed3806a6b03698c0ca5b0329640ca538889440ea4b00e90e262390165bc0496b01258c0595f0165740394f01252c0594700e50c059350164bc049230139f804e7d02b5f403d790175d403d710331f405c75016de805b7801ada803b520129a803a5e02a9680aa5600e9480ca4a03291805a3d0165f80597d0265f00596e0125a4069620125840895a0165580894a0165180593d0164b403b6c8a4d900aa4c00e8f003b6000ed4003a6c8a496003a5001b5aa2945e00f1740eb5d03ad5403b4d03ad1406a6a00e94803a5000e9080595d88cd500ca4c88c92006c6a00f1780ec5a03b15803c5203ad5a2334e01a9a80594d0275bc03d6b01b59c03d630271bc06c6700f17c0ec5701ada803b520129ac04a6a00e97c03a5e8d096e2825a8cc95e3225600e94c03a528c492e2224a8c091e2f2460168f40596f0265b80496b01258c0896200e57c0495b0225680595760c5580395301252c0894a01651cf81460164f40592f0164b404e7e0139f40ad7d00f5e406d7500f5c40dc7d01b1d406b6a01a9f807a7d0229f003a5e01e9680aa5600e94807a4a03691806a3d01a5f80797d01a5b80496901a588049610225680a9560225280d9460164b40492901248403d6e00f5880ec5d02b15406b6a02ad6806a6a01a99805a5a00e8f40592d01649403b4c8ac9900aa4c0168f006b6a00ed4807a6e0129a804a6601e98803a568a49540ea4a03a9180aa3d0164b404929016494049210139f804e7d02b5f803d7d8b15f003d7900f5d403d7200f5c403d700275b803d6203b1f40ac7500f1740ec5501ada803b5202a9f811a7d0469f005a7a02a9e405a780169d80aa750169d00aa728a89c62827001e9b806a6a01a99807a6203a9280ea4600e8f40997e0225f40996e0125a4089620125840395a00e5580894a02e5180592d0124a4059250124840ec5d03315406b6a032d6806a6a01a99805a5a00e93803a420164b4059258949500ca4c0168f006b6a01e9b804a6a01299807a6200e9780ea5a03a95803a5288c9140ca3d0164b404929016494049210139f804e7d03b5f403d790335d403d710331fa2647c0271b80ec5601ada80ca7e04a9f412a7c0169e80ca790169e005a760329d405a740329ca242718889c007a6e01a9a806a6601e98803a5e03a9680ea5600e9480997e0225f40996e0125a4089620125840895a0325580592d0124a40592501248404d6f0135b804d6d01317c04c5e01317405b6f00edac05b6700ed8c06b5f00ed6c06b5700ed4c05b4f016d3403b4b016d1c0ab4500ed0c05a6f01699c06a5f01a95c05a4f01693405a4703291403a3f02a8dc0596b0165a4059630265840695b01a54c0594b01650c0993b00e4cc0992b0135bc04d6e0135b40ac6f8dd1b403c6b00f1a405c677c919403c6300f1840ac5f00f16c06c5700f14c0cb6f8d8db405b6759cd940db5f01ad5c03b4f03ad1c05a6b39c9a6352638b898406a5b8b494e2724b00e90e2123b0165be2016e85c5b40595f8805780495b012564049538605480495100e53c0494b80452805947608518039430124ed7d13a0164dcf71360164bc04923 16 65535 6 63 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf52b3e6ca17241c513140b24eb84ad06b409a4e6809a0254568b58c562057065c0148a4e112c34b00e523708d423500b872e00b802914029 0x246368964d624c3480269b2452680269900ea6095896003a5092492007d6f00f5ac09d6700f58c07c6f02719c03c5f97915c07b62960d6a4b34a01298c04a6200e97c03a5e02696e5425a02695c09a5600e94c03a5202692e4724a02691c09a460168f40496b01659c0496300e57c0495b01655c0395301252c059470164f40592f0164b65b4540329f2452780469d00ca700329b25b464964da25626804699007d6e00f58803c5d96515407b6e01ed8a4634a948d1803a5e00e97409a5500e94805a3d00e8e803a3600e8d403a340164f4059350269900ba4c0168f01482803e0a007d6e00f58803c5d95915404a6e01a9a806a6601298803a560269564524a9549180ba3d0164b4049290164940492105e0a80f8280171b25346804719005c609489a004e7e0139f407d7e00f5c803d6d00f5a403d6500f58409c6d97119403c5d96915409b7a026daa5836800ed4807a7e01a9e806a7601e9c805a6e0269b405a6c0269aa572699509a009a6604699411a6401698809a610169824324a94491803a3d0225e8049790265d804971026598089650164b404929016494049219391500ba7c9149e012a7402e9c00ba6c00f1a24e464930da24926804a99003a4c01f1ba4c45601edb807b62918d6a4135602691405a3d0164f4059350269500ca4c0168f01482800e97003a4c03e0a007c6e92515804a6e01a9a806a6601298803a5e91496a4825600e94809a450328f40592d0124a4059250124841982a03e0a005a340164d00592403e0a2463680169b24526891099005a600124a0059240175b24256804b59005d609049a004e7e0139f409d6d00f5a64f56500f58407c7e93515809b7a026daa4b36801e9f806a7a01a9d807a720169b809a6d0169b009a6a9289a64726802699812a6504a99005a6202698405a6000e97a4325a90095803a520225e8049790265d804971026598089650164b40492901649404921 14 16383 6 63 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x93838b22832081c57fc87e857c497c01798a77497701770075087500748274027382708c67e35fe0562750964669373d33cd2ba1216921401b9716160edd003b 0x4a3c0164b00892000f5bc03d6b00f59c03d6303adaa8526f01e9b80ea6b01a9a80ea6701a99a8226301e98803a5700e95812a550469140ea3d90c5bc0896b03a59c0896300e57c0395b00e55c039539fc4bc0592d0224ac049299f849c0592502248c0492104b5bc07d6e03b5ac06d6a03b59c06d6604b58c07d6200f1bc03c6b00f19c03c6300f17c12c5e00f1740ea6a9005bc0896b03a59c0896304a57c0595d02256c0495904a55c0595502254c0495100e53c0394b00e51c0394301e9f00da7401e9b008a649c493003b5c04ad5003a6c02299003a5c9d09527024c0164d009b7c01add008b5401a8e009a34026df006b740168f004a380228d005a300124a00592404e0a004a4c01edf00db749bcd32772540168f004a380228d005a300124a00592400edb2733649b8d3003a3c0128e003a3400e8c00492801649003a4c0231927445400e9b004a6800e99003a609cc96003a5004ad10059340168d00593400e8d0059349c51ba7045604adba6f3629b8d6812b5601a9a806a660224e80c9360164d4059349ed5fa7a5669e51e812b7e9e0de812b769d8dc803b6e9d4da812b6600ed8809a7e0329e80da760269c803a6e0329aa7226600e98808a550229500ca4d9b493004a3e0128f404a3c0224e8049390224e00c9360164d4059340124c40c9260224940bd6f00f5ac0bd6700f58c0bc560169bc05a6e0169ac06a6a01699c05a6601698c07a6200e97c03a5e01696c0ba5a01695c05a5600e94c03a520165bc0496b01659c0496300e57c0495b01655c039530164bc0592e0164b6a956f00f5aea356700f58ea146ea6d15a9a36a04a9be9826ea589ae9426a04a99e93266a3098e8a26200e97c03a5ea1896e7d25a04a95e7c25600e94c03a528fc5bc0896b88459c0896300e57c0895b61855c039539b04bce412d0224ac0492904a49e6b12502248c0492101b5b803d6200f1a803c6200f17803c5a00f15803c5200ed740db55036d340db4502692409a4101a5a80696600e5340494900e514039410264b80992200f9f803e7d01b5f807d7d9a55f004d6e0135b406c7e00f1f406c6e00f1a403c6200f18403c5d00f16403c5500f1440db7d01add407b5d036d5403b4d036d1406a790269c409a5901e9440397d0125e4059750125c40696a0125a4069660125840695601a5540992e0264880687204e1c003d6f00f5b404d6b0135a403d6700f59403d6300f58403c6f0171b803c6d00f17c07c5e00f16c03c5700f14c03c5202edbc0bb6d02ed9e6236501ed7c0ab5700ed3c03b4d00ed1e6134502e9ae5426902e98c0ba6102696c07a5300e92c03a4393c8ec0396f00e5b40396b00e5a4059670165940396300e5840495b02a5680595702a5580495300e53c0394d00e52c03947016514039430124ec059370164bc0b92e01248c9f12201b1b80ac5600ed780ab5a02ad5803b520268e409a3101a5a8069660124e40992e02648806d7e01f5f66657c0135b804d6d02b1f403c7901b1d403c7101f17403c5902b15403c5101adf806b6e02ad1806a790269c409a5901e944049790165d40497101a5a80496901a5980496101a558069550264b80992201a1c8138700135ac04d690331bc0cc6d00f1ac03c6903319e6246500f18c03c6101f17c03c5b03715c03c53016db807b5e980d180ca6b91c9a40ca6303298409a5b01e94e5c24b00e90c059670165940495b036568059570325580495300e53c0494b01651c039430164d40592f0324b80492327848806d6d0135a406d650135840cc6e00f1b40bb6e9149a66326102e5b80596d0165b0049690165940e9620125840a95a02a5580394d0165140593502e4b89d12200f5b403d650171b807c5e01f1480bb6e02ad5803b4e9589a40ba619388e40396d0165940a95a02a5580b94e0165340594503a5080593502e4b89c1220171b803c6900f18803c6100f18007c5e01f1480cb6e00eda403b6200ed8403b6000ed680db569249a40ca6196c8e403a310165940a95a02a5580b94e0165340594503a5080393d0164d40b92e26c48804e7e0139f407d7e01b5e806d7601f5c805d6e02f5b405d6c02f5a80ed6903b5a00bd6603b596625640175880bd6101758003c7a0371d803c6d00f1a803c6900f1a00bc6600f1966146400f1840ab7602ed9a6036400ed7803b4e9789a40ba6190c9640ea5196892403a419348e40a97a0125e40a9760125c40a96602a5940b95e0165740595c0125640595503a548049510125400394d0165140593502e4b89a122 16 65535 6 63 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe681cb0b8e26572b5d55e367d04d4988c8fb59ad2ad61570ead054a4294052809b28f311a8f244442188208d8b0a440e181c00380038e07000c08006 0x3a4c03e0a29f46ca78d829d26000e9300ed6f0275b80ed6b03b59c0ed6302758803c6f00f1ac03c6a00f19ea046600f18c0eb6a03ad4812a6f03a9ac0aa6a03a99c0aa66a4898c03a5300e94803a4f00e93803a4d00e93003a4704a91403a4300e90a4d16f0225ac0e96702258c0e95f02256e9c15702254c0394f00e5340394b00e51d9714500e50e7a12f02e4b40892b04a49c0b92502248c09d6f00f5ac06d6700f58c09c6e03b15809b6f01edb812b6d01ad9c0db65026d8c07b6200ed7c0eb5b03ad680eb5703ad5803b5300e97c06a5b02695c03a5302691409a3f01e8f40996f01a5ac0696702258c0395f02256c0e95700e54e7913f0224ec129370224cc0692f0224ac0992701a48c03d6d01f5a403d6500f58407c6e00f1b407c5e00f14807a5a0165b4049690165940496101f5bc07d6e01f5b407c6f00f1ac07c6700f18c07c5f01f17403c5b00f16407c57a6515403c5300f14407a6a01e5bc0796b01e59c0796301e57c0595d01e56c0495901e55c0595501e54c0495100e53c0894b64051c039430271b80ec5604adb406b66036d9403b5e00ed48089390224c409d7e03b59809b7e04adf412b7c01add80db7501add009b7200edb80eb6a03ad9803b620369d80da7500e9b80da6a03a99803a6202695409a540369369724c0268f809a3d01e8f27813d0224e4129350224c40c92d0124a40c9250124840d82a05a0a006c5f00f16c06c5700f14c0ab4601a57c0695b01a55c0695300e53c0894b02a51c0394301a16c0384f02a12c0a84700e10c0881f03e06c0f81702204c06d6f00f5ac06d6700f58c06c6e02b15806a6701a99806a6500e97c03a5e01a96c06a5a01a95c0aa5600e94c03a5201a91406a3d01a5bc0696b01a59c0696300e57c0895b02a55c0395301a4bc0592d01a4ac0492901a49c0592501a48c0492101a0aa9502801b5bc06d6e01b5b406c6f02b1b403c6b00f1a406c6701b19403c6300f18406c5f00f16c06c5700f14c06b5e02ad180696f0165b40696b0125a406967016594069630125840695f01a56c0695701a54c0394f02252c0a94700e50c03b5c00e9b28e26400e9729125403693006a3c00e9328e464a4515003a6c01a9a003a6400e9828425800e9428f45aa3915809b6a01e9b809a6d04a9968825a04a95a7712d04a496925660271e807b7e026df407b7c026de809b7604add412b7400edba8736a04ad9803b620269f809a7d00e9b809a6aa4099803a620269568d2540269340da4c0368f809a3d01a8f27613d0224e4129350224c40992d0124a40c92501248407d6e00f5a803d6600f58807c6e00f18807c5e00f17407a6a016574049590165540495100e5358d14501f5bc03d6b01f59c03d6301eda807a6f01e9b807a6d00e97c03a5e01e96c07a5a01e95e8b25600e94c03a5201e91407a3d01e5bc0796b01e59c0796300e57c0895b63055c0395301e4bc0592d01e4ac0492901e49c0592501e48c0492100ed7007a7c0369d007a6c0369900ea4c00e93007b7c036dd00eb4c00e9b284264a209500da4c01a8f003a3800e8d003a30a255f80ec7a04adf80eb7a03adda8737200edb803b6d00edb003b6604ad9412b6400ed8809a7e0369e80da760269c803a6604a99411a550469500ea4d03a93003a3e00e8f403a3c9d44f40893904a4d4089310324b4049290324940492103ade00eb6803a9e007a7001a9900ea3c01edf00eb7403ad3284264a0c9500ea4c01a8f0059349cc99281254a0093004a3c0224e005934 15 32767 6 63 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc81b21f2aedd9fb88b6c16cc35749ae03522a9a2d340a48949028e15142a203363a2523b265fda94ad145228043868700ee812ec209418a402b8001 0x7b7c02add00eb4caf89928325402a93006a3cafd9f803e7203b1e803c62046df80eb7a03addabd372046d5411b5400ed3409a7e02a9e80aa760269c803a6604a99412a640469540ea4d03a932b413d0224e4119350224c40b92d0124a40b92501248403d6f00f5ac03d6700f58c11c6f01f1b80ec6b01b1a80ec6701b19811c6301f18803b56046d380ea6a9445bc0896b03a59c0896300e57c0395b00e55c0395304653c0594d02252c0494904651c0594502250c0494101e9f00aa7401e9b008a64ac493011b54022992b3254ac093005934026df006b74022d9003a4401a8e009a34026df006b740168f004a380228d005a300124a00592404e0a004a5c01edf00ab74abcd32b62640168f004a380228d005a300124a005924a04d52ae34c0128e00492801649008d64acd19004a58a0492011b440164d005a340164d005934ac55b803d6200f176b0455046dbaaf362ab8d2811b4601a9a806a660224e80b9360164d405934ae99f803e7200f5b6b9565ae11e803c62046dfab737a046ddab5372ad0d6811b5600ed3409a7e02a9e80aa760269c803a6602299408a6402e96ab225602e936ad24c0128f804a3d0128f00893a0124e40893802e4d8059350164d00493102e4980892500f5bc03d6b00f59c03d630331bc0cc6700f17c03c5d00f15c0cc550169bc05a6e0169ac06a6a01699c05a6601698c07a6200e94c03a5201692c0ca4a01691c05a460165bc0496b01659c0496300e56c0395a00e55c0395600e54c0494b01651c0592f0164b80592d00f5bede56e00f5ac03d6700f58c03d62b751bed746700f17c03c5d00f15ed1455b40da803b520469bece26eb309aeca26a04699ec9266b0898ec0262af092e7d24a04691ebb24600e8f65016f0225ae2716702258c0395f00e56c0395700e54c0894b4c851eac12f3944b40892b0124a411927aac4940892301248403e7e00f9f403d7a00f5e409d7600f5c409d6600f59407c7e01f1b809c6c00f15809b7a026da80eb6801e9f806a7a01a9d807a7201e9b809a6d01e9b009a6a03a9a40aa680269980ea6502a99007a6202698407a6000e97803a5a00e95803a520265b4049690325940496102e4b40492902e4940492100f1b40db6a01ad6806a6a01a96806a5600e92803a460124a404921a9c9500da4c01a8f003c5601ada807a6e00e9a803a6600e98803a5e00e96803a5600e94aa52450368f40592d0124a40592501248403e7e00f9f409d7e00f5f409d6e00f5a403d6200f5840dc7eaa11f009c6e00f15aa045401ada80da7e04a9f412a7c01a9e80da7901a9e006a760369d406a740369caa6271a909c007a6e01a9a806a6601e98803a5e00e96803a5600e9480c97d0125e40c9750125c40b92d0124a40b9250124840d87205a1c007c6e00f1b407c5e00f14809b5a0469b40da6501a96806a5603618807c6f00f1ac09c6700f18c07c5f02717403c5b02715ea245500f14c09b6a026d6807a6f0269b409a6b01a9a809a6701a99812a6502696c06a5a00e93e8924b04a91c03a4301e5bc0896b02659c0796301e57c0895b02655c0795300e53c0894b66051c039439ec4bc0892b04a49c0892300f5b803d6d01f1b807c5e03716407c5203b14406b5a03ad080da6e04a9b412a6c0369940da6201a96806a5600e9080c96d0325940b92d02e4940d86205a1800ba44 15 32767 6 63 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x89657f297cc97cc07bc47bc0794a6eab68596801680067c167035ee14fbd4c4d42a7400a36a62fdb256a1b291a041a00170c1700170016040d630a8b01650005 0xf5bc03d6e00f5b407c6f02719c07c5f02717409c57b7d15409b6a026d6807a6f0269b409a6b01a9a809a6701a99811a6502696c06a5aafc92c11a4700e8f40796f0225ac0996701e58c0795f02256c0995701e54c0894b4ec51eba12f0224ac1192702248c07d7e00f5c807d6e00f5b409d6c00f5a403d6500f58803d6100f58009c7602719809b7a026da80eb6800ed4807a7e01a9e806a7601e9c807a6e0269b407a6c0269a80ea690369a009a6603a9940da6401e98809a6101e98003a3d0265b40496902e594049610324b4049290324940492100f5b806b6a02ad6806a6a01a99806a5a00e8f40492901248403b4cb6c9900aa4c01a8f006b6a00ed4807a6e00e95ad925502a8f40592d0124a4059250124840ad7e00f5f6dc57c00f5e403d7500f5c803d7100f5c009d6e00f58809c7e0271b803c56b5915006b6a00ed480aa7e0469f411a7c01a9e80aa7901a9e006a7602a9d406a7402a9cada271b609c007a6e01a9a806a6601e98803a3d02e5f40497902a5d4049710324b4049290324940492102a1c81a87001f1b803c6900f18803c6100f18007c5e02b16407c5203b14406b5a03ad080aa6e0469b411a6c02a9940aa6201a96806a5600e8f40b96d02a5940c92d0324940a86206a1800ca4403e0a2d546cb50d82d326003b5bc09d6e03b5ac0ed6703b58c09d62b5919803c5e03ada80eb520469bc0ea6b0369a80ea6703699ac826304691403a3d9685bc0896b03a59c0896303a57c0895bb4855c089534e8516b912f0324b40892b04649c0c92502248c03d6f0275b803d6b00f59c03d6300f58809c6f01b19c03c5f00f17403c5703b15409b6f01edb811b6d00edac06b6702ad9409b6301ed880eb4b03ad280eb4703ad1803a5f00e97803a5d00e96c03a5702695403a5300e94806a4b02691c09a3f01e8f403a3b00e8e803a3700e8d803a3500e8d003a330265bc0696b01a59c0896300e57c0395b00e55c0395302252c0e947ae04fc0893b0464dc0893301a4bc0892b02649c0692301f5a403c6d00f1a403c6500f18407b6e01ed7803b4601e9680596d0125a40596501258407d6f01f5b807d6d00f1bc03c6d00f1ac03c6700f19403c5b00f16407b6f01ed9c07b5f01ed7407b57b3cd5403b4f00ed1c07a6a00e96803a5801e5bc0796b01e59c0796301e57c0595d01e56c0495901e55c0595501e54c0495100e53c0394b00e51c039430224ed381370275b803d6200f1740ec55046db406b6602ad9403a6a0224e4089310279f803e7200f5b40ed6500f1e803c62026df811b7d046df006b7602add406b74026dc80eb5a03ad5803b4d02a9d80aa7500e99809a650269900aa5a03a9580aa4db3493009a3e0268f407a3cadc4f4089390464d40893102a4b40492902e4940492102a0a81a82800f17c03c5b00f14c06b5f01ad5c03b4f00ed3403b47036d140695f01a56c0695701a54c0394f00e52c0394700e50c0893b0364dc0685b00e12c0d83b0360dc0881f03e06c0f81702204c03d6f01b5b803d6b00f58c03d6201b1bc06c6700f17c03c5d00f15c0dc5501a99c06a6601a99403a5700e95806a5501a92c06a4a01a91c0da4601a8f40696f01a5ac0696701a58c0395f00e56c0395700e54c0894b03651c0692f0164b40692b0124a406927016494069230124840682ab2c0a006d6f01b5b806d6d00f18c03c6200f18403c5f01b17803c5d00f15c03c5500f14c03c5201adbc0db6d01ad9c06b6501ad7c06b5700ed3c03b4d00ed1c0db4501a5bc0596d01a5ac0496901a59c0596501a58c0496101a57c0695b01a55c0695300e53c0394b00e51c039430224ec0d937b14992c425402a93006a3cb1d176c5455026da803b5201e9b809a6d046996be24a04691803a3dad84b411925b15592c446401a9628324800f9c803d6db2159409c7a00f18807b7e026df407b7c026de809b76046dd411b74af4d6811b5600ed3409a7e0269f403a66026996c626402696ac32560269340aa4c02a8f809a3d01a8f2b513d0224e4119350224c40992d0124a40b92501248407c6e00f15807b6e00ed5807b4e01e9a80594d012524059450125053613500f5ac03d6700f58c07c6f01f19c03c5f00f15c07b6a01e9bc07a6e01e9b403a5700e95807a5501e92c07a4a01e91ec124601e8f40796f01e5ac0796701e58c0395f00e56c0395700e54c0894b4d451c0792f0164b40792b0124a4079270164940792301248407a7c02a9d007a6c02a9900ea4c 16 65535 6 63 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8534c12921d048a0814006762ce038fb31a16224c440860b0c021803f8e7e82e759c42b7065dc291a91632242448080250001ec52d4232a0154000a 0x3d6b00f5a803c6f01f1b803c6b00f18c03c6200f17c07c5e00f17407b6f02ad9f0535fc10d7703357bbcd5403b4f00ed3403b47c04d140aa6a01e5bc0896b02a59c07963c0057c0595d02256c04959bfc55c0595502254c0495100e53c0394d00e52c03947740514039430224ed4d13700e9b2fa26400e9200aa3c01ad800ea6c02a8f003c6000f1400eb6001e9a007a6000e972f925402a8f003b5000f1b2fa45800f142f336cbe4d5004a580224a00592400f5bafd56abf159803d6201f1fafb46601f17807b7a00e9b807a6abe099803a6201e92407a4801e8f40da3cbdc57404959518554049515145140792d0224a6e312501e48403d6cbc5592ee46400ed7007b4801edb803b56bc4d540aa6a5105140593d0124e4059350124c403c6cbc516003c50bccdb00da6001b5aaf145e00f176f035e02a9a80ea5201a9400595d012564059550125440394d7345154313500ed3007d6e01f58803c6a03719803b5e01ed6403b5200ed4403b5000ed3aee34900ed0803b4100ed000aa6a03a9480e95d5045540394d72c5140593d0164d404c5c01ed300895801655140134013172e435c0369400594c0225001685001f5bc03d6b03759c03d6300f17c03c5ebd516ef445abc915eef45600f14c03c5201edbaed35601ed380da6a01e5bc0896b03659c0796300e57c0895b72855c03953bb053c0594d02252c04949bac51c0594502250c049414fc4d406d6f00f5ac06d6700f58c06c6f01b19c03c5f02b15c03b5f01ad6c06b5700ed4c06b4b01ad1c03a5f01e96c07a5a01e95c0aa5600e94c07a4b01e92807a470369180696f01a5ac0696701a58c0395f02256c0a95700e54c0894b03651c0693f01a4ec0693701a4cc0792f01e4ac0792701e48c03b6cb98d9003a3c0128e003a3400e8c2e43540128e003a6c0129a003a6400e982e625800e9400596c012581c9154012962e4248016570049504f851007c7a012de803b6eba0da9d536600ed8ae735a518d5803a6e01e9aae526600e98807a5ab8c95807a4d0128f804a3d0128f00797e01e5c80896a7205980895a4f45580793e01e4f40792e0164b40592c0124a4079220124840792001f5bc03d6b02f59c03d6301f1bc0cc6700f17c0bc570129ac04a6a00e97c03a5e01696c0ba5a01695c05a5600e94c03a5201692c0ca4a01691c05a460165bc0596e0125ac0496301e5880395f01256c0895a01655c0595600e54c0494b022528059470165180592f0164b80592d01f5bc03d6bc3959c03d6301f1bf0b46700f17f0a457ba4da803a5f00e97807a5bb0096b06257bf895803a5300e94807a4ba2892af6247ba891ae923d01e5bc0896b8b459c0796300e57c0895b71c55c0395302252d3c14701e4bce612d0224ac04929b8849ee112501e48c0492100f5b807c6e01f17809b6a01a9a806a660469740aa5500e8f40a852 15 32767 6 63 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9adf96918d26822c7d9278d3774676446bab5f7156644ede45e43b6a39c6364e2e602cc629cc235a17ee1703158614060ba20ac3074e06830680030e01860006 0xf5bc03d6b00f59c03d6303ad8803b5a03a9bc07a6e03a9ac06a6a03a99c06a6603a98c07a6203a8f40e96f0225ac0e96702258c0395f00e56c0395700e54c0e92f0164b40892b0124a40e927016494089230124840eb6a00ed4807a6e01a9a806a6601e98803a5e00e96803a5600e94805a3d0165b80896200e568039560164f40592d0175bc07d6e0175ac05d6a01759c06d6601758c05d6200f1bc03c6b00f19c03c6300f16c03c5903a9ac0ea6301696f1d25901694c05a5100e92c03a430165bc0596e0125ac0596701258c0e96201655c059560165540394b00e5280394700e518039430164bc0492303b9f80ee7a03b9d80ee7200f5e80ed7603b1d803c6e00f17808b69022d8408b5900ed4408b490129e80ea7603a9b804a6d03a9b004a6501298804a6101298003a5d01295404a450228f804a3203a5f80497a02a5d80497202e59804965016590039560125540c9540125140b9440224f8049320124b80492d03b5b80ed6203b19803c5e01ada806b6600ed169f24902e8e6d323103a5a80b96602e5780595d03a5480394502e4b8a612203b5b80ed6200f1a80ec6601ada806b66b5492403a410328e69d23103a5a80b96602e5780595d03a5480394d00e4f40b92e29448a80368b50d629e3480129a2d3258a7492280360012980049280164900be7e02b9e80ae7603b9c80ed7e03b5e80ed7603b5c804d6e0135b404d6c00f1e80ec7602f1b803c6dc691b00eb7602edbb1936c00ed7803b4e02e9a718261c5c9640ea51b4892403a41a708e40e97a02e5d80b96e02e5b40b95e0165740595c0125640e9520125440e95000e5340393502e4b8a412203b5bf3b56e03b5af3956a03b59f2c56603b58f2856200f1bc03c6b00f1a803c67c9119803c63c80d9803b5e00ed380ea6bc2898f1f25b9f49640ea53c7894403a4bb4492403a4300e9069b23997c5bc0e96b03a59e1a16303a57f1c15dc6c56c04959c5855d5f15503a54c0495100e53c0394d00e52c0394777c514039435644d4e812f28048c03d6300f58803c6b00f1a803c6701b19803c6300f17c06c5e00f17409b6f01ad9c09b5f02ad7409b57026d5403b4f00ed1c0996f01a5ac0696702258c0995f0165740895b01256409957016554089530125440394f00e52c0394700e50c0893b03a4dc09d6f00f5ac06d6700f58c03c5f00f17809c5b03716809c5702715803c5300f14806b6601ad380996f01a5ac0696702258c0395f02256c0e95700e54c0994f0165340894b012524099470165140894301250409d6f00f5ac06d6700f58c09c6f01b19c03c5f02f15c04a6301298803a5f00e97805a5b02e96805a5701695803a5300e94805a4b03292805a470169180496b01a5a8059670165980496300e57c0495b01655c0395301252c059470164bc0592e0164b409d6f00f5ac06d6700f58c09c6f01b19c03c5f03b15ee9362b40d6a9a34a00e97c03a5e01a96eca25a02695f1425600e94c03a5201a92e9424a02691f13246ba48f40996f01a5ac0696702258c0395f02256ddd15700e54c0894b55c51c0692f39c4b40892b0124a409927c484940692301248405a7c0129e008a740169c00492801649003c5d03715406b6a00e97803a5a00e94807a4a03691806a3d01e4b40492902e4940492103e0a403e7e00f9f406d7e00f5f406d6e00f5a403d6200f5840dc7d01b1d403c5d03715406b6a01a9f807a7d0469f003a5e00e96803a5201e9280da4601a8f71017d0125e4069750125c40792d0124a40b92501248406872c3c1c005a7c0129e008a740169c0049280164900ac5601ada803a5e01e9680aa5600e94806a3d01e4b4049290324940492103e0a40ad7d00f5e406d7500f5c406c7e01b1b80ac5601ada806a7e01e9f412a7c00e97807a5a02a95803a5201a8f70d17d0125e4069750125c40792d0124a40c92501248406872c301c007e7e01b9e806e7601f9c803d7a0375d80ac7600f1b803c5e02ade80eb6203ad800ea6e03a9b40ea6c03a9a807a6901e9a00ea66bf0996ef26403a98807a6101e98003a5e00e97403a5c00e96803a56c209570125400e94afb245bb49100aa3d03a5b40496954c5940496100e575db1555485140b92d0124a40b92501248403a5cbcc9100aa3c03ad8007a6801e98003a5cbe49100aa3c00e9b004a6800e99003a600224a00592400f9e807d7e00f5c807d6e00f5b70946dbf119403c5dc2115407b7a00e9b803a6d00e9b003a5e00e96807a5901e96003a5200e94403a5001e92af824601e8f40aa3cc1c5b4049697545940496100e575d415501e4b408929b944940792101f162f0364c08d5007c6e00f1a803c6600f18803c5a00ed5af034602a9a80395d74c5540594d01252405945012506fa46cbc0d700aa6001f5b807d6200f1a807c5902ad9803b5ec08d380aa6a03a9480e95d5405540594d0165154e1350135b007c5c00f14008968016591d11440135b2e646c02a9800595c0225401a860 16 65535 6 63 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa919d0e765c57192a89c5c0691f61afb007d803ec01f502fa807d403ea01ef0ced157248b6065835ab6965708a80710a6c84813e879b284ae56560225ca8cac821880021 0x6c6f02b1b403c6b00f1a406c6701b19403c6300f18406c5f00f16c06c5700f14c06b6e01ad780ab4601a9ac06a6901a98f4026101a96c06a5302a92c03a4301a5bc1396d01a5ac0696901a59c0696501a58f3f16101a57c0695b01a55c0695300e53c0a94b02a51c039430664bcb512300e13c0a84b02a11c0384305a0bc1682306607c1681b06605c1681302b17c03c5b01b15c03c53c84d1806a5bc3094c1aa4b00e90c1395f01a56c0695787054c0394f05e52c1394700e50c1392f2cc48c0384f03e12c1784700e10c1482f03e08c1381f03e06c1381703e04c0ac6fd411b403c6b00f1a406c67cb119403c6300f1840ac5f00f16c06c5700f14f4f36ed3cd7b2034601a9ae94269d3898f4826101a96f0b253b5c92c03a43d105bf4216d01a5ac0496901a59d67165d0458c0496199457c0695b01a55e1b15300e53e0214b79c51c039433b84bcb2123cf818b3d06001f5bc07d6e01f5b403c6b00f1a803c6701f19803c6300f15c07c5600f15407b6601ed5807a6b01e98c07a5b02696407a5301e94403a4b02692403a4300e90409a3901e5bc0796b01e59c0796301e57c0595d01e56c0495901e55c0595501e54c0495100e53c0394b00e51c039430264bc0992301ada806a6a00e97803a5a00e95803a5201a8f40592d0124a40592501248403d6f00f5b403d6700f59403d6301b19c06c6601b19403c5f00f17806a6b01a98c03a5b00e94c06a4bce892406a4301a9040696f01a5ac0696701a58c0395f00e56c0395700e54c0694f0165340694b0125240694701651406943012504ed12f2c048c06b6a01ad8803b5a00ed4806a6a00e96806a3d3b04f4af1310164b40492901649404921cd40c06d16c01a5900395cccc55332144cc406003c5f00f16c03c5301a96c06a5701a94c03a4b00e91c03a4301a57c0695b01a55c0695300e53c0394b00e51c03943cdc4bf3612bcd049f3012301717c05c5b01715c05c5300ed7c03b5b00ed5c03b5300ed3c03b4b00ed0c0595b01654c0694b01a50c0393b00e4cc03c5f00f16c03c5301a96c06a5300e92c03a4301a57c0695b01a55c0695300e53c0394b00e51c0394304e4bc1392301a16c0384b03e0bc0f82303e07c0f81b03e05c0f81301b5bc06d6e01b5b403c6f01b1b803c6d00f17c03c5b00f14c06b6e01a9b806a6b01a9a406a6301a98b38261cbc98006a5b01a94c03a4b00e90c0696f01a5b80596dcb85b00696b0125a4069670165940696301a588049610125800695f01a56c0695701a54c0394f00e52c0394700e50ceb12f2b448c06862cb418003c5f00f16c03c5701e97c07a5b01e94c03a4f00e92c03a4700e90c0795f01e56c0795701e54c0394f00e52c0394700e50c0992f0264ac0992702648c03c5f00f16c03c57016d7c05b5b016d5c05b5300ed3c03b4b00ed1c03b4301e56c0795300e52c039430164ec0593300f17c03c5b00f15c07a5b01e94c03a4b00e90c0795f01e56c0795701e54c0394f00e52c0394700e50c0992f02648c0785300e13c0384b00e11c038430260bc0982303e07c0f81b03e05c0f81300f5bc03d6d00f5ac03d6a00f59c07d6600f59407c6f01f1b807c6d00f17c03c5e00f17407b6600ed1803b4401e9ac07a6300e96c09a5900e94c03a5101e92c07a4a0269272b24801e91807a4301e90409a3901e5bc0796b01e59c0796300e57c0395b00e55c0395301e53c0594d01e52c0794a0125240494801e51c079460165172a14401e50c049410264bc0992301e12b2904803693007d6e01f58806c6600f17806b6a03ad4803a6a03a9780ea52c9c92406a3d570514ac1310164b40592503717c06c5b03714c06b5600ed3806a5b03694c0ea4b03a90c16a3903657c0695b01a55c0d95303a53c0e94b03a51c0e94304e4d41392f05a48c0385b03a13c0e84b03a11c0e84303e0e41482f03e08c1381f03e06c1381703e04c03d6f00f5b803d6d0371bc07c6e03717c07c5e01b16c0dc5903714c07c5203b1440db6e01ad5803b4e01a9ac0da6903698f2626101a96c0da5303a92c0ea43a808e40d96f0325b40696b01a59c0c96503658c0d95f01a56c0695703654c0e94f03a52c0e94703a50d5b1353a84bcaa12303618b2506002a93003a3c01f5b807d6200f1a806c6601ada80eb5200ed0803b4003a9780ea5200e93b2324900e90803a4100e90006a3d00e535e21452a44c40592d0164940ac5f01b16c03c5702b14c03b5f00ed6c03b5a00ed5c06b5600ed4c06a5b02a94c0ea4b03a90c03a3b06a8e403a3300e8c40a95f01a56c0695702a54c0e94f03a52c0e94703a50c0393f00e4f40393b00e4dc1393500e4cc1392f05e48c0e84f03a12c0e84703a10c0383f00e0ec0f83900e0dc0383300e0c41482f03e08c1381f03e06c1381703e04c0ac6f01f1b803c6b00f1a403c6700f18c03c6200f18403c6002b17c07c5e01b16c0ac5900f15c0ac5301f1480ec5100edbc0ab6e00edac03b6900ed9c03b6300ed8803b6100ed8003b5f00ed6c03b5a00ed5c06b5600ed4c06a6b02a9a40aa63c8898406a5b02a94c0ea4b03a90c03a3bb588e403a3300e8c40a96f02e5b40696b01a59c0a96502a58c0a95f01a56c0695702a54c0e94f03a52c0e94703a50c0393f00e4f40393b00e4dde113500e4cce912f29c48c0a862c841800ee7e03b9e80ee7603b9c803d7a03b5d80ec7600f1b803c5e03ade80eb6203ad800ea7e02a9e80aa7603a9c803a5604a95412a5404691411a4403a8f40e96d0225a7171650225840395d7805555a14502e4b40492902e49404921 17 131071 7 127 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc93bbdaeb951b29ba33e9a248cb688cf81dc77e8701f6bd1626658294e28436b3c5c3b0539c5368d358434062ba22a452a4028871fa41c0e11e908e4050f0014 0x3d6f00f5b404d6b0135a403d6700f59403d6300f58403c6f00f1b403c6b00f1a403c6700f19403c6300f18403c5f00f16c03c53016dbc05b6d016d9c0cb65032d7c06b5700ed3c03b4d00ed1c0cb450169af5f26901698c05a6101a96f1025300e92c03a430328ec059670165980596500e57c0495b01a568059570165580495300e53c0394b00e5280394700e518039430124ec059370164bc0592e01248cd512200f9f803e7d01b5f803d7d01b5b803d6900f58803d610371f406c7500f1740dc5501ade408b710129f404a7a0129e404a7801a9d804a7501a9d004a6a01a99803a5a00e95808a3e0128c80697e0125f40597c01a5b80396a00e5980396200e5780395a00e558039520125280d9460224f8049320124b80492d01a1cb5b07001b5b803d6200f1740dc5501ada803b5a00e9a803a5a0369280da4601a8f4d013102e4b40492902e4940492106a0f406d6e00f58803c5d03715404a6a01a99803a5a00e95808a3e0128c80696e00e5a80396600e5880395e00e5680395600e5480494a0365180893e0124c80492e0124b40482d05e0940b81900f5bc03d6e00f5b403c6f01b1b803c6d00f17c06c5e00f16c03c5900f14c03c5200f14406b6f036db406b6701ad9406b5f01ad5c03b4f00ed3403b47036d1406a6b01a9a406a63d7098406a5b01a94c03a4b00e90c0da3b01a5bc1396d01a5ac0696901a59c0696501a58f5b16101a57c0695b01a55c0695300e53c0394b00e51c039430364ec0d93705e4bccc12300e16c0384b0360ec0d83706a0bc1782305e07c1781b05e05c1781300f17c03c5b00f14c0db5f01ad5c03b4f00ed3403b47c94d1406a5bc3c94c03a4b00e90c16a3b04e57c0695b01a55e1e15300e53c0394b00e51c039430664ec1393704e4bcca12300e16c0384b03e0ec168370520bc0f82304e07c0f81b04e05c0f81300f5bc03d6e00f5b403c6fdb11b803c6d00f17f6c45e00f16c03c5900f14c03c5200f1440db6fdacdb406b67cb0d940db5f01ad5c03b4f00ed3403b47c90d1406a6bb289a76a263d9098406a5bc3894c03a4b00e90ea323bd805bf5e16d01a5ac0496901a59df2165d7458c049619a057c0695b01a55e1d15300e53c0394b00e51c039435f84ed711373c84bcc9123d6818b5906001f5b803d62026da803b5a01e9b803a6a00e99803a6200e9680da3d3204c40592d0124a40592501248403c5f00f16c03c5302696c07a5300e92c03a4301e57c0a95b02a55c0795300e53c0394b00e51c0394304e4bc1392301e17c0385b00e15c0385300e12c0f82f03e08c0f81f03e06c0f81703e04c03d6f00f5b403c6f01f1b803c6d00f17c07c5e00f16c03c5300f1480ab560369ac0da6903698f5726102696c07a5300e92c03a43a888e40d96f0165b40d96b0125a40d9670165940d9630125840795f02a56c0a95701e54c0394f00e52c0394700e50cf112f31848c0d862d5818007d6f00f5ac09d6700f58c07b6203ad6803a5f00e97809a5b03696809a5702695803a5300e94807a3d01e5bc0896b02659c0796300e57c0895b03a55c039530264bc0592d0224ac0492902649c0592502248c04921026da803b5201e9b804a6a01299807a6200e9780ba5a02e95803a520168f40596e01e5880895a0165580593d0164b404d6b0135a807c6f00f1ac0bc6700f18c05c5f02f17403c5b00f16405c5701715403c5300f14409a6b01e98c05a5b01696405a53d4c9440ba4b00e90c0596f0165b80496b01258c0796201657c0595e0165740394f01252c0b94a01651c0594600e50c0592f01248c07c6f00f1ac0dc6700f18c07c5fced17403c5b00f1640dc57d5515403c5300f1474f366d3cd5809a6b01e98c09a5bd5096407a53a28946dd24b00e90ea123901e5bc0d96b03659c0796301e57d7015d03656c0495903655f5215501e54c0495100e53e0414b7b451c039433c04bcc512300f5bc03d6e00f1ac03c6a00f19c06c6600f18c03c5701b15803c5501a9ac0aa6302a96c0aa5902a94ed825100e92edc24900e90c03a4102a5bc0696b01a59c0a96302a57c0595d02a56c0495902a55c0595502a54c0495100e53c0394b80c5240394700e50c039413bc4bcc412301adbc03b6b01ad9c03b6301ad7c03b5b01ad5c03b5301ed3c07b4d00ed2c07b4702ad1403b4301a9ac06a6901a98c09a6101a96c06a5301e92c07a430268ec03a3301a5bc0696b01a59c0696301a57c0695b01a55c0695301e53c0794b01e51c0794300e4fc0a93b02a4dc039330264bc0992301a1880ad7d00f5e406d7500f5c406c7e0271f006c6e02b15806b7a01ade006b6a00ed4803a5e02a9680aa5600e94806a3dd1c5f40697901a5d40897130c4c40c92d0124a40c92501248406872d001c32356400edb2d936402a93003a3c00ed8003b5000e9b2d925800e94006d6ab6517803c5d01a9a803a5200e94003a42016574049590165540495100e535e9145d1893004a3c0224e00593401ad0004a3c3085000592c022480168300275bc03d6b01b59c03d630271bb2245601ada803b5200e97c03a5ed3496ed825ad3095f4b25600e94c03a5201a8f40996f01a5ac0696702258c0395f02256de815700e54cc1131d284bc0592d0224ac04929d2449c0592502248c04921d18de004a783004c004928016493463700129c004a6c01a99009a4404e1c0168280139f804e7d0139f004d6902b1f403c7901b1d403c7102b1b403c6902b19403c6101adf806b5e02ad1806a79d1c9c7452690329840697a0125e40697801a5d8059750165d00497101a5980696501a5680695600e538039420324b8bf12201a1c81387002f15804a6e01a9a806a6601298803a5e02e9680ba5600e94805a3d0164f40592d04e0a80f8280135ac04d690171bc05c6d00f1ac03c6901719c0bc6500f18c03c6102b17c03c5b01b15c03c5302ed1805a6bd0c9a405a6301698406a5bc3494c0ba4b00e90c059670165980596501256c0695a01655c0595601254c0394f00e5380494b01651c0394300e5080592f0164b8049232f84880ad7d00f5e406d7500f5c406c7e01b1b80ac5601ade408b710129f404a7a0129e404a7801a9d804a7501a9d004a6a01a99803a5e00e94808a3e0128c80697e0125f40597c01a5b80395e0125680a95600e5480893e0124c80492e0124b406872cfc1c006c6e02b15806b6a00ed4803a5e02a9680aa5600e94806a3d2e44c40c92d0124a40c9250124841683d01b1b80ac560129a806a6600e97803a520228f804a3201a5b80395e0125680a95600e5480893e0124c80492e0124b40482d0660940c819 16 65535 6 63 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x7a0ce735a4aaff2da9598f2fdd1ab42be647428b0d140a0493e8877189d49245248041202770013 0x1f1b803c56026da803b5201e9b803a5602a8f4df1310164b4049290164940492100f16c03c5700f14c03b4602696c07a5300e92c03a4301e57c0a95b02a55c0795300e53c0394b00e51c0394304e4bc1392301e17c0384703e0bc0f82303e07c0f81b03e05c0f81300f5bc03d6e00f1ac03c6a00f19c0ac6600f18c03c5700f15407b6e01ed7803b460269ac07a6302a96c0aa5902a94f7325100e92edf24900e90c03a4101e5bc0a96b02a59c0796302a57c0595d02a56c0495902a55c0595502a54c0495100e53c0394b00e51c039433d44bcdd12302a14b7205000f5ac03d6700f58c07c6f02719c03c5f00f15c07b6200ed680eb4a00e98c03a6200e96c03a5a02692c0aa4a02691c09a4601e8f40796f0225ac0996701e58c0395f00e56c0395700e54c0894b03a51c0992f0164b40892b0124a4099270164940892301248409b6a00ed4807a6e0129a804a6601e98803a5e00e96803a5600e9480ca4a03291805a3d0165b80796200e56803956022528059460164f40592d00f5bc03d6e0135ac04d6a00f59c03d6600f58c03d6200f1ac03c6700f18c03c5f00f17403c5b00f16403c5700f15403c5300f14407b6f02ad9c05b5f032d7405b57016d5403b4f00ed1c09a6b01e98c05a5b01696405a53dbc94403a4b00e90c0ca3b0165bc0596e0125ac0396701258c0796201657c0595e0165740394f00e52c0394a00e51c0394600e50c0493b0324e8059370164d80592f01248c03d6f00f5b803d6d00f1ac03c6a00f1a403c67db119803c6300f18403c57db115803c5501edbc0ab6701ed7f3b35d02ad5f7135500ed3c03b470269ac07a6302696f7025901e94ec025100e92ede24900e90c03a41aa48ec0796f02a5ac0a96701e58c0795f7ec5740a95b0125640a957db8554079530125440394f00e52c0394700e50d8013b5dc4dcf412f37048c03d6f00f5b803d6d00f17c03c5e00f17406b6f01ad9c06b5f01ad5c07b4f01ed3407b4702ad1406a6b01a9a406a6302698406a5b01a94c07a4b01e90c09a3b01a5bc0696b01a59c0696301a57c0695b01a55c0695301e53c0794b01e51c079430364ec0d9370264bc0992301a18803d6f00f5b403c6f00f1b403c5f00f16c03c5301ad9806b5600ed180da6b0369a40da63a9098406a5b03694c03a4b00e90ea82390365bc0596d0365ac0496903659c0596503658c0496103657c0695b01a55c0d95300e53c0394b00e51c039435fc4e4f312f36c48c03e7e00f9f406d7e00f5f409d7c01b5b803d6900f58803d610371f406c7500f1740dc5501ade806b7801ada803b5a00e9a803a5a0369280da4601a8f76317d01a5e4069750225c4da13102e4b40492902e4940492101a1cb5c070c9d592a5354036932a524801b1a803c5aa94d3806a6a01653404949016514049415cc4d76224c0128f0089380164d006b400128f0d91400164b00892006a0c003d6f0275b803d6b00f58c03d620271bc06c6700f17c03c5d00f15f2645501ada803b5a00e9ac03a6a00e96c03a5ada492ea424ada091f6724601a8f40996f01a5ac0696702258c0395f00e56c0395700e54c0894b5c851cd8131d984bc0592d0224ac04929d9449c0592502248c04921d88de004a7835c4c004928016493623700129c004a6c01a99003a5c0269501387005e0a004e7e0139f404e7c00f5f803d7d00f5b404d6900f59403d6101b1f803c7d00f1b403c6900f19403c6101b17803c5900f14803c51036df406b7502edb40db6500ed340db4501a9e763271d849a40ba6101a5e80497901a5e0069760165d4059740125c40696601a5940695a01a5580394a00e5180b92e3584880687204e1c003c5d03315404a6e01a9a806a6601298803a5e00e96803a5600e9480ca4a03291805a3d00e568039560164f40592d04e0a80f828 15 32767 6 63 11 2047 22 4194303
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_27 (Nat.sub p 864)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xdc928ee41436e6abb7259dbd28edc554018bfacc5ed65b6eb298f65497b2a47d95236ca4bf6524faca61d8538ec4dc3614d3ac96fd7d34eb25b7592c7ada61d6cb0eb218b590c000c57d5930eac183528aba9259d4d28ea4554016bf9ec6dcf5af67a98f494b7a4a57d252b6924bf4924f9ea61d1538e8cdc3454d39e96fd0d34e7a5b73d2c79fa61cfcb0e7a18b3d0c000b57c5ab767492716ad596a61cc097e604af3506198127cc4aa6625133103198123cb53065a5b32d0c18b566ca524652513290918b562c9d24e4a987250c18b466c8d24e42987210c18b366c592de2c9471d4b38b15dc58ade2f1b3176d98ba61c5d2ce2c55c0168f89256c4923624494014b78797dc3c385c359f0c2fb86070b8633dc315f078db83c55c1cb6dc295eff6bf7fb5dbfdabe04d3aff68b7f95fbfcabdc295af7ad57bd66bde335f3162f96a97ba66bdcaedc291eeb8b775c5abcdb65d715ef08bd7835ebae2b5dcd26eb6ad7594fbaca3dc291ae147b71b6ab8dad5cc962e34cd72248b8d2b5c249ee124a00a53b7e2ad575baab8df6c57cb6d325b09c6d94ab6c270aae33da519ad38d969b60b4d305a455eab8ab55b6ab3daad569bacd49955a6bb2c145569aaab4cd61d65b1e2ed86992c4ac962464b0d2b55698ec148d55a62af73f57c992bd6e555a4baad2355b9faadacb56c7aab5bd56c992ad6e556b5aace3255a95aaeadd57455ab9b155cd2aad4995592faac9280292e6badf5247ca9d2a5489c6a548b522709aeb3d451566b8dd4e466a763653ad829d4c14e1579ae2b4d6daa998ab35a6ea5d264d69ae9505135a6a9ad3351b59a918a946a66a3a2d51d15a8d4a935a63a2d2b4d698a87afd44254a1db94d696e7e4df41a64a0d2a4fc98e804a94024c9f897cfc49e6b4b535a569b6bf4db59a6d8f536b7a9dd2a4dadca6d6d539c549cd2c4da99a6e8dd374569b9b14dcd6a6d4993592f9ac928028ee69af91fc678fe2accd5f23f6cf1fb5598d30cc1592608c9303648fda3cbd15e3f4b328c6596e324a3156598ab28b6894534cab1565548d28a6894a344a49a25148d1fa4b902b2c9d192408ad26456901b44809a6488ad2425690134488da2444d1222649012d4835a2414d1202568fd1d80257e394dd1c9668e4ab47251a390300095b88236c40db6204c717a5b8bd2bc5e95a2f49717a478bd23440986204a71457c8ad324509c6294ab1427088125c451f2254a91127188d22c449c2204771015e004abc3c1c206acf0e07081a33c0d15e192d903266818b7422d7e116bb0a46c845abc24d3a1168b0315681e2dc0f16a0d6d903c5782a2f414d7a078ad0434981dab40c518012a6fec6f80ebe3fb19dfd4cd003557f4b73fa599fd28c0094b60ab73f492582ad6fc24960ab53e6db1f34c2f9a607cc30305599f1492c15637bda2b05589826def62497a2b83d29b1e94a8f4271609b3bccdb9826baf2239789b03c4985e06ccf025b609a2bbc9b9824d6e446d7222ab909b9c84daebb5575da2b909b1c84cae4255745aeba2d35d12bce425472e36397181cb8a8e634072daa390919c92a8e412660931b7d9e9bece4e23546f9b93855e1be4fcdfa6c6fd2237c9c9824a6cd46f6e5b83729f1b94e0cd4676d9b036c981b48ccda35a66a2ab5d155ae6aad83546b9a335c4d99a6c4d637066937b52df1a9498cd26b696be34b1f1a56c0cd26768d36340dd1a04a8d024c66931b3d5919a496cd24766db3334919824a2c3c7e61e2a3291b9948a8ca24561db03235a1914a0c3a7e635b031a9b18d4a8c3a7262d2a30e985888dcc424561d303048ed852bcc116a60cb0b045980128ebcd6f5fe3e2f359d794ccbe4555e4b72f2599792ac0093b3deb7aec8e5728e0b9a5c5cd222e49c4f7ace7bc6e5bd1c9ef1ad6d4727bc6a5a2362d0985684c0b40603de332cc8e4f78c6b23563de312c55b8f78b4b02513de2b2bc8e55c6c0ae26156a332b496cf76acac25e3dd35a7b5a9546c0aa26c4f6b327b1994e8c0a745453da029cd513d4cc9ea5e4f52ea91159486b4a43564f52e27a9553d48aa045a5022b280d69406aca014e4f52227c5113d24c7ba634cf3f267191398d099a7e4d92e26c911334e49a2644cd289ee96d29af494d724bda2252dc92d8f094a7e4a932254971294e47ba433f2b7a48dc1244f8922703f2b3a42d81214c08fc6647dad1f9159198ac8e344465ab232d151926c7e362452b7229151146dc8a3623f1ad224dc0fc4de87b7c43d261f89ad0baf885c7c42db01f899d094d8833744193220c930fc4c6825643f12da055b8fc4b4803583f12b9fb198fd8bc7e2563dd209f4538f72d47c1613dcb30024dcf58ca70d6f3ce3e9c359cf1aca70c6f3bebe9c319ce9cf4763703a73b1d35d8e98ec70c57385351c2988e14b470a4a384b71c2558e128c0092f379b01bc5b0dd8ca0156f32a3e994dc8d946c6537035d381949f8ca4f86517e349b29a4188ca2f866b70334be19c980cd0286507232c0a1941c002ace63b7031cbe18d594028de59d7d2cdb91848d8b36e0602702cd3f1669f0b32fc5dc652ec311665f0b66e05b17c2dd3016c050b30e45a0142cc3800519cb12a850e7a2b9b815c5f0a1cec55b702acbe1435d8a86e05417c2863b14b1b0a56d850a6628a36144db0a12cc0145726a2a934d549bac84dc6426db2134d1c024dc4656b25d2411958c8c6de49d7024d38118d9c916dc4635d239b011c9808d6cc463450092b0fb5bc888e0442701f6b38fb1ac854703ec6320eb70fb1687d8ac3fb601fd300fd1987d6ac012461e6b70f2db4790c4334651d9b68ec188668aa3956e1ca368e4188666ca37c6d1bc310ccd546d4c033d7419eb20cf1d0678c833b7419db20ccd1c022dc0116618e3207d5bc61cf81f56b17a3e0bcdf03eace2e46c1673a0b2d10594901f56314a2c8a5144526da29262148b70a41883e8cc284640f9b789b5f04dae01f3670f9af891598486dc2404a0f9ae88d1b03e6ae1fd6a10d3007f598416c01fb660fda707cd14022ac1e36404ab78731f0398e0095670ddb20251bc35af80946b0cabe064df0128ce1836c0b6ba05ad902d4700946304a2d8535b8290740945a09db602515c238cc11c5e08daf0251581a8da0d359069a8834d281a68c0d262068b7034188126cc09d6a05d30027598156c009c6604da4824d580228c0835500e2f81cdb4038ae0645500daf8151b4036ae0256a01d30009598048cc0236600da3804060012460003f 10 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 884 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 884 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 884 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 884 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 884 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_27
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941264000 * 2 ^ 32 + 3936922240) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264000 * 2 ^ 32 + 3936922240)) (12 - 1) := by
  rw [show canon fullMask (3941264000 * 2 ^ 32 + 3936922240) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_87897

theorem PEqualNP.Outside.L_meta_87897 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264000 * 2 ^ 32 + 3936922240) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264000 * 2 ^ 32 + 3936922240) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87897.table2_from_lowerBin (3941264000 * 2 ^ 32 + 3936922240) 12 PEqualNP.Outside.L_meta_87897.root_lb PEqualNP.Outside.L_meta_87897.wg 17 rfl PEqualNP.Outside.L_meta_87897.wfits PEqualNP.Outside.L_meta_87897.weval
