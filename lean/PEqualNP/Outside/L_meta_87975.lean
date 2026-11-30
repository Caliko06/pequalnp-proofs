import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87975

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

def m_0 : Nat := 0x2222222200000000
def s_0 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_0 : Nat := 0x2022200000000
def ep_0 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2222222200000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x4444444400000000
def s_1 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_1 : Nat := 0x4044400000000
def ep_1 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4444444400000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f000000000
def s_2 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_2 : Nat := 0x10007000000000
def ep_2 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_2 : ep_2 = edgePack 0xf000f000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xaaaa
def s_4 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_4 : Nat := 0x22a
def ep_4 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaaaa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaaaa00000000
def s_5 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_5 : Nat := 0x22a00000000
def ep_5 : Nat := 0x2800000000000002080000000000000220000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc
def s_6 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_6 : Nat := 0x44c
def ep_6 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_6 : ep_6 = edgePack 0xcccc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xcccc00000000
def s_7 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_7 : Nat := 0x44c00000000
def ep_7 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_7 : ep_7 = edgePack 0xcccc00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f0
def s_8 : List Nat := [0x5050, 0x3030, 0xf0]
def g_8 : Nat := 0x1070
def ep_8 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_8 : ep_8 = edgePack 0xf0f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xf0f000000000
def s_9 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_9 : Nat := 0x107000000000
def ep_9 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_9 : ep_9 = edgePack 0xf0f000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xff00
def s_10 : List Nat := [0x5500, 0x3300, 0xf00]
def g_10 : Nat := 0x1700
def ep_10 : Nat := 0x60000000000000012000000000000001400
theorem epk_10 : ep_10 = edgePack 0xff00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xff0000000000
def s_11 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_11 : Nat := 0x170000000000
def ep_11 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_11 : ep_11 = edgePack 0xff0000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x2222222222222222
def s_12 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_12 : Nat := 0x2022200220222
def ep_12 : Nat := 0x20000000000220000002000002002000220020000202000000020000000000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x2222222222222222 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x4444444444444444
def s_13 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_13 : Nat := 0x4044404040444
def ep_13 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x4444444444444444 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_14 : Nat := 0x10007000300070
def ep_14 : Nat := 0x20000000000060000000400000000000000000000000000000000000100020003000200010004000000040
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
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
def g_15 : Nat := 0x100070005000700
def ep_15 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0x2a022a
def ep_16 : Nat := 0x20000000000002a0028000000000008020800000000002002200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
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
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaa00000000
def s_18 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_18 : Nat := 0xa022a00000000
def ep_18 : Nat := 0x22000000000000a002800000000000a02080000000000000220000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaa00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccc
def s_19 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_19 : Nat := 0x40c044c
def ep_19 : Nat := 0x40000000000008004800000000040c040800000000000000000000000004000440
theorem epk_19 : ep_19 = edgePack 0xcccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x3333333300000000
def s_20 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_20 : Nat := 0x1113133300000000
def ep_20 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_20 : ep_20 = edgePack 0x3333333300000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_20 : ∀ b ∈ bds_20, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc00000000
def s_21 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_21 : Nat := 0xc044c00000000
def ep_21 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_21 : ep_21 = edgePack 0xcccccccc00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0
def s_22 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_22 : Nat := 0x10301070
def ep_22 : Nat := 0x400000000000200060000000000000000000000000103010200000000010001040
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f00000000
def s_23 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_23 : Nat := 0x10f070f00000000
def ep_23 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f000000000
def s_24 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_24 : Nat := 0x1010107000000000
def ep_24 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00
def s_25 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_25 : Nat := 0x15001700
def ep_25 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_25 : ep_25 = edgePack 0xff00ff00 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00000000
def s_26 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_26 : Nat := 0x1f007f00000000
def ep_26 : Nat := 0x60000000000000000000000000000e00080000000000100020000000000010004000000000
theorem epk_26 : ep_26 = edgePack 0xff00ff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff0000000000
def s_27 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_27 : Nat := 0x1100170000000000
def ep_27 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_27 : ep_27 = edgePack 0xff00ff0000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff
def s_28 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_28 : Nat := 0x177f
def ep_28 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_28 : ep_28 = edgePack 0xffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_10, s_10, 4, g_10)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_6
  · exact lb_8
  · exact lb_10
theorem sub_28 : ∀ b ∈ bds_28, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 43 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 43 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff00000000
def s_29 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_29 : Nat := 0x177f00000000
def ep_29 : Nat := 0x6800000000000006080000000000001220000000000000144000000000
theorem epk_29 : ep_29 = edgePack 0xffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_7
  · exact lb_9
  · exact lb_11
theorem sub_29 : ∀ b ∈ bds_29, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 43 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 43 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 43 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x5555555555555555
def s_30 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_30 : Nat := 0x1115155515151555
def ep_30 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_30 : ep_30 = edgePack 0x5555555555555555 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_30 : ∀ b ∈ bds_30, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xaaaaaaaaaaaaaaaa
def s_31 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_31 : Nat := 0xa022a002a022a
def ep_31 : Nat := 0x2000000000022000000200000a0028002a0028000a02080008020800000220002002200000000000000000
theorem epk_31 : ep_31 = edgePack 0xaaaaaaaaaaaaaaaa g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4), (m_18, s_18, 5, g_18)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_16
  · exact lb_4
  · exact lb_18
theorem sub_31 : ∀ b ∈ bds_31, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x38381834182c38200c586450294c5140184c3840325c0a5421282924382818240b4f0b4b0b470b430a4f0a4b0a470a43823f723b42371233094f094e094b094709430942293f293b29372933292f292b29272923084f084e084b084708430842183f183b383a183718361833182f182e182b182718233822181f181b281a181718161813001f 13 8191 6 63 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 9 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 9 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 9 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 9 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0x3333333333333333
def s_32 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_32 : Nat := 0x1113133311331333
def ep_32 : Nat := 0x20000000000220000002000002002000220020000202000000020000000000000000001110100011001000
theorem epk_32 : ep_32 = edgePack 0x3333333333333333 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_32 : ∀ b ∈ bds_32, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xcccccccccccccccc
def s_33 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_33 : Nat := 0xc044c040c044c
def ep_33 : Nat := 0x40000000000044000000040000c004800080048000c0408040c040800000000000000000000044004000440
theorem epk_33 : ep_33 = edgePack 0xcccccccccccccccc g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_6, s_6, 4, g_6), (m_21, s_21, 5, g_21)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_19
  · exact lb_6
  · exact lb_21
theorem sub_33 : ∀ b ∈ bds_33, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x183c3830382818240c586450294c5140184c3840325c0a5421282924382818240b4f0b4b0b470b430a4f0a4b0a470a43823f723b42371233094f094e094b094709430942293f293b29372933292f292b29272923084f084e084b084708430842183f183e183b183718333832182f182b382a182718261823181f181b281a181718161813001f 13 8191 6 63 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 9 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 9 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f0f0f0f0f0f0f
def s_34 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_34 : Nat := 0x10f070f050f070f
def ep_34 : Nat := 0x40000000000060000000200000e0008000a0008000000000000000001000200000002000100040005000400
theorem epk_34 : ep_34 = edgePack 0xf0f0f0f0f0f0f0f g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xf0f0f0f0f0f0f0f0
def s_35 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_35 : Nat := 0x1010107010301070
def ep_35 : Nat := 0x20000000000060000000400000006000200060000000000000000010101020103010201010104010001040
theorem epk_35 : ep_35 = edgePack 0xf0f0f0f0f0f0f0f0 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_22, s_22, 5, g_22), (m_8, s_8, 4, g_8), (m_24, s_24, 5, g_24)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_22
  · exact lb_8
  · exact lb_24
theorem sub_35 : ∀ b ∈ bds_35, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x71206220c3c38601971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189671286238c46188630fc61f0c3b186e30cce19042f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_35 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 9 bds_35 (dagTraceF m_35 s_35 6 f_35) (cur_35 0) s_35 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 9 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff00ff00ff
def s_36 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_36 : Nat := 0x1f007f003f007f
def ep_36 : Nat := 0x20000000000060000000400000000000000000000e0008000c000800100020003000200010004000000040
theorem epk_36 : ep_36 = edgePack 0xff00ff00ff00ff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 5 f_36) (cur_36 0) s_36 5 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 5 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xff00ff00ff00ff00
def s_37 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_37 : Nat := 0x1100170015001700
def ep_37 : Nat := 0x400000000000600000002000000000000000000000006000400060011001200100012001100140015001400
theorem epk_37 : ep_37 = edgePack 0xff00ff00ff00ff00 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_25, s_25, 5, g_25), (m_10, s_10, 4, g_10), (m_27, s_27, 5, g_27)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_25
  · exact lb_10
  · exact lb_27
theorem sub_37 : ∀ b ∈ bds_37, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x3130e201c3818681971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189c312c6238c43388430fc61d9c3a186e30d8619842f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_37 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 9 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 9 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 9 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 9 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff0000ffff
def s_38 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_38 : Nat := 0x177f0000177f
def ep_38 : Nat := 0x6800000068000006080000060800001220000012200000144000001440
theorem epk_38 : ep_38 = edgePack 0xffff0000ffff g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_38 : ∀ b ∈ bds_38, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x2 0xfef 2 3 2 3 5 31 6 63
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 6 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffff0000ffff0000
def s_39 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_39 : Nat := 0x111f0000153f0000
def ep_39 : Nat := 0x42000000000000000000000000e0000002a0000000e0000040c000011100000103000001110000015000000
theorem epk_39 : ep_39 = edgePack 0xffff0000ffff0000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_39_3 (Nat.sub p 96)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 105 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 105 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 105 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := nj_39_3
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xffffffff
def s_40 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_40 : Nat := 0x153f177f
def ep_40 : Nat := 0x24000000000002a006800000000040c060800000000103012200000000015001440
theorem epk_40 : ep_40 = edgePack 0xffffffff g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_40 : ∀ b ∈ bds_40, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 7 f_40) (cur_40 0) s_40 7 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 7 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xffffffff00000000
def s_41 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_41 : Nat := 0x111f177f00000000
def ep_41 : Nat := 0x66000000000000e006800000000000e06080000000011101220000000001110144000000000
theorem epk_41 : ep_41 = edgePack 0xffffffff00000000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 7, g_29)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_29
theorem sub_41 : ∀ b ∈ bds_41, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 7 f_41) (cur_41 0) s_41 7 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 7 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0x6666666666666666
def s_42 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_42 : Nat := 0x6066604260666
def ep_42 : Nat := 0x420000000000660000002400006006000220060000606000404060000000000000000000000000000000000
theorem epk_42 : ep_42 = edgePack 0x6666666666666666 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_0
  · exact lb_13
  · exact lb_1
theorem sub_42 : ∀ b ∈ bds_42, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf457a03c83e01f007413a01cc1e60710b881c40e00f00350da80d20e807401904c806307181842c206103003800b432fac0dc001 0x2a483e5040089c00c4d0741f02a0c80d054050260020f0010741d0a80b04406cae003170008a80d02c0602e02c1301304809844054aa003170008a80a03c0481a0220b00f0b80404c034aa003170008a80602c0282a010110050680284c01cae003170008a80304c010220060b001e9e0074b003a3803d0c01c9e0064b0032380390c4b47e2523b1151b8808cc01a9e0054b0fca480151c01a861f1410ec9f8724ec3226e181330b4978564ac2424e111230062784013400896004470782280310c1c07e0c83b05c1b8200cc0e05e0582b0241380408c0083e0041e0020e803d3c00e9600747007a180393c00c960064700721d168fe824772ea378b91980353e2129a0054b002a3c2851401a870513f7d49dbd44ddb8266d392f63095aee49d352460044f00225a161240088e00443384209ac0fc00876638370021996a0bc008564e8270021192007c008363a01a1300b802058008260001f 13 8191 6 63 10 1023 21 2097151
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2ab1ac2749c26198251942508ca30759d0705b16c1745c16158151541504c930358d0304b106801 0xf493b1242b08ea6236024b8092d020b8082d02069f016d40d01b5c02d53d150f00d3a258d85236240d41300c5807143824cdc9034158cc13312509c0901a5c02952f158b8092c250a050283409c0f00b5806d42a348a4d026150940f23258020b2114902504084602115b03a600d8f02e1c088081e02074082c 10 1023 4 15 11 2047 18 262143
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc06507281940ca065031858c0b255902a0b5009e2cf0250b2808a2c20cb585802c01600b005802c01018800400200100050c00a 0x2f01a5a340b20797493ae1215b23ab046c024b80496d702e0105a02068f80b01b5c016a806542a89c3c034018b00714004ac531406609806970052a00958a2250b809005ac01b50032a13c4c1281e0185c010a8020b0052f00a5a014b202960052b00a52054a20694399277224ade48db890b691f6c23ad246da08c814ae809550125c024b4042f0085a010b37c160042b00852010a358142a0270084aa408c0210a801f0083a9c06c020ca68170082d9a03c02068040c808180102402044062c01c509229920502382646040034b8029522094431248405104091d125342465e47c8c8c804970092d0305c020b4040d21016 13 8191 6 63 11 2047 19 524287
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc836403087801be0df02f81781b0352193d69034412201082705341170ca845402808f146843401a00d005842c01408a0050000a 0x822440195c009548113c7f1341a0140195c00954030147a12078134781247a2340195c009547914c771440c01400949029410284d008450081e0081d00b4f00b4b00b4700b4300a4f00a4b00a4700a438f23f8e23b8a237862330094f0294d0094b0094700945009438513f8413b831377e1337d12f7c12b7b127761230084f0084b008490084700843008410083f0083b00837008330082f0082b008270082300817750160081501b5c00b545d05067058550146604800c5801c507124c70240640585c0505301401a5c00a54620585b050510145a04000b5801b506b3486a34058050610584f014662406504c630246724a642466223e612320092e0092d6002e0082d0081a21016 13 8191 6 63 11 2047 20 1048575
def cc_42_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41bf8df80f037803c01e00dc56e0340da00d006802f1493a48024012009004801830c006003000c306001860810208100080001 0xb580195c0093c00b5e00b5a00b5900b5800b5600b5202b5101b50b434eb334aaf346ae34200a3e00a3d0295d00955ad13d9513969135ac1310085e008590085200851a10500084a9f0469e03e0083d9e02e0082900822008210081a4e0160195c00954550140195c009549913c98134530140195c00954510140195c009549314c921444f01402a5d00a550095e0295d0195c0095a009560095500954009529c14e9b14a9a146971429613e9513a94136911320092e0092d00859008510082a008294d026008214d016008157501400c5801c508d14c8c1408b04c0084001a5c00a54891288812400828870240195c0095411014821308012480134 13 8191 6 63 11 2047 20 1048575
def cc_42_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc05d06e816c2b605b02c8538b961a88d2869404a025012808053c11914a88540280940090448024010088004001c1032c180003 0xbe024a6034b9014a6124b9024bd24abc24600a3e00a3d6212dbb125ba02600825a50240081ab801600b540195cb013400a5e02a5d01a5c00a5a00a5600a5500a5400a52c624ec524ac4246c124200a3e00a3d0295d009556d12dc0129bf125911210085a00859b70580085600851b604e008420083a008399e036008319e026008250081a5001601b5c00b54aa05000c5801c50b214cb1140b004ca9050a002400a5801a50a805000820250140195c00954008184f014ab034a402ca3014a402da6025a413ca303caa34ea934200a3e00a3da813d58135a703e0083da503c0081aa201601c5000a58a0240 13 8191 6 63 11 2047 20 1048575
def cc_42_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c121c5870214285021408309e0b558d54053093854a112804809200480118246011804408e4b360c4e313004030e083800e002450510005 0x195c00954008185501401c5c00c54db050008483c014ce044d9014ce134d903400b4e00b4daa23ddc2355d13ddb135da03600835cd0340081ad801600b5e02b5d01b5c00b5a00b5600b5500b5400b5200b4e00b4db423de0239df235c12310295d009557313dde139dd135971310085e008590085200851d70500084a00849c804600841c803600835b602e008220081a54016d1058a002400b5801b50d005800830330140195c009540081853014cc03ccb014cc03dce035cc14ccb04c00b4e00b4dbd249d1241d014d64145cf04e0084dcd04c0081aca01601c5000a5400a4c00c5e00c5a00c5900c5800c5600c5202c5101c5000b4e00b4dd524dc5249af245d42410295d00955d314d9b1496f145d21410085a00859c90580085600851c804e0084dc803e0083900832008310082a9f0260081a5201601a5c00a54bd058bc058b004c01a5c00a54c3128c2124a00240195c00954008185101401b5c00b54bb058008382e014 14 16383 6 63 11 2047 20 1048575
def cc_42_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83690f481a40ca26407105880c20e103081687b20d70ab815c0a42cf0e7813c09e04f0248d201900460a28310162982bc100002 0x8123880a340053880134004387f8342e94c0054073824005287e124004287d824328447c95c00550730247ba4c7b244005287a92472834004287a0243182c00538791340052878124720340042877824005482c144718247625c75a540052875124004287482400430731340041800418004387394e729427213a719360052e0052d6c04e004420043a510360042a004290f826004210041a00419004180f816004118534f8434b81b477f3437ea4f7d24b7c24779a4378a3f7723b76a37742330054f6b94e0054b0054700543005420053f0053b0053a0053750936005330052f0052b0052a005272b126005230044f0044b00447004430043f0043b00437004330042f0042b0042a0042771026004230041f0041e0041d6e0505804c 13 8191 6 63 10 1023 20 1048575
def cc_42_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40641b087840c205d12e03682b405906c81640a43d1068033c19e04d09d262ef12108043041800c006003000060000000000000 0x90a4c90244005288f924004288f0243113c0053087824005288d924004288d0242c8348c14c00540870248b25c8aa54005288a12486834004288982400418004480042087144004188894a881468793e869320052e0052d0044a650465c03e004320042a0042910826004210041a0041900418108160041199b4f9934b96b47943439324f91a4b912478ea438e23f8ca3b8ba37892330054f0054b0054a0054764946005430053f5b93e0053b0053700533005320052f0052b0052a005272f926005230044f0044b00447004430043f0043b00437004330042f0042b0042a0042786026004230041f0041e0041d5514c005405f02c005388493483a5c832508295c005508205c00450 13 8191 6 63 10 1023 20 1048575
def cc_42_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60530270b2849404a025012808831ca0d826422e11700b805c02e01118880440220110058c28110108004000c50018000000000 0xa005c9f8549f04c9e8440041c0055800d508a058750509d14d9c9459c0499b8410041a00416baa5db9a55b8a4eb7a42a3a3da223ab6a36b523500d5eb495d00d5c0055a00556b41550055400d52b394eb214db094caf14aad946ac145a7944a5142a493ea393da312ea212d89059740513b02a010264881da081a00419004189e0169d8159b014004115583c005489a1445e93c0053098a5c982509795c005509705c004509623895a34005389513400438948342f03c00548939440052892924888340042892024005583215488024 13 8191 6 63 10 1023 20 1048575
def cc_42_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1700bc6c3b02c095e328c2308c221882208094c501405014035cd0340b21d070148501400500000 0x75c006a960510010c57c14aa2495d502aa9e57130ad2b9595529ca65213ca2a59420627a0a545240282954492a2a61e018aba9b56516aa9f54d32a425b454aaa493541258a892eb104ee0d0101600eb800d529ca65353ca625800862960a521440066801d7001aa002182882945510019200b5c006a94353284a213c14 10 1023 4 15 9 511 19 524287
def cc_42_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81a80a80a42a21a019a35fe5c14e74e04454404023e13833803423213202a42051651601601600c50c00c0006000000 0xbf93cbea40be1340053c0053c00f5c007548c05800f5e0075a0075600f52c5b4ec534ac3b46c2b42c224ac1246bca3ea323dc095dc0155bf14abd946bd13ea493dbd12ebc929b6922b51218b85976851bc03d0043934835004313d81a0481604014b6234bb154b194cab94403824004189d014ba15cb114cab144004189c814aa944b9134aa134b8234ae144ae924a9144b713ca8934b625ca8144b593c3d02800554b314cad14401418a001400d5cb294cac944004189f814b315cb2954b0144a18189f014b194db11458b049760413c81a03016 12 4095 5 31 10 1023 20 1048575
def cc_42_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60d30270b3809c049164810c6801c002000f437223901c80e4072033187c83c01e00f0078028514004182001000410104002000 0xa609c006570012a95d12c0040c674050032b800954c189a002063340280195c004aa538532c0288008182780a00a570012a851014ca82e650150010380095800ca846c161e00a19114dc80a2e3c1271c0820081a0040b6989774a4aba424ad19236888fb4247b79235a211900657b402ba0195c004ad00255b3e2aa0095400ca967853b382959b146cc8a16604daf226b9712ea2096c64165dc0a27c02a058132540772c034008190040c64c05b2402b8d01400408803160038a18914cc4026002100034b800a54c191a5f44900105186024c19205f04d2d82400a014 13 8191 6 63 11 2047 21 2097151
def cc_42_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe627303981cc0e606d1a2d1101880420a0830408203c15e00dc56c0b601b00d02680320978645e1c18a104822010e08604186003 0x2560032a11f0587a8286f45377828bbb049dd0208020680102de825df312af749378e495e4246f0922ea48fade4640195ef00ae806570012b400956ef8aa802550032a5de14eee8a6f704fbb227bd613ccc89d7544dba426bca134a50997244bb8e25b1d059798289f80a82004c9701de200d00206401031bf016df00aee4050010234d234db0a06b04f29a47000c5800e28624533640980084000d2e002952fa24800828d801203c0535848989134d509a5fc490014b001a50790286dcd2b6a68c01a5e0052d002958034a5b424ed99256c491b5e4859723ea391eeb85775a2abab14ed48a16884eb422737a136a3898de849b3024b1c059788289b40b401053a8025004109f40681c02d741540040c644052ec2b80d0240040c640052982497214cb70925ac4d0012a802818ca80a0065700103194014 13 8191 6 63 11 2047 21 2097151
def cc_42_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0362d8360d8315c4310ada83a028085e107c9f07c1f0749c1430c4300a2280a0154501405014005 0x689cf4d3b6ae76954c1a69c6063820a7614deba8b21125ee20a041a0a02d5d4c354965c120ea2b9d35539ea65353ce4259c5063800a7353409829cd511000c55134e8a9bd05179e9ef213ae726dcc4d7549772d2290092f6104fe0d0481600eb800d50010c15414e426800c9005ae00354e3279c54d0a60a70c5ce10a9c10f3801a0021c 10 1023 4 15 9 511 19 524287
def cc_42_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03c87d44ea07503a81d40de34b925812c08a34502185081820c005f82f033cf1e00c8a60122391007843811c00a1028a005 0x7f8171fd05400207000958006541250583f0141fa14d7e4515f80497dc1040081a00205a0925d8209560724e818935ec24571c909a423a5f88d80195e8145740195c002568009568105540095400654a031467b05160213e6704ea011365784ca0012e71c4b5230593e81448402a0640989b01d7fc06800819002061fc0167ec055f601400204401a5c002951602445f4490008287cc091603405f04901801478c4c000a4c00253001c5c003150f905000717800c5a00315801c527b0d39c934d7d0935b324961c915f22417c48f5f02357bc575ee1557b4539de14d7b44f9ec1397904c9e113168c4a97b126488164f80517ac134008491bc1140084120c068170167a4551d813c7444d0008186f40501601478c911e715c75c4f1d0134054090008186f0051e514c738491cd12478c951e214c7304d082028002551db13c7504d00281870c0500195c7684f1d3134002061c2014 13 8191 6 63 11 2047 22 4194303
def cc_42_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607b03d81ec0ea37503a81d40ea06f1a2570c1860410a003000762bb01d02dc332f15109064412008d0c506280120890018c003 0xc588791421d14c8705021b04c0021021925c0029521812885c4900082885809000b4f002d2c00b47002d0c00a4f00292c00a4700290e2023f87c8ee1a2378548cc0094f0025380194d8304fe0813b7b84dde61336b44bda512b60049d7312300213c0084b0021240084700210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b0020680081707805800813538d12121406b04b14e24c00316001c506245320f04c0021001d014002d6001b5049c16001b5e002d6800b56006d4a0034e774d361324d8449158b23d8408e60e2356bc8c60d15d8305560714a818525ed146774505ed13680c4d5ab12e5c4489260593f41447303d0020e60b0350020c48501a070059e715406c090008187e8051e915c002061f90147944d1e2144002550028187f80500195c002061fd0145304a00195c0025514d13c60c4d00081814c0500295c00255055014 13 8191 6 63 11 2047 22 4194303
def cc_42_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607b03895c40e206c17601b00d806c0338b8c4c6063031817466f33701b80dc06e03701b80c466203101880c4056300ac000000 0x24423d90c8ea422369048d64014d8fc5152b0494041063e01a8f405802a5c0029523b1288e8490a00248e0572371540024b2360188d405000a580069412a058400142321498c45062304d8581163001d10c0565534d94cd2a5b346964d1401a5e96097401a5c00296800a5695c95400a5400694a5624e9549365423e94c8f62215d854555af12d9404aa4e1299244a2461269144963c124528485280593f8144c102d8e40a8008290020a2340268cc0962f0240020848601a10005a2b4580071422a14c8a45022804c00210001a5c898952251288904900082888c09001b4f006d2c01b47006d0c01a4f00692c01a4700690e2d23f8b08ee272378888cc00947002518009458344fe0913b7bc4dde81336b84bda612b60449d7512300613c0084b0021240184700210c0084100a0fc0083b00a0dc0083300a0bc0082b00a09c0082300a07c0081b00a0680281708005800813 13 8191 6 63 11 2047 22 4194303
def cc_42_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2b4a9a00c82640300958a9854c024092008824402200e8a7402a41500a805402a00f187803c010380200000000000000000000 0xc5800b1426014c97c500b004c00717800c5aa0516400c5800315801c52a0114401c509f8d3a5434d9fc93a5624d9fc8fa7e23996c8ca5923189c5761a1559ec53a7a14d9d45319c14961c516721429c05066b1408444f5f01356d44b5821254b41650305199813a6504d984130008492bc1165e0420021040084022806845016970932421249689324112400295252128920490028288e009001a5c9444a2471240020a237024002912441240028d243124948972512545f44923b0288d80922525c8609500195c002550890281080900081893c0524d14d9305152c0494081064b01a92805a4815c91c5524414c90c4f14c12c8e80623501400697000a54890572171540020a04302422006041014 13 8191 6 63 11 2047 22 4194303
def cc_42_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf47d0f4385c2300c0300c02a6a82a0956506719064190640fa3c0f03c0f029464180601800600000 0x29327d4589f11415d34c9a01326004000316001c508a85721d15412413000840234060470149e4d26783414c4125070419dc0fa760329d1162734506245326704c97c1022925c8709521224c6d88f00195c0025516014460c4d08c028118090008189c40526f14d9b85161213d54c4d5b612d72c495300494181066d01a9b005a6a4589a514000b4c9a01326704000717000c544bc16105050990d36633458a01361b0451240f662035 10 1023 4 15 11 2047 22 4194303
def cc_42_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20b85b80b237bc7817616a65e65e05455404e317c0c5025001 0x195c0025514e14c0020628f014002d6001b504d016001b5e002d6800b56006d4a8734e954d368a24aa249267f2469549067f236a208d62d15d8805561314d7c45158b13da384e68d1356644c533059428144b403d0020e68c0350020c48f01a12c05a5c23496891000c580071418914c574500b004c00210001a5c0029514c1285f4490008282800900195c0025514d13c0020628601400296001a504241428a34ea24d367e34594cd0801a5e00296800a5600694a882469f89168723e94c8f62c15d87c555b713d6104d5b312da144a68412557848532059420144c502d0020a6830250020848e01a12805801b5c9f4572741509a817000850002d727c15c9cc5426905c00a14000a4c 12 4095 5 31 11 2047 22 4194303
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_42_20 (Nat.sub p 640)) (cc_42_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_42_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_42_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_42_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_42_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_42_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_42_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_42_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_42_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_42_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_42_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_42_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_42_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_42_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_42_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_42_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_42_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0xa3c0a5184e68c26b460350051fd06d3a8369b41a46a0d1f50c0528325341925a0c128028ee5e8b32f4519791f4bc8e67c8b13e450978a74bc536766933b3419d81f4ec0ca5e29939c589ce284bc50a710292f1419b0a6cd85166c03536016978a04cf162678a13384c99c204bc13a5e09b3134d989a2cc40d65e0992f94c97ca04bc1080146f2e24c8bda34b49322f68b17a5d8bd2ac5e93a2f49b17a3e8bd1eca2972514a91792a93c0a45e4a64a29b251459280d49405a2f2512395c91caa45e49a2f24b1ea3d8f51d47a8da3d46b1e94d8f4a2c7a06a3d02d179248e8944744922f0551a95c8d4aa46a06235029178268bc12c60526302831801d8bc120028ce2247f1123b8a22c450532282811404c8891bc46952232511192488c124448cc0129b0aa3f8551dc371421b2990d94086c2642a8de164b90b1288589242c092154660094582d26c245020b48b05a3983c264168d60b2bb0595582c1a8024fdf64bafb2557d9273ec935f62bafb1557d8a33ec4f9f626cfb12e7d80d3fa171fd0a8fb0167d80abee535f728afb8497dc20bec05001276f5a4d7cc123d6905eb47af5a357acaebd6555eb27cf59397ac268024dde92a8dca5d79cae372955e5298dca467892a3c4531b948adc95d6e4aab72539b929adc93e768ae3b4551b927aeb94d75ca2b724f1b926ce995c74caa3724d5cb29ae594572c9eb964d9cd288e593572c913724d1b925ce41346e496b8a4f1c5268dc81a7002e380151c0078e00346e40b372055ba29add1456e824b74105b9028009336a1a536c501a868cd424e6a125364131a848cd80246a121350575a82aad62446a0a73544d1a8284d402500497b1a9758d4aac6a4a6352331a8f98d47ac695d634aab1a5399d028c694a634a33340518d284c69366349731a069940b8ca0546340b31a0558e29ac714563824b1c1058d0280092b5e1a72f0d2988298c404c5e1a330c09178684bc24a60d202f0919782babc1555fc9e2f05297c480be1345e0a32f04b978252bc03d00493aec551364baba15c4d92aae44d13649cb82344d9212dc4f13646cb5a5c5ac9e26c8d5362ba9b1554d8a72ca571652a89b14d588a6ac451536298af94457c0a26c5295c280ae1304d8a32b2571592a89b145540a6aa05155027caa124540992a049951298a81254d8a22965314b278a592c52c0a26c5093627ca41444d89ea6c4b9452889b12d508a6284511360349e85c4f42a27a1313d0889b0164d80aa6e5353728a9b8494dc20a6c050012469a144431a7a18d2d2e4b8972504b8ae25c1710c68e94a384a51a2524d1290688634349ca221893d242489202443125a1891d1e4988f2444789223c0910c4868623f468922340910c4768c14c4311ba26971134a88992444c122188cd0d294869464349f21c5110d26486026004249c4d3d092687134b4112e208941042b88205c389a39fe8e0ff4687f9343fc1a1c4d0ce249e7d9243ec121c492cf92b8712473d1261e8910f42487a024389219e44d0e247e779243bc121c48ece246e74a5c3a52a1d2490e90487123338ca71cc4d0e32847193a38c9b1c4098010826ba3935d1a9ae4e4d726a6c2353609a9b00d8d90686c01635c280020fcc849a64241320a6990504ca4826514d3282719c0d4ca0986594c32c26194058c80b06403e0041b96c938b64945b24630894184490b64845b1292d89297c090b84945c2462e092970098b90485c0162d82c16c1380105e4f34e279a5160530b02805804c279a313cd089e27a4f1312ac1a144d38a26845113d2881f14c094a20785193c28c1e1440589e0a0502402782313c0b80104e4894e244a5122518982784c134244a11224f89127448936248a6124510912640081f1d51f8ea8ec8b2984594022c260ea8dc872504392421c120ea8cc7527e3a93b1d49b8fe9107f278401341fc9a0ea4cc7525e3a92b1d4938ee8d0772983c1241dca20ea48c7502c0081a1352709a92870498382401352309a9084d47c26a3a1a9a40d4d004d46c26a32181250ca900650983024618c120c08f8604643002e1342c0bc0d05749c2ba4215d1d0b2d00590782ba3615c1709a140552702684e14ca009a118512502683e13c9809a0d84d03c008170091f8048ec46298231401182608c1000246e20928104920820a04104801233008a48045043c2a01e0340089f8749600227619a4c0cd2006a90035098199580cc260044dc314a0011330b8ac05c0900225e162500089584ad202568013b4009c1e04a540250780112708d2c00448c212920104d07ca08041141d0a80103f068ae0340b0020760c05c0081b82c130112a80883c04c220220d0110580103303c2e0040bc0c2a80602c008158141500204e0404400cae006130050980184400c1600408c0102c0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 656 bds_42 (dagTraceF m_42 s_42 7 f_42) (cur_42 0) s_42 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 128 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_4 : treeBlockF 128 160 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_5 : treeBlockF 160 192 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_6 : treeBlockF 192 224 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_7 : treeBlockF 224 256 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_8 : treeBlockF 256 288 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_9 : treeBlockF 288 320 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_10 : treeBlockF 320 352 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_11 : treeBlockF 352 384 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_12 : treeBlockF 384 416 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_13 : treeBlockF 416 448 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_14 : treeBlockF 448 480 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_15 : treeBlockF 480 512 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_16 : treeBlockF 512 544 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_17 : treeBlockF 544 576 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_18 : treeBlockF 576 608 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_19 : treeBlockF 608 640 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_20 : treeBlockF 640 656 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nj_42_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_3 (fun _ h1 h2 => treeBlockF_at nb_42_4 h1 h2)
theorem nj_42_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_4 (fun _ h1 h2 => treeBlockF_at nb_42_5 h1 h2)
theorem nj_42_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_5 (fun _ h1 h2 => treeBlockF_at nb_42_6 h1 h2)
theorem nj_42_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_6 (fun _ h1 h2 => treeBlockF_at nb_42_7 h1 h2)
theorem nj_42_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_7 (fun _ h1 h2 => treeBlockF_at nb_42_8 h1 h2)
theorem nj_42_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_8 (fun _ h1 h2 => treeBlockF_at nb_42_9 h1 h2)
theorem nj_42_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_9 (fun _ h1 h2 => treeBlockF_at nb_42_10 h1 h2)
theorem nj_42_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_10 (fun _ h1 h2 => treeBlockF_at nb_42_11 h1 h2)
theorem nj_42_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_11 (fun _ h1 h2 => treeBlockF_at nb_42_12 h1 h2)
theorem nj_42_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_12 (fun _ h1 h2 => treeBlockF_at nb_42_13 h1 h2)
theorem nj_42_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_13 (fun _ h1 h2 => treeBlockF_at nb_42_14 h1 h2)
theorem nj_42_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_14 (fun _ h1 h2 => treeBlockF_at nb_42_15 h1 h2)
theorem nj_42_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_15 (fun _ h1 h2 => treeBlockF_at nb_42_16 h1 h2)
theorem nj_42_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_16 (fun _ h1 h2 => treeBlockF_at nb_42_17 h1 h2)
theorem nj_42_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_17 (fun _ h1 h2 => treeBlockF_at nb_42_18 h1 h2)
theorem nj_42_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_18 (fun _ h1 h2 => treeBlockF_at nb_42_19 h1 h2)
theorem nj_42_20 : ∀ i, 0 ≤ i → i < 656 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_19 (fun _ h1 h2 => treeBlockF_at nb_42_20 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 656 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 656 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := nj_42_20
theorem lb_42 : LowerBin m_42 s_42 g_42 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xff00ff00ff00ff0
def s_43 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_43 : Nat := 0x110077005300770
def ep_43 : Nat := 0x420000000000660000002400000000000000000000000000000000001100220003002200110044005000440
theorem epk_43 : ep_43 = edgePack 0xff00ff00ff00ff0 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_15, s_15, 5, g_15), (m_3, s_3, 4, g_3)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_15
  · exact lb_3
theorem sub_43 : ∀ b ∈ bds_43, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a062808906240831a0818201f847d05f407c05f007619d417405d007401d007209a0a67059c067019c0650994064059005a28beb01b8001 0x1e0b0080480313407426038110018780043406c1601c0b00426800c3c0021a0300b0030480682c0309e02a170140a800c3c0021a0260b000858038240342200a09011252005210402501e1180e07c06032002130010940083c0041d002160100d0070580282c002948144840909c030420101d0060d80085c00c2d0020f0010744b69e2534b115a3880d0c00c9e00e4b0032380390c00c7e00e3b0031b8038cc3e29e1e94b0e4a387050c3627e1a93b0c49b8604cc01a5e0052b0a89480149c01a46111210842783e12c1e08e0d0430641f82e0ec1606e09033006178160b400856004270081280308c0083e0041e0020ed16d3e826972eb478b9a180193c01c9600647007218018fc01c760063700719c4c53e1529706147798a1bae4fdc0276d69375dc998034bd5825a0052b00293a6a49401a469804f00225a5411c008869003f0021da260dc008660042f002159b80a40084e004232741092007c008363a01a1300b802058008260001f 14 16383 6 63 10 1023 21 2097151
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5341d0331cc2d6b06c0a12719c261982067c5f07c1d2705c04a9204451044110440f21684110004 0x1a48029128120fc112f238b84a3c35cecd400a5c06942d128e81727230068e00a34b04a37034988c25120d11633450029301a408c483204cac8e2e240a41324024bc92ad246b08fab232024b8092d060b8082d020691016a40d25340900f2824e9c90a623a8c8d8092e024b4082e020b4081a280589024404f0183c020d2002c 10 1023 4 15 11 2047 18 262143
def cc_43_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa055029854c0a40d20290120a90047063811c08e04702285140765380c6583001800c0060030018006183001800c0060000c000 0x2f240ba132d824be92ae246b48faca32014b8052db00b8042d010688816ac0d29340a20f2aa4ea890a9a3aa08d8052e014b6782e010b4041a140580c3c010d0042ce697b925ade95b7252da93b624ad291b4242018f8063a018e40638018d80632058c40e30054f40535014b8052dcc178045ac81580452c4138044ac01180442010f8043a010e6b838010d80432010c670309a0b8042d9a078041a010640418010480411019700e509257241508e1723050038e00634884e21934840e20834 13 8191 6 63 10 1023 18 262143
def cc_43_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd636b034079c1cc0e603301941be35919756ac352129014028c54211e0ce047003609614a045001e28f0050a2800a2850000a000 0x822548114c7f1440193c00934200140193c00934130147a13078144781347a2447915c771540193c009341801400929029210282d008250081e0081d8f34f8e34b8a3478634300a4f00a4b00a4700a4300a3f00a3b00a3700a338514f8414b831477e1437d13f7c13b7b137761330092f0292d0092b0092700925009230084f0084b00847008430083f0083b00837008330082f0082b0082900827008230082100817750160081501a4800a44550205f038670145e0287135c7035000a5c01a505c028540306501401a3800a345a0285303063014520206b4586a45000a4c01a4050020590386101401a4800a4467148019203f04400a5c01a5065150009283a05c01a3800a3463138009283703400a4c01a4061140019203204c 13 8191 6 63 11 2047 20 1048575
def cc_43_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc9bfbdf80f037803c01e00dc56e0340da00d006802f1493a48024012009004801830c006003000c306001860810208100080001 0x5494ea72854c4ea949b0052e00a5b4413802210043a9f06c010a80214850260084201068020c804180a02c010476da7ec34bd368f9cd0f3527e524bc848f8690f051fdf23bbd46f708cc02a7d914e00a960151c02a18054200a7e014ec029d00537aa26c014cc02978052b00a540149d3893005230089e0112c0223804430087e010ec021b804330085e010ac0215004279e04c0108c020f8041e0083a034f0029a338149929930510069e0053465028034f0029a31814932b924550069e0053461028058f4031ace15e9b2b53455a5ca94b14e952952851a44a10053e02a7a034f0029d0053600a6a014d002990052e00a5a010e402188042a008529a0980210a68160082aea050032e00e508d2b9185422c2e0045001c70018d2249c44134008710e0d0069e005341b02904502009a40144 13 8191 6 63 10 1023 19 524287
def cc_43_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc56e3b82e0b82e0a1a8098a609824266d9060580589605814226c812006214441100400882008002 0x29460124a6068010a2fc1200548502894a092f12e5da5400a517449002145c824a408946052d016d202500e9c01d36c11edba355527b6c4d6d41b00435b30680106a880b58834a1059400528416d6025b069d5ed08031f0063dae27aa04d6b41f0043dab0780106a7c0b00430a826801060020c00438a4269460d2849e5003c 10 1023 4 15 10 1023 19 524287
def cc_43_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01554d35e902480230508484042021010806c63601b00d806c02a3120c9004801c20d045842c01408a005000c70408008000000 0x561246f8247314a729467213e711320052e0052d0044a700466f03e004320042a0042908826004210041a0041900418088160041188b4f8834b85b47833438224f80a4b802477da437d23f7ba3b7aa37782330054f0054b0054a0054776146005430053f7393e0053b0053700533005320052f0052b0052a005272b926005230044f0044b00447004430043f0043b00437004330042f0042b0042a004276e826004230041f0041e0041d5814c005406d02c005386c9346ba5c6b2506a95c005506a05c004506923868a34005386813400438678342a94c0054054824005286612400428658242e8446495c005505402463a4c6324400528629245383400428620242d82c0053861134 13 8191 6 63 10 1023 20 1048575
def cc_43_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83a0e8346c4f10c42d4b06a2a8291a429089e2080a0056d41501224807b18451104400882000800 0x3fd267f24400a51fa49002147e0245a278014c3901200528f9248010a3e01228834f6298015038c127a25cf34a8014a3c8927103400851e2092d01e7081400e9c01d37ad24f7a41ee29ab8517b4270044db30980106b800b6d024ac069be053ad257524600c7c018f56896f4925e804c01096ac120041ade02c01060022400420e328801062d0a67084c 10 1023 4 15 10 1023 19 524287
def cc_43_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540a02ce0a48b1448a0420df867233609908b845c02e01700b8044622011008804401630a044042001000314006000 0xa5c00d28474572382a11b05c8b01a2bc0800147801a30004182b8080640280193c0049a002060c20291635000ca80024f0014980094c00c9447d17a3c8b51a4568ca29002d380169a00a4e005268029300149200a4501521002904034811814d4a8a49a45162e2820292d0049280216a2a0ad1404e00426c500f80107200832004188020b8010520082200410aa808001034600165881e00252224288eb13c0049843c9721c4a10d15c004a8430170010a10a2388491a0024e210268008388381a1580f001291051440049440c491cc0680082881012002560b82a8e5024 13 8191 6 63 11 2047 21 2097151
def cc_43_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd007400cc132c1cb032c0cb032c0c6166eb9b0264295124056d8db406b0998562117c33c8cf00390cdc23700dc03214b842914983038c003 0x50149f09e010090010313d0140180a4e8572722a93813c0040c4dc052ae69f5634ba89a3d30d0c0149e00a4b0052380290c0147e00a3b0051b8028ce9629f4814ba38a3d0050e7e27f3c13b9d89bcd84cc0125e0092e00c9680213c0109600847004218020fc0107600837004198020bc01056008290041380208c010420081f0040d8020680102e0201600409c6c1716e0400193c0049a002060ce02801a580052a0021616c0403f0140062f0031763e69b34349999a2c90d040149a02a4a005248069200148c00a4500522002904e629b32149988a2a5c5040525a009250042d002166560ac00851958230021164207c00832004170020a4010440082159010002068cc02d16034778140029300348000840770140e805003278009340040c194050016b8019500049a003178018bb2f35d941acc68d565c6a200a5e0052e802970014b200a5501529002944034a12d15d4d8ac9bc556582a20292d00492cac178010bb2b04e00424802108010820083a8a81b0020a801052ec02800413002084010346401600d1c0028d1d60511b05c750140068e001469261389289a4580d003278009340040c18c0500349000a44004243a40a06e0291b244004a20064a2526bd2835a939ab490d480169c00b4d0051e80a8e80147201a380051b0028d40146800a313689ec8c4e64426a9113101496802496420bc00852004250021262808c008418a01b0020d4010540082973814002098010420081a3100b00692001488b0020 14 16383 6 63 11 2047 21 2097151
def cc_43_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028013829c0471ce567003801c00e007003801618b005802c0160080c3c11e00f006062c11408a005002020e0870000e000 0xae144ae13406814af244ae95cad9549f1340602400418ad014bb34fbab4bb8347b5b4300e4f00e4b00e4700e4300e3f00e3b00e3700e33b514fb414bb3947b1943b113fb013baf937ac9330052700526005250144f0044b01447004430143f0043b014370043300c2f0042b0042900c2700423004210141f0041b0141a0141705816004130065caaa50aa15ca9950a905c00450a823800634a7938a713400438a683404814a513c00418a4814a3140a2134a21440401403814a3254a294ca1944a113c0302400418a0814 13 8191 6 63 10 1023 20 1048575
def cc_43_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40520268b244920490218c6e83601b00d806c03601b00a8c5402a01500a803c61e00f005882811400a005001450808400086001 0xc005cbf854bf03cbe8340041c0053800d30790385d030ad12d9b925bd029bc8210041a00416d5a5ed4a52c6a4dc224ad3a46d2a45aca3d9b235d215ed195dd115ccf95ace156cd955ca954c8152c794ec694d00d3ec513d00d3c0053a00536c39350053400d32c312ec212d780395c0313b02a090264881dc081a0041900418be016bd815bc01400411ba25c00e50b995cb9150b885c0045000e38b7a34b7138b693400438b6034a11340802400418b481407814b314cb2944a513400418b2014070149c13400418b0814af130 13 8191 6 63 10 1023 20 1048575
def cc_43_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0371d0ed7b42d0b06c0a89ec781e0781e05dd705c1525415041500400b51d070148501400500000 0xcca699e54334a667540ca2b98e533169e62134c2a5982062fe0a66534ae2587806334a766142c727b854eb2e9b65935ada5b39495e614aec213b8341405b28ae64d4c00e7800cd3249600218c88298e55001a26315cc5aa800cd0050c5f814c4ab988550039e00218be82801cf0019a002183182985550019260d5cc12a802cf0019a18414 10 1023 4 15 9 511 19 524287
def cc_43_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e09e09e09459408868808808428408218208207e27c17a174339e3803423212c32c02822802042001650a60a00a0005 0x2970034a1bd15cde02e0021436e68801a380051a6cc4d001071ba034db9a86c85136a299b3350d91220029300129801a48005223d80a37e8bdbe45adda2b6e514b706b5b6356d79a7618d340149a01a4900522806907682b5b1156d80a763c5376027daf139d38996944c6be25b3b125d7026802124d208a008417a814af4084f603416016cd0aa6b051332289aa244ce8aa6784932e2a9a814caf11e6585534c2987a028d08aa6304f31226983018c000a5744b67424af40295e0109e40682a02da115400c9e0024d001031a0014 12 4095 5 31 11 2047 21 2097151
def cc_43_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207417a01c82e40700b6873de9c0cd066032c1940ca0228b1408a04016000f43741b419886c406202e0d508a805402418048000 0x1a380051a6cc4d001071de034ee1aa6f4913b4289b51340051e0068c184041e545af1a2b788d7bc26b5df356ee9a9724d3b1a69a00a3d00d1c8028d403463db15eec8a975052ba6293b0146c68a0ec04db9826b6212d9f8929b40f401073d803500418be80a5820427d01a0c80b648493582b9a8134d30a26485200327800934cf096002063a2029b714400c9e0024d001031ce0140049a00a0638e0280193c0040c718053282b9a115400c9e0024d001030610140149e0024d0c6029c703ce301a00207001270019307c81c3000c2c225b3d125e1814f080840103400816eb12d75495ba849dd324dd7922e1090ac047b3c235e90af74056b9e2adcd152e60a36bc5140327dcb13d00c9e0024e80126dca1350049a0064cb9225d8412d7b81caf80c4f8054170264a80ef200680103200818e280b7100578202800811 13 8191 6 63 11 2047 21 2097151
def cc_43_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc416106a99540aa05016801400962c7123811428a0450200b0008004002000ec56e23701b80c4613408044001820a08500280005 0x51092100061992890014d7d0a53fe519fe28aed13e7f4992ca4b54324a7f029318108fe0681c02cfd94c7e8a20014d002830f68147e0a63ee51001a78004187b00a0034f000a680041819c0a3e851000a48f914c7c4a20054f000a68328147bc263dc111ed078f60340020e0014e001a607e838314182c84b54124af48297a0108010680082d0325d7cd2d41495a084aaeca4e6a5212c68f54046b0395e818aec0a53a0429b0194c734a540451a0128afe144640a10034f9f927a00d3c0029d0014d9f626a00534006993ea4b9f325a7d83930c188fc0a81a04c4b81d7c00d00106400830f58167a80abce05000822c9b44790a83b8531936900065c0072837a571e00b800450 13 8191 6 63 10 1023 21 2097151
def cc_43_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83790fc81e40ec1f213901c80d8348924012008434202004fc17c0bb0cebc7403611b00b885c02a1150080a2860e1801c000000 0x64c531b71440064f0009340020606501400a4f00093419c0521c03c86c0d00081c0024e00193040c0e0cc0305a44b5491258600a6170210020680081689497a2425d838955f3252758929b42465a08f54823588c55a0e155888539d014a8845199f1420064fa2013d0064f00093a0024da1f1350024d0019328784b9f312d4040e4ca0312100a81f02626c0761d01a0020640081886805a1901585805000811684d5001a380028d1b31340020e213034685141b2134002d700095c00696000a543240820e45e7d51761435d784d65bb355848d461134d840d1400a5d00696400a550069460f15e81c5760f14e8385260a142820505d513a6c44d96712d51c4960d05d0021646f055002145000293200848301a07805a0b15c7fc4d146234824571fe1442080a000954800511b71447ec4f1f81347c8061ef0145984b5451253fc0a4c70212040681d016678501da13c6a84c20015c64c531fa13c7dc4d1f412c7c4061ee014 13 8191 6 63 11 2047 22 4194303
def cc_43_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07703695b40da06817401a00d00680318b7c4be05f02f816466733205900c025e0af0150a9c312f08043821c00c08600186003 0x24434d90cd2a42346904d164012a8fc49a3e02a8f40990901934404402a380028d23b1388e84d1160340028f2381288dc492360288d409000a3c0068c1080283400823212e8c448a3002d10c0956c01d5340565745d95516a5b4569651565835e95cd765634e954d3400a3d9508e801a390068e2532360028d400a340068c5dd13d9404ea4e1399244e2461369144d63c1346404c56b12d5304952403d8e40e8008390020e2340368cc0d62f0340020c5060293380848601a100059944548b0541dc13c650d7000a5c006941bd15c8a41700085000293001a404140a21e45e8191762d35d8acd55bf34d8a8d2628345774d0400a4d00692400a450069062515a8905660f1568185460f14688c515db13e6ac4c96a12d52c4947304d00212627045002105040293340848501a08405a0b144824551921380024d0028188700500193c0020621b014 13 8191 6 63 11 2047 22 4194303
def cc_43_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2b4a9a00c826403009800b825c02c0938a8854402200e8a7402a41500a805402a00f187803c010380200000000000000000000 0xa5c00a9426015c97c5411b05ca0117a5645da04d7a5835da04d3a8034996cd0a593419fc97800a5d00297001a590029567e25200694401a509ec57a7a15d9d4571d01596ec556721529c05466b1508ac5361014578c4f5b61355c04b55112599817a6505d984170008594681565e0520021440085042c0a4d302122806845016970d7242134968d7241134002d5244134002d12431340028d2521389204d0028388e00d001a3c9444a2471240020a2370249488e2512346cc4d23b0388d80d16e23c53c8d00193c0024d0890281080900081893c0524d12d9304950a0293480864b01a92805a4425c90c9319223c9204a2471248e80a2350240068e000a345b44b14e1240020e04303422006041014 13 8191 6 63 11 2047 22 4194303
def cc_43_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf57d0f4385c2300c0300c02a6a82a0956506719064190640fa3c0f03c0f029464180601800600000 0x29727c15c9cc5426905c00a1419e45c9f45727c1509a01726005000297001a505cc4b15412412417000850234060470149e453a781429dc13a7604243c064d70119d0972732506f45726705c97c1422c25c7909317223c54c8d1a11546dc5100193c0024d08c028118090008189c40522c14d660515e413d7f44d66f12d9b84950e0293580866d01a9b005800c5c9a8572691509a01726705000696000a544340a0d502099052a63146124136620455c407552015 10 1023 4 15 11 2047 22 4194303
def cc_43_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b05b00aa373c7016e16265665604c54c04630fc0c10a1005 0x19415c0064f0009340020628f01400293001a404480a28745e95d1768a35aa24d668135695cd4681346a20d1400a4d00692400a450069062d15d844555bf14da385268d1457345057612d55c4951f04d0021268c0450021051102936c0848f01a12c05a5c344968d5000a5c006941bd15c6785411b05c00214001a380028d1921386cc4d0008384580d19314c0064f000934002062860140028f001a303640828a45ea251768045595514a88356a00d568734e954d3400a3d0068e400a350068c5e514d6e0515e113da144e68413567c4c57512d5584952803d0020e6830350020c5100293600848e01a12805800b5c002d7001c5c9f4572741509a817000850 12 4095 5 31 11 2047 22 4194303
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_43_20 (Nat.sub p 640)) (cc_43_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_43_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_43_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_43_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_43_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_43_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_43_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_43_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_43_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_43_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_43_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_43_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_43_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_43_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_43_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_43_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_43_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_43_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_43_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0xa3c0a5185268c28b46045005a7d0717a838bb41b56a0da750c0528327341935a0c1a802d2e5e69d2f3499792f4bc94a7c2b93e150978af4bc5767629d3b1429d8274ec10a5e2b939a5c9cd284bc54a710292f1519b096cd84966c03536016978a84ce572672a13385c99c284bc17a5e0bb3114a988a34c41165e0b92f95c97ca84bc1480168f2e35c8be2b4b4d722f8ab17b5e8bdaec5ed3a2f69b17a3a8bd1b4a28e2514691793a93c0a45e4e64a25b251259280d49405a2f2712392891c9245e4da2f26b1eb4d8f5a547ad1a3d68b1e92a8f49347a0aa3d04d179348e89c4744d22f0751a9288d49246a0a235049178368bc1ac604ba302451802d8bc1a002d0e276bb1615089daac4ed26290b913b4589c2280253e164bd0b25d858ab42c53a1628d0b13d8589ac2c4ba160350d83c86c1a42c05a1602b0b82985c10c2c0500129706b5d84c1a41ad460d69b06b45834a741a5260d0ba0094782cae3ce95a092b8f3a5579caf3ce575e729cf394d79ca63ce519e728afe94d7f4a33fa515fd264f39447e8a63f4511e727afb94c7dca23ce4d5e725cfa14479c96be2531f1288f381a7b0263d8111ec078f603479c0b3ce055e8052f402179c0a00250dd88b4f21507622b3b0d79d86b4f005c761ab3bc0d1d86a4ee354760af3b4511d82a4ec0350049fb82969c14ace0a4e70526b82579d1028e095a704ab39c051c12a4e09467049eb824d5c125ce081a7181e38c0d1c102ce081570814b84085c10280093b6ba2f35d169bc2b8de05c6ba2b3740d1ae8a4d735a6dda835cd59b5298d715a6c9a8364911ae2acd713e6b89cb5c1340126ed61445e12f354911784a4d414c5e12334c5317848abc15e5e0aeaf0571a02a8d00145e0ad33a5419d280bc1565e0aab2c53999268cb1426589b32c4d5782a8c895c644a63224b191028bc1525e0a731c5517829ac595c62caa2f04f5882b8c41545e09aaf04b9852a8bc12d608ae30455178034be85c5f42a2fa0f17d068bc0165e00aaf20a579042bc01400499ab2d3d59696b8a5c5c4ae2e2541710b8acb475b11a2d84e16c268b6034565a1ab253d69028ac94b564a3ac853164288b2014564a1ab24fd61028ac93b5649bab49115a2b8ae134568aa2b4051592660092d4d9a7a6cd2d524a0a915c548a82a41713668ea6a385349c29a4d14d0689b3434d8a7a924f1490289b14b4d8a3a8295141298a2144504a22824f1410289b1434d89fa7a4f13d0289b13b4d89ba6e571372a89b93c4dc0a26c4cc0124a98b494c5a2a625253128a0084f4adaea56d452b2ba959514ac2700211d216bc90b5a485ab24a4e12526890b524849ca424d5210bc0083f4522f2291691b2b88d95046c2e229159148a48a14d450a0a2cd41140ac8a03e0041ba24510dd69e6eb4b4312e2189410c2b88605c375a3a0e8e1074688393441c1a1bad0d052886ea4f40892204090dd4966ea473f1261f8910fc2487e024375219ba8fcf82487c0243751d9ec530dd46e78a5c3c52a1e2490f10486ea333b5209da534ed09c6e9463a1251d0918e824a740263749f1bc528de28c6f13e38ca21bc4c8e10986f04637c121bc0f8dd04c00829279a79b40b0d92684f34b3512e1a8940d42b86a05c279a399e8e0cf4686793433c1a13cd0c9e49e6592432c1213c92cc92b84f24731126188910c424862024279219844d09e47e5f9242fc1213c8ec9e46e5ca5c2e52a172490b90484f2332cd1a9664d4b306c5a02d2cc1a13c538b106855b4e2ada11564f4ab07c560252ac1e13c4d89f29c5413427ca113e4e89f26c5193428c1a13e138a02785003c27c1b13c098010424895e244ad122558982984c144244a91225389129448946248ae124550912840081f1d5a78ead2c8b2b84595022c2e0ead1c872704393421c1a0ead0c7529e3a94b1d4a38fe9507f298401441fca20ea50c7527e3a93b1d49b8ee910772b83c1341dcaa0ea4cc7502c0081a1352f09a968706b8383501352b09a9484d49c26a4a1aa2c0d51404d48c26a4219ca409a178652a02685618c9c09a1386128026846161250ba9005d0982c24616c120b08f8584642c02e1341c0ac0d04f49c27a4213d1d0a2d005107827a3613c1709a0c04d03c00817009a7804d2c462b8231501182e08c1400268e209381049a0820e041068013430fc2200453c022961d35c0e9a80741700228e011430dc1a0044fc02276194580ca280641300226e011330ad2505c9002b48c15a3e0ad190044a42906811a4e08d210468e8246801203c08d1b0044840209e1002c0082580411c1b0980d84406c1600410c0207e0c02c0081d8040dc130b80985404c160040cc0c2520604a030230180f80d08806032008168064840309c0383401c16006108050580183a00c1b0040940102c0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 656 bds_43 (dagTraceF m_43 s_43 7 f_43) (cur_43 0) s_43 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 64 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_2 : treeBlockF 64 96 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_3 : treeBlockF 96 128 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_4 : treeBlockF 128 160 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_5 : treeBlockF 160 192 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_6 : treeBlockF 192 224 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_7 : treeBlockF 224 256 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_8 : treeBlockF 256 288 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_9 : treeBlockF 288 320 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_10 : treeBlockF 320 352 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_11 : treeBlockF 352 384 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_12 : treeBlockF 384 416 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_13 : treeBlockF 416 448 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_14 : treeBlockF 448 480 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_15 : treeBlockF 480 512 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_16 : treeBlockF 512 544 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_17 : treeBlockF 544 576 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_18 : treeBlockF 576 608 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_19 : treeBlockF 608 640 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_20 : treeBlockF 640 656 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nj_43_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_1 (fun _ h1 h2 => treeBlockF_at nb_43_2 h1 h2)
theorem nj_43_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_2 (fun _ h1 h2 => treeBlockF_at nb_43_3 h1 h2)
theorem nj_43_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_3 (fun _ h1 h2 => treeBlockF_at nb_43_4 h1 h2)
theorem nj_43_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_4 (fun _ h1 h2 => treeBlockF_at nb_43_5 h1 h2)
theorem nj_43_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_5 (fun _ h1 h2 => treeBlockF_at nb_43_6 h1 h2)
theorem nj_43_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_6 (fun _ h1 h2 => treeBlockF_at nb_43_7 h1 h2)
theorem nj_43_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_7 (fun _ h1 h2 => treeBlockF_at nb_43_8 h1 h2)
theorem nj_43_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_8 (fun _ h1 h2 => treeBlockF_at nb_43_9 h1 h2)
theorem nj_43_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_9 (fun _ h1 h2 => treeBlockF_at nb_43_10 h1 h2)
theorem nj_43_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_10 (fun _ h1 h2 => treeBlockF_at nb_43_11 h1 h2)
theorem nj_43_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_11 (fun _ h1 h2 => treeBlockF_at nb_43_12 h1 h2)
theorem nj_43_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_12 (fun _ h1 h2 => treeBlockF_at nb_43_13 h1 h2)
theorem nj_43_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_13 (fun _ h1 h2 => treeBlockF_at nb_43_14 h1 h2)
theorem nj_43_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_14 (fun _ h1 h2 => treeBlockF_at nb_43_15 h1 h2)
theorem nj_43_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_15 (fun _ h1 h2 => treeBlockF_at nb_43_16 h1 h2)
theorem nj_43_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_16 (fun _ h1 h2 => treeBlockF_at nb_43_17 h1 h2)
theorem nj_43_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_17 (fun _ h1 h2 => treeBlockF_at nb_43_18 h1 h2)
theorem nj_43_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_18 (fun _ h1 h2 => treeBlockF_at nb_43_19 h1 h2)
theorem nj_43_20 : ∀ i, 0 ≤ i → i < 656 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_19 (fun _ h1 h2 => treeBlockF_at nb_43_20 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 656 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 656 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := nj_43_20
theorem lb_43 : LowerBin m_43 s_43 g_43 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def g_44 : Nat := 0x111f177f153f177f
def ep_44 : Nat := 0x42000000000066000000240000e0068002a0068000e0608040c060811101220103012201110144015001440
theorem epk_44 : ep_44 = edgePack fullMask g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_38, s_38, 7, g_38), (m_37, s_37, 7, g_37), (m_31, s_31, 7, g_31), (m_33, s_33, 7, g_33), (m_35, s_35, 7, g_35), (m_42, s_42, 8, g_42), (m_43, s_43, 8, g_43), (m_40, s_40, 8, g_40), (m_39, s_39, 7, g_39), (m_41, s_41, 8, g_41), (m_36, s_36, 6, g_36), (m_28, s_28, 7, g_28), (m_34, s_34, 6, g_34), (m_30, s_30, 6, g_30), (m_32, s_32, 6, g_32), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20), (m_0, s_0, 4, g_0), (m_23, s_23, 5, g_23), (m_29, s_29, 7, g_29), (m_26, s_26, 5, g_26), (m_22, s_22, 5, g_22), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21), (m_25, s_25, 5, g_25), (m_24, s_24, 5, g_24), (m_16, s_16, 5, g_16), (m_2, s_2, 4, g_2), (m_8, s_8, 4, g_8), (m_4, s_4, 4, g_4), (m_10, s_10, 4, g_10), (m_6, s_6, 4, g_6)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_38
  · exact lb_37
  · exact lb_31
  · exact lb_33
  · exact lb_35
  · exact lb_42
  · exact lb_43
  · exact lb_40
  · exact lb_39
  · exact lb_41
  · exact lb_36
  · exact lb_28
  · exact lb_34
  · exact lb_30
  · exact lb_32
  · exact lb_12
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_20
  · exact lb_0
  · exact lb_23
  · exact lb_29
  · exact lb_26
  · exact lb_22
  · exact lb_17
  · exact lb_21
  · exact lb_25
  · exact lb_24
  · exact lb_16
  · exact lb_2
  · exact lb_8
  · exact lb_4
  · exact lb_10
  · exact lb_6
theorem sub_44 : ∀ b ∈ bds_44, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_44_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe58072c039209c802d3225c1b2d419640cb08358402ba115314a78452c22822923bb86d63c0eda576bcac4f9da7c013e009f004e8227401321079401ebc07eec017c0001 0x795a01d56000257006950012130018440b917c2d45b0a915c27453032d7c04b5b032d5c04b53032d3c04b4b032d1c04b4302a97c01a5b02a95c01a5302a93c01a4b02a91c01a430128fc04a3e0068ec01a390028dc01a330128c801a3100257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092309817c2505b08815c2105308013c1f04b07011c1b0430020fc0183b0020dc008330020bc0482b00209c0082300207c0081b0020680081900205c0081600204c068110e55bc3856b0d159c3156301b1bc02c6e01b1ac3046a01b19c06c6601b18c02c6201b17c03c5e01b16c2f45a01b15c06c5601b14c03c52032dbc04b6b032d9c04b63032d7c04b5b032d5c04b53006d3c01b4e006d340aa6f0069ac0aa6700698c0aa5f00696c0aa5700694c04a4f01293804a4d0128fc04a3e0068ec01a390068cc04a320068c40096f0025ac0096700258c0095f00256c0095700254c0094f0025380094d0025300094b002524009470025140094301a508009410685000093f0024ec009370024cc0092f0024ac0092700248c0086f0021ac0086700218c0085f00216c0085700214c0084f0021380084d0021300084b002124008470021140084301a108008410221000083f0020ec008370020cc0082f0020ac0082700208c0081f0020780081d00a9f010a7400a9b001a6804299001a6000e9700ea540244a0009240220a00082400a9f00da7400e9b00fa6400e97001a5803e95001a500204a0009240220a00082400758001c600025b0071600021b00886000a9b00da6400e9700ea540224a00092401c0a01502404b1f004c70046df001b700589f001a780169d001a7000a9b00da6400e9700ea540025f0141700184a0009240021f0088700220a00082400719001c5400ad1002a44014520009440221200084400a9b010a6400e9700fa540224a0009240140a01d82401316012c54006d6011b5400a9f010a7400e9b00fa6400a97001a5804895001a50044560009540104a000924022160008540220a00082400b17c02c5b00b15c02c5300ad7c02b5b00ad5c02b53012d3c04b4b012d1c04b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc00a3300257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081e00207401d6e0075b405c6d00f1a405c6500f18410c5d0371640dc5504314402b6d012da402b65012d8404b5d012d6404b55012d4401a6d0069a401a6500698401a5d00696401a550069440096d0025a4009650025840095d002564009550025440086d0021a4008650021840085d002164008550021440081e00207410c5f03716c0dc5704314c04b5f012d6c04b57012d4c04b4f012d2c04b47012d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370028cc0095f00256c0095700254c0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020780081d00f17c03c5b00f15c03c53012d7c04b5b012d5c04b5300ed3c03b4b00ed1c03b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc00a3300257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081e00207402d6e0175a805d6600b5880ec6e03f1a80ec6603f18801c5e00717403b5d012d6403b55012d4404b4d012d2404b45012d0401a5d00696401a5500694401a4d00692401a450069040095d002564009550025440094d002524009450025040085d002164008550021440084d002124008450021040081e0020740ec5f03f16c0ec5703f14c04b5f012d6c04b57012d4c04b4f012d2c04b47012d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370028cc0095f00256c0095700254c0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020780081d0025b0089600621b007060012d2012b4400692011a44022520009440141201884402517c0845b01915c04453012d7c04b5b012d5c04b53012d3c04b4b012d1c04b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc00a3300257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092306217c1885b06215c1885306213c1884b06211c188430020fc0083b0020dc048330020bc0082b00209c0182300207c0081b0020680081900205c0081600204c018110615bc1756b04d59c105630131bc04c6b01319c04c6301317c04c5b01315c04c53006dbc01b6b006d9c01b63006d7c01b5b006d5c01b53006d3c01b4d006d2c01b4a006d1c04b46006d1401a6f00a9b801a6d03c9b001a6b0069a801a6703899801a6503499001a6300698801a5f00e97801a5d03097001a5b00696801a5702c95801a5502895001a5300694801a4f01293801a4d0068fc01a3e0068f40096f0025ac0096700258c0095f00256c0095700254c0094f00252c0094900251c009430025040093f0024ec009390024dc009330024c40092f0024b40092b0064a80092900c4a00092700249800925002490009230024840086f0021ac0086700218c0085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b0060a8008290220a00082700209800825002090008230020840081f0020780081d3a917ce645b35915cce453328d7cc535b304d5cbc3532e0d3cb134b298d1ca234326897c9125b1fc95c762531b093c6124b15891c4e2431108fc3a23b0648dc0223300257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081e002076f445fbc516eed457b8d14ee035fb70d6ed8357b54d4ed234fb34d2ec5347b08d0ebb25fad096ea9257a8c94e9c24fa5092e89247a0c90e7a23f9c48ee4c23789c8cc0b95f84856c0b9577b854c0b94f76452c0b9476d450c0b93f6804ec0b9375f04cc0b92f59c4ac0b92750c48c0785f02616c0785702614c0784f02612c0784702610c0783f0260ec078370260cc0782f0260ac0782702608c0781f02606cee01a01e05c0101602604c0003f 17 131071 7 127 11 2047 22 4194303
def cc_44_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00c9f028f207f204c66470a420a400440003e04380c3506330429141a1e0b1e0b000b000b000b00090409000900050804020400040004000204010200020000 0x98b0331500dac11b54054b8069608d2a01a507e2b002550442c0085401034020580eb701d6d0b8da0f1a42e3283c610d6da0ada435b282b61196ba32d540d3681a69034ca069840d2c81a51012dc025b404b600969012ca3658804b0bd160010da021a40432808610103c0207416b705d6a0bacc0b5880e2f01c5d0d6ba0ed6435aa83b511969a32d140d2e81a59034aa069440d2481a41012ba0256404aa80951010bc02174042e00859010aa3a1480428888500103c020761ab7c256b80acef958c663784c6b198ce1318c662f84c5b198ae1314c0db781b6b036ce06d8c0daf81b5b036ae06d4c0da784b4e0369a06d1c0da281b4303684069bc153701a6b034d40699de13301a63034c40697c1d2f01a5b034b40695dd92b01a53034a40691c352301a450347e068f80d1e8096f012d60259c04b18095f012b60255c04a98094f012960252404a38094301282024fc049d8093701266024bc04968092b012520249c04928092301242021bc043580867010c60217c042d80857010a60213c04258084701086020fc041d8083701066020bc04168082b010520209c041280823010420207c040f0081d058d8431a0363202c601d8b00f14004a62e14001098221006e3c02c70078b83f160362a03c5001298b450004260884001278ac4c0041e088300129822501b0262b0400d8f8171e02e3a37470012f8d45c004a62a140010f8221c004260884005680068c0049e2913001078220c004a6089403b098a4100863c02c701f8d00f180162e334580d8a80b14025ac0cb54034b02a95190ac00954012989c500442c0085401098221006eb490d61198da3319435b306b65076bc16d682dab03b520569c06d280da302b42154da2a994251e81a390946a068c4049e809390126a024c4041e808390106a020c4040f0081d1dadc3f588662e8cc55056dc16da82db302b620d6ac1ad541da701b4a0368c0ed08552e8aa550947a068e4251a81a310127a024e4049a809310107a020e4041a808310103c0207404b608960580d8ac18025a40cb44034902a91044a40094452090a011034ac00954488d88d18004b60696003078120d034a400944 16 65535 7 127 11 2047 19 524287
def cc_44_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xae835602a90413f1298cdca24a36370c9d6b7635805a808d00866042e0a16810a02836341a810d0086800318518c00ba184d2026010f08012cc070402820140000140000 0x1f6a842992f8a400944010982210056be0cd780bae9795c07da210a64010f8221c0042e08850058dc331a86e3302c62078bc071680e2b03c52196dc3ed8875ad0cb560d68c1ad141d2681a490748a06904351e86a350129a0252404a28094101272024c40426808490108a02104040f0081d238bc0f17425ac84b510768c3ad14853510a66074bc0e9740d2481a41010bc461481c25008460103c02074262f01c59098a4071440e280fb6a1f6cc0ed781dae8eb4e096923ad0825a08fa6a1f4cc3a9780d2c8ea52034a20e9381d268095e1d2a40213874210081e0103a0b5b816b101c5e038ba42d347da28aa66034ca3e9780d2e83a4e03484021787c290182a0104c02078040e81d6e03ada0b1b81e3482c62078c20b180162f0ac59058a42b14455b703b69156c40ed840da701b4d1f4ba42954851e8fa35012dc2a58804270a8420103c0207456b70fd6a15acc3f5880e2f01c5d236ba2ad6455aa91b512369a3ad147d350aa66074bc0e9741d2701a49074840690404ae80959012aa02544042f0085d010b802078440e8ad6f05adc3f5af02b50ad670bacc3f58c16b10ec6f078d63b19c1e3181c5f038bc071747db791b6bba6ce3ed8c8dafdc35d156b612d6455ab86b55236a612d441da7db34d1d6963ad1ed1a283b43154de069aec9350aa67b04cc0698c1d2f83a5e074ba0e93c1d2701a4b034920690c1d2101a411547e068ec551b81a33012de025ac04b380963012be0257404ad80959012ae0255404a9809510129e0252c04a3809430127e024ec049b809330125e024ac049380923010de021ac043380863010be02178042e8085c010b602164042b80855010a75c1480428888500109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02078040e8081401279544c0441c008340549806922a12201a401109002110441400824078b20f14404ae80955010ba02154040d0081603adc075b4163683c69058ca0f1841e2c83c51196da12da465b284b61256ba36d540d3681a69034ca069840d2c81a51034940e91804b70096d012d8025a404b28d962012c34858004ae80955010da021a4043280861010ba02154040f0081d03472068c4049e809350107a020d4040d00816058dc371a8663302c62078bc0f1681e2b03c52216d432d981daf03b520369c06d340d2e81a550349a069240d2281a4103472068c404a70094d012980252404a28c9420128340500049e809350109a021240422808410107a020d4040f0081d07ade0f5ac1eb383d63258de431ac8633d3463078be0f16c1e2b83c53036de06dac0db381b63036be06d740dad81b5a036ae0ed580daa81b4f0369606d1c0da181a6f054dc069ac0d3501a67a24cc0698c0d3101a5f074bc069740d2784a4e03496069280d23cf24603486069080d1f81a3e0347a025bc04b580967012c60257c04ad80957012a60253c04a58094701286024fc049d8093701266024bc04968092b012520249c04928092301242021bc043580867010c60217c042d80857010a60213c04258084701086020fc041d8083701066020bc04168082b03054020a44414008270104c02094041200823010420207c040f0081d056d812da085b202b60076b812d607daa03b50256f812de02dba04b70154f8069c004be4b170010f8221c0262c12c54056b812d6095aa02b50034b02a95248ac00954110b00215026b704d6d0b8da0f1a42e3283c61056da06da415b281b61096b212d44353681a690d4ca06984552e8aa55012da025a404b280961010dc021b4043600869010ca361880430888600103c02074040d0081605adc175a82eb302d62098bc131741dae81b59076aa06d4425a484b410d4ba06964352a81a511549a2a91404af0095d012b80256404aa8e952012a318540042e80859010aa02144040f0081d9aadf315ae52b3c8563098de131ac263384c63098be1316c262b84c53096de0adb825b584b6a096cf1cd9825b182b62096be0ed7825ad84b5a096af14d5825a983b520369e06d380da68aa6f034d62a99c0d318aa5f034b62a95c0d2981a4b0949406924252384a460348606904251b84a360d46a025bc04b580967012c60257c04ad80957012a60253c04a58094701286024fc049e8093b01272024dc049a8093301262024bc0495809290124e0248c04908086f010d60219c04318085f010b60215c04298084f010960211c04218083f0107a020ec041c808370106a020cc04188082f010560209c04118081f0103c02074153601a68214c8069801d2e01a581f4a806940663e04c70234f8069e02d3a01a70012f9045c0043e08870 17 131071 7 127 11 2047 19 524287
def cc_44_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8026bc0b56119826c29361207070564be987447e8a3b091c828c4443e49fd44fe017e81378f952d4a704530128821322488223b9119888cb02648222df043a801400001 0xf2270024d0041e08830f2050620901d2601a48fc48806903e8a400944f02500249016b702d6a05acc0b588163702c62038bc0717465ae84b59196aa12d4495a68eb45034d40a9980d2e81a59034aa069440d2481a41012ba0256404aa80951010bc02174042e00859010aa3a1480428888500109a02114040f0081d058dc0b1a8163302c62078bc3b168662b03c52056dc0ad887dad0cb560369c06d340d3681a650349a069240d2281a4103472068c404a6809490128a0250404270084d010980212404228c8420108222100041e808350103c02074040a79038370680b17c162d82c57058a60ad7c15ad82b57056a64ad3c7da58fb47f06860697c0d2d81a57014a60693c0d2581a4703486068fc0d1d81a37034660257c04ad80957012a60253c04a58094701286024fc049d8093701266024bc049580927012460217c042d80857050a66e13c7c258f847370866e0fc941d9283737066020bc041580827030460207c040d8081a0102e02058040982d6f05ad60b59c16b182c6f058d60b19c163192c5f1f8b63f15fe22981b6f036da06dac0db501b67056cc06d940daf81b5b036ae06d4c0da781b4b0368e06d0c0d3782a6e034da0697c1d2f01a5b034b40695fd92b01a53034a40693c252701a4b034940691fd12301a4303484068fc0d1f01a3d012de025ac04b380963012be0256c04ab809530129e0252c04a3809430127e024ec049b809330125e024b404958192a01253dc4a00493809260124a02490049180921010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b40415808290104e020940411808210103e02078040e83d6e07ada0b1b40e3482c65038c20f1641e288cb6d096d232d9425b085a6d034d2169940d308aa5d154aa0e9281d230096d012d20259404b08086e010da021b00434808651b0c40218444300081e0103bbc5a004b20086c110c1bc120ec2202c6c078d1d1190163073168012c9b852004a212c5e078ba42da885b303b5e076ba12d241da081a59034a20e91875228095e252a40e52804a30081e0103a0b5b86eb50cd6605ac40f1740e2c83c55038a242da865b303b5e076ba0ed381da106a5d034b21a9540d2886a3d0d46a0257404ac80955012a2024e404988085d010b2021540428808390106202078040e80814de0b08a1501e2f83c5b078ae0f14f71af90b5b216ae46d4c1da783b4b0768e0ed0c552f81a5b154ae0694c052781a4b0748e0690c551f81a3b1546e068cc04af8095b012ae0254c04a78094b0128e0250c049f8093b0126e024cc04978092b0124e0248d142f9085b210ae8a14c04278084b0108e0610c8c1fa283b4506e460cc04178a82b0104e0208c040f8081b010340205c040b0081307ade0f5ac1eb383d63078de0b1b81e3583c6a078cfd51981e3182c62038be071780e2ef236f216d642d9c8db183b5f076ba0ed6c1dabf1355076a60ed3c1da683b4b096920ed1f81a283b43076822a9bc0d358aa67034c60696c1d2d01a59074ae0e9580d2981a510748e0e91b31228aa3f034762a8dc0d198096f012d60259c04b18095f012b60255c04a98094f0129a0252c1ca500949da2900251c04a300945012880250c04a08093f01276024dc04998092f012560249c04918086f010d60219c04318085f010b60215c04298084f0109a0212c0424808470108a0210c04208083f01076020dc04198082f010560209c04118081f0103c02077209c0093401078220c32014188240949806923592201a40d42900251318940092403adc075b41e3483c611f6ba42d54853701a6d054bc06948552301a45012dc425880c95009260103c020740eb701d6d0b8da0b1a42e3282c610b8ba1715465b684b69196ca12d847dae8db55034da069a40d3281a61034b20694404b680969012ca0258404ac80951010da021a4043280861010b202144040f0081d05adc175a82eb302d62018bc0317435ae84b590d6aa12d441da68eb45034d42a9981d2f01a5d0749c029240d2101a41012ba0256404aa80951010bc02174042e00859010aa2a1480428888500103c0207416370dc6a198cc0b1881e2f06c5a0d8ac0f14875ad0cb560369c06d340d2e81a550349a069240d2281a4103472068c404a6809490128a0250404270084d010980212404228c8420108222100040f0081d01029900e0dc1a0ec5f078b63b15c1e298fb5fc66b64ad5c7da983b4f1d6963ad1c1da181a5f034b60695c0d2981a4f014960691c0d2181a3f03476068dc0d198095f012b60255c04a98094f012960251c04a18093f01276024dc04998092f012560249c04918f85f370b66e15c7c298084f1d0960211c04219b83f250764a0dcdc198082f010560209c0c118081f0103602068040b80816010263b5bc1eb58ed6707ac63f1bf4a3592c671f8c60f17c762d8ec57078a606dbc0db581b6a036cfa0d980db181b5f076bc06d740dab81b55036a606d480da781b4b0368e06d0c0d3782a6e034d6069a80d33e7266034c6069880d2be6256034aa0693c252701a4b034940691f292301a4303484068fc0d1f01a3d012de025ac04b380963012be0256c04ab809530129e0252c04a3809430127e024ec049b809330125e024b404958192a01253884a00493809260124a02490049180921010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b40415808290104e020940411808210103e02078040e85d6d0baca171982e3282c5e038b40715816290db691f6c232d3425a48cb45096822a9b4553283a4d034920e9140d2080969012c20253404a48094501282021340424808450108202078040e80814 17 131071 7 127 11 2047 19 524287
def cc_44_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xab5055806a80950088db546a063109148889c140a89e540f0846fd12aba9334488a23fc91c86cde0c6f0037011a428b53a5a802d0096408b20057042b80154106c7c006c 0x2d6d01d6902d6501d610ec6d03c690cc6503c6102b6e02b6d02b5e02b520fb4a0cb4606a6d01a6906a6501a6106a3d06a350096d00969009650096100939009310086d0086900865008610081e0081d008140096c9d160088680086402c6c03c689c46402c600886800864088480084401d6f01d6e01d6d02c6f02c6b02c6702c6302c5f02c5d02c5b03c5902c57a045502c5302c5102b6f02b6d02b6b02b679f36502b6302b5f02b5d02b5b04b5902b579e35502b5302b519b34f0fb4b0fb4711b4301a6b02a6a01a6902a6702a6601a6301a6102a5702a56952550aa4f01a4b0aa4701a430aa3f01a3b0aa3701a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086b00867008630085f0085d0085b0285a00859088580085700856008550085400853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d008140093c99130088380083404a4c01a489824401a40088480084408828008240081a0081600d6e00d6d05c6d03c6905c6503c6106b6d04b6906b6504b6102b5d0db5502a6e01a6d02a5e00a5901a5201a5101a4a0aa460096e0096d0096c00969009650a96200961961600086d0086900865008610081e0081d02d6e05d6a05d6602d6205c6a05c6601c5e01c5d0cb5d04b590cb5504b5110b4d0eb4501a5d01a5901a5501a5101a4901a410095d00959009550095100949009410085d0085900855008510081e0081d01a3901a310081a0081602c6e06c6a06c6602c6203c5e0ec5a0cc5603c520db6a0cb6601b4e01b4d01a6d01a6501a4d01a4901a4501a4101a3901a310094e0094d0094c00949009450c94200941931400084d0084900845008410081e0081d02d6f0dd6b0dd6702d6302c6f0dc6b0dc6702c6310c5f9745b12c5710c5301b6f02b6e01b6d01b6701b6501b6301b6201b5f01b5b01b5a01b575935601b5301b4f01b4b01b4701b4301a679526601a6501a5f03a5e01a5b01a5a01a579425601a5301a5201a4f04a4e01a4b01a4a01a479224601a4301a4201a3f01a3e01a3d0096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092d0092b00929009270092500923009210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0182a00829088280082700826008250082400823008210081f0081e0081d02d6e01d6a01d6602d6205c6a05c6605c5605c550cb5d04b590cb5504b510eb4910b4102a5d01a5902a5501a510aa4d0aa450095d00959009550095100949009410085d00859008550085100849008410081e0081d02d6e01d6a01d6602d620cc5d03c590ec5503c510db6a0cb6606b5606b550cb4e10b4202a5d01a5902a5501a5106a3d06a350095d00959009550095100939009310085d00859008550085100839008310081e0081d11d6e02d6d04b6904b6102b560db5502a6e02a6d01a5901a510fa4a0fa460096e119620295a009560081e0081d04d6e01d6904d6201d6101d6002b6e02b6d0db5e04b590db5204b5110b4a10b460da6e01a690da6201a6102a5e02a5d10a4a10a460095e0d9520086e0d8620081e0081d10b640fa540094c8614008848008448b06c860600cd7c0ad7805d748c57010b640fa440097c851700095c8a15001d6e01d6d10c6d0ac690ac6510c6111b6d0ab690ab6511b6111b5d0db5502a6e02a6d02a5e01a5902a5201a5110a4a0aa460096d0096900965009610086e0086d0086c0081a00816008148705c860500dd6800d600095c089500aa4c00a400094c0894002c5f0dc5b0dc5702c5302b5f0db5b0db5702b5310b4f11b4b8534710b4302a5f01a5b00a5701a530aa4f01a4b0aa4701a430aa3f01a3b0aa3701a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0185b00857008531084f8404b83047108431183f8203b81037118330082f0282b00827008230081f0081b0081a00817008160081301d6f01d6e01d6d10c6f9046d0ac6b03c690ac6705c6510c6303c6102c5f0dc5b0dc5702c5311b6f8f36d0ab6b04b690ab6706b6511b6304b6102b5f8e35d0db5b0db578d35502b5310b4f11b4b8934710b4302a6f02a6e02a6d02a5f02a5e01a5b01a5901a5302a5201a510aa4f01a4b6824a0aa475824601a430aa3f01a3b0aa3701a330096f0096e0096d0096c0096b009690096700965009638816200961801600095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d 17 131071 7 127 11 2047 20 1048575
def cc_44_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x920223428801a1fe047b489dd206a1a99f1263c818e025f4897b045a889356a490891b124366cfca23b874ee003b010ec003a810cb3e255b082261bc98503e071a01a04024880012 0x4a3e04a320092d009250082d008250081a0081602c6d04c6502b6e01b6a01b6602b6203b5e0eb5a0ab5603b5204b4e01b4a01b4604b4202a6e02a620fa5a0aa5604a4e04a4202a3e02a3d0093e0093d0093c00939009350a93200931be1300092d009250083d0083900835008310082d008250081e0081d02d6f02d6b02d6702d6302c6f02c6d02c6b02c6a02c6702c6604c6504c5f04c5b04c5704c5302b6f02b6e02b6d02b5f03b5e02b5b02b5a02b57bf35602b5302b5202b4f04b4e02b4d02a6f02a6b02a6702a6311a5f0fa5b0fa575325304a4f04a4b04a4704a4302a3f02a3d02a3b01a3902a37bd23502a3301a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0283a00839088380083700836008350083400833008310082f0082b00827008230081f0081e0081d03c5903c510081a0081603d6e03d6d02c6d03c6902c6503c6103c5903c5105b6d02b6905b6502b610cb5d0cb5503b4a03b460aa6d01a690aa6501a610096e0096d0096c00969009650d96200961bb1600086d0086900865008610081e0081d02c6e0dc6a0ac6602c6203c5e01c5a01c5603c5206b4d01b4906b4501b4110a6a0aa6603a5e03a5203a4e03a4d06a3a06a360094d00949009450094100929009210084d0084900845008410081e0081d03d6f03d6b03d6703d6303c6f02c6e03c6b03c6a03c67ba46603c6302c6203c5f03c5e03c5d0cb6f04b6b0cb6704b6303b5b03b5a04b5903b5703b5603b5303b5103b4703b46b43459b26f10a6b10a6712a6303a5f03a5d03a5b03a575b25503a5303a4f03a4d03a4b01a4903a47b924503a4301a4104a3f0ca3b0ca3704a330096f0096b00967009630095f0095b00957009530094f0094d0094b00949009470094500943009410093f0093b00937009330092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084d0084b0384a00849088480084700846008450084400843008410083f0083b00837008330082f0082b00827008230081f0081e0081d04d6e04d6d03c6903c6110b6e04b6d02b5e02b520cb4604b450fa5d10a550086e108620483a008360081e0081d04d6e04d6d05c6d02c6905c6502c6105c5d05c5502b6d03b6902b6503b6104b5904b510aa6d01a690aa6501a610fa5d0da550096d00969009650096100959009510086d0086900865008610081e0081d0081a0081602d6e05d6a05d6602d6200c5e00c5d04b6a0cb6603b5e03b5d03b4e00b4903b4203b4106a5d01a5906a5501a5103a4d0ea450095e0095d0095c00959009550c95200951b51500085d0085900855008510081e0081d04a3e04a320081a0081604c5d04c5502b6e0db6a0ab6602b6201b5e06b5a06b5601b5203b4e01b4a01b4603b420ea5a0aa5604a4e04a4204a3e04a3d0093e0093d0093c00939009350a93200931b31300083d0083900835008310081e0081d0ed6f03d6b0ed6703d6304c6f04c6b04c6a04c67b746604c6303c5f03c5e04c5d04c5704c5503c5303c5204b6f02b6e04b6b04b6a04b67b636604b6302b6204b57b435604b5503b4f03b4e03b4d0fa6f9726b11a670fa6303a5f0ea5b0ea5703a5304a4f04a4b04a4704a4304a3f04a3d04a3b01a3904a37b223504a3301a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0483a00839088380083700836008350083400833008310082f0082b00827008230081f0081e0081d05d6d05d6505c6605c6502c5e04c5a04c5602c520cb6d0cb6503b4d02b4903b4502b410da690fa610aa4d01a490aa4501a4100969009610094d00949009450094100869008610084d0084900845008410081e0081d02d6e02d6204c5e04c5d0cb6604b650fb5e04b5d03b4e03b4210a4d0fa450095e0f9520493a009360081e0081d04d6e04d6d02c6e03c6902c6203c6102c6002c5e0cc5902c520cc510cb6e03b690cb6203b6104b4e04b4d0fa5d10a5510a3d0fa350094e0c9420086e0c8620081e0081d02d6e0ad6a0dd6602d6204c5d01c5904c5501c5103b5d01b5903b5501b510aa6e0fa6206a5606a550ea4a0aa4606a3a06a360095d00959009550095100929009210085d00859008550085100829008210081e0081d0cd6e0fd6a0cd660fd6204c5e04c5d0fb6a0cb6603b5e03b5d03b4e04b4903b4204b4112a5d0ca590ca5512a5112a4d0ea450095d0095900955009510085e0085d0085c0081a008160ec6c00c600096c089600cb4800b400093c089300ec5f03c5b0ec5703c530cb5f04b5b0cb5704b5303b4f04b4b00b4703b430fa5f12a5b8a2570fa5303a4f0ea4b0ea4703a4304a3f0ca3b0ca3704a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230f85fab05baa0570f8530084f0484b00847008430083f0383b00837008331282fa902ba8027128230081f0081b0081a0081700816008130cd6f02d6e0fd6bb056a0cd6705d660fd6302d620ec6f03c6b0ec6703c6304c5f04c5e04c5d0cb6f04b6baf36a0cb67ae36604b6303b5f03b5e03b5d03b4f03b4e04b4b04b4903b4303b4204b410fa6f12a6b892670fa6312a5fad25d0ca5b01a590ca5706a5512a5301a5103a4f7124d0ea4b0ea475a24503a4304a3f0ca3b0ca3704a330096f0096b00967009630095f0095e0095d0095c0095b00959009570095500953ac15200951a71500094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d03d6e03d6d02c6d03c6902c6503c6103c5903c5102b6d04b6902b6504b6104b5904b5103b4a03b460aa6d01a690aa6501a6111a5d0da550096d0096900965009610086e0086d0086c00869008650d86200861088600085d008550081e0081d03c5d04c5502b6e0db6a0ab6602b6203b5e01b5a01b5603b5204b4e01b4a01b4604b4210a6a0aa6603a5e03a5204a4e04a4203a3e03a3d0093d0093900935009310083e0083d0083c00839008350a83200831088300082d008250081e0081d03c5f03c5b03c5703c5304b5f04b5b04b5704b5303b4f03b4b03b4700b4311a5f10a5b10a577d25303a4f03a4b03a4703a4304a3f04a3b04a3704a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009231885f1085b10857188530084f0084b00847038430083f0083b00837048331882f1182b11827188230081f0081b0081a00817008160081303d6f03d6b03d6703d6304c6f04c6b04c6704c6303c5f03c5d03c5b03c5a03c5703c5604c5503b6f02b6e03b6b03b6a03b67a536603b6302b6203b5f03b5e03b5d03b4f04b4e03b4d11a6f10a6b10a677c26303a5f03a5b03a5703a5304a4f04a4b04a4704a4303a3f03a3d03a3b01a3903a37a423503a3301a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b0393a00939a31380093700936009350093400933009310092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081d02c5e02c520081a0081602d6d01d6902d6501d6102c6e02c6d02c5e02c520cb6d04b690cb6504b6105a6d01a6905a6501a6102a5a02a560aa4d0aa450096e0096d0096c00969009650e96200961a11600086d0086900865008610081e0081d12d6e02d6d02b6e02b6d04b5902b510fb4a0fb4601a6901a6102a560da550086e128620285a008560081e0081d 18 262143 7 127 11 2047 20 1048575
def cc_44_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4e0ad282b4a02d280b4a02d084b3e0aadc49dfb25a3b910b226bb824edf32c756edb5c05e7e168a255e8938be40fa8f2a238688d0a22c6f87cea1b2805ca013874186c050200028 0x385c028540592800924db348da3400093c059300286c0386402c5f02c5e03c5b03c5900c5702c5302c5203c5102b5f0db5b0db5702b5303b4f0eb4b0eb4703b4302a5f0da5b0da5702a5303a4f0ea4b0ea4703a434b23f4123b35237142330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0385b00857008530084f0284b0084700843e303fe203bdf037de033dd02fdc02bd9027d80230081f0081b0081a008190081700816008130581103d6f03d6e03d6d02c6f02c6e02c6d02c5f02c5e03c5b03c5902c5302c5203c5105b6fe536d05b6b04b6905b6705b6505b6304b6102b5f0db5b0db5702b5303b4f0eb4b0eb4703b4305a6fe426d05a6b01a6905a6705a6505a6301a6102a5f0da5b0da5702a5303a4f0ea4b0ea4703a434a23f4023b34237132330096f0096e0096d0096c0096b009690096700965009630596200961d71600095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086e0086d0086c0086b008690086700865008630586200861088600085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c5f02c5b02c5700c5302b5f02b5b02b5702b5303b4f03b4b03b4703b4302a5f02a5b02a5702a5303a4f03a4b03a4703a4304a3f04a3b04a3704a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c6e02c6a02c6602c6203c5e03c5a03c5603c5202b6e02b6a02b6602b6203b5e03b5a03b5603b5202b4e02b4d06a4d01a4906a4501a4112a3d0ca390ca3512a310094d0094900945009410093d0093900935009310084d0084900845008410083d0083900835008310081e0081d02c5f02c5b02c5700c5302b5f02b5b02b5702b5303b4f03b4b03b4703b4302a5f02a5b02a5702a5303a4f03a4b03a4703a4312a3f0ca3b0ca3712a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c5f02c5b02c5700c5302b5f02b5b02b5702b5303b4f03b4b03b4703b4301a5f01a5b01a5701a5301a4f01a4b01a4701a4301a3f01a3b01a3701a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c6e01c6a01c6602c6203c5e01c5a01c5603c5206b4d04b4906b4504b4102a6e02a6a02a6602a6203a5e03a5a03a5603a5202a4e02a4d0aa3e11a3a0aa3611a320094d0094900945009410092d0092900925009210084d0084900845008410082d0082900825008210081e0081d02c5f02c5b02c5700c5302b5f02b5b02b5702b5303b4f03b4b03b4703b4302a5f02a5b02a5702a5303a4f03a4b03a4703a4311a3f0aa3b0aa3711a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c5f02c5b02c5700c5302b5f02b5b02b5702b5303b4f03b4b03b4703b4302a5f02a5b02a5702a5303a4f03a4b03a4703a434923f3f23b32237112330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857028530084f0084b00847038431d83f1d83b1d8371d8331d82f1d82b1d8271d8230081f0081b0081a008190081700816008130281102d6f02d6d02d6b02d6a02d6702d6603d6502c6f02c6e02c6d02c5f03c5e02c5d02b6f02b6b02b6702b6303b5f03b5b03b5703b5302b4f02b4d02b4b02b4a04b49d534802b4702b46d4345d334402b4302b4102a6f02a6b02a6702a6303a5f03a5b03a5703a5302a4f02a4d02a4b02a4a01a49d224802a4702a46d1245d024402a4301a414823f3e23b31237102330096f0096b009690096700963009610095f0095b009590095700953009510094f0094d0094b0294a00949cf1480094700946009450094400943009410093f0093b00937009330092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084d0084b0284a00849088480084700846008450084400843008410083f0083b00837008330082f0082b00827008230081f0081e0081d02d6d02d6902d6502d6102c6e02c6d02c5e02c5205b6d03b6905b6503b6102b5a02b560cb4d0cb450aa6d01a690aa6501a610096d0096900965009610086e0086d0086c00869008650e86200861088600081e0081d02d6e01d6a01d6602d620ec5d03c590ac5503c5106b5d01b5906b5501b5102a6e02a6202a5e02a5d0fa4a0aa4606a3a06a360095d00959009550095100929009210085d00859008550085100829008210081e0081d02c5f02c5b02c5702c5300b5f02b5b02b5702b530cb4f04b4b0cb4704b4302a5f02a5b02a5702a537324f0fa4b0fa4712a4304a3f0ca3b0ca3704a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0085b00857028531d84f0f84b0f8471d8430083f0c83b00837008331282f1d82b1d827128230081f0081b0081a00817008160081302d6f02d6e02d6d02c6f02c6b02c6702c6302c5f02c5d02c5b03c5902c57cd45502c5302c5102b6b02b6a04b6902b6702b6602b6302b6102b5702b56c93550cb4f04b4b0cb4704b4302a6f02a6d02a6b02a678e26502a6302a5f02a5d02a5b01a5902a57cc25502a5301a517224f0fa4b0fa4712a4304a3f0ca3b0ca3704a330096f0096b00967009630095f0095d0095b0295a00959cb1580095700956009550095400953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d00d6e00d6d05c6d03c6905c6503c6102b6e02b6d02b5e00b5902b5202b5104b4a0cb4606a6d01a6906a6501a6102a5d0da550096d0096900965009610086e0086d0086c00869008650c86200861088600081e0081d02d6e05d6a05d6602d6205c6a05c6604c5e04c5d03b5d02b5903b5502b5104b4904b410aa5d01a590aa5501a5110a4d0ea450095d00959009550095100949009410085d00859008550085100849008410081e0081d04c6d04c6501b6e06b6a06b6601b6203b5e0eb5a0ab5603b5202b4e01b4a01b4602b420da6a0aa6604a4e04a4204a3e04a3d0093d0093900935009310083e0083d0083c00839008350a83200831088300081e0081d02c5f0dc5b0dc5702c5302b5f00b5b04b5702b5304b4f04b4b04b4704b4302a5f0da5b0da5702a5310a4f6a24b11a4710a4304a3f04a3b04a3704a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230085f0d85b00857008531084f1884b18847108430083f0083b00837028331882f1182b11827188230081f0081b0081a00817008160081302d6f0dd6b0dd6702d6302c6f02c6e04c6d04c6704c6502c6302c6204c5f04c5b04c5a04c57af45604c5304b67c936604b6504b5f03b5e04b5b04b5a04b57c835604b5303b5202b4f02b4e02b4d02a6f0da6b0da6702a6310a5f6925b11a5710a5304a4f04a4b04a4704a4304a3f04a3d04a3b01a3904a37c723504a3301a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b0493a00939c61380093700936009350093400933009310092f0092b00927009230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081d02d6e04d6a04d6602d6205c6a05c6605c5605c5502b5d03b5902b5503b510cb4d0cb450aa5d01a590aa5501a510ea4910a410095d00959009550095100949009410085d0085900855008510081e0081d04d6d01d6904d6501d610ac6d03c690ec6503c6102b6d01b6902b6501b6106a6606a650da5a0aa560aa4e10a4206a3a06a360096d00969009650096100929009210086d0086900865008610081e0081d04d6e04d6d10c6d0cc690cc6510c6102b6e02b6d02b5e04b5902b5204b5110b4a0cb4612a6d0ca690ca6512a6112a5d0da550096d0096900965009610086e0086d0086c0081e0881d04d6f04d6e04d6d10c6fc446d0cc6b03c690cc6705c6510c6303c6102c5f0dc5b0dc5702c5302b6f02b6e02b6d02b5f02b5e04b5b04b5902b5302b5204b510cb4f04b4bb734a0cb47ae34604b4312a6fc326d0ca6b01a690ca6706a6512a6301a6102a5f9f25d0da5b0da578d25502a5310a4f12a4b5d24710a4304a3f0ca3b0ca3704a330096f0096d0096b00969009670096500963009610095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230086f0086e0086d0086c0086b00869008670086500863c206200861088600085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081d02c5e02c520094d009450084d008450081a0081602d6e02d6a02d6602d6202c6e02c6202c5e02c5d02b6a02b6603b5d04b5903b5504b5104b4904b410aa5d01a590aa5501a5111a4d0ea450095e0095d0095c00959009550e95200951c01500094d009450085d0085900855008510084d008450081e0081d 18 262143 7 127 11 2047 20 1048575
def cc_44_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe74a72a238d11bc94cf9de06eec87746bba34051a028d014484a240502224180e6f4649dae4817004a8203ab31d008c840542010b304878063c020201000080004000004 0x12c7c02638046df0036e10027c00d3c0169d0034e002a6c06d3200e9701d4a80097c044b80224a001248ff07c004380020a1e604801c6400e2a00ad100548808948004a2002121e40880296c084b200e5701f2a81494c790a20220600102804c580962a006d60236a802a7c0853a00e9b01f4c802a5c00d2c3f4950034a008958004aa0224a001248008587e02a0020a1e204802c5f0162d80b15c058a602b5f015ad80ad5c056a604b4f025a5812d1c0968601a5f00d2d80695c034a601a4f00d2580691c0348601a3f00d1d8068dc014660095f004ad80255c012a60094f004a580251c012860093f0049d8024dc012660092f0049580249c012460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c01046008170040b002054218be0dc5b06e2b84314c096be04b5b025ab812d4c0969e04b4b025a3812d0c034be01a5b00d2b80694c0349e01a4b00d2380690c0347e01a3b00d1b8028cc012be0095b004ab80254c0129e0094b004a380250c0127e0093b0049b8024cc0125e0092b0049380248c010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0102e008160040a80f17c078b603c5701e29812d7c096b604b57025a980ed3c0769603b4701da180697c034b601a5700d2980693c0349601a4700d218068fc0347601a370051980257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc01256009270049180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c008150762f83f16c1d8ae0fc53025af812d6c096ae04b53025a7812d2c0968e04b4300d2f80696c034ae01a5300d2780692c0348e01a4300d1f8068ec0346e00a33004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040b8020580102af416c0e4b00021b0110c004b48095a2006920234881c948790a202212001088f645f7aa2dbcd15de28a604b5f025ad812d5c096a604b4f025a5812d1c0968601a5f00d2d80695c034a601a4f00d2580691c0348601a3f00d1d8068dc014661c95f0e4ad87255c392a61c94f0e4a587251c392860493f0049d8024dc012660192f0049580249c012460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c03034008170040b002054010270256f80ab5bf959df6ac604c6f0263581319c098c604c5f0262d81315c098a601b6f00db5806d9c036c601b5f00dad806d5c036a601b4f00da6806d2c0369401b47025a3006d14034de02a6e00d36be89b0034d601a6a00d33866998034caf926400d31806988034be03a5e00d2ebe0970034b601a5a00d2b84e958034aaf725400d298069480349e04a4e00d268068fc0347c01a3d004b78025ac012ce00963004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024b4012560192a004948224a00124e00926004928024900124600921004378021ac010ce008630042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b4010560082a004148020a00104e0182600412bc009001046008210040b8020580102b4245fa0a2dcfd15e728a73735f9a9adcd0d5e666a73234f989a5cbcd1e5a6872c25f9592dca495e4e4a72524f91925c8891e424871a23f8991dc0c8ddde4660095f004ad80255c012a60094f004a580251c012860093f0049d8024dc012660092f0049580249c012460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c01046008170040b00205405adc02d6a016b300b5880b8ba03c5902e2a80f144056dc02b62015af00ad741d6940cb460352e8069640d4aa01a51004ae802564012aa009510042f002174010b8008590042a832148010a2088500040f0020740103400816016b70075a803acc02d6202e2e8071640b8aa01c51035ae812d640d6aa04b510153700a988054bc02a5d0752502a918012bc0095d004ae002564012aa0a952004a8bb0540010ba008590042a8021440103c0081d016b780b5b805ada02c6b0163500f1a4058ce02c660163180b184058ae02c5602e2a80adbc056d602b67015b180ad7c056ba02b5b025ac80ad5dda6aa02b53015a880ed3c1d6960eb4701da180a9bc054d602a670153180a97c054ba02a5b00d2c80a95dd64aa02a5300d2880e93c1d4960ea4701d219348fc86476392370c1198025bc012d600967004b180257c012ba0095b004ac80255c012aa00953004a880253c0129600949004a380250c012820093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042e80216c010b2008570042a80214c010a20084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040f0020740103400816016370171a80b8cc02c620162f00f168078ac02c5206db5032d98076bc03b5201da700ed340d49a01a49035228069040129c0094d004a60025240128a0c942004a0ba45000109a00849004228021040103c0081d00e370171a80b8cc01c620162f007168038ac02c52035a6812d240d68a04b4106d3502a998074bc03a5201d2700e9340129a00949004a28025040109c0084d004260021240108a0a842004208221000103c0081d016b780b5b807ada03d6701eb280b58c05ac403c6702e3300f194058be02c5e0162e80adbc1b6d60db67015b180ed7c076b603b5701da980ed3c0769a03b4b025a480ed1dd068a03b4301da080a9bc1b4d60da670153180e97c074b603a5701d2980e93c0749a03a4b00d2480e91dce48a03a4300d209308fc84476382370b9198025bc012d600969004b380258c012c20095f004ad80255c012a60094f004a680252c0129200947004a280250c012820093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042d80215c010a60084f0042680212c01092008470042280210c010820083f0041d8020dc010660082f0041580209c010460081f0040f00207407ada02d6901eb280b584058da03c690163280f1840b6cc05b6506dad032d581d6940cb46035368069a40d4ca01a610651c84a8c4012da00969004b2802584010da00869004328021840103c0081d01eb68075a407aca01d61016368071a4058ca01c61035b6812da40d6ca04b6102d330169941b4b40aa560752502a9181547c11a32004b68025a4012ca00961004368021a4010ca008610040f0020740b27000934709263809000129805940 17 131071 7 127 11 2047 21 2097151
def cc_44_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x880042c2a1601050c69b2344119e08cf00650532801881892644685220290c0884043f061ec18f2086f1437801bc00de006d0436801a4209280136c068601c30080c0008 0x95be012de00b6e804b700553e0069c0012f8089708f03e0021c0098b012c54015ae012d60256a802b5000d2c02a950112b0009540042c47015240adf1f56b8eab3c6d58c098de04c6b0263381318c098be04c5b0262b81314c096de02b6e025b5812da8096ce19b66025b180ad88096be03b5e025ad812d68096ae13b56025a980ed480369e01b4e00da682a9bc034d60aa6700d3182a97c034b60aa5700d2980692c0949401a49025238129180348601a410251b8128d80d46a0096f004b580259c012c60095f004ad80255c012a60094f004a580251c012860093f0049e8024ec01272009370049a8024cc012620092f0049580249c012460086f0043580219c010c60085f0042d80215c010a60084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c01046008170040b002054054d801a6808532006980074b801a5807d2a006940198f804c7008d3e0069e00b4e801a70004be0225c22e0f8008700262c033150036b011b540152e006960234a801a50044ac002550010b1150548cab7c615ae2cacf14563066378131ac198ce04c630662f81316c198ae04c5300db7806dac036ce01b6300daf806d6c036ae01b5300da7812d380369a01b4700da2806d0c0368401a6f015370069ac034d401a670cd3300698c034c401a5f01d2f00696c034b401a5709d2b00694c034a401a47035230069140347e01a3e00d1e8025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125a0092b0049480249c0124a00923004908021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc0105a0082b0041480209c0104a008230041080205c0102c00815016360431a00d8c802c600762c00f1400129808940850260021001b8f002c7001e2e03f1600d8a803c50004a602250212098008400049e0224c2100780083009db4420d8001078088300363e0171e00b8e910470004be0225c001298089408783e0021c20e09800840015a00068c001278089308301e0020c20c69014b400041e0220c0218f002c7007e3400f180058b90d4580362a00b140096b00cb5400d2c02a950112b000954004a6022500010b10c054828260021002b6d908360004360221820c69015b4402524032910032900a94404424002112148bf0945b83a2bc1514c2b6be15b5b0adab856d4c2b69e15b4b0ada3856d0c194be04a5b0652b81294c1949e04a4b0652381290c0347e00a3b0051b8028cc152be0195b054ab80654c1529e0194b054a380650c0927e0093b0049b8024cc0925e0192b0049380648c010be0085b0042b80214c0109e0084b0042380210c0107e0083e0041e8020ec0106e008350041981a0c80105e0082b0041380208c0103e0081b0040b80204e24adf1156b872b3c2d58c0d8de02c6e036358671a80d8ce06c660363180b1880d8be03c5e0362d84f1680d8ae06c560362980f148196de04b6b065b3812d8c196be04b5b065ab812d4c0369e01b4e00da682a9bc034d60aa6700d3182a97c034b60aa5700d2981293c0949c04a4d0251f8128f80347601a3900d198128c8034620096f004b580259c012c60095f004ad80255c012a60094f004a7002534012980094b004a480251c0128a00943034a1002504112800093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042d80215c010a60084f03427002136080980084b0042480211c0108a0084300421002104010800083f0041d8020dc010660082f0041580209c01046008170040b002054054f810a74015360069a0214c801a6001d2e03a9501125000924004143d8090054f80da7401d3603e990074b801a5807d2a0069401125000924004143d409003ac001c60004b6022581e80d8008607a0b604e590052b80d95401ca603a5101103000814 17 131071 7 127 11 2047 21 2097151
def cc_44_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fd77384ee61ddca63b90c81131d216203f76a7ae80e89a9b73433c64610d0b51a15a9f27d704b8848a1a0fa341c0683427c5a5c0a421114681e8802fda84fa006a6a06cd001190010200004 0x162f80b16c058ae00c53015af80ad6c056ae02b5301da780ed2c0768e03b430152f80a96c054ae02a5301d2780e92c0748e03a430251f8128ec0946e04a33004af80256c012ae00953004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040b8020580102a02c5f0162d80b15c018a602b5f015ad80ad5c056a603b4f01da580ed1c0768602a5f0152d80a95c054a603a4f01d2580e91c0748612a3f0651d8328dc254660095f004ad80255c012a60094f004a580251c012860093f0049d8024dc012660092f0049580249c012460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c01046008170040b002054058be02c5b0162b80314c056be02b5b015ab80ad4c0769e03b4b01da380ed0c034be01a5b00d2b80694c0349e01a4b00d2380690c0347e01a3b00d1b8068cc012be0095b004ab80254c0129e0094b004a380250c0127e0093b0049b8024cc0125e0092b0049380248c010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0102e008160040a80b17c058b602c570062980ad7c056b602b57015a980ed3c0769603b4701da180a97c054b602a570152980e93c0749603a4701d218468fc154760aa3708d1980257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc01256009270049180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c008150162f80b16c058ae00c53015af802d6c016ae00b5301da7802d2c0168e00b430152f80a96c054ae02a5301d2780e92c0748e03a430a51f8528ec2946e14a33014af80a56c052ae0295301ca780e52c0728e039430a49f8524ec2926e149338e097c544ae1824efc1230042f80216c010ae008530042780212c0108e008430041f8020f4010760283a0041b8020d80106a00833004178020ac0104e008230040f80206c0102e00813016b780b5b405ad602d6a016b380b59807aca02c6f0163700b1b4058be03c5e0162e80adbc056d602b67015b180ed7c076b603b5701da980ad3c0569a02b4b015a5012d267c69002b47015a3056d167a68802b43015a080a9bc054d602a670153180e97c074b603a5701d2980a93c0549a02a4b015250069267849002a470152305e9167648802a4300d20c6c8fe284770b2377d9198025bc012d600967004b180257c012b600957004a980253c0129a0094b014a50025241129000947004a30025140128800943004a08024fc0127600937004998024bc0125600927004918021bc010d6008670043180217c010b6008570042980213c0109a0084b004250021240109000847014230021167408800843004208020fc0107600837004198020bc01056008270041180205c0102c008150162f80316c018ae00c53015af80ad6c056ae02b5307da7852d2c1f68e14b430052f80a96c054ae02a530052780292c1948e00a430651f8128ec1946e04a33014af80a574052b6029570f4aa80a54c2929e1294b0a4a384a50c2927e0f93b07c9b84a4cc0925e0c92b0649381248c010be0085b0042b80214c0109e0084d0042580211c0108a008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813016b780b5b805ada02c6f0163580b19c058c602c5f0162e80b16c078b202c5709e2a80b14c058a202b6b015b5012da4056ce02b66015b180ad84056ae02b560adaa832d3c096960cb47025a180a9bc054da02a6b0153387a994054c602a5f0152e80a96c034b202a570bd2a80a94c034a214a4f07d2583e91c2548604a3f0651d8328dc094660096f004b580259c012c60095f004ae80256c012b200957004aa80254c012a20094f004a580251c012860093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042e80216c010b4008590042c00215c050ac008559c02a00214c010a20084f0042580211c010860083f0041d8020dc010660082f0041580209c01046008170040b002054058be0dc5b06e2b80b14c056be00b5b025ab80ad4c0969e04b4b025a5012d1c2968c04b430052f80296c1b4ae00a530852785292c2948e10a430151f8028ec0146e00a33014af83656c1b2ae02953084a785252c2328e109430249f8124ec0926e0493308c978664ac2324e199230042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020b401056008270041280208c0103e0081b0040b80204c05ade0dd6b06eb380b58c058de02c6e0263681319c098ca02c630163101317c098b604c5a0262b853158098a604b670adb3012d94096be03b5e025ad812d68096ae13b56025a980ed480569e02b4e015a680a9bc1b4d60da670153184297c294b611a570852981293c0949604a47025218128fc0947a04a3b00d1c8128dc2f46a04a3300d188025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127a0093b0049c8024dc0126a00933004988024bc0125600927004918021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107a0083b0041d0020e401070008370241b0020d66c06800833004188020bc01056008270041180205c0102c00815026b78135b809ada10c6f09e368331ac078d20cc6702e3284318c078c202c5f06e2d83715c058a602b6f015b700adb4056be02b5e025ad812d64056a602b52025a8832d3c0969614b4a065a3852d180968612a6f0bd368329ac034d20ca670353284a98c034c202a5f0f52e83696c1b4ae19a550152984293c2549614a47085218128fc194760ca37025198025bc012da0096b004b480259c012ca00963004b080257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125600927004918021bc010da0086b0043480219c010ca008630043080217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c00815016b780b5ac05ace02d630163780b1b4058d602c6a0163380b198098ca04c5f0262d81315c098a602b6f015b700adb4056be03b5e015ad80ad68056ae13b56015a980ad480569e04b4e015a680a9bc054d602a670153184697c1f4b60fa570a52981293c0949604a470252180a8fc0547a02a3b00d1c80a8dc2f46a02a3300d188025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127a0093b0049c8024dc0126a00933004988024bc0125600927004918021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107a0083b0041c8020dc0106a00833004188020bc01056008270041180205c0102c0081501eb780f5ac07ace03d6301e3780b1b8078d603c6a01e33867198078c602c6201e2f80f178078ba0cb6f025b5832d9c096c603b5b01dad012d64076ae03b5601da980ed440768e03b4609da28529bc214d610a670953180e97c074ba03a5b01d2b87a954074a603a4f01d2680e92c0349203a470bd2280e90c0348204a3f0651d8328dc094660096f004b580259c012c60095f004ad80255c012a60094f004a680252c0129200947004a280250c012820093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042e80216c010ae008550042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180205c0102c00815076b780f5ac1dace03d63026378131ac098d404c670a63301318c078be03c5e0262e81315c098aa03c5301e29012dbc056dc04b6b025b5012d9c296cc04b63015b1012d5c276ac04b5501da780ed380769a0fa6f0a53584699c1f4c603a5f0752d83a95c074a604a4f0252581291c0948604a3f0251e8128ec0347204a370bd1a8128cc034620096f004b580259c012c60095f004ad80255c012a60094f004a580251c012860093f0049e8024ec01272009370049a8024cc012620092f0049580249c012460086f0043580219c010c60085f0042d80215c010a60084f0042680212c0108e00845004218020fc0107a0083b0041c8020dc0106a00833004188020bc01056008270041180205c0102c0081507e2f84f16c278ae0fc53075af80ed6c1d6ae03b53025a7802d2c0168e00b430652f81296c194ae04a5301d2780292c0148e00a4301d1f8128ec0146e03a3307caf84a56c292ae0f95309ca784a52c2728e1294301c9f83a4ec1d26e03933024978324ac1924e049230042f80216c010ae008530042780213401096008470042280210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c19ade02d6e07eb58535a819ace05d6607eb180b5881d8de03c6b0763380f18c098be04c5e0262e832dbc096d614b6a065b3852d98096c603b5f01daf00ed740769e03b4e025a5812d240768603b42025a083e9bc254d614a6707d3184a97c2f4ba0ca5b00d2c83295c0d4aa12a5300d2880e93c3d49a0ea4b0752384e9140748604a3f0651d8328dc094660096f004b580259c012c60095f004ae80256c012b200957004aa80254c012a20094f004a580251c012860093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f09c2f002176600b80085b0042c80215c010aa0085300429002144010a00084f0042680212c0108e00845004218020fc0107a0083b0041b8020d4010660082f0041580209c01046008170040b002054078be03c5b01e2b80f14c096be04b5b025ab812d4c0769e03b4d01da580ed280768e03b46025a2802d0c294be10a5b0852b85294c0749e00a4b0052380290c0947e00a3b0051b8028cc232be1095b084ab85254c0729e0394b01ca380e50c0927e0493b0249b8124cc2325e1a92b08c9386a48c010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082d0041580209c0104a008230040f80206c0102e0081301eb780f5ac07ace03d63026378131ac098ce04c6301e2f80f174078b603c5a01e2b80f158098aa03b6f015b700edac076d403b670cdb300ed8c056c403b5f01daf00ed740769e04b4e01da68469bc214d610a670a53180e97c074b603a5701d2981293c0949604a470252180e8fc0747a03a3b00d1c80e8dc2f46a03a3300d188025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127a0093b0049c8024dc0126a00933004988024bc0125600927004918021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107a0083b0041d0020e4010700083701c1b0020d65c06800833004188020bc01056008270041180205c0102c0081500eb78075b803ada02c6f0163580b19c058c602c5f0162e80b16c078b202c5709e2a80b14c058a202b6f015b680adac056ce1eb65015b180ad7c056ba02b5b025ac80ad5c2b6aa02b53015a8852d3c1f6960fb4708da18069ac054d401a690153380a998034c601a610152b80a9582f4aa0aa4f00d2582a91c034860aa3f00d1d82a8dc034660096f004b580259c012c60095f004ae80256c012b200957004aa80254c012a20094f004a580251c012860093f0049d8024dc012660092f0049580249c012460086f004368021ac010ce008650043180217c010ba0085b0042c80215c010aa008530042880213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c00815016b78375ac1bace02d63016378371ac1b8ce02c630862f85316c258ae10c5300db780adb8036da01b6700db2806d8c036c401b5f00dad806d68036ae14b5600da9806d3c0369601b4700da180699c2f4cc01a6500d2f80e978034b601a5a00d2b84e958034a601a5200d278129380349601a4a00d238569180348601a4200d1f8068f80347a0096f004b580259c012c60095f004ad80255c012a60094f004a580251c012860093f0049d8024dc012660092f004968024ac01252009270049280248c012420086f0043580219c010c60085f0042d80215c010a60084f0042580211c010860083f0041e8020ec0106e00835004198020bc0105a0082b0041480209c0104a008230041080205c0102c0081500e2f80316c018ae00c530a5af842d6c296ae10b53015a7836d2c1b68e02b430bd2f84696c2f4ae11a530152783692c1b48e02a430851f8468ec2946e10a33014af80256c012ae00953014a780652c0128e019430549f8064ec1526e01933054978064ac1524e019230042f802174010b6008570042a80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c03ade01d6e00eb68431bc278da0ac6b01e3482b19c0b8ca10c6301e3080b17c1b8b60dc5701629846dbc2b6da0ab6b025b482ad9c0d6ca11b63025b080ad7c3d6ba0db5b06dab866d54056a610b4f08da5852d1c2168602a6f0153700a9b4054be02a5e00d2d806964034a602a5200d2882a93c0349614a4a05523852918034860aa3f00d1d82a8dc034660096f004b68025ac012d200967004b280258c012c20095f004ad80255c012a60094f004a580251c012860093f0049d8024dc012660092f0049580249c012460086f0bc370021b6540d80086b0043480219c010ca0086300431002184010c00085f0042e80216c010ae008550042980213c0109600847004218020fc0107600837004198020bc0105a0082b0041380209401046008170040b002054058be02c5b0162b80b14c056be02b5b015ab80ad4c2569e0fb4b07da3852d0c034be01a5d00d2d806968034ae02a5600d2a80294c0349e01a4b00d2380690c0347e01a3b00d1b8068cc052be0095b004ab80254c2929e0f94b07ca385250c2927e1293b0949b8524cc0325e0092b0049380248c010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081d0040d80205c0102a00813016b780b5ac05ace02d630163780b1ac058ce02c630962f83f16c1f8ae14c5300db7806db4036d601b6a00db380ad98036ca01b5f00dad806d5c036a601b4f00da5806d1c0368601a6f015370069b4034be03a5e00d2d806968034ae13a5600d298069480349e04a4e00d258069280348e15a4600d218069080347e01a3e00d1e8025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125a0092b0049480249c0124a00923004908021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc0105a0082b004150020a4010500082700c1300209650048008230041080205c0102c0081501e2f80f16c078ae03c530a5af842d6c216ae14b5300da7802d2c0168e00b430a52f84296c214ae11a5301d2780e9340749603a470f52280e90c2f47e11a3b0bd1b8468cc152be0195b054ab80654c0129e0194b01ca380650c0127e0093b0549b8024cc1525e0192b0549380648c010be0085b0042b80214c0109e0084b0042380210c0107e0083d0041d8020dc0106a00833004178020ac0104e008230040f80206c0102e0081301eb780f5ac07ace03d6301e3780b1b8078d603c6a01e33867198078c602c6200e2f807178038ba14b6f085b5842d9c236c603b5f01dae80ed6c076ae1eb5501da980ed3c0769a03b4b025a480ed1c2b68a03b4301da082a9bc034d60aa6700d3180696c074b401a5901d2b80e958034a601a5101d2380e9182748a0aa3f00d1d82a8dc034660096f004b580259c012c60095f004ad80255c012a60094f004a680252c0129200947004a280250c012820093f0049d8024dc012660092f0049580249c012460086f0043580219c010c60085f0042d80215c010a60084f0042680212c01094008490042400211c0708c008459302200210c010820083f0041d8020dc010660082f0041580209c01046008170040b0020541d8be03c5b0762b80f14c1f6be14b5b095ab83ed4c0769e0eb4b075a380ed0c034be01a5b00d2d00695c294ac01a5300d2780292c0348e01a4300d1f8068ec0346e01a3307caf84e56c272ae0f953004a780252c1d28e0094309c9f84a4ec2526e1393300c978024ac0124e009230042f80216c010ae008530042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80207401036008170040a80204c1dade03d6b076b380f58c1f8de14c6b0963383f18c078be0ec5b0762b80f14c036de01b6b00db5006d9c296cc01b6300daf80ed78036ba01b5700daa806d4c036a401b4f00da5806d1c0368601a6f015370069ac034d401a670a53300698c034c401a5709d2b0069540349e04a4e00d258069280348e15a4600d218069080347e01a3e00d1e8025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125a0092b0049480249c0124a00923004908021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc0105a0082b004150020a4010500082700c1300209648048008230041080205c0102c00815056b780b5b81fad614d6a056b38175981fac602d620763780f1ac1d8ce03c6300e2f807178038ba0fb6f08db5852d9c1f6c611b5f0adae82ad6c096b20ab57035aa846d4c096a203b4f0f5a683ad2c1d68e13b4501da182a9bc034d614a6a05533852998034c603a5f01d2f00e9740749e03a4e00d258069240348603a4200d2082a8fc034760aa3700d198025bc012d600967004b180257c012ba0095b004ac80255c012aa00953004a880253c0129600947004a18024fc0127600937004998024bc0125600927004918021bc010d6008670043180217c010ba0085b0042c80215c010aa008530042880213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c0081501eb780f5ac07ace03d63096378431ac218ce14c6301e2f80f16c078ae03c5300db7806dac036ce01b6300daf806d74036b601b5a00dab80ed58036aa01b4f00da5806d1c0368601a6f015370069ac034d401a670cd3300698c034c401a5f01d2f0069740349e04a4e00d258069280348e15a4600d218069080347e01a3e00d1e8025bc012d600967004b180257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125a0092b0049480249c0124a00923004908021bc010d6008670043180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc0105a0082b0041480209c0104a008230041080205c0102c00815015b6012da0216c802b6001dae012d601f6a803b50 19 524287 7 127 11 2047 21 2097151
def cc_44_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xada2aa3a69f33a7b829d63263a4907123c8a8ae8a06ca81a02018a7b6a1c9c8645c558f15541d508953e094a0b52409418f5060136964da012c943c3e0ba6d2219056640d900006c 0x425b0032d00e96400cb000e5701d2a80494ca40a20260600f02804c6d02632813168258ac01b6e00db5032d98036c403b5e075ad03ad58076a402b4e00da5006d180368401a3d0051c8068d4014620494e024a10024f41127200935024988064a80324c0783d0b41d0260e4130700b83603c1a81e0d0130620081a0040b00b5f809afa04d75016b90135a825acc12c760263a80f1b8098d55e46601e3100b178058ba01b4d00da4806d140368204a5e025290029341149200a45025208028f40347401a360051a80a5f8032f40d97600cb900e5b8032d40f96600cb1012578032ba0495c00cad012558032ab4715400ca90125380329a0494c00ca5006524032900494600ca2d74510032840194100ca00024f80127a0892e00c96812134090940984904c240121180f08a07844024208020a80104c0181d00c0d026064130300181603c0a81e050030220785c04c280029b0114c15b16c00cb403a590032c00395c074aa01e1b0130c00981803c0a00b1b4058d402c660263280adb8036d401b6600db100ed781d6b40eb5601da9012d380369401b4600da10068f40147201a3500518812538092840093d0449c8024d4052620092d00c950064980124a0783d04c1c81e0d4130620081a0040b00b5f405af402d76026ba80b1f8058fa03c6e01635569198058c404c5e0162e806d340369201b4500da0812978094a400a4d045248029140548200a3d00d1d0068d80146a0297e00cbd00a5d8032e40396e00cb503e598032c40495e00cad012558032a40294e00ca680a530032940194900ca400a5180328b5914400ca1006504032800093e0049e8224b80325a0284d04c2481e114050820082a00413006074030340981904c0c0060580f02a0781400c0883e5f0032f00d97400cb800a5b01b2c80494ca30a20260600f02804c6a09633013174098aa02b6e06db5036d98056c401b5e00dad032d58036a403b4e00da5006d180368401a3d0051c8068d4014620494e024a10024f41127200935024988064a80324c0783d04c1c81e0d4130620081a0040b0135e825aec03d6e026b681359407ac402c7e0263d55d1d8058e412c660263280f178078ba01b4d00da4806d140368204a5e025290029341149200a45025208028f40347401a360051a80a5f8032f41097600cb900e5b8032d40e96600cb1012578032ba0495c00cad012558032ab4515400ca90125380329a0494c00ca5006524032900494600ca2d58510032840194100ca00024f80127a0892e00c968121341309207845024208020a80104c0181d00c0d026064130300181603c0a81e0500302200a7c045385505f0032f00d97400cb800a5b01b2c80981803c0a00f174078b403c560262a80adb81b6d40db66015b100ed78036b401b5600da9012d380369401b4600da10068f40147201a3500518812538092840093d0449c8024d4072620092d00c950064980124a0783d0b41d0260e4130700b83603c1a81e0d0130620081a0040b00f5b407ad403d66026b280b1f8078f5534760163900f1b8078da04c5e01e2e806d340369201b4500da0812978094a400a4d045248029140748200a3d00d1d0068d80146a0297e00cbd0425d8032e40396e00cb500e598032c40495e00cad012558032a40394e00ca680e530032940194900ca400e5180328b5214400ca1006504032800093e0049e8224b80325a0384d01c25026124130900384603c2281e110070820082a00413006074030340981904c0c0060580f02a0781400c088075bc03adc01d6d06e378171b41b8d603c6906e338171941b8c603c610162f8431741b8b60dc5706e2a80b14c1b6de0cb6d06db5812da41b6ce0cb6506db1812d84056be12b5d06dad836d5c1b6aa02b53085a7842d2c2168e10b4300d378069b4014d600a6900d33806994034c600a6100d2f80696c034b201a5700d298069440349e01a4b00d2380690c0347e01a3b00d1b8068cc012de0096d044b58225a4012ce00965044b1822584012be0895b044ac80255c052a608951004a782252c0128e089430049f8224ec0126e08933004978064ac0124e0192303c3781e1b4130d60986903c3381e194130c6098610142f82616c0f0ae0285303c2782612c0f08e0984303c1f8260ec0f06e0983300c178060ac0304e0182303c0f80206c01034008170040b02204c1dade02d6e076b58175a81dace05d66076b180b5881d8de03c6b07e3503b19c1d8cc03c6300e2f807178038ba0fb6f07db583ed9c1f6c60eb5f065ae83ad6c096b20eb57065aa83ad4c096a203b4f095a683ad2c1d68e0eb4501da18069bc034d601a6700d3180697c034ba00a5b0052c80695c034aa01a530052880693c0349601a4900d2380690c0348201a3f00d1d8068dc034660096f044b580259c112c60095f004ae82256c112b200957004aa82254c112a20094f044a58225240128e03943044a08024fc1127600937044998024bc032560092700c9181e1bc130d60786704c3181e17c0f0ba0985b04c2c81e15c0f0aa0985304c2880e13c130960784701c2181e0fc130760783704c198060bc030560182700c1181e07c010360081a0040b8020581102602c6c08634033190058c004b68065b201a5001b8f002c7001e2e03f160198a803c50025ac032d500d28001b44044980331f00b8f005c74a6238012de00b6e80097c044b801a5000f0f80987000da00224c01b8f002c700162e529160198a802c50025ac032d50034b011a54044ac0025500d2800985803c2a00b1b8058c40ec5a0662b032d98096ca04b5aa41ab032d380969a01a3900d188125380928408939024988064a80324c0483a0241b0020680102c0dc6a0663300f178078a404b6aa31b3032d58096aa0cb4e025a68068e4034620494e024a10224e4092620192a00c930020680102d4e56fa6ab5d2d59e92ac60cc6f016370331ac1b8d40cc670663303318c058c40cc5f01e2f03316c1d8b40cc570662b03314c078a40cb6f025b5d1cda8196ce0cb66025b1832d7c096b74535a065ab832d58096a601b4f00da7006d34034de01a6b00d3380698c034be01a5b00d2b80694c0349e01a4d005258029240348e01a4500d218029040347e01a3b00d1c8068dc0346601a31004b78225ac012ce08963004af82256c012ae08953004a78125380129a0894b034a480251c0128a08943044a101a5040d2800093f0249f0224ec1127200937024998124c8112620092f00c958064a80124e0192600c9181e1bc130d60786704c3181e17c130b60785704c2981e13c0f09a0984b04c2481e11c0f08a0984304c208120fc1307607837024198060bc030560182700c1181e07c010360081a0040b802058110276656fb2ab5d8d59ebeac612c6fae23584b19eb08c612c5faaa2d84b15ea28a601b6f00db5806d9c036c601b5f00dad806d5c036a601b4f00da5806d1c0368600a6f0453580299c114c600a5f0452d80295c114a600a4f05d2702292c0148e08a43045210028fc0147a01a3b00d1d0028dc0346c00a3500cb780a5b8032d60196a00cb3d40598032c60196200caf80e578032b60195a00cabd3c558032a60195200ca7812538032960194a00ca3d1051803286019420049f8024f80127a0192f044970064b40f0de0986b03c3382618c0f0be0985b03c2b82614c0f09e0984b03c2382610c0307e0183b00c1b8060cc0f05e0082b0041500209c0104c0882300c0f806074030360181a04c0c8260600302e0181603c0a81e0500302601811016b780b5b805ada02c6b0163500f1a4058ce02c660163180b184058ae02c5602e2a80adbc056d602b67015b180ad7c056ba02b5b025ac80ad5c2b6aa02b53015a880ed3c1d6960eb4701da180a9bc054d602a670153180a97c054ba02a5b00d2c80a95c2f4aa02a5300d2880e93c1d4960ea4701d21c808fe3247712237811198025bc012d600967004b180257c012ba0095b004ac80255c012aa00953004a880253c0129600947004a18024fc0127600937004998024bc0125600927004918021bc010d6008670043180217c010ba0085b0042c80215c010aa008530042880213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c00815016b780b5b807ada03d6701eb280b58c05ac403c6702e3300f194058be02c5e0162e80adbc1b6d60db67015b180ed7c076b603b5701da980ed3c0769a03b4b025a480ed1c2968a03b4301da080a9bc1b4d60da670153180e97c074b603a5701d2980e93c0749a03a4b00d2480e91c2948a03a4300d20c7c8fe3047711237809198025bc012d600967004b180257c012b600957004a980253c0129a0094b004a480251c0128a00943004a08024fc0127600937004998024bc0125600927004918021bc010d6008670043180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180205c0102c0081501e2f80316c018ae00c53015af802d6c016ae00b53015a780ed2c0168e02b4309d2f84e96c274ae13a530152783692c1b48e02a4301d1f83a8ec1d46e03a3309caf84e56c272ae13953014a783652c1b28e0294301c9f83a4ec1d26e039338f097c5c4ae1e24eff1230042f802178010ba0085b0042b802154010a6058520042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e0081301eb780f5b807ada02c6f0163700b1b4058be02c5e01e2d80f164058a602c5201e28816dbc2b6da05b6b025b4816d9c0b6ca05b63025b080ad7c1b6b60db57015a980ed3c1d6960eb4701da18169bc2f4da05a6b00d3481699c0b4ca05a6300d3080a97c1b4b60da570152980e93c1d4960ea4701d21c748fe2c4770e2377f1198025bc012dc0096d004b60025ac012d200967004b280258c0b2c400961044b000257c012b600957004a980253c0129600947004a18024fc0127600937004998024bc0125600927004918021bc0b0dc0086da00360021ac010d2008670043280218c010c4008610043000217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180205c0102c00815 18 262143 7 127 11 2047 21 2097151
def cc_44_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe305b5078c67b6f7c4b5712afcca7e8275d49c6224ace91a2222c887629fac67da21ced0661b561ed57e115d8456229528c471b4e5ed307209dc822c9461541448041200a8b80054 0x1b6d40ab6601daf00ed48034d57f2660552b0069540949c01a420551f0068f4092940494600c9f0064c8112520192100c150060980103400816c3ab7e195af08acf82563026378131ac098ce04c630262f81316c098ae04c53055b780adb8156d60db6a055b382ad98156c602b62055af80ed78156b60eb5a055ab82ad58156a603b52005a7802d380369601b4a025a3806d180968600b42055378069af004d40aa670553300698c154be01a5bbf12d02a95c154ac01a53025278129380349604a4700d218129080947e04a3e0251e8025bc112d600967044b180257c112b600957044a980253c092960494a004a3812518092860093f00c9f0024f411276069390049b8024d411266089320349881a4c00125e0192e044958224a40124e0192300c910224840f0de0986b03c3382618c0f0be0985b03c2b82614c0909e0484b0242381210c0f07e0783d04c1d8260e40f06e0783504c198260c40305e0982b03c1380608c0f03e0081b0040d00205c0102c08813cfab7e795af38acf98563026378131ac098ce04c630262f81316c098ae04c5308db7e54dac236cf9136308dafe38d6c236af8a353025a7812d2c0968e04b43005378229ac014ce08a630052f82296c014ae08a53005278029340949604a4a005238129180148a00a3f05d1f0228ec0146e08a33045190125bc052dc0496b024b501259f122cc04963014b101257c072bc0495b024ad01255f102ac0495301ca900253c0129c0094d0249f8064f8092760493a0249bdf44d80926601932024978224b80925a0786f04c3581e19c130c60785f04c2d81e15c130a60484f0242581211c090860783f04c1d81e0dc130660782f004158020a80104e008260441181207c0903a0481b0240d02606413030048170240b01e0540f028048130240880b9f805cfa02d7a01ebc80b5d805ae202d6602eb280b1b4098d212c650163080adb4036d20ab6500db08029b4114d200a65015308229281748c01a3e0051e8028d4034640297e014bd00a5d8052e40296e014b680a5b0052d408969044b400a598112ca10964014b100a584052c00395e044ad03a558072a40494e034a55b051809284009360049a8064b80325a0286d04c3481e194050c20082a0041301e074110340981904c0c0220580f02a078140440880b9f807cfa03e75017390175d807aea02d6e016b680f174098b212c5501e2880ed74036b20ab5500da8802974114b200a5501d288229281748c01a3e0051e8028d4034640297e044bd0365d8052e40396e01cb500e598072c40395e01cae80e570072b408959044ac00e558112aa0f95401ca900e544072a00494e034a55ac51809284009360049a8064b80325a0385d04c2c81e154070a20082a0041301e074110340981904c0c0220580f02a078140440880f9f807cfa02d7e016be80b5b807ad202d6201eb084b1f4098f205c750263882adf4036f205b7500db88169f8014fa00a7c02d3c8029d40b4e408a71045380229281748c01a3e0051e8028d4034640597e044be8865f00b2f40597902cbc0165d80b2ea0597402cb90225c4112e00296e044b5036598052c40395e044ad03a558072a40494e034a55a851809284009360049a8064b80325a0587e03c3e81e1f00b0f20587502c390261c4130e00082a0041301e074110340981904c0c0220580f02a07814044088229281748c01a3e0051e8028d4034640296e014b500a598052c40395e01cad00e558072a41294e034a503251811284009360049a8064b80325a0082a0041301e074110340981904c0c0220580f02a078140440880b9f405cf402e7601f3a80b5f805afa03d6e016b680b174058b404c5908e2c00b158258ab784540162880ad74056b401b5900dac00ad58156aa0ab5400da8802974054b408a590452c00a958014aa00a54015288229281748c01a3e0051e8028d4034640297e014bd00a5d8052e40396e01cb500e598072c40295e014ae80a570052b408959044ac00a558112aa21954014a900a544052a00494e034a55a451809284009360049a8064b80325a0285d0142d026164130b00285603c2a81e150050a20082a0041301e074110340981904c0c0220580f02a07814044088029f0114e02197c044bc03a5d0112e00981803c0a00b9f805cfa02d6d01eb4dd959405ac202c7a0263c80b1d8058e202c6608e3280adf4156ea02b6d015b5006da4036d002b66055b282ad90036c200a6d04534802994054c208a4a05d230068f80147a00a3500d1900a5f8052f402976014b900a5b8052da0296c014b50225a4112d002966044b2886590052c402961014b000e578112b40f95601ca90125380d2940c946024a10024d80126a0192e00c9680a1b4050d40986904c3400a1980f0ca07864014308020a80104c0781d0440d026064130300881603c0a81e050110220e96c044b4042590112c00395c074aa0260600f02804e7e0273edd15f407af205d7501eb880b1f8058fa02c6e0263480b188098c211c5a0962b02adf4036f206b7500db882adb4156ca00a7d0453c8029d4114e208a4a05d230068f80147a00a3500d1904a5f8112fa2197c034bd01a5e40d2f00c976044ba8325d0112e408971044b800a5b8112d40d966014b100e578112b40f95601ca90125380d2940c946024a10024d80126a0192e00c9681e1f4130f20787504c388020a80104c0781d0440d026064130300881603c0a81e0501102200a7c045380865f0112f00d974044b801e1f0130e00981803c0a00b5f807af572576016b900f5b807ada03c6a0263480f198078c203c5608e2a80edb4156ca03b5d00dac82ad54036a200a5d0452c802954074a208a4a05d230068f80147a00a3500d1900a5f8112f410976014b900e5b8072d40396601cb100e578072ba0395c01cad022564112b003956044aa886550072a40395101ca80125380d2940c946024a10024d80126a0192e00c9680e174130b20785501c288020a80104c0781d0440d026064130300881603c0a81e050110220297c06cba036570112b00f954044a80260600f02802e7eb833d0179d805ce404d6e026b68471e8258ec03c6e01e3680f178098b203c5202628846db8156da0ab6c00db481ad94256c401b6100db002ad74156aa00a6d04534802994114c208a4a05d230068f80147a00a3500d1900a5f8112f410976014b904a5b8112da2196c034b501a5a40d2d00c966044b2832590112c408961044b000e578112b40e95601ca90125380d2940c946024a10024d80126a0192e00c9682e1b80f0da0786c04c3481e194250c40986104c300020a80104c0781d0440d026064130300881603c0a81e0501102208d6f046b70235b41b8de05c6d06e3580f1a41b8ce05c6506e3180f184058be0dc5b06e2b80b14c1b6de0cb6d06db5812da41b6ce0cb6506db1812d84056be0db5b06dab80ad4c2169e10b4b085a3842d0c154de00a6d00d358069a4014ce00a6500d31806984054be0aa5d00d2d82a95c154aa01a530552780692c1548e01a430551f8068ec1546e01a33004b78025b4032d601969004b3802594112c601961004af82256c112b200957014a98225440129e0894b004a382250c0127e0893b0049b8224cc0125e0892b0049380648c0f0de0786d04c358261a40f0ce0786504c31826184050be0985b03c2b80a14c0f09e0984b03c2382610c0f07e0983b03c1b8260cc0305e0982b03c1380608c0f03e0081b0040d00205c0102c08813076b780b5b81dad605d6a076b38175981dac602d620763780f1ac1d8ce03c630462f823178118ba0fb6f07db583ed9c1f6c60eb5f065ae83ad6c096b20eb57065aa83ad4c096a203b4f075a583ad1c076860aa6f00d3582a99c034c60aa5f0052e80696c034b200a570052a80694c034a203a4f0552680692c1548e0aa4500d2182a8fc034760aa3700d198025bc112d600967044b180257c012ba0195b00cac80255c012aa0895300ca880253c1129608949004a380e50c112820093f0449d8024dc112660092f0449580249c032460786f04c3581e19c130c60785f03c2e82616c130b20785703c2a82614c130a20384f04c2581e11c070860783f04c1d81e0dc130660182f04c1581e09c030460781f0040d8020680102e008160440980b1b0218d00cc640163000f1701f8b00cc5401e280331f00b8f005c7408e38032df0096e00097c044b801e1f0130e002c5c08e2c033150058a004b58065aa006960154a808958004aa0261600f0a96c56fb5ab5da959ed2ac60cc6f016370331ac1b8d40cc670663303318c058c40cc5f01e2f03316c1d8b40cc570662b03314c078a40cb6f025b5832d9c096c60cb5f025ad832d5c096a606b4f035a701ad34154de01a6b0553380698c154be01a5b0552b80694c0d49e00a4d00d258069240148e00a4500d218069040947e06a3d00d1d81a8dc0d46a01a33004b78225ac012ce08963004af82256c012ae08953004a78025340329601949004a380251411286019410049f8224ec1127200937024998224c40125e0892b0049380648c0f0de0986b03c3382618c0f0be0985b03c2b82614c0f09e0784d04c258261240f08e0784504c218261040907e0983b03c1b8120cc0305e0982b03c1380608c0f03e0081b0040d00205c0102c08813bdab7de95aef2acf77563baa378471aee68ce11c63b8a2f84716ede8ae11c53055b7806dac156ce01b63055af806d6c156ae01b53055a7806d2c1568e01b43005378229ac014ce08a630052f82296c014ae08a530052782292c1149400a4705d2302290c0147e01a3e0051e8028dc0146a01a3300d190225bc052dc0896b044b502259edc2cc08963014b102257c072bc0895b044ad02255eda2ac0895301ca902253c0929c0894b034a502251ed028c08943024a10024dc0126c0093500c978064b80325a0786f04c3581e19c130c60785f04c2d81e15c130a60784f04c2581e11c130860183f04c1d81e0dc030660782f004158020a80104e008260441181e07c0f03a0881b0440d02606413030078170440b01e0540f028088130440880b9f805cfa02d7a01ebc80b5d805ae202d6602eb280b1b4098d212c6501630806db4036d201b6500db08029b4114d200a650153082e9381148400a3d00d1d0068d80146a0297e00cbe80a5f0032f40297600cba8425d0032e40296e00cb680a5b0032d40196900cb400a598032ca1096400cb1006584032c00395e00cad03a558032a40494e00ca5538518032840093e0049e8224b80325a0286d04c3481e194050c20082a00413006074030340981904c0c0060580f02a0781400c0880b9f807cfa03e75017390175d807aea02d6e016b680f174098b212c5501e28806d74036b201b5500da8802974114b200a5501d2882e9381148400a3d00d1d0068d80146a0297e00cbd0365d8032e40396e00cb680e5b0032d40396600cb283e590032c40395e00cae80e570032b40195900cac00e558032aa0f95400ca9006544032a00494e00ca5534518032840093e0049e8224b80325a0385d04c2c81e154070a20082a00413006074030340981904c0c0060580f02a0781400c0880f5b403ad201d6500eb080b1b4038d201c6500e30832db4096d20cb65025b08069b4014d201a65005308165b8012da0096c02cb4802594112c40896105c9f0224c8032540192605c3701e1b40f0d80986903c3285a188130c2098600040d00205807cfc03e7d016bf00b5f405adc03d69016b100f584258fa04c7902e3a8131c4036fa01b7900dba806dc40b4fc00a7d0053e0169e4014ea05a72045388229c01749c08a420051e8068e80346c00a3502cbf0065f6c82f80197a00cbc8065e00b2ec0197502cba0065c8032e201970014b70065b4052d80196a06cb30065941b2c80196201caf006574072b80195a074ab0065541d2a801952024a700652a9628c019420049f0024f41125c0192d02c3f01e1f40f0f80587902c3a8161c8130e209870004150020980303a0181a04c0c8260600302c0781503c0a0060440949c04a420051e8068e80346c00a35014b70065a8052cc0196201caf006568072ac01952024a70065280928c019420049f0024f41125c0192d004150020980303a0181a04c0c8260600302c0781503c0a0060440149a08a4a055230029141747c08a32014b70065a8052cc0196201caf006568072ac01952054a70065340927c0193a08c9b0064c81125c0192d004150020980303a0181a04c0c8260600302c0781503c0a00604405ada02d6a016b300f594058dc01c6a00e33007188078bc01c5a00e2b0071481969a04b49065a2812d040349a00a4a0052480a9180348a02a44005208025341129408949014a3002514012880294105c9f0224c80125a0192a00c930024940f09a1684a04c248261201708c0784503c2202610401034008160173e80b9e805cec03e75016bf00b5f407adc02d6d0162e80b168098b3624580162b04b154258a802c5100dae806d68036b201b58015ab006d56c26a801b510052e80a968114b208a580152b002954014a802a5105d270229080147a01a3a00d1b0028d4052fc0197a014bb0065c8072dc0196a01cb3006588052bc0195d014ae006568032b201958014ab006556c02a80195200ca88065400929c0194aa48a30065080127c0093d044970064b4050ba0285a04c2c826160050ac0785503c2a00a144010540082600c0e806068130320981800c0b01e0540f02801811 18 262143 7 127 11 2047 21 2097151
def cc_44_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x887220f2579551d52071481ae2e611517f0a5b889494a52401440a4c0a10c4841c28f42633538cc0231830b4242491059f1085c41c890641c180204a2c11820283c0a00000500000 0xb9f807cfa03e75017390175d807aea02d6e016b680f174098b204c5501e2880ed74036b211b5500da8802974114b200a5501d288029340949404a460052282e8f8114640297e024bd0365d8052e40396e01cb680e5b0072d403966024b283e590072c40395e01cae80e570072b404959024ac00e558092aa0f95401ca900e544072a00094e004a68064f8092758613600c990224b80925a0385d04c2c81e154070a20082a00413012074090340981904c0c0120580f02a078140240880f5b405ad203d65016b080b1b4078d202c6501e30812db4016d204b65005b082a9b4034d20aa6500d308165b8012da0096c02cb4802594112c4089610249d0124d81725c0892205c3701e1b40f0d80986903c3285a188130c2098600040d00205807cfc03e7d016bf00b5f405adc03d69016b100f584098fa04c790263a8131c4236fa01b7902dba806dc40b4fc00a7d0053e0169e4014ea05a72045388229c00149a04a4a025230029141747c08a3202cbf0125f73a2f80497a024bc8125e00b2ec0497502cba0125c8092e204970014b70125b4052d80496a06cb30125941b2c80296201caf012574072b80495a074ab0125541d2a803952004a70025340327c0493ac209b0064c81125c0492d02c3f01e1f40f0f80587902c3a8161c8130e209870004150020980903a0481a04c0c8260600902c0781503c0a0120440149a08a4a05d230029141747c08a32014b700a5a8052cc0296201caf00e568072ac03952064a70125340327c0493a0949b0064c81125c0492d004150020980903a0481a04c0c8260600902c0781503c0a0120440149a04a4a025230029140347c01a32014b700a5a8052cc0296201caf00e568072ac03952004a70025340327c0193a00c9b0064c81125c0492d004150020980903a0481a04c0c8260600902c0781503c0a01204405ada02d6a016b300f594058dc02c6a0163300b188078bc03c5a01e2b00f1480569a00b4a005a480ad180568a02b44005a082a934034920aa4500d208025341129408949014a300251401288029410049e8124e80926c0093505c970224880f09a1684a04c248261201708c0784503c2202610401034008160173e80b9e805cec03e75016bf00b5f407adc02d6d0162e80b168098b204c580162b013157368a802c51015ae80ad68036b39a358015ab046d54236a801b510052e80a968114b208a580152b002954014a802a51005268129280948c00a4505d1f0228c8052fc0297a014bb00a5c8072dc0396a01cb300e588052bc0295d014ae00a568092b204958014ab012557322a802952014a880a5400129c0094d00c9f0124eb0426c01932044970124b4050ba0285a04c2c826160050ac0785503c2a00a14401054008260240e81206813032098180240b01e0540f02804811084b60125a01d2c80496001cae03a550032798113404c0c01e050036da01b6500dad046d58054dc04a6a0553300a988074bc0ea5a0752b00e9480149c01a4a00d230029080347c01a3a00d1b0068c8092940494600c9f0064c80125a08929004928064840f05a0982903c1282608401034008160163f0071f4038ea01c7200e35047198236ec01b7501db7006dab2e6cc01b62025af006d68096ac01b5200da7006d34014ba04a5a0252b0029540349c01a420051e8228e40146a01a31014bf0125e81b2ec0297201cb70125a81f2cc03962004af0025740329c0194d00ca60065280328c04945c00a20065080327c0193d00c9e0064e8092720493800c9b0124d72c2680193200c988064c01125c0492d00c1e8260e40f06a01831004150020980903a0481a04c0c8260600902c0781503c0a012044014d808a60ca0b60125a01d2c80496001cae03a550130300781400db6806da8056cc01b650153700a9a8054cc02a6201d2f03a9681d4ac03a52005270069280348c00a4200d1f0068e80346c01a32004a68125280928c0094500c9f0064c80125a08929004928064840f05a1682a04c148260a01704c0782503c12026084010340081600e3e8071e8058ec01c75015bf006df4076dc01b6ac99b3006d88096bc01b5a025ab006d480369c01b4d0052e812968094ac00a5500d270069080147a08a390051a8068c4052fc0297a014bb00a5c8072dc0496a07cb300e588012bc0095d00ca70065280328c0194200c9f0064f4032780193a0249c8124e00326c04935c909a0064c80326201930044970124b40307a0183a04c1c8260e00306c0783503c1a0060c401054008260240e81206813032098180240b01e0540f0280481107cbe0125e01b2e804970014b6036590032797f13404c0c01e050036d411b6600dae806d54054dc0da6a06d3300a988074bc04a5a0552b00e9480149c01a4a00d230029080347c01a3a00d1b0068c8092940494600c9f0064c80125a08929004928064840f05a1682a04c148260a01704c0782503c12026084010340081600e3d0471d8078dc01c6d00e32807188056fc01b7ac81bb006dc8236cc01b65025af006d68096ac01b5200da7006d34014ba04a5a0252b0029540349c01a420051e8228e40146a01a31014bf0125e8212ec0297201cb70125a81d2cc03962004af0025740329c0194d00ca60065280328c04945bf0a20065080327c0193d00c9e0064e8092720493800c9b0124d71e2680193200c988064c01125c0492d00c1e8060e8130720983800c1b01e0d40f06801831004150020980903a0481a04c0c8260600902c0781503c0a0120440f0d8098600053e0229c31a2f80497806cba0125c0052d80d96403c3e0261c0130300781400dae806d68076ac01b55015370369a81b4cc02a6201d2f00e968074ac03a52005270069280348c00a4200d1f0068e80346c01a32004a68125280928c0094500c9f0064c80125a08929004928064840f05a0982903c12826084010340081600e368071a8078cc01c65015bf006deb186ec01b7201db7006db4096bc01b5a025ab006d480369c01b4d0052e812968094ac00a5500d270069080147a08a390051a8068c4052fc0497a084bb00a5c8072dc0396a01cb300e588012bc0095d00ca70065280328c0194200c9f0064f4032780193a0249c8124e00326c04935c589a0064c80326201930044970124b40307a0983903c1a8060c401054008260240e81206813032098180240b01e0540f02804811026b78135b809ada0dc6f02e368371ac078d20dc6702e3283718c078c202c5f0862e83716c1b8ae0dc550162980adbc056da00b6b005b4812d9c056ca04b63005b080ad7c096b604b59025ab80ad4c096a204b4f025a5812d1c096860da6f055368369ac034d20da670553283698c034c202a5f08d2e83696c1b4ae0da550152984293c2149610a47085218128fc0947604a37025198025bc012da0896b044b480259c012ca08963044b080257c112b608959004ab80a54c112a20094f044a580251c112860093f0249d8024dc092660092f0449580249c112460786f03c368261ac130d20786703c3282618c130c20285f04c2d81e15c050a60784f04c2581e11c130860483f0241d8120dc090660782f04c1581e09c130460781f0040d8020680102e008160440983b5bc05adc0ed6b02eb503b59c0bacc0ed63016b103b1bc078d60fc6a0763383b198078c604c5f0262f013174096de04b6b025b3812d8c076be03b5d005ad802d64096ae03b55025a9802d440769e04b4b025a4812d1c0768604b4107d3783e9ac1f4ce0fa630752f82a9741d4b601a590752b82a9541d4a601a5101d278469341d4960ea470752280e90c0947e04a3b0251b8128cc012de0896b004b382258c012be0095d044ad822564012ae00955044a98225440129e0894b044a480251c07286089410049f8124ec0126e04933004978224ac0124e0892303c378261ac0f0ce0986303c2f81e174130b60985903c2b81e154130a60985101c2782612c0f08e038430241f8120ec0906e0483303c178260ac0f04e0982303c0f80206c01034008170040b02204c056d810b68055b200ad801d6b003b5000d3402a9900d26003b5c07dac02ad50076a001a580552a01a4c00946808920055be016de00b6e98537000d3c0169d0012f8089700349801e1f0130e001a3004490013160258a80eb6801db000ad73066b00ab54015a8006960154a808958004aa01a4c0130b007854015b700ad881d6b40ab5605533006994034b581256025270069081547c01a3d024a50125180327c01932044948064840103400816 18 262143 7 127 11 2047 21 2097151
def cc_44_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3c1f4a89d260b440bd0c0b3b8fbffe2c771a3bc6586d8d91214447b931de206d151af0a631198808581415c084d539310843520d6ed281b49e0427010970a244305aed091b40048 0x12b7c025bc036dd0096e002b6c06db20165c0198f804c7008d3e0069e01b4e801a70015360369900b2e003b640449801b1f01b8f006c74de23800b1b00d8c805970004a60225000f0980984000eb0022540198f804c70dd13e0069e01b4e801a7001536036990074b80fa5402cb80224a0012480982803c1200f5bc07adc03d6d0163780b1b4018d600c6901e3380b194078c600c610162f80f16c078b203c570162980f1441b6de0cb6d06db5812da41b6ce0cb6506db1812d84056bfc135d06dad836d5c1b6aa02b5301da780ed2c0768e03b4306d3782a9b41b4d601a6906d3382a9941b4c601a610152fefc9741b4b60da5706d2a80a94c0749e03a4b01d2380e90f7c47fbd23bdd91bee48cc012de0296e004b68225ac0b2d200967004b282258c112c40596102cb000257c052bc0895b044ac80255c052a602952044a880253c072960394a004a380e518072860093f0449d8024dc112660092f0449580249c112460786f03c368261ac130d20786703c3282618c130c20285f04c2d81e15c050a60384f01c2580e11c070860783f04c1d81e0dc130660782f04c1581e09c130460781f0040d8020680102e008160440980f5bc07ad603d6701eb18331bc058dc0cc6b06e3503319c198cc0cc630163100317c018bc03c5b01e2d00f15c078ac03c5300629032dbc096d610b6a065b3832d98096c603b5f01daf00ed6c076ae03b5301da900ed3c0769c03b4d095378429ac214ce12a6301d2f80e96c074ae03a530652781a9341949601a490652381a9141948601a410251f84a8f4194760ca370651a8128cc012de0896b004b382258c012be0395b004ab80e54c0129e0094d044a58225240128e00945044a18225040127e0893b0449c8024dc0926608931004978224ac0124e0892303c378261ac0f0ce0986301c2f80e16c070ae0385303c2781e134130960984903c2381e11413086098410241f8260ec0f06e0483303c178260ac0f04e0982303c0f80206c01034008170040b02204c07ade03d6b01eb380f58c238de10c6b0863384718c078be03c5b01e2b80f14c156de02b6e055b5836da8156ce0ab66055b180ad88016be00b5e00dad806d68076ae01b5601da9802d481569e04b4e055a581ad281568e06b46055a1812d08154de01a6b0853502a99c154cc01a6301d2f80e978034b603a5700d2980e9481549e01a4b08d2502a91c1548c01a4301d1f80e8f80747a0096f044b580259c112c60095f01cad80255c072a60094f044a580251c112860093f0049e8224ec11272009370049a8224cc112620092f044958224a40124e019230449081e1bc130d60786704c3180e17c070b60385701c2981e13c130960784704c2181e0fc0f07a0983b04c1c81e0dc0f06a0983304c188060bc130560782700c1181e07c010360081a0040b8020581102603d6f01eb580f59c07ac7d646f0863584319fa48c603c5f01e2d80f15c078a7cf36f085b5842d9f966c603b5f01dad80ed5c076a7ca34fe49a5f1cd1f8668600a6f05d370229ac014ce08a630453100297c014ba03a5b01d2d00295c074ac00a550052782292c0148e08a430051f8228ec0146e08a3301cb780a5b8072d60396a01cb3ee0598072c602962004af802578012ba0394f024a700e52c0729403947db8a300e50c072840393f00c9f00e4ec0727403937db09b00e4cc032640392f0449700e4b40f0de0986b03c3382618c070be0385b01c2b80e14c0f09e0984b03c2382610c0f07e0983b03c1b8260cc0f05e0082b0041500209c0104c0882301c0f80e074070360381a04c0c8260600702e0381603c0a81e05007026038110173f00b9f405af403d79016bb00b5c405acc05d65016368131a4198ca02c61015b6806da4236ca01b61005368229a4014ca02a61025270029340148a04a420451d02e8d8052fc0297a014bb00a5c8052dc0296d014b600a5a8112d208968014b3022594212c802962014b080a580072bc0895a074ab00e5480128c0094500c9f01a4eb4a26c01932024970124b4050da0986903c3280a184010540082603c0e82206813032098180440b01e0540f028088110173f00f9f407cea02e7202ebb00f5d405adc02d6d01e2e813164198aa03c5101dae806d64236aa01b510052e822964014aa03a51025270029340148a04a420451d02e8d8052fc0897a06cbb00a5c8072dc0396a01cb300e588072bc0395d01cae00e568112b20895801cab0225541f2a80395201ca880e5400128c0094500c9f01a4eb4826c01932024970124b4070ba0985903c2a80e144010540082603c0e82206813032098180440b01e0540f0280881101f3f00f9f405afc02d7d016b700f5a405ac403d610663e8131e40b8ea04c7108dbe806de40b6ea01b7102d3f0029f4014f805a790053a8169c8114e208a70025270029340148a04a420451d02e8d80b2fc0897d0fcbe0165e80b2f20597802cbb0165d40b2e805972044b88225c0052dc0896a06cb300a588072bc0895a074ab00e5480128c0094500c9f01a4eb4626c01932024970124b40b0fc0787d03c3e0161e40b0ea0587204c388261c0010540082603c0e82206813032098180440b01e0540f028088110452502a9180947c00a3d0051a8128c8052dc0296a014b300a588072bc0395a01cab00e5482329c0694a054a30225080126c00935024970124b4010540082603c0e82206813032098180440b01e0540f028088110173e80b9e805cec03e75016bf00b5f407adc02d6d0162e80b168098b204c580162b033154198a802c51015ae80ad68036b212b58015ab046d57626a801b510052e80a968114b208a580152b002954014a802a51025270029340148a04a420451d02e8d8052fc0297a014bb00a5c8072dc0396a01cb300e588052bc0295d014ae00a568112b208958014ab0225543f2a802952014a880a5400128c0094500c9f01a4eb4426c01932024970124b4050ba0285a04c2c826160050ac0785503c2a00a144010540082603c0e82206813032098180440b01e0540f028088110053e0229c03f2f808978074ba0225c00f0f80987004c0c01e05003cfc01e7d016b680f5a75eaca02d610163e8331d4058da04c690663280b184056f401b79015bb006dc4056cc11b65005368229a4014ca02a61025270029340148a04a420451d02a8d8052fc0297a014bb00a5c8052dc0296d014b600a5a8112d208968014b30225943f2c802962014b080a580072bc0895a07cab00e5480128c0094500c9f01a4e81526c01932024970124b4050da0986903c3280a184010540082603c0e82206813032098180440b01e0540f02808811074b60225a0212c80896001cae03a550130300781400f3f0079f75aafa03d7902eba80f5c4238fc0cc7d0663e0131e40d8ea11c72026388131c0198da0cc65015bf00adf4056dc01b69015b1006d84256b411b560053e8229e4014ea08a71025270029340148a04a420451d02a8d8232fc0897d0fcbe01a5e80d2f206978054bb0225d4152e808972044b88225c0052dc0896a06cb300a588072bc0895a07cab00e5480128c0094500c9f01a4e81526c01932024970124b4170fc0787d03c3e0261e40f0ea1187204c388261c0010540082603c0e82206813032098180440b01e0540f028088110053e0229c03f2f80897806cba0225c01303007814016bf00f5eb56aec02d7200eb70075b4078da0cc6501e2e80f168098b204c5801e2b033154198a803c5101db5006da4076cc01b6101dab046d54014ba08a590052a80e9440949c00a4d00522812908114740aa36014bf0225e8212ec0297201cb700e5a8072cc0396201caf00e574072b80395a044ac822560072ac089550fcaa00e548072a203950004a30025140327c0693a0549b0064c80925c0492d01c2e80e168130b20985801c2b01e1540f0a803851004150020980f03a0881a04c0c8260601102c0781503c0a022044052f80d97406cae0225601f2a80895004c0c01e05005cfda967a02f3b00b9c803adc01d6d066368131a40d8ca04c610662e833154256f411b7601db700edb4076bc01b5901da9006d44014da08a69005328229840949c00a4d00522812908114740aa36014bf0225e8212ec0297208cb70225b43f2d80696a034b481a5a0152cc08965054b2022588112c20896001caf0225681d2ac03952004a30025140327c0693a0549b0064c80925c0492d03c368261a40f0ca09861004150020980f03a0881a04c0c8260601102c0781503c0a02204411ade08d6e046b68371bc0b8da0dc6b01e3483719c0b8ca0dc6301e3080b17c1b8b60dc570162982edbc016da04b6b015b4802d9c016ca02b63015b080ad7c196ba04b5b065ab832d54056a60cb4f025a5832d1c096860da6f055368369ac034d20da670553283698c034c202a5f06d2d83695c054a610a4f0852584291c2148604a3f0651d8328dc094660096f004b68125ac092d200967004b282258c092c20095f044ad822564012ae02953044a880253c1129600947044a18024fc1127600937024998024bc11256009270449181e1bc0f0da0986b04c3481e19c0f0ca0986304c3080a17c130b6078570142981e13c130960784704c218120fc13076078370241981e0bc130560782704c1181e07c010360081a0040b802058110260ed6f016b703b5ac0bad40ed6702eb303b58c05ac40ec6f01e3583b19c078c608c5f0462f023174196de04b6b065b3812d8c176be00b5d025ad80ed64016ae00b5501da980ed440769e0cb4d025a5832d1c1968a03b4307d3783e9ac1f4ce0fa630752f82a9741d4b601a590752b82a9541d4a601a5101d2783a92c1d48e03a430251f8328ec1946e04a33004b78225ac012ce08963004af802574092b604959004ab802554112a604951004a782252c112920094701ca18225040127e0893b0049b8124cc0125e0892b0049382248c0f0de0986b03c3382618c0f0be0785d04c2d8261640f0ae0785504c298261440709e0984b03c2380e10c0907e0983b03c1b8120cc0f05e0982b03c1382608c0f03e0081b0040d00205c0102c08813015b6042da0156c802b6001dae03ed60156a803b50055be016de00b6e812b700553e0069c0012f80897003c3e0261c0098b00cc54015ae04ad60156a802b5000d2c02a950112b00095404c2c01e1534aadfa456bd1ab3e8958c198de04c6b0663381318c198be04c5b0662b81314c156de02b6e055b5836da8156ce0ab66055b180ad88156be03b5e055ad83ad68156ae0ab56055a980ed480969e01b4e035a5802d280168e00b4600da1806d08154de01a6b0553380698c154be01a5b0552b80694c0949e01a4b0352501a91c0d48c01a430351f81a8f80d47a0096f044b580259c112c60095f044ad80255c112a60094f044a580251c092860093f0049e8124ec09272009370049a8224cc092620092f044958224a40124e019230449081e1bc130d60786704c3181e17c130b60785704c2981213c13096078470242181e0fc0f07a0983b04c1c81e0dc0f06a0983304c188060bc130560782700c1181e07c010360081a0040b80205811027b456fd9ab5ec959f60ac60cc6f0263583319c098c60cc5f0262d83315c098a7ae36f095b5eb0d9c256c7aa35f095adea0d5c256a604b4f065a5832d1c0968600a6f0453580299c114c600a5f0452d80295c114a600a4f025270029340148e00a45025218129080147e08a3b0451d0028dc1746c08a33044b780a5b8112d60896a044b3e9c598112c602962044af80e578112b60895a044abe98558112a603952004a38025180128a0893f00c9f0224ec0d27408937d089b0224cc032640492f024970124b40f0de0986b03c3382618c0f0be0985b03c2b82614c0909e0984b03c2381210c0f07e0983b03c1b8260cc0f05e0082b0041500209c0104c0882303c0f81e074110360881a04c0c8260600f02e0881603c0a81e05011026088110173f00b9f405af403d79016bb00b5c405acc05d65016368131a4098ca02c61015b6806da4236ca01b61005368229a4014ca02a61005268129280948c00a4505d1f0228c8052fc0297d014be00a5e8052ec04975084ba00a5c8052dc0296d014b600a5a8092d204968014b3012594212c802962014b080a580072bc0495a074ab00e5480129c0094d00c9f0124eb0e26c01932044970124b4050da0986903c3280a18401054008260240e81206813032098180240b01e0540f02804811 18 262143 7 127 11 2047 21 2097151
def cc_44_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb322ac68ca41b659ed88db5eced79e29d4a66b739ac8269a3194a45cb116d8a5728937ca4de01328a47aa0fac835b20b2c82809476541988056200fcb81554054000a16028000014 0x1b1f01b8f006c7407e380371a0058c00094c044a001e130130800fa7c00d3c0369d0034e002a6c06d3200e9701d4a808928004920260a00f04805d6f02eb70175b40b8de00c6d01e3580b1a4018ce00c650163180b184058be05c5d01e2d81715c0b8aa02c5306db7832db41b6d604b6906db3832d941b6c604b61015af836d6c1b6ae02b5301da783ad2c1d68e03b4306d3782a9b41b4d601a6906d3382a9941b4c601a610152f83696c1b4ae02a5301d2783a92c1d48e03a43f011ff7c8efbc46fdd233004b78025b4072d603969004b3802594112c603961004af82256c112b200957014a98225440129e0894b004a380e50c0127e0893b0049b8224cc0125e0892b0049382248c0f0de0786d04c358261a40f0ce0786504c31826184050be0985b03c2b80a14c0709e0984b03c2380e10c0f07e0983b03c1b8260cc0f05e0982b03c1382608c0f03e0081b0040d00205c0102c08813076b780f5ac1dace03d630663780b1b8198d60dc6a06633833198198c602c6201e2f80f178178b600c5a0062b803158078a603c52065b7812dac196ce04b6301daf812d6c1d6b40cb57065ab00ed4c1169e08b4e045a683e9bc254d612a6707d3180e97c1d4b60ea5701d2983293c0d49a0ca4b00d2483291c0d48a0ca4300d208128fc194760ca37025198025bc112d600967044b180257c112b60095701ca980253c0129a0394b01ca480251c0128a0894301ca08024fc11276089390049b8124cc112620092f0449580249c112460786f04c3581e19c130c60385f04c2d81e15c070a60784f03c2682612c130920784703c2282610c130820483f04c1d81e0dc090660782f04c1581e09c130460781f0040d8020680102e008160440983b5bc07ad60ed6701eb183f1bc238d611c6707e3180f17c1d8b60ec5701e2982adbc056dc0ab6b06db502ad9c156cc0ab63015b100ed7c036bc0ab5b005ad002d5c016ac01b5300da902ad3c0969c0ab4b035a502ad1c0d68c0ab43025a102a9bc034d60aa6700d3180e97c034b60ea5a0552b82a958034a60aa4f00d2582a91c0348608a3f0451f0228f4012de0896b004b382258c012be0895b004ab80e54c0129e0894b004a382250c0127e0093d01c9d80e4e40126e009350449980e4c40125e0892b0449480249c032460892103c378261ac0f0ce0986301c2f82616c0f0ae0385303c2782612c0f08e0984303c1f81e0f4130760983903c1b81e0d4130660983100c178260ac0f04e0182303c0f80206c01034008170040b02204c1dade03d6b076b380f58c1f8dfec46bf523383f18c078be0ec5b0762b80f14c1f6dfe836bf31b383ed8c076be0eb5b075ab80ed4fca69fe434bf19a3f84d0c014de08a6b0453500299c174cc08a630052f80e978014ba00a570052a80e94c074a400a4f0452580291c1148600a3f0451d8028dc114660896f014b70225ac0b2d408967ee0b302258c052c400957004ab0025541129e0494e044a58225281128fdb146044a18125081127e0193e0449d8224e81126fda136044998064c80725e0392e01c9681e1bc130d60786704c3180e17c130b60785701c2981e13c130960784704c2181e0fc130760783704c1981e0bc010560082a00413802098110460781f03c0e82206c110340981904c0c01e05c1102c0781503c0a02204c110220297ce10ba04a5b0072d00a96401cb00064f0152680981803c0a00b5b805ad402d66016b100b174018b202c550062880ada8056cc03b5d01dac832d54076a202a6d0853282a974034b20aa5500d2880a5b8052c40095d044ac802554052a20394a01ca301e174290b40985904c2c02e1580f0aa0785404c288020680102c02e7e0173e80b5b407ad203d65016b080b1e8098f202c760163880b198218ca02b7d085ba80adb4036d3d836500db080a9f8054e400a6d04534802994054c200a5d01d2d00e958014aa0297e014be80a5f0052f40297601cbaf045d0052e40296e014b680a5b0052d40396901cb400a598072cbd7164014b100a584052c00095e004ae812538072940c94601ca10064f8072741193600c990224b80725a0286d014350261a4130d00286603c3281e190050c20082a0041300e074070340981904c0c00e0580f02a0781401c0881e0f01306000a4c04520754530072900a94401ca00064f0152680784c04c200260600f02802c6d0163500b198098ca02b6e015b500ad98056c400b5e015ad00ad58016a404b4e01da500ed18076840aa3d00d1c82a8d4034620296e014b1002574072b403956004aa8024f411272009350149881e0f4130720783504c188020680102c02d7d016bd00b5d809aea02c7e0163e80f1b8058d403c6601631013178058ba02b4d00da4f50d140368202a7e015390029b4074d403a66005328029341149200a450152080a5f8052f402976014b90025b8012da0495e01cad012558072a40294e014a680a530052940394901ca400a5180728bd3144014a100a504052800193e01c9d0464d8032640892e01c9680a1341309207845014208020a80104c0381d01c0d026064130300381603c0a81e050070221197c01cbc0325d0072e00296ce00b2012530192880981803c0a0075b805ad402d6600eb100b174018b202c550062880adb4216ca0cb5d025ac832d54096a202a6a0153300e974034b20aa5500d2880a5b8052c40095d044ac802554052a20394a01ca301e174130b20785504c288020680102c01e7e00f3e80b5b407ad203d65016b080b1f4218ea02c6d02634f45194058c202b7a00dbc80add8036e202b66085b280a9f8054e400a6d04534802994054c200a5d01d2d00e958014aa0297e014be80a5f0052f40297601cbaefc5d0052e40296e014b680a5b0052d40396901cb400a598072cbd0164014b100a584052c00095e004ae812538072941294601ca10064f8072740a93600c990224b80725a0286d04c3481e194050c20082a0041300e074070340981904c0c00e0580f02a0781401c08802970114a1ce15c01cac032550072a00494c064a20260600f02801b6d00db500ad98036ca02a6e0153500a998054c400a5e00d2d006958014a404a4e065250329180948401a3e00d1d0068d8034640296e014b1002574072b403956004aa8024b4112520092500c9081e0b4290540982904c1402e0980f04a0782404c108020680102c01c7d00e3d00b1d8038ea02b7e00dbe80edb8036d403b6600db1012d78036b5cd35600da9006d380369a02a7e015390029b4074d403a66005328028f41147200a3500d1880a5f8052f402976014b90025b8012da0495e01cad04a558072a40194e00ca5006518032840193e00c9e8064f0032740393901c9c0064d80726bcc13400c990064c4032600892e01c968060f4030740983904c1c0060d80f06a0783400c188020a80104c0381d01c0d026064130300381603c0a81e0500702202c7e0263d0431d8058e403c6e01e3500f198078c401c5e00e2e812d68036b204b5600da8812d180d68a0ba7e045390029b4074d403a66005328029341149200a450252080a5f8072f5be176014b90025b8012da0495e01cae812570072b40495601caa84a550072a40494e01ca6812530072940394901ca40125180728a1294401ca100e504072800193e01c9d02a4d8032640892e01c968121341309207845024208020a80104c0381d01c0d026064130300381603c0a81e0500702204c5e00e2e807154038a402b7e00dbd042dd8036e403b6e00db500ed98036c406b5600daa806d380369a0ba7e045390029b4074d403a66005328028f41147200a3500d1880a5f8072f5bd176014b90025b8012da0495e01cad032558072a40194e00ca6806530032940194601ca2846510032840193e00c9e8064f0032740393901c9c0064d80726a1193400c990064c4032600892e01c968060f4130720783500c188020a80104c0381d01c0d026064130300381603c0a81e0500702202c6e06e35037198058c400c5e01e2d00f158018a401b4d01da4806d140768204a4d00d2480e914034820b96e044b100e568072ac0694e004a68025300d29200945044a10225041709c0784d03c260261240f08a1684204c208261000103400816016bf0435e80daec02d7201eb700f5a807acc03d6200e2f007174096bc04b5d025a7006d240968401b4105d3f0229c8014da03a6a01d330029940d4bc00a5d0052e01a964014aa06a5204528822940052fc0397add8bb00a5c8012dc0096d034af00e577902b80395a01cac80e5600d2ac03955034aa00e548072a203950024a700e534092980394a064a300e514192880394200c9f00e4f4032780393a0549b00e4d415268019320449700e4b40d0bc0785d03c2e01a1640d0aa0685204c28826140010540082601c0e80e068130320981801c0b01e0540f028038110153700a988014ba03a5a01d2b002954052dc0296a014b300a588012bc0095d024a700e5280928c0394200c9f0064e80326c019320449700e4b4010540082601c0e80e068130320981801c0b01e0540f0280381105d37022988014ba08a5a05d2b002954052dc0396a07cb300a5881d2bc0395d024a700e5280928c0394200c9f0064e80326c019320449700e4b4010540082601c0e80e068130320981801c0b01e0540f0280381100da6806d280968c01b45015370369a81b4cc02a620052f002974034b401a5600d2a806950014a404a4e01d2500e9180748401a3e00d1d0068d8034640b96e044b1002574072b403956004aa8024b4112540892900c93002494012480192103c1685a0a8130520982805c1301e0940f048098210040d002058038ba01c5a0262b007154056fc01b7de31be006de8216ec01b75085ba006dc8076dc01b6d01db6006da8076cc01b65e29b2006d88096bc01b5d00da7006d34174fc08a720053680e9a8074cc00a650051e8068e81147208a3800d1b0028d40146801a31014bf00e5eb722ec02972004b70025b4092bc0395a024ab00e5480329c0194a00ca30065080327c0193d00c9e0064e8072720393800c9b00e4d7882680193200c988064c01125c0392d00c1e8060e8130720983800c1b01e0d40f06801831004150020980703a0381a04c0c8260600702c0781503c0a00e0441badc02d6d01e2c80b144096d204b61015ab036d54154da0aa650152ef08954052dc02962044ac80a54407294039460142d00a158010340081606eb700b5b4078b202c51065b6832d94056bbc035500d34806984054ac0da55014b700a588112b20295101ca500e5180103400816 18 262143 7 127 11 2047 21 2097151
def cc_44_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7e8288ae97b525e809525254809265a45099061e40828ec2e3a028ca3df6f86f9c585f153db54b084913920083f120f70a35118d0082a1408644191103e4c0b8800454008100004 0xa6d00a9a802a6600299403a5e00e9480096e0025b40395e00a5680395600a5480494e00a5280494600a5080193e0064e8019360064c80892e00a4b40082a0020980281d00a068098190260600281601e0540781400a04401b4d006d2804b46006d1400a6e0029b401a6a00699801a6500699000a6200e9780ea5a03a95803a5201293802a4a00a91802a420068f801a3a0068d801a320025b40296a00a5980096502e578089520024b40892a0224a401926002494009240064840782d05a0a8098290260a00b82601e094078240260840081a00205801c5d00716804c5600715402b7e006df402b7c006de802b76006dd5ff374006dc803b6e006db5fe36c006da80fb66006d940fb64006d8804b5e006d7401b4e006d3400a7d00a9e802a760029d40ba6e02298800a3d0068e808a390228e001a360028d400a340068c40097e0025f40396e00a5a9f216600a5880495e00a5680495600a5480194e006528019460065080193e0064f40193c0064e80293900a4e00193600a4d5fd1340064c8019310064c00892e00a4b40183d0060e8098390260e00183601e0d4078340060c40082a0020980281d00a068098190260600281601e0540781400a04402c6e00b1880ec5e00f17404b59012d4403b4603ad140aa5d02a95403a4d7ec9140296a00a5980395e00e5480894900e5040081a00205802c6e00b1880ec5e00f1740cb5d032d5403b4d7e4d1401a5900694403a4603a9140296a00a5980395e00e5480894900e5040384a00e1180081a00205812b6c012da00eb64012d8003b5c03ad500aa6c006980059600469b001a6803a99001a6000e9700ea5401658002b540224c006c6c03b1a006c647d518003c5c01b150059600025300894001e130098400071400894002adb001b6000a9f010a747cc9b001a6803a99001a6000e9700ea54016580089280024900982801e09000d6f0035b802d6b00b5a802d6700b59802d6300358802c6f00b1b802c6b00b19c02c6300b18802c5f00b17802c5d00adbc02b6b00ad9c02b6303ad7c0cb5d03ad6c04b5903ad5c0cb5503ad4c04b5100ed3dfa34d03ad2c0eb4703ad1403b4300a9bc02a6b00a99c02a6303a97c0aa5d03a96c01a5903a95c0aa5503a94c01a5100e93df824d03a92c0ea4703a91403a437dc8fdf623b7d08ddf22330025bc0296b00a5a80096700a5980296300257c0395e0025740895b0165640095700255408953022548059510165400094f00e5380894b0225240094700e50c039420225040093f0224ec009370224cc0092f0224ac0092702248c0286f00a1ac0286700a18c0785f01e1740985b0261640785701e154098530261440384f02612c0784700e10c0783f0260ec078370260cc0782f0260ac0782702608c0781f00206c0081a00205c0081602204c02d6f00b5ac02d6700b58c00c6f0031b802c6b00b1a802c6700b19802c630031880cc5f00f1780cc5b03b1680cc570331580cc5300f14802b6f00adb802b6b00ad9c02b6300ad880cb5f012d6c0fb5a032d5c0cb56012d4c02b4f00ad3802b4d00a9bc02a6b00a99c02a6304a97c0fa5b03e95c12a5303293c06a4d03292c01a4903291c06a4503290c01a410128fc12a3d0328ec0ca370328d404a330025bc0296b00259c0296300257c0895b00255c0895300253c0094d02252c0894900251c0094502250c089410024fc0893b0224e4009370124cc089310024bc0892b00249c0892300a1bc0286b00a19c0286301e17c0985b01e15c0985301e13c0784d02612c0984901e11c0784502610c098410120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0081b002068008170020580881300b5bc02d6b00b59c02d6300b1bc02c6b00b19c02c6304717c0fc5b03f15c11c53002dbc00b6e006dac01b6a00ad9c01b6600ad8c00b6202ad7c03b5e02ad6c0eb5a02ad5c0ab5602ad4c03b5202ad3c04b4e02ad2c06b4a02ad1c06b4602ad0c04b4200a9bc02a6e0069ac02a6700698c02a6202a97c01a5b03e9680aa5702a95801a5302a93c01a4b0469280aa4702a91801a4300a8fc02a3e00a8f40096f00a5ac0096700a58c0095f02256c0095702254c0094f02252c0094702250c0093f0024f40893b0224e4009370024d4089330224c40092f0224ac0892900249c019230224840286f00a1ac0286700a18c0785f02616c0785702614c0784f02612c0784702610c0783f01e0f40983b0260e40783701e0d4098330260c40182f0260ac0782700608c0781f00206c0081a00205c0081602204c02d6f00b5ac02d6700b58c02c6f00b1ac02c6700b18e0f45f03f16c0fc5782d14c02b6f00adac02b6700ad8e0835f03ed6c0fb57810d4e0334f808d2e003477f0d0c00a6f0029b402a6b00a9a800a6700a99800a6500297c0ba5e02296c00a5702294c08a5200293c08a4b00291c08a430028fc08a3b0028dc08a330025bc0096e0025b40295f00e5780295b00a568029577c45580295300a5480294f0125380294b00a528029477c05180294300a5080293f0064f80293b00a4e8029377bc4d8029330064c80292f0224b80292d00a1bc0286b00a19c0286301e17c0985b01e15c0985301e13c0984b01e11c0984301e0fc0983b01e0dc0983301e0bc0082b0020a8008270020980882300a07c0281d00a06c0281a0260640981800a05c0281601e0540781400a04c0281100293008a4008a5300894802a510089400260600781400b5f804d7d0135d402d720135a80ed6603f1d804c7500f1b804c6d00f1b004c6a03b19804c6503b19003c6200b17802c5d012d3401b497b4d1401b410229e80ba7600e9b800a6d00299403a6200293408a4900291404a4100a5f80597a0365d802972002598009650125780495a012558049520125380494d0125300494a022524089480125180894508a51004942012504049400064f80893a0464d80193200e4b80392d0121340484a026124098480121180784501e110048410020a80082601e0740881a026064098180220580781501e0500881102a5f00897804a5d0089700064f00a934026060078140139f804e7d03b5f403d790175d403d7100b1f802c7d00b1b804c6900b18804c6103b1680ec567acdf401b7901add401b7103edb410b650029f408a790029d408a710229a80ba6600e97800a5d00295403a520425f80897d08a5f00597a0165e4059780325d8089750325d0089720225c40897000a5b80596a03659802962002558009550125380894a032518049420064f80893a0464d80193200e4b80392d01e1f40987901e1d4098710020a80082601e0740881a026064098180220580781501e0500881100297008a5008a570089580325500895001e170098500260600781400b1f801c7d0071d401c720071a80ec6603edd801b7500edb801b6a03ad9801b62012d7801b5a7a4d5801b52006d3801b4d0229e80ba7600e9b800a6d00299403a620028f408a390028d401a3100a5f80597a0365d802972002598009650125780895a04a558049520065380194a006518019420064f80193d0064f00193a0224e4089380064d80893508a4d0019320064c40193000e4b80392d0060f40983901e0d4018310020a80082601e0740881a026064098180220580781501e050088110325b008968046590089600125300c944026060078140079f801e7d03f5f80ed7d03b5f003d790175d410d7200f5c403d7079d1f404c7901b1d404c7103f1b410c6500adf802b7d00adb801b6900ad8801b6103ad680eb560029f408a790029d408a710229a80ba6600e97800a5d00295403a520425f80897d08a5f00597a0165e40597802a5d80897502a5d0089720225c40897000a5b80596a03659802962002558009550125380894a04a518049420064f80893a02a4d80193200e4b80392d02e1f80787d01e1f00987901e1d4108720261c4098700020a80082601e0740881a026064098180220580781501e0500881100b1f804c7a0431d802c7200f1b804c6a03b19803c6200717801c5d012d6801b59012d5801b51012d1806b450229e80ba7600e9b800a6d00299403a6200293408a4900291404a4100a5f80597a7805d802972002598009650125780495a012558049520125380494d0125300494a022524089480125180894504a51004942012504049400064f80893a02a4d80193200e4b80392d0121340984901e114048410020a80082601e0740881a026064098180220580781501e0500881101317801c5d00715401c5200adf801b7a042dd801b7200edb801b6a03ad9801b6201ad5801b55006d3801b4d0229e80ba7600e9b800a6d00299403a620028f408a390028d401a3100a5f80597a77c5d802972002598009650125780895a032558049520065380194a006518019420064f80193d0064f00193a0224e4089380064d8089350464d0019320064c40193000e4b80392d0060f40983901e0d4018310020a80082601e0740881a026064098180220580781501e0500881100b5f810d7a01b5d802d7200f5b80ed6a01b59803d6200717801c5d012d7804b5d012d3801b49012d0801b410229e80ba7600e9b800a6d00299403a6201a97800a5d00297006a5900295406a5202294408a5000a5f80597a7785d8029720025980096501a5780895d08a5700695a01a5640695801a5580695501a55006952022544089500125380894a032518049420064f80893a02a4d80193200e4b80392d01a1780785d01e1700685901a15406852026144098500020a80082601e0740881a026064098180220580781501e050088110229a80ba6600e97800a5d00295403a520425b80596a03659808962002558009550125380494a012518049420064f80193a0064d80193200e4b80392d0020a80082601e0740881a026064098180220580781501e0500881100717401c5a01315801c5500adf801b7d03edf001b7a042dd801b75788dd001b7200edb801b6d00edb001b6a03ad9801b6503ad9001b62012d7801b5d006d3801b4d0229e80ba7600e9b800a6d00299403a620028f401a3a0228e408a380068d800a350028d001a3100a5f80597a7745d802972002598009650125780495a012558049520065380194a006518019420064f80193d0064f00193a0224e4089380064d80893508a4d0019320064c40193000e4b80392d0060f40183a0260e4098380060d80783501e0d0018310020a80082601e0740881a026064098180220580781501e0500881103edf004b78036dd004b7003e9f001a780369d001a70 18 262143 7 127 11 2047 22 4194303
def cc_44_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc712cfc4aa73299a09bf526d849ae12668a982322a6d7cfb5bd6d61bb5818a5c2894bca52e01468a4caa10ec842628f6a633f38ce8232230b6a42531070c8133203a25041500020 0x2c7e0131e80dc7600b1c803c6e0131a80fc6600f18801c5e00717404b5a006d6404b56006d4404b4601ad1402a7e0029f400a7500a9c808a6a02e99800a4d02292400a45012904009760025d40396e0165aa1916600e5880495e012568049560125480494e0125340494c012528089490225200494602251412944012508049410125000193e0224e80a9360064c80292e00a4b40484d026124078450121040082a0020980781d022068098190260600881601e0540781402204404c5e00717401c5500714802b7e006de80db76006dc803b6e006da80fb66006d8806b56006d5401b4e006d3402a7e0029f400a7500a9c808a6a02e99800a3d0228e400a350068c4009760025d40396e0165aa1816600e5880495e0225680c9560125480194e006528019460065080193e0064f40193c0064e8089390224e0019360224d4119340064c8019310064c00292e00a4b40183d0260e4078350060c40082a0020980781d022068098190260600881601e0540781402204402d7e0375e806d7600b5c803d6e03f5a806d6600f58801c5e00717404b5e012d7404b4e006d2404b42006d0402a7e0029f400a7500a9c808a6a02e99806a5e00297400a5c01a96400a5501a94808a51022940009760025d40396e0165aa1716600e5880695e0225742095c01a5680695901a5600695601a5540695401a548089510225400494e0225280c9460125080193e0224e80a9360064c80292e00a4b40685e01e1740785c01a1640685501a148098510261400082a0020980781d022068098190260600881601e0540781402204402a6e0029b400a6500a98808a5a02e958009660025940f95e0165680e9560225480494e012528049460125080193e0064e8019360064c80292e00a4b40082a0020980781d022068098190260600881601e0540781402204401c5d00716804c5600715402b7e006df402b7c006de80db76006dd40db74006dc803b6e006db410b6c006da80fb66006d961b364006d8804b5e006d7401b4e006d3402a7e0029f400a7500a9c808a6a02e99800a3d0068e808a390228e001a360028d400a340068c4009760025d40396e0165aa1616600e5880495e012568049560125480194e006528019460065080193e0064f40193c0064e8089390224e0019360224d4209340064c8019310064c00292e00a4b40183d0060e8098390260e00183601e0d4078340060c40082a0020980781d022068098190260600881601e0540781402204410b6c012da00eb64012d8010a6c0069a00ea6400698006c6c03b1a006c640431800ec5800f1400094c0225000784c02610002a7c0369d010a6c0069a00ea6400698003a5c03a950089280024900982801e09002d6f00b5b805d6b0035a800d6700359802d6300b58802c6f00f1ac05c6a01719c05c6600b18c05c5f01717805c5d00adbc0db6b036d9c02b6303ad7c0cb5d03ad6c04b5903ad5c0cb5503ad4c04b5100ed3c0eb4b03ad1c03b4300a9bc0da6b03699c02a6303a97c0aa5d03a96c01a5903a95c0aa5503a94c01a5100e93c0ea4b03a91c03a438648fe1823b85c8de162330025bc0896b00259c0296300257c0095d00a56c0295900255c0095502254c0295100253c0894b0225240094700e50c089410024fc0893b0024dc089330024bc0892b00249c0892300a1bc0986b01e19c0286301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c0384301e0fc0983b01e0dc0983301e0bc0982b01e09c0982301e07c0081b002068008170020580881300b5bc0dd6b03759c02d6300b1bc02c6e02f1ac00c6a00319c00c6600b18c02c6203317c03c5e03316c0ec5a03315c0cc5603314c03c5200adbc04b6b036da80cb67032d9802b63032d7c04b5b032d5c04b53022d3c08b4e022d3402a6f0369ac0da6700a98c10a5f04a96c12a5704294c0ca4f01a9340ca4b0069240ca4701a9140ca4300690404a3f0328ec0ca370128cc0096f0225ac0096700a58c0095f02256c0095702254c0094f0025340294b00a524009470025140894300a5040093f0224ec089390024dc049330224c40092f0224ac0092702248c0286f0261ac0786700a18c0785f02616c0785702614c0784f01e1340984b0261240784701e114098430261040483f0260ec078370120cc0782f0260ac0782702608c0781f00206c0081a00205c0081602204c02d6f0375ac0dd6700b58c02c6f0371ac0dc6700b18c10c5f04716c11c5704314c02b6f006db80ab6b002da800b67002d9801b63006d880ab5f00ed780ab5b03ad680ab5702ad580ab5300ed480ab4f012d380ab4b01ad280ab4701ad180ab43012d0802a6f0069ac0da6a02a99c0aa6600698c0aa5f00696c0aa5700694c0aa4f00692c0aa4700690c08a3f0228f808a3d0025bc0896b00259c0296300257c0895b00255c0895300253c0894b00251c089430024fc0093d00a4ec029390024dc009350224cc029310024bc0892b0224a40092700648c0892100a1bc0986b01e19c0286301e17c0985b01e15c0985301e13c0984b01e11c0984301e0fc0783d0260ec0983901e0dc078350260cc098310060bc0982b01e09c0182301e07c0081b002068008170020580881300b5bc0dd6b03759c02d6300b1bc0dc6b03719c02c6304317e2545b88d15c10c5300adbc0db6b036d9c02b63042d7e2135b87cd5c10b53878d3e1d34b870d1e1a3430029bc02a6e0029b400a6700299402a6300a98800a5f02296c08a5a00295c0ba5602294c00a4f02292c00a4702290c00a3f0228ec00a370228cc009670025980096502257c0395e02256c0595a02255e1515602254c0395202253c0494e02252c0894a02251e1414602250c049420224fc0193e0224ec0893a0224de131360224cc0193200a4bc0292e00a4b40286f0261ac0786700a18c0785f02616c0785702614c0784f02612c0784702610c0783f0260ec078370260cc0782f0020ac0082a00209c0082602208c0781f01e0740881b02206809819026060078170220580781501e050088130220440396c7ec5901295c00a5600a95400a5400193c02a4d00981801e05000c6e00b1a802c6600318803c5e00b16802c5600b14803b5a00ed5802b4d00ad240cb4500ad0403a5d03e9540aa4d0069240aa450069040296a00a5980395e00e5480094d0225240094500e5040784d026124078450261040081a00205802d7e00b5e802d7600b5c803d6e00f5b403c6a0131a403c6600f18403c5603f15403b6d03ed9403b5d006d6611355006d4400a7d00a9e802a760029d403a6e00e98800a5d02296400a5500e9440097e0025f40396e00a5b40396c00a5a80396600a595fa16400a5880395e00a5740395c00a5680295900a5600395600a5561015400a5480295100a5400494e00a5280c94600a5080193e00a4e8119360064c80892e00a4b40385d0261640785500e1440082a0020980281d00a068098190260600281601e0540781400a04400a4c0229020e14c00a5200a94400a5000193c02a4d00981801e05003c5d00f16803c5601315400b6e00ada802b66002d8803b5e00ad6802b5600ad4804b4e00ad2802b4600ad080aa3d0068e40aa350068c40096d00a5a8029660025940395e00e5480093d0224e40093500e4c40783d0520e8098390260e00b83601e0d4078340260c40081a00205803d6d00f5a803d6601359402c7e00b1e802c7600b1c803c6e00f1b404c5e00f17403b4d006d260d345006d0400a7d00a9e802a760029d403a6e00e98800a4d02292400a4500e9040097e0025f40396e00a5a80396600a5880495e00a5680495600a5480394e00a5340394c00a5280294900a5200394600a5160c14400a5080294100a5000193e00a4e8119360064c80892e00a4b40384d00e128098490261200384601e1140784400e1040082a0020980281d00a068098190260600281601e0540781400a0441196c00a5a00c96400a5800395c7e45500494c0325100981801e05000c6e00b1a802c6600318801c5e00b16802c5600714803b5d03ed540cb4d012d240cb45012d0403a5a00e95802a4d0069240aa450069040296a00a5980395e00e5480094d0225240094500e5040784d052128098490261200b84601e114078440261040081a00205802d7e00b5e802d7600b5c801d6e0075b403c6d03f19403c5d0131660a45500f14403b6a006da403b66006d8403b5603ed5400a7d00a9e802a760029d403a6e00e98800a5d02296400a5500e9440097e0025f40396e00a5b40396c00a5a80396600a595f816400a5880395e00a5740395c00a5680295900a5600395600a5560915400a5480295100a5400494e00a5281294600a5080193e00a4e80a9360064c80892e00a4b40385d00e168098590261600385601e1540785400e1440082a0020980281d00a068098190260600281601e0540781400a0440784c02610000a5c0229420715c00a5600c95400a5400494c0325100785c0261400981801e05001b5d006d6803b56006d5400a6e0069a801a6600298803a5e00a96802a5600a94804a4e0329280ca4601290801a3e0068e801a360068c80096d00a5a8029660025940395e00e5480092d0224a4009250064840782d0260a4078250260840081a00205801c6d0071a803c6600719402b7e006de802b76006dc803b6e006db404b5e006d6a06356006d4801b4e006d3400a7d00a9e802a760029d403a6e00e98800a3d0228e400a350068c40097e0025f40396e00a5a80396600a5880495e00a5681295600a5480194e006528019460065080193e0064f40193c0064e80293900a4e00193600a4d6051340064c8019310064c00892e00a4b40183d0260e4078350060c40082a0020980281d00a068098190260600281601e0540781400a04402c7e00b1e802c7600b1c803c6e0131a80fc6600f18801c5e00717404b5a006d6404b56006d4404b4601ad1400a7d00a9e802a760029d40ba6e02298800a4d02292400a450129040097e0025f40396e00a5a9f716600a5880495e00a5740495c00a5680495600a5541295400a5480494e00a5340494c00a5280294900a5200494600a5141294400a5080294100a5000193e00a4e80a9360064c80892e00a4b40484d026124078450121040082a0020980281d00a068098190260600281601e0540781400a04404c5e00717401c5500714802b7e006de802b76006dc803b6e006da80fb66006d8806b56006d5401b4e006d3400a7d00a9e802a760029d40ba6e02298800a3d0228e400a350068c40097e0025f40396e00a5a9f616600a5880495e00a5680c95600a5480194e0065340194c0065280194600a514119440065080193e0064f40193c0064e80293900a4e00193600a4d4119340064c8019310064c00892e00a4b40183d0260e4078350060c40082a0020980281d00a068098190260600281601e0540781400a04400c6e00b1a802c6600318803c5e03b1680ec5600f14801b4d00ad2401b4500ad0404a4d00692402a450069040296a00a5980b95e0225480694e0025340094c01a524009450225080894102e1380784d01e1300984901e11416842026104098400020680081600b5f802d7a00b5d802d7200f5b80fd6a01b59803d6200717801c5d012d7804b5d012d3801b49012d0801b410029f402a7a00a9d800a7502e9b808a6201a97800a5d00297006a5900295406a5202294408a500025f80097d00e5b80296a7d05980296201a5780295d8045700295a00a5640295801a5580295501a5500295200a544029500125380294d0125300294a03251802945032510029420064f80293d0064f00293a02a4d80293502a4d0019320224b80292d01a1780785d01e1700685901a15406852026144098500020a80082600a0740281a0260640981800a0580781501e050028110029b408a6a02e99800a6502e97808a520365b80296d00e5780295a042558029520125380294a012518029420064f80193a0064d8019320224b80292d0020a80082600a0740281a0260640981800a0580781501e05002811 18 262143 7 127 11 2047 22 4194303
def cc_44_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1f7ac407b021ec080af41ebd00ae61e9eb6a26aa5ade8eef9fd7d7b481ce3e6bcf970fd5828141be4d269279a45a8901aa38af8a777288287f461ec20535013c20284e090200048 0x3e7e00f9f402d7e00b5f402d6e00f5a402d6200f58405c7e0131f412c7c0131e404c750131c804c710131c005b7e006df411b7c006de401b75006dc801b71006dc001b4d006d2804b46006d1405a7e0069f64327c0069e801a790069e005a760069d405a740069c801a710069c002a6e0069b402a6c0069a80da660069940da6400698803a5e00697403a5c0069680ea560069540ea5400694804a4e00693401a3e0068f40597e0025f40b97c0165e4009750165c8089718fc5c00092d0064a8089298a84a0019260024940b9240064840587e01e1f40787c0161e4058750161c8098710261c00182d0060a8098290260a00182601e09407824006084fe01a04c05801c6400715002b4400a910009448ec12239044006d9001b54022d3002a3400a4d01683802e0d001c6400715002b4400a9123b14805a51007844006d9001b54026d3002a3400a4d23903802e0d002d6d00b5a802d6600f59402c6e00b1b401c6a00719801c6500719001c6200f17803c5d00716801c5600715401c5400714802b4d012d2804b4900ad1802b4500ad1002b4100693401a4a00692402a4600691402a4400690401a3d0068e804a360068d40094d8f4528089490225223c146002514009440225040784d8e8128098490261223804601e11407844026104fd01a04805801b4d006d2804b46006d1402a6e0069b402a6c0069a802a6600699410a6400698803a5e00697403a5c00696803a560069540fa5400694804a4e00693401a3e0068f40192d0064a8089290224a001926022494209240064840182d0060a8098290260a00182601e094078240060840881a02205802e7d00b9e802e7600f9d402d7e00b5f403d6e00b5b402c5d00b16804c5901316002c5601315412c5400b14401b5d006d6801b59006d6002b56006d5411b54006d4401b4d006d2804b46006d1402a7e0069f402a7c0069e802a760069d410a740069c803a6e0069b403a6c0069a803a660069940fa6400698802a5e00697402a5c00696801a5900696002a560069563725400694801a5100694004a4e00693401a3e0068f40095d00a568089598d8560029560025540b95400a5440092d0064a8089298a44a0019260024940b9240064840285d00a168098590261600285601e1540785400a1440182d0060a8098290260a00182601e09407824006084fb01a04005802c5f00b16c02c5700b14c02b5f00ad6c02b5700ad4c04b4f012d2c04b47012d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370068cc0295f00a56c0295700a54c0b94f03e52c0b94771850c0493f0124ec049370124cc0192f0064ac0192700648c0285f00a16c0285700a14c0784f02612c0784702610c0483f0120ec048370120cc0182f0060ac0182700608c0781f02606cfa01a01e05c0f01602604c01d6f0075b801d6d0371bc05c6d0371ac03c6903719c05c6503718c03c6100b17c10c5d03716c0dc5903715c0dc5500b14c10c5100adbc02b6d012dac04b69012d9c02b65012d8c04b6100ad7c04b5d012d6c04b59012d5c04b5500ad4c04b51012d3c04b4b012d1c04b430069bc01a6d0069ac01a6900699c01a6500698c01a6100697c01a5d00696c01a5900695c01a5500694c01a5100693c01a4b00691c01a430068fc01a3b0068dc01a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0b95d03656c0d95902e55c0b95500a54dff15102e53c1094b02e51c109430124fc0493b0124dc049330064bc0192b00649c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0785d02616c0985901e15c0785500a14c0985101e13c0984b01e11c098430120fc0483b0120dc048330060bc0182b00609c0182301e07c0981b06606807817038058098130029b408a6a02e99800a6502e97808a520025b80096d00e5780895a042558039520125380294a012518049420064f80193a0064d8019320224b80892d0020a80082601e0740881a026064098180220580781501e0500881104317c0dc5b03715c10c53012d7c04b5b012d5c04b53012d3c04b4b012d1c04b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc01a3302e57c0d95b02e55e3215302e53de214b02e51c109430124fc0493b0124dc049330064bc0192b00649c0192301e17c0985b01e15c0985301e13c0984b01e11c098430120fc0483b0120dc048330060bc0182b00609c0182301e07c0981b3e4068078170340580981300f17c03c5b00f15c03c53012d7c04b5b012d5c04b5300ed3c03b4b00ed1c03b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc01a3302e57c1095b02e55dfe15300e53c0394b00e51c039430124fc0493b0124dc049330064bc0192b00649c0192301e17c0985b01e15c0985300e13c0384b00e11c038430120fc0483b0120dc048330060bc0182b00609c0182301e07c0981b3e0068078170300580981303b5bc02d6e03b5ac05d6a03b59c05d6603b58c02d6203b1bc0ec6e00f1ac0fc6a03b19c0ec6600f18c0fc6200717c01c5e00717404b6f012dac04b67012d8c03b5f00ed7404b5b012d6404b5700ed5404b53012d4403b4f012d3404b4b012d2404b47012d1403b43012d0401a6f0069ac01a6700698c01a5f00697401a5b00696401a5700695401a5300694401a4f00693401a4b00692401a4700691401a4300690401a3f0068ec01a370068cc0b96f03e5ac0b96703e58c0b95f0025740e95b0225640b9570025540e9530225440394f02e5340e94b03a5240b94702e514039437145040493f0124ec049370124cc0192f0064ac0192700648c0786f0261ac0786702618c0785f01e1740985b0261640785701e154098530261440384f01e1340984b0261240784701e114038430261040483f0120ec048370120cc0182f0060ac0182700608c0781f02606c1381a01e05c0b01602604c0ba6e02298800a5d0229680ba560029540296e0225a80f96600a5880095e0025740494e00e528049460125080193e0064e8019360064c80892e0224b40082a0020980781d022068098190260600881601e054078140220440ec5f03f16c0ec5703f14c04b5f012d6c04b57012d4c04b4f012d2c04b47012d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370068cc0b95f86c56c0b95703e54c0b94f03a52c0b9478b850c0493f0124ec049370124cc0192f0064ac0192700648c0785f02616c0785702614c0784f02612c0784702610c0483f0120ec048370120cc0182f0060ac0182700608c0781f02606cf701a01e05c0a01602604c02d6e00b5b402c6a00f1a402c6600b18402c5601715402b5d012d6404b5500ad4401a5d00696401a550069440295d0225640895500a5440285d0261640785500a1440881a02205802d6e00f5b403d6500b58805c6600f19402c5e00b17403b4d012d2404b4500ed0401a4d00692401a450069040394d0225240894500e5040384d0261240784500e1040881a02205803d6e00f5b402c6e00b1b402c5e00f16402c5200f14404b6d012da404b65012d8401a6d0069a401a650069840596e0225b41f96c0165a405965016588089610225800586e01e1b40786c0161a405865016188098610261800881a02205802d6d00b5a802d6600f59402c6e00b1b403c5e00b17402b4d00ad2804b49012d2002b46012d1412b4400ad0401a4d00692801a4900692002a4600691411a440069040294d00a52808949022520029460225141f94400a5040284d00a128098490261200284601e1140784400a1040881a02205a2c45f8ad16e2a4578a514c04b5f012d6c04b57012d4c04b4f012d2c04b47012d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370068cc0895f02256c0895702254c0894f02252c0894702250c0493f0124ec049370124cc0192f0064ac0192700648c0785f02616c0785702614c0784f02612c0784702610c0483f0120ec048370120cc0182f0060ac0182700608c0781f02206c0881a01e05c0881602204e4b56f9295ae3e5678d558c04c6f0131ac04c6701318c04c5f01316c04c5701314c01b6f006dac01b67006d8c01b5f006d6c01b57006d4c01b4f006d3401b4b006d2801b47012d1801b450069bc02a6e0069b63426c0069ac01a6a00699e332660069963126400698c01a6200697c03a5e0069763025c00696c01a5a00695e2f2560069562d25400694c01a5200693c04a4e00693401a3f0068f801a3d02e5be1a16b02e59dfc16302e57de115b02e55dc315301253c0494b01251c049430064fc0193b0064dc019330064bc0092d0064ac0192a0224a62812800649c019260024940b92400648c0192101e1bc0986b01e19c0986301e17c0985b01e15c0985301213c0484b01211c048430060fc0183b0060dc018330060bc0182d0060ac0182a0260a40982800609c0182601e0940782400608c0182101e07c0981b3bc068078170080580981300293008a400825300894802a5100894001e13009840026060078140135e80dd7600f5b804d6d01359403d6200b1f804c7a0371d802c7203f19804c6500f17803c5d012d3401b49898d1401b4100a9f800a7d0029d402a720229a80ba6600293408a4900291404a410025d80097500e5b80596a03a598039620125780495a012558049520125380494d0125300494a022524089480125180894508251004942012504049400064f80893a0464d80193200a4b80292d0121340984901e114048410020a80082601e0740881a026064098180220580781501e0500881102a5b00896804a590089600064f00a9340260600781400b9f80de7a03f9e40de780179d802e7203f9c402e700135b804d6d0371e80dc7600f1b803c6d00f17804c5900f14804c51890db401b6901ad9401b61042d740fb5500a9f800a7d0029d402a720029b408a6900299408a610229680ba560025d80097503e5b80896d0825b00596a0165a40596803259808965032590089620225840896000e5780595a03a558039520125380894a032518049420064f80893a0464d80193200a4b80292d02e1b80786d01e1b00986901e1940f862026184098600020a80082601e0740881a026064098180220580781501e0500881100297008a500825700895803255008950026060078140071e80dc7600f1b801c6d00719401c6200adf801b7d00adf001b7a036dd801b75036dd001b7203ed9801b65012d7801b5a888d5801b52006d3801b4d00a9f800a7d0029d402a720229a80ba660028f408a390028d401a310025d80097500e5b80596a03a598039620125780895a04a558049520065380194a006518019420064f80193d0064f00193a0224e4089380064d8089350824d0019320064c40193000a4b80292d0060f40183a0260e4098380060d80783501e0d0018310020a80082601e0740881a026064098180220580781501e0500881103257008958046550089500125300c9440260600781400b9f80de7a0179d802e720075b801d6d8811b404c6901b19404c610431740fc55036de80db7600edb803b6d00ed7801b5900ed4801b5100a9f800a7d0029d402a720029b408a6900299408a610229680ba560025d80097503e5b80896d0825b00596a0165a40596802a5980896502a590089620225840896000e5780595a03a558039520125380894a04a518049420064f80893a02a4d80193200a4b80292d01e1b40986901e194098610020a80082601e0740881a026064098180220580781501e05008811 18 262143 7 127 11 2047 22 4194303
def cc_44_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6007a617a759c2a2c9ef571be49df169c844e42202110107827a533d201e900f1866e552f6f90cde5f4e1c270d614660a330018428c2005c0a182c0c00060002a0c002a 0xad0002a3005a4f25e13001e0f002b6e00ada802b6600ad8803b5e00ed6803b5600ed4802b4e006d2801b49006d1802b4200ad0402b4001293801a4901290801a410128f804a3d0068e402a3500a8c801a310068c26213e0024f40093c0224e4009359844c8089310224c25f03e01e0f40783c0260e4078359740c8098310260c10d01a0cc05802c6e00b1a802c6600b18803c5e00f16803c5600f14801b4e006d3404a4e01293404a3e0068e404a320068c40694e0225342094c01a5240694501a508089410225000684e01e1340784c01a1240684501a108098410261000881a02205802e7d00b9e802e7600f9d402d7e00b5f403d6e00b5b402c7e00b1e806c790431e002c7600b1c802c7100b1c003c6e00f1a806c6903f1a003c6600f18803c6100f18002c5e00b17402c5c00b16806c5997116002c5601b15406c5400b14802c5100b14002b5d00ad6804b59012d6002b56032d540cb5400ad4401b4e006d3402a5d00a96801a5900696002a5602a9540aa5400694404a4e01293404a3e0068e404a320068c40095d00a5680895996c560029560025540b95400a5440694e0025340b94c01a5240094501a508089419385000285d00a168098590261600285601e1540785400a1440684e01e1340784c01a1240684501a108098410261010b01a0c405802d6f0375ac0dd6903759c02d6304358402c6f0331b404c6b03319c0cc6500b18c0cc5f01316c0cc5701314c06b6701ad9806b65036d7c03b5e036d6c05b5a036d5c05b56036d4c03b5200ad3c02b4e006d2c01b4a032d1c01b46012d0c02b4200a9bc0aa6d0069ac0aa6702a99401a6302a97c01a5b02a95c01a5301293c01a4b01a91c01a430128fc04a3d0068ec01a3902a8dc04a350068cc01a3100a5bc0d96b02e59c0296302e57c1095b02e55c1095301253c0c94b02e51c0494302e4fc0093d0364ec0893902e4dc009350364cc089310064bc0a92b02a49c0192300a1bc0986b01e19c0286301e17c0985b01e15c0985301213c0984b01e11c0484301e0fc0783d0260ec0983901e0dc078350260cc098310060bc0982b01e09c0182301e07c0981b066068078170c00580981303b5bc0ed6e00f5ac0ed6700f58c0fd620331bc04c6b03319c04c6300f17c0cc5d01316c0cc5703315403c5303adbc02b6e03adac05b6a03ad9c05b6603ad8c02b6201ad5c06b5601ad5403b4f00ed3801b4b006d280cb47006d1804b4300ed080aa6f0069ac0aa6700698c03a5f02a97401a5b02a95c0aa5500694c04a4f00692c06a4700690c04a3f0128f401a3b0068e40aa370128d401a330068c40b96f03e5ac0b96703e58c0395f03a56c0b95700e54c0494f03252c0b94701250c0b93f0024f40e93b0224e40b9370024d40e9330224c40192f02a4ac0a92700648c0786f0261ac0786702618c0385f02616c0785700e14c0484f02612c0784701210c0783f01e0f40983b0260e40783701e0d4098330260c40182f0260ac0782700608c0781f02606c1381a01e05c2f01602604c02d6e00b5b402c6a00f1a402c6600b18402c5601715402b5d012d640cb5500ad4402a5d0069640aa550069440296d0225940295d0225640895500a5440285d0261640785500a1440881a02205802d6e00f5b403d6500b58805c6600f19402c5e00b17403b4d012d240cb4500ed0403a4d0069240aa450069040395d0225540394d0225240894500e5040384d0261240784500e1040881a02205a5505e95014803d6e00f5b402c6e00b1b402c5e00f16402c5200f1440cb6d012da405b65012d840aa6d0069a405a650069840596e0225b65316c0165a405965016588089610225800895d0225540894d0225140586e01e1b40786c0161a405865016188098610261800881a02205802c5d00b16802c5600f1565103a9400d802d6d00b5a802d6600f59402c6e00b1b403c5e00b17402b4d00ad2804b49012d2002b46032d140cb4400ad0402a4d00a92801a4900692002a4602a9140aa440069040294d00a52808949022520029460225164f14400a5040284d00a128098490261200284601e1140784400a1040881a02205a5745f95916e5245793914c0cb5f012d6c0cb57012d4c0cb4f012d2c0cb47012d0c0aa5f00696c0aa5700694c0aa4f00692c0aa4700690c04a3f0068ec06a370068cc0895f02256c0895702254c0894f02252c0894702250c0493f0064ec089370124cc0192f0124ac0892700648c0785f02616c0785702614c0784f02612c0784702610c0483f0260ec078370120cc0182f0260ac0782700608c0781f02206c0881a01e05c0881602204e7056f9bd5ae6356796958c06c6f00b1b806c6b9651a806c6701b19806c6300b18806c5f00f17806c5b96116806c5701b15806c5300f1480cb6f012dac0cb67012d8c0cb5f012d6c0cb57012d4c01b4f006d3801b4d02a9bc01a6b02a99c01a6302a97c01a5b02a95c01a5301293c04a4e01293404a3f0128f801a3b0068e401a330128c801a3102e5be1c16b02e59e0016302e57de315b02e55dc715301a53c0694e0025340b94c01a52c0694901a51c0094501a50c069420225064d1400124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0985b01e15c0985301a13c0684e01e1340784c01a12c0684901a11c0684501a10c06842026104098400120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b40c068078170640580981300b9f802e7d00b5e803d7900b5d802d7100b59805d6500b1b404c6901319402c61006db401b69006d9401b61006d3401b4a012d1801b4500a9f801a7d00a9f001a7a00a9d801a750429d001a7200a9b801a6d00a9b001a6a0069a401a6800a99801a6504299001a6200698401a6000e97801a5d00e97001a5a03a95801a5503a95001a5201293801a4d0068f801a3d0025b408969002594029610024b40192a0224a62c1280064980092502e4900192100a1b40986901e194028610060b40182a0260a4098280060980782501e090018214080681801600b9f803e7d00f9d402e720175d803d7500b5b802d6d00f17404c5901315403c51006d7401b59006d5401b51006d3401b4a012d1801b4500a9f801a7d00a9f001a7a0369d801a750369d001a7200e9b801a6d00e9b001a6a00e99801a6503e99001a6200e97801a5d00e97001a5a00696401a5800e95801a5503e95001a5200694401a5001293801a4d0068f801a3d00257408959002554039510024b40192a0224a62b1280064980092502e4900192100e1740985901e154038510060b40182a0260a4098280060980782501e09001821404068170160235b001c60006d800b86c05a18001d600071800096c91c1b2450600275b001c60006d800b86c91c18001d600071801696c9145800786c00f5b803d6d0075a401d6500758801d6100758002c6e00b1b401c6900719401c6200718401c6000b17803c5900b14803c51012db404b69012d9404b610069b401a6900699401a619245b80096d0025b00896900259648162022584089609181b80786d01e1b00986901e1964406202618409860400068160160068f401a3a0128d801a3590806a41016006d3401b4a012d1801b4500a9b801a6d00a9b001a6a03699801a6503699001a6200e97801a5d00e97001a5a03a95801a5503a95001a5201293801a4d0068f801a3d0064b40192a0224a40892800649808925900490019210060b40182a0260a4098280060980782501e0900182102206808816 17 131071 7 127 11 2047 22 4194303
def cc_44_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xae26a91ce96db622f17bd9dd03e6c4f9a31c5f929711a5293911f136db4a7e720b285dca1700c5a8316a00590316400578310aa8428010a0041820ba9807ce01414028500a000005 0x2b6e00ada802b6600ad8803b5e00ed6803b5600ed4801b4e006d3404a4a00692404a4600690404a3601a8d40493d0224e4089350124c40483d0260e4078350120c40881a02205802e7d00b9e802e7600f9d402d7e00b5f403d6e00b5b402c5d00b16804c5901316002c5601315412c5400b14402b7e00ade802b7600adc803b6e00eda803b6600ed8802b5e00ad7402b5c00ad6804b59012d6002b56012d5412b5400ad4802b5100ad4001b4e006d3402a5d00a96801a5900696002a5602a9540aa5400694404a4a00692404a4600690404a3601a8d40095d00a568089599f8560029560025540b95400a5440093d0224e4009350124c40285d00a168098590261600285601e1540785400a1440483d0260e4078350120c51b01a12005804d6f0135b804d6d0371bc05c6d0371ac03c6903719c05c6503718c03c6100b17c0dc5b03715c02c5300adbc02b6d006dac01b69012d9c02b65012d8c01b6100ad7c04b5b012d6404b5700ad4c04b51012d3c04b4b012d1c04b4302a9bc06a6d0069ac01a6901a99c06a6500698c01a6100a97c0aa5d00696c0aa5702a95401a5302a93c01a4b02a91c01a430128fc01a3b0128dc01a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0d95b02e55c0295302e53c1094b02e51c109430124fc0493b0124dc049330064bc0a92b02a49c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285301e13c0984b01e11c098430120fc0483b0120dc048330060bc0982b01e09c0182301e07c0981b0660680781711c0580981303b5bc02d6e03b5ac05d6a03b59c05d6603b58c02d6203b1bc03c6b03b19c03c6301317c04c5e01317404b6f012dac04b67012d8c03b5f00ed7401b5b006d6404b5700ed5404b53006d4403b4f012d2c04b49012d1c03b43012d040aa6f0069ac0aa6700698c0aa5f01a97401a5b00696406a5701a95401a5300694403a4f02a93401a4b02a91c0aa4500690c04a3f0068ec04a370068cc0b96f03e5ac0b96703e58c0b95f0025740e95b0225640b9570025540e9530225440394f03a52c0b94700e50c0493f0124ec049370124cc0192f02a4ac0a92700648c0786f0261ac0786702618c0785f03a1780785d01e1700985b0261640785701e1540985303a148098510261400384f02612c0784700e10c0483f0120ec048370120cc0182f0260ac0782700608c0781f02606c1381a01e05c4501602604e8256fa055ae7f5679f558c04c6f0131ac04c6701318c04c5f01316c04c5701314c04b6f00adb804b6b012da804b679f0d9804b6300ad8804b5f00ed7804b5b012d6804b579ecd5804b5300ed4801b4f006d3801b4d02a9bc01a6b02a99c01a6302a97c01a5b02a95c01a5300692c04a4a00692404a4701291801a4300690404a370128d806a3502e5be1e16b02e59e0316302e57de515b02e55dca15301253c0494b01251c049430124fc0093d0124ec089390124dc009350124cc049310064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0985b01e15c0985301213c0484b01211c048430120fc0483d0120ec098390120dc078350120cc048310060bc0982b01e09c0182301e07c0981b468068078171100580981300b9f802e7d00b5e803d7900b5d802d7100b59805d6500b1b404c6903319402c61006db401b69006d9401b61012d3801b4d006d1401b4200a9f801a7a00a9d801a7200a9b801a6d00a9b001a6a0069a401a6800a99801a6504299001a6200698401a6000e97801a5a03a95801a5201a91801a450068f801a3d0025b408969002594029610024b4089290024940192100a1b40986901e194028610060b40982901e094018214640684301600b9f803e7d00f9d402e720175d803d7500b5b802d6d00f17404c5903315403c51006d7401b59006d5401b51012d3801b4d006d1401b4200a9f801a7a0369d801a7200e9b801a6a00e99801a6200e97801a5d00e97001a5a00696401a5800e95801a5503e95001a5200694401a5001a91801a450068f801a3d00257408959002554039510024b4089290024940192100e1740985901e154038510060b40982901e0940182146006842016012d3801b4d006d1401b4200a9b801a6a03699801a6200e97801a5a03a95801a5201a91801a450068f801a3d0064f4089350064b408929022494019210060b40982901e094018210220680881600f9f803e7d00b5f802d7d00b5b803d6900b58803d610171f80cc7d0331f004c790171d405c720131c404c70006df401b79006dd401b71012d3801b4d006d1401b420169f801a7d0469f001a7a0069e401a780169d801a750169d001a720069c401a7000a9b801a6a03699801a6200e97801a5a03a95801a5201a91801a450068f801a3d0165f80097d02e5f0059790025d4059720225c6771700024b408929002494019210161f80787d01e1f0058790161d4058720261c4098700060b40982901e0940182145806840016012d3801b4d006d1401b4200a9b801a6a00a99801a6200e97801a5a00e95801a5201a91801a450068f801a3d0064b408929022494019210060b40982901e094018210220680881600b9f402e7a00b9d803e7500b5f802d7d00f5b802d6d00b17402c5a01316404c5800b1580cc5503315002c51006d7401b5a006d6401b5800ad5801b55046d5001b51012d3801b4d006d1401b4200a9f801a7a00a9d801a7200e9b801a6a00e99801a6200a97801a5d00a97001a5a00696401a5800a95801a5504695001a5200694401a5001a91801a450068f801a3d0025740295a0225667515800a5580095502e550029510024b4089290024940192100a1740285a0261640985800a1580785501e150028510060b40982901e094018214500683e0160075bc01d6e0075b40dc6f0171b40dc6b00f1a40dc670171940dc6300f18402c5f03716c0dc5700b14c0cb6f01adb404b6b00ada406b6701ad9402b6300ad8402b5f032d7404b5b032d5c0cb5500ad4c0cb4f012d2c0cb47012d0c01a6f0069b401a6b0069a401a6700699401a6300698401a5f00696c01a5900695c01a5300694401a4f00692c01a4700690c01a3f0068ec01a370068cc0b96f0025b40d96b0225a40b9670025940d9630225840295f03656c0b95700a54c0b94f04252c0b94704250c0493f0324ec0b9370124cc0192f0064ac0192700648c0786f0361b80786d01e1b00986b0261a40786701e19409863036188098610261800285f02616c0785700a14c0784f02612c0784702610c0483f0260ec078370120cc0182f0060ac0182700608c0781f02606c1981a01e05c3c01602604c0ed6f00b5b80ed6b0175a80ed670175980ed6300b5880ec6f00f1ac0ec6700f18c01c5f00717801c5d032dbc04b6b032d9c04b63032d7c06b5d012d6c03b5901ad5c06b5500ed4c03b5100ed3c0cb4d012d2c0cb47032d1403b430069bc01a6b00699c01a6300697c01a5d00696c01a5900695c01a5500694c01a5100693c01a4b00692401a4700690c01a410068fc01a3b0068dc01a3302e5bc0f96b02e59c0f96302e57c0095d03a56c0895902e55c0095503a54c0895100e53c0e94b02e51c039430124fc0c93b02e4dc049330064bc0192b00649c0192301e1bc0986b01e19c0986301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c038430120fc0983b01e0dc048330060bc0182b00609c0182301e07c0981b04e068078170ec058098139e55be7856b9d959e745630331bc04c6b03319c04c6303317c04c5b03315c04c53006dbc01b6b006d9c01b63006d7c01b5b006d5c01b53006d3c04b4e006d3401b47006d1401b43006d0801a6f00a9b801a6b0069a801a679cc99801a6300698801a5f00e97801a5b00696801a579c895801a5300694801a4701a91801a450068fc01a3e0068f40b96f8745ac0b96780858c0b95f79056c0b95772454c0494f03252c0b94701250c0193f0064ec019370064cc0192f0024b40192b0224a401927002494019230064840786f0261ac0786702618c0785f02616c0785702614c0484f02612c0784701210c0183f0060ec018370060cc0182f0060b40182b0260a40182701e094018230060840781f02606d1301a01e05c3a01602604c02e7e00b9f402d7a00f5e402d7600b5c402d6601759402c7e00b1e802c7600b1c802c6e00b1b402c6c00b1a806c690431a002c6601b19406c6400b18802c6100b18003c5e03b16806c5903b16006c5600f14806c5100f14002b6d012da40cb6500ad8401b4e006d3402a6d0069a40aa6500698404a4e01293404a3e0068e404a320068c40096d0225a40096500a5840694e0025340b94c01a5240094501a5080894195c5000286d0261a40786500a1840684e01e1340784c01a1240684501a108098410261011201a0e405802e7e00f9f403e7500b9c805d7600f5d402d6e00b5b402c7e0371e806c790371e006c7600b1c806c7100b1c003c6e00f1a803c6600f18803c5e00f17403c5c00f16806c5903f16003c5601b15406c5400f14803c5100f14003b5d012d640cb5500ed4401b4e006d3403a5d0069640aa5500694404a4e01293404a3e0068e404a320068c40095d0225640095500e5440694e0025340b94c01a5240094501a508089419585000385d0261640785500e1440684e01e1340784c01a1240684501a108098410261011101a0e005808a3c02e0f0168300024f26c03c9a80c009a3c02e0f26c03005a4f26a13001e0f002d6e00f5a402d6200f58402b6e00eda803b6600ad8803b5e00ad6802b5600ed4804b4e006d2801b46012d0804a4e00692404a4200690404a3d0068e404a350068c66e13e0024f40093c0224e4009359b44c8089310224c26b03e01e0f40783c0260e4078359a40c8098310260c11001a0dc05a6703e9980c802c6e0371a806c6600b18803c5e03b16806c5600f14801b4e006d3404a4e01293404a3e0068e404a320068c40694e0225366514c01a5240694501a508089410225000893d0224d40892d0224940684e01e1340784c01a1240684501a108098410261000881a02205803e7e00f9f402d7e00b5f402d6e00f5a402d6200f58405c7e01b1f406c7c0171e805c790171e005c760171d405c740171c806c719a11c002c6e0371a806c6600b18803c5e03b16806c5600f1480cb7d012de405b75012dc401b4e006d340aa7d0069e405a750069c404a4e01293404a3e0068e404a320068c40597e0025f40b97c0165e4009750165c8089719905c00694e0025340b94c01a5240094501a508089419485000587e01e1f40787c0161e4058750161c8098710261c00684e01e1340784c01a1240684501a108098410261010e01a0d005802b400228f00293002e0f01683000ad0002a300024f26003c9780c002b400268f00293002e0f260030 18 262143 7 127 11 2047 22 4194303
def cc_44_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x991bb241c62cf6c590188c4d08529f96ebba71709d6d35bd8b76adf6f5bb06b16c150e426a6f47bb28299ceeec9aa6730b92541aca7c093ca623b7c385e4527c871670a47c0ccf8128e0004a 0x335bc0fd6b03359c0fd6300f1bc03c6b00f19c03c6300f17c12c5e00f1740cb6f012dac10b6a032d9c10b66012d8c03b5f00ed7803b5d00ed3c03b4b012d2403b4700ed0c03b4102a9bc01a6b02a99c01a6302a97c01a5b0069640aa5700694c01a5100e91c03a4603a91404a3f0068ec0aa370068cc0b96f0425ac0b96703e58c0b95f03256c0b95704a54c0394f00e52c0394700e50c0493f0324ec0b9370124cc0192f02a4ac0a92700648c0786f0261ac0786702618c0785f04a1780985b01e15c0985304a1480384f00e12c0384a00e11c0384600e10c0483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1e81a01e05c7101602604c0cd6f00b5b80cd6b0375a80cd670335980cd6300b58803c6f00f1ac03c6700f18c03c5f00f17401c5b00716403c5700f15403c530071440cb6f012dac10b6a032d9c0cb66012d8c03b5f00ed7803b5d00ed3c03b4e00ed2c03b4700ed0c03b4202a9bc01a6b02a99c01a6301a97c06a5d00696c01a5901a95c06a5500694c01a5100e93c01a4b00e91c01a430128fc06a3d0068ec06a3701a8d401a3302e5bc1096b02e59e0a16302e57c0095d03256c0895902e55c0095503254c0895100e53c0394b00e51c039430124fc0c93b0324e40b9370124cc119310064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0785d02616c0985901e15c0785502614c0985100e13c0384b00e11c038430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b056068078171c00580981300f5bc03d6b00f59c03d6300f1bc02c6e00f1ac03c6a00f19ea246600f18c02c6200717c01c5e0071769f36f042dac10b67046d8c03b5f00ed7403b5b00ed5e9e35500ed4c03b4f00ed3403b4b012d2403b47a74d1403b4300ed040aa6f0069ac0aa6700698c01a5b00e96801a5900e95c03a5600694c01a5100e91c03a46a589140aa3f0068ec0aa370068cc0b96f0425ac0b96782058c0395f00e56c0395700e54c0394f0025340394b022524039470025140394300e5040b93f6a84ec0b9370464cc0192f02a4ac0a92700648c0786f0261ac0786702618c0385f00e16c0385700e14c0384f00e1340384b00e128098490261200384700e1180784501e1100384300e1040783f0260ec078370260cc0182f0260ac0782700608c0781f02606d2501a01e05c6c01602604c09a3c0131b404c650131680ec56006db801b6a032d9801b6200ed7804b5a02ad5803b5200ad3801b4a006d1801b420069a80da6600697401a550068f401a390068d401a310024f4089390024d40893101e0f41483a0260e409838a6c0d80783501e0d0098310520686b01600b5f804d7d0135d402d720135a80ed6603f1d804c7500f1b804c6a03b19803c6200b17802c5d006de80db7600edb801b6d006d9401b62006d3401b49006d1401b4100a9f801a7a0369d801a7203e99801a6501297801a5a01295801a5201293801a4d01293001a4a00692401a4801291801a45a6891001a4200690401a400068f801a3d00253408949002514049410024b408929002494019210121340484a026124098480121180784501e110048410060b40182a0260a4098280060980782501e09001821052068690160075bc01d6e0075b40ec6f00f1ac03c6902b19c03c6300f18402c5f00f16c0dc5700b14c10b6f02adac0ab67042d8c02b5f03ed740db5b036d5c10b5500ad4c03b4f03ad2c0eb4700ed0c01a6f0429b801a6d00697c02a5e00696c01a5700694c01a5200691c0aa4600691401a3f0068ec01a370068cc0b96f02a5ac0a96704258c0295f03656c0b95700a54c0394f03a52c0b94700e50c0b93f04a4ec0b9370464cc0192f0064ac0192700648c0786f0421b80986b01e19c098630421880285f02616c0785700a14c0384f02612c0784700e10c0783f0260ec078370260cc0182f0060ac0182a00609c0182600608c0781f02606c1481a01e05c6801602604c01d6f0075b801d6d0171bc05c6d00f1ac02c6901719c05c6500b18c02c6100b17c05c5d00f16c05c5701715402c53036dbc0cb6d036dac04b69036d9c0cb65036d8c04b6100ad7c0fb5d036d6c0db57036d5402b5300ed3c0eb4b03ad1c03b430069bc01a6d0069ac01a6900699c01a6500698c01a6100697c01a5b00696401a5700694c01a5100693c01a4b00691c01a430068fc01a3b0068dc01a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0d95b0365640b95700a54c0f95100e53c0e94b02e51c0394302e4fc1293b02e4dd901330064bc0192b00649c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285300e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0182b00609c0182301e07c0981b0520680781719c0580981302b5bc02d6e02b5ac05d6a02b59c05d6602b58c02d6200f1bc03c6b00f19c03c6300717c01c5e0071740fb6f03edac0fb6703ed8c0ab5f01ad740ab5b012d640ab5701ad540ab53012d4403b4f00ed3403b4b00ed1c0eb4500ed0c01a6f0069ac01a6a00699c0aa6600698c01a5f00e97801a5d00693c03a4e00692c01a4900690c01a4200690401a3f0068ec01a370068cc0b96f03e5ac0b96703e58c0a95f0025740a95b0225640a9570025540a9530225440394f00e52c0394700e50c0b93f0464ec0b9370464cc0192f0064ac0192700648c0786f0261ac0786702618c0785f01e1740985b0261640785701e154098530261440384f00e12c0384700e10c0783f0260ec078370260cc0182f0060ac0182700608c0781f02606c1381a01e05c6601602604c0ed6f00f5ac0ed6700f58c0cc6f00b1b80cc6b0371a80cc670331980cc6300b18803c5f00f1780cc5b01b1680cc5701b15803c5300f1480cb6f012dac0cb67012d8c03b5f012d6c0eb5a032d5c0cb5600ed4c01b4f006d3801b4d0069bc01a6b00699c01a6300697c01a5d00696c01a5700695401a5300693c01a4d00692c01a4900691c01a4500690c01a410068fc01a3b0068e401a370068cc01a3102e5be2216b02e59c0f96300e57c0e95b02e55c0395302e53c0094d03252c0894902e51c0094503250c089410124fc0c93b02e4dc049330064bc0192b00649c0192301e1bc0986b01e19c0986300e17c0985b01e15c0385301e13c0784d02612c0984901e11c0784502610c098410120fc0983b01e0dc048330060bc0182b00609c0182301e07c0981b056068078171940580981303b5bc03d6b03b59c03d6303f1be9946b04b19c0fc6300f17c0ec5b03b15c03c53006dbc01b6b006da801b67a60d9801b63006d7c03b5e006d7401b57006d5401b53006d4801b4f006d2c01b47006d0c01a6f00a9b801a6b0069a801a67a5c99801a6300698801a57a5895801a5500693c04a4e00692c01a4a00691e9524600690c01a420068fc01a3e0068f40b96f8845ac0b96703e58c0395f03a56c0b95700e54c0b94f04a52c0b94763850c0193f0064ec019370064cc0192f0024b40192b0224a401927002494019230064840786f0261ac0786702618c0385f02616c0785700e14c0784f02612c0784702610c0183f0060ec018370060cc0182f0060b40182b0060a8098290260a0018270060980782501e090018230060840781f02606d2301a01e05c6101602604c02d6f0175b403d6b01759c05d6500b58c05c6701719805c6500b17c02c5e00716c01c5a01715c01c5600f14c02c5200adbc0db6b036da40db6700ad8c0fb6100ed7c0eb5b03ad5c03b53036d3c0cb4d036d2c04b49036d1c0cb45036d0c04b4100a9bc0aa6d0069ac0aa6702a99401a6300e97c01a5b02a95c01a5300e93c03a4d00692c01a4902a91c03a4500690c01a4102a8fc01a3b02a8dc01a3300a5bc0d96b02e59c0296300e57c0e95b02e55c0395302e53c0094d03652c0894902e51c0094503650c0894102e4fda913b02e4dc119330064bc0a92b02a49c0192300a1bc0986b01e19c0286300e17c0985b01e15c0385301e13c0784d02612c0984901e11c0784502610c0984101e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b0520680781718005809813026d300fa5404259002c6e0131a804c6600b18803c5e00716801c5600f14802b6e012da402b62012d840cb5d03ad680eb56032d540fb5400ad3404b4900ad1404b4102a9b40da6a0369980aa6504299003a5e00696403a5200694403a4d00692403a450069040094d022524009450225040784d052128098490261229204601e114078440261041481a17805804e7e0139f40fd7e02b5f40ad7c0335e80fd790335e005d760175d405d740435c80fd71a455c002d6e0375a805d6600b5880ec7d00f1e405c7500f1c401c5e00717402b7e00adf402b6e012da402b62012d840cb5d012d6406b55012d440cb4d03ad280eb46032d140fb4402a9f401a7901a9d401a7102a9b40da6a0369980aa6504299003a5e00e97403a4e00692403a420069040097d0225e4009750225c40095d022564009550225440787d0261e4078750261c40785d026164078550261441481a1740580ed6f00f5ac0ed6700f58c0cc6f00b1b80cc6b0331a80cc670371980cc6300b18803c5f00f17801c5b0071680cc5700715803c5300f1480cb6f032db804b6b032d9c04b6303ed8803b5f012d6c0eb5a032d5c0cb5600ed4c06b4701ad1806b4502a9bc01a6b02a99c01a6300e97c01a5b02a95c01a5300e93c03a4d00692c01a4901a91c03a4500690c01a410128fc06a3d0068ec06a3701a8d401a3302e5be2016b02e59c0f96300e57c0e95b02e55c0395302e53c0094d03252c0894902e51c0094503250c089410124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0986b01e19c0986300e17c0985b01e15c0385301e13c0784d02612c0984901e11c0784502610c098410120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b056068078171700580981302b5bc0fd6b02b59c0fd6300f1bc03c6b00f19c03c6300f17c11c5e00f1740cb6f012dac0cb67012d8c0cb5f012d6c04b5902ad5c04b53012d4403b4700ed180eb4502a9bc01a6b0429a80aa6704299801a6300e97c03a5e00e97403a4f00692c01a4900e91c01a4300690404a3f0068ec0aa370068cc0b96f0425ac0b96703e58c0b95f02a56c0a95704654c0394f00e52c0394700e50c0493f0324ec0b9370124cc0192f02a4ac0a92700648c0786f0261ac0786702618c0785f02616c0785702614c0384f00e12c0384700e10c0483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1e81a01e05c5b01602604c0cd6f03b5ac0cd6703b58c0ac6f03b1ac0ac6703b18c04c5f01317801c5b0071640ac5703b14c04c5200714401c50032dbc04b6b03eda80cb6703ed9804b6300ed7c03b5e00ed740cb4f03ad3804b4b012d240ab47012d0c0eb42012d040aa6f0069ac0fa6a02a99c0fa6600698c0aa5f03a97801a5b0069640aa5700694c0ea5200694403a4f00e93803a4d0128fc01a3b02a8dc01a3302e5bc0f96b02e59c0f96302e57c0c95b02e55c0e95302e53c0a94b02a51c0e9430124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0e85e02616c0785702614c0e85201e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b04e068078171680580981300b5bc02d6e0375ac0ad6700b58c02d6200b1bc03c6b03719c02c6300717c01c5e00717402b6f036dac0db6700ad8c0fb5f02ad6c0ab5703ed4c03b4f042d340eb4b03ad1c0fb4500ed0c01a6702a99801a6500697c0fa5e00697401a4f00e93801a4b00691c01a4300690801a3f0068ec01a370068cc0296f0365ac0b96700a58c0b95f02a56c0a95703e54c0394f03a52c0b94700e50c0b93f04a4ec0b9370464cc0192f0064ac0192700648c0286f0261ac0786700a18c0785f02616c0785702614c0384f02612c0784700e10c0783f0260ec078370260cc0182f0060ac0182700608c0781f02606c1481a01e05c5901602604c01d6f0075b801d6d00b1bc02c6e00f1ac03c6902b19c0ac6300b18803c6100b18002c5f00b1780ac5b02b1640ac5700b14c02c5202b1440ab6f02adb803b6b00eda40ab6700ed8c0ab6200ed8402b5f00ed6c0db5700ad4c01b4f006d3801b4d02a9bc0aa6b02a99c0aa6300a97c0fa5d03696c0da5704295402a5302a93c0aa4b02a91c0aa4300e8fc10a3d03a8ec0ea3703e8d403a3302a5bc0a96b02a59c0a96300a57c0d95b02e55c0295302a53c0a94b02a51c0a94300e4fc0e93b02e4dc0393302e4bc1192b02e49c1192301e1bc0a86e0261ac0786702618c0a86200a17c0985b01e15c0285301e13c0984b01e11c0984300e0fc0983b01e0dc0383301e0bc0982b01e09c0982301e07c0981b052068078171600580981302b9f80fe7a02b9d80fe720075b801d6d0471b40ac6902b19411c610471740ec5503ede80ab7600edb803b6d00ed7801b5900ed4801b5102e9f808a720029b408a6a0229a408a6802a99800a6502a99008a5a02e9580ba4e02290808a3a02a8d80297e0225e80f97600a5c80096e0025b40096c0025780195a006558039520125380894a046518049420024f80393a00e4d8019320224b80892d01e1b40986901e1940986101e0b40082a0020980782515c0900781d022068098190260600881601e054078140220440ad6f00b5b80fd6ba4d5a80ad670175980fd6300b5880ec6f00f1ac0ec6700f18c01c5f00717801c5d03edbc11b6ba40d9c0fb63046d7e8f35d02ad6c04b5902ad5c06b55046d4c04b5100ed3e8e34d03ad2c0eb47a34d1403b4302a9bc01a6ba309a80aa67a2c99801a6300e97c03a5e00e97403a4f00e93801a4b00692401a4300e90801a4102a8fc01a3b02a8dc01a3302e5be1f16b02e59c0f96302e57c0095d02a56c0895902a55c00955a2854c0895100e53c0e94b02e51c0394302e4fda813b02e4dc119330064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b48806807817158058098130268f002c6d00b1a802c6601319402b6e006da801b66006d8803b5e00ad6802b5600ad4804b4e006d2801b46006d0801a5d00696803a5600695401a3d0068e401a350068c40093d0224e4009350224c68803e01e0f40783c0260e4078350520c8098310260c01481a15005802d7d00b5e802d760135d402c7e00b1f403c6e00b1a803c6600b18804c5e00b17401b6d006da803b66006d9401b4d006d2401b45006d0402a7e0069e802a760069c803a6e0069b404a5e00696804a5600694802a4e00693402a4c00692801a4900692002a460069168724400690801a4100690001a3e0068f40094d0225240094500a5040092d0224a4009250064840284d0261240784500a1040182d0260a4078250060841481a14c05801d6f0075b801d6d00b1bc02c6d00f1ac03c6900f19c02c6500f18c03c6100b17c03c5b00f16403c5700b14c03c51036dbc0cb6d036dac04b69036d9c0cb65036d8c04b6100ad7c12b5d036d6c0db57036d5402b5300ed3c03b4b00ed1c03b430069bc01a6d0069ac01a6900699c01a6500698c01a6100697c01a5b00696401a5700694c01a5100693c01a4b00692801a4700e91801a430068fc01a3b0068dc01a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0b95d03656c0b95702e5540295300e53c0394b00e51c0394302e4fc1293b02e4dd8c1330064bc0192b00649c0192301e1bc0d86e01e1b40786c0261ac0986901e19c0786502618c0d8620261840986000a17c0785d02616c0785701e1540285300e13c0384b00e11c0384301e0fc0983b01e0dc098330060bc0182b00609c0182301e07c0981b066068078171440580981300f5bc03d6b00f59c03d630331bc02c6e0331ac0dc6a03319c0cc6603318c02c6200f17c03c5e00f16c03c5a00f15c03c5600f14c03c52032dbc04b6b042da80cb67032d9804b6300ed7c03b5e00ed6c03b5700ed4c03b52006d3c01b4e006d3401a6f0069ac01a6700698c01a5f00697401a5b00695c01a5500694c01a4f00693401a4b00692401a4700691401a4300690401a3f0068ec01a390068dc01a330068c40b96f0425ac0b96781858c0395f00e56c0395700e54c0b94f0025340c94b0225240b9470025140c9430225040493f02e4f40c93b02e4dc0b9350124cc0192f0064ac0192700648c0786f0261ac0786702618c0385f00e16c0385700e14c0784f0321380784d01e1300984b0261240784701e11409843032108098410261000483f01e0f40983b01e0dc078350120cc0182f0060ac0182700608c0781f02606c1581a01e05c4f01602604c03d6f00f5ac03d6700f58c12c6f0431ac10c67a1918c03c5f00f16c03c5700f14c01b6f006dac01b67006d8c01b5f006d7401b5b006d6801b5700ed5801b55006d3c01b4b006d1c01b430069bc02a6e0069ac01a6a00699e8526600698c01a6200697c03a5e00697401a4f01293801a4b00692801a47a1091801a4300690801a3f0068f801a3d02e5bc1096b02e59e0416300e57c0395b00e55c0395302e53c1294b02e51d8a1430064fc0193b0064dc019330064bc0092d0064ac0892900649c0092500648c0192101e1bc0986b01e19c0986300e17c0385b00e15c0385301e13c0984b01e11c098430060fc0183b0060dc018330060bc0182d0060ac0982900609c0782500608c0182101e07c0981b484068078171380580981300b9f802e7d00b5e803d7900b5d802d7100b59805d6500b1b404c6901319402c6100adf802b7a00add802b7200adb802b6d00adb002b6a012da404b6800ad9804b65042d9002b6200ad8402b6000ed7804b5a03ad5803b52006d3801b4d00a9b401a6902a99401a6101292801a4901291801a410128d806a350025b408969002594029610024f4089390024d40493100a1b40986901e194028610120f40983901e0d4048314800684d01600b9f803e7d00f9d402e720175d803d7500b5b802d6d00f17404c5901315403c5100adf804b7a036dd802b7200edb803b6a00ed9803b6200ed7803b5d00ed7003b5a012d6404b5800ed5804b5503ed5003b5200ed4403b50006d3801b4d00e97401a5902a95401a5101292801a4901291801a410128d806a3500257408959002554039510024f4089390024d40493100e1740985901e154038510120f40983901e0d40483147c0684c01600adb804b6a036d9802b6200ed7804b5a03ad5803b52006d3801b4d01292801a4901291801a410128d806a35012534089450124f4089390224d4049310120f40983901e0d4048310220680881600f9f803e7d00b5f802d7d00b5b803d6900b58803d610131f404c790131d404c71016df804b7d04adf004b7a012de404b78016dd804b75016dd004b72012dc404b7000adb804b6a036d9802b6200ed7804b5a03ad5803b52006d3801b4d0169f80aa7d02a9f001a790169d405a720069c401a7001292801a4901291801a410128d806a350165f80097d02e5f0059790025d4059720225c6801700024f4089390024d4049310161f80787d01e1f0058790161d4058720261c4098700120f40983901e0d4048314740684a016 19 524287 7 127 11 2047 22 4194303
def cc_44_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x942032389a36a1438e9870030949a02213ccef72aded6fcd93b4aeef156ce2a1f752a33a52834756084b40f6e51ba6730dce53dbca74093ba62318c37dcc52f98706b071de0e00412930004a 0x9d6c00b5b401d6900b59401d6100b1b403c6900b19402c6100adb402b69032d9402b6100ad740cb5500ed2803b4600e9b401a6902a99401a6100a96802a5600e9340aa450025b40896900259408961af81b80786d01e1b00986901e19414862026184098600520689c0160079f801e7d00b5b403d6900f59402d6100b1f802c7a00b1d802c7200b1b802c6d00b1b002c6a00f1a403c6800b19803c65af519002c6200b18402c6000f17803c5d00adf40cb7500adb404b69032d9402b6100ed6804b5900ed5803b5100ed180fb4500a9e801a7900a9d801a7100a99810a6500e9740aa5500e93401a4902a91401a410025b40896900259402961002534089490025140394100a1b40986901e1940286100e1340984901e114038410520689b0160075bc01d6e0075b402c6f00b1ac02c6700b18c02c5f00b17402c5b00f16402c57b0515402c5300b14402b6f00adb402b6b00ad9ec036500ad8c02b5f00ad7402b5b012d6402b57afcd5402b5300ad46bc34f03ed2c0fb47046d0c01a6b00a9a801a6900a99c02a6600698c01a6100a95c02a56adc9540aa4f00692c0aa4700690c0aa3f0068ec0aa370068cc0296f00a5ac0296700a58c0295f0025740295b022564029570025540295300a5440b94f03e52c0b94773c50c0b93f6b84ec0b9370464cc0192f02a4ac0a92700648c0286f00a1ac0286700a18c0285f00a1740285b0261640285701e1540285300a1440784f02612c0784702610c0783f0260ec078370260cc0182f0260ac0782700608c0781f02606d2c01a01e05c9a01602604c09a3c0131a80dc6601317404c5500adb804b6a02ad9802b62006d7801b5a032d5801b5200ed3801b4a006d1801b420069b401a650069680ea560068f401a390068d401a310024f4089390024d408931ae80f80783d01e0f00983901e0d4148320260c409830052068980160135e80dd7600f5b804d6d01359403d6200b1f804c7a0371d802c7203f19804c6500f17803c5d00adf801b7d006dd401b72006da80eb66006d3401b49006d1401b4103e9d801a7500e9b801a6a03a99801a6201297801a5a01295801a5201293801a4d01293001a4a00692401a4801291801a45ae491001a4200690401a400068f801a3d00253408949002514049410024b408929002494019210121340984901e114048410060b40982901e09401821052068970160075bc01d6e0075b40ac6f0171b40ac6b00f1a40ac670171940ac6300f18402c5f00b16c02c5700b14c0ab6f01adb40ab6b012da40ab6701ad940ab63012d8402b5f00ad7402b5b00ad5c0db5500ad4c10b4f03ed2c0fb47042d0c01a6f00a9b801a6d00697c02a5e00696c01a5900694c01a5200694401a4f00692c01a4a00691c0aa4600690c01a3f0068ec01a370068cc0a96f0025b40a96b0225a40a9670025940a9630225840295f00a56c0295700a54c0b94f03e52c0b94704250c0b93f0464ec0b9370464cc0192f0064ac0192700648c0786f02a1b80786d01e1b00986b0261a40786701e1940986302a188098610261800285f00a16c0285700a14c0784f02612c0784702610c0783f0260ec078370260cc0182f0060ac0182700608c0781f02606c1781a01e05c9501602604c02d6f00b5b805d6b0175a805d6701759802d6300b58802c6f00f1ac05c6a01719c05c6600b18c01c5f00717801c5d00adbc0db6b036d9c02b6303ad7c0cb5d03ad6c04b5903ad5c0cb5503ad4c04b5100ed3c10b4d03ad2c0eb4703ad1403b430069bc01a6b00699c01a6300697c01a5d00696c01a5900695c01a5500694c01a5100693c01a4b00692401a4700690c01a410068fc01a3b0068dc01a3300a5bc0d96b02e59c0296302e57c0095d03a56c0895902e55c0095503a54c0895100e53c0e94b02e51c0394302e4fc1293b02e4dd971330064bc0192b00649c0192300a1bc0986b01e19c0286301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0182b00609c0182301e07c0981b04e068078172500580981300b5bc0dd6b03759c02d6300b1bc02c6e0331ac06c6a03319c06c6600b18c02c6203317c03c5e03316c0ec5a03315c0cc5603314c03c5200adbc04b6b036da80cb67032d9802b63032d7c04b5b032d5c04b53006d3c01b4e006d3401a6f0069b401a6b00699c01a6500698c01a5f00696c01a5700694c01a4f00693401a4b00692401a4700691401a4300690401a3f0068ec01a390068dc01a330068c40296f0365ac0b96700a58c0b95f7a456c0b95704254c0b94f0025340c94b0225240b9470025140c9430225040493f0324ec0b9370124cc0192f0064ac0192700648c0286f0261ac0786700a18c0785f02616c0785702614c0784f0321380784d01e1300984b0261240784701e11409843032108098410261000483f0260ec078370120cc0182f0060ac0182700608c0781f02606c1581a01e05c9201602604c02d6f0375ac0dd6700b58c02c6f0371ac0dc6700b18c10c5fae116c12c5704314c01b6f00adb801b6d006d9c01b65006d8c01b62006d7c01b5b006d6801b57a30d5801b53006d3c01b4b006d1c01b4300699eb726600699401a5f00e97801a5b00696801a57ad895801a5300694801a4f01293801a4b00692801a47ad491801a4300690801a3f0068f801a3d00a5bc0d96b02e59c0296302e57de815b02e55c1095302e53c1294b02e51d951430064fc0193b0064dc019330064bc0092d0064ac0892900649c0092500648c0192100a1bc0986b01e19c0286301e17c0985b01e15c0985301e13c0984b01e11c098430060fc0183b0060dc018330060bc0182d0060ac0982900609c0782500608c0182101e07c0981b4ac068078172440580981300b5bc02d6e0075ac01d6a01759c01d6600b58c02d6200b1bc03c6b0171a805c6701719802c6301715c05c5601715402b6f036dac0db6700ad8c0eb5f032d740eb5b012d640eb57032d540eb53012d4403b4f03ad2c0eb4903ad1c03b43042d0402a6f0069ac0aa6700698c02a5f00a97401a5b0069640aa5700a95401a5300694403a4f02a93401a4b02a91c0aa4500690c0aa3f0068ec0aa370068cc0296f0365ac0b96700a58c0b95f0025740e95b0225640b9570025540e9530225440394f03a52c0e94902e51c039430425040b93f6b44ec0b9370464cc0192f02a4ac0a92700648c0286f0261ac0786700a18c0785f01e1740985b0261640785701e154098530261440384f02612c0784700e10c0783f0260ec078370260cc0182f0260ac0782700608c0781f02606c1381a01e05c9001602604c02d6f00b5b801d6b0075a80cd6700759802d6300b58802c6f0371ac0dc6700b18c0cc5f0331740cc5b00f1640cc5703b1540cc5300f14402b6f012dac0db6a032d9c0cb6600ad8c06b5701ad5806b55032d3c0cb4e012d2c0cb47012d0c10b4200a9bc01a6b02a99c01a6300a97c02a5d00696c01a5901a95c02a5500694c01a5102a93c01a4b02a91c01a430128fc06a3d0068ec06a3701a8d401a3300a5bc0d96b02e59c0296302e57c0095d03256c0895902e55c0095503254c0895102e53de714b02e51c109430124fc0c93b0324e40b9370124cc119310064bc0a92b02a49c0192300a1bc0986b01e19c0286301e17c0785d02616c0985901e15c0785502614c0985101e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b0560680781723c0580981300b5bc11d6e00b5b40fc6f02b1ac0ac6704318c02c5f00b16c02c5700b14c0cb6f012dac04b6902ad9c04b63012d8402b5700ad580db55032d3c04b4b032d1c04b4300a9bc02a6e00a9b402a5f00696c01a5900a95c01a530069440aa4f00692c0fa4a02a91c0fa4600690c04a3f0068ec0aa370068cc0b96f02a5ac0a96704658c0295f00a56c0295700a54c0b94f03e52c0b94704250c0493f0324ec0b9370124cc0192f02a4ac0a92700648c0786f0461b80986b01e19c098630461880285f00a16c0285a00a15c0285600a14c0784f02612c0784702610c0483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1e81a01e05c8e01602604c04d6f0135b801d6b0075a40ad6703758c04d6200758401d600371bc0cc6b03319c0dc6303717c0ac5b02b15c0dc5300adbc02b6e00adb40cb5f036d7804b5b012d640ab57012d4c0db52012d440cb4f012d2c10b4a032d1c10b46012d0c0aa6f0369b801a6b0069a40aa6700698c0da6200698402a5f00a97802a5d02a93c01a4b0429280aa4704291801a430128fc01a3b02a8dc01a3302e5bc0c96b02e59c0d96302e57c0a95b02a55c0d95302e53c1094b02e51c109430124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0986b01e19c0986301e17c0d85e02616c0785702614c0d85201e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b0660680781723405809813026d3010a6403e55002c6e0071a801c6600b18803c5e01316804c5600f1480cb6d036da80db66032d9410b6400ed7804b5900ed4804b5100ed3404b4900ed1404b4100a9b801a6900a98801a6102a9740ea5a03a9580aa5503e95002a4d00692402a450069040094d02252400945022506af04e01e1340784c02612407845052108098410261001481a23005801e7e0079f40fd7e0335f40cd7c02b5e80fd7902b5e005d760175d405d740435c80fd71ab95c002d6e0375a805d6600b5880ec7d00f1e405c7500f1c404c5e0131740cb7d012de406b75012dc40cb6d036da80db66032d9410b6400ed7803b5d00ed3804b4900ed0804b4100a9f802a7d00a9b801a6900a98801a6102a97401a5901a95401a5102a9340ea4a03a9180aa4503e9100097d0225e4009750225c40095d022564009550225441087e01e1f40787c0261e4078750421c8098710261c00f85e01e1740785c0261640785503e148098510261401481a22405801e7e0079f410d7d02b5e40ad750435c411c7d02b1e40ac750471c411c6d03719402b7e00adf402b6e006da402b62006d8410b5a02ad5800a7d0229e808a790229e00aa760029d40aa740229a80ba6602e97808a5202e93808a420228e80aa360025f80097d0025f00096e0065a80196600a5880395e0225680f95600e5480494e022528119460125080093e00a4e8029360064c80892e0224b40a87e01e1f40b87c0261e40787502a1c80987105a1c00082a0020980781d022068098190260600881601e0540781402204407d6f0275b807d6d0275b001c6f0071b801c6d00717c02c5b01f15c02c5302adbc10b6d02adac0ab6902ad9c0ab6502ad8c10b6101ed7c07b5b01ed5c07b5300ad3c0db4b036d1c02b4302a9bc11a6d02a9ac0aa6902a99c0aa6502a98c11a6101e97c07a5b01e95c07a5300a93c11a4d03692c0da4703691402a430428fc10a3b0428dc10a3300a5bc0296e00a5b40295f00656c0795700654c0294f00a5380194b0065240194300a5080194102a4fc0193b0424e80a93702a4d80193302a4bc0192b02a49c0192302a1bc0b86d02a1ac0a86902a19c0a86502a18c0b86101e17c0085d01e16c078570021540785300a13c0b84b02e11c0284302e0fc0b83b02e0dc0b83302e0bc0b82b02e09c0b82300607c0a81b02a05c018130075bc01d6e0075b40ac6f0431b40ac6b02b1a40ac6702b1940ac6304318402c5f03716c0dc5700b14c0ab6f046db40ab6b02ada40ab6702ad940ab63046d8402b5f046d740db5b036d5c0db5500ad4c10b4f042d2c10b47042d0c02a6f00a9b802a6d00a97c02a5e00696c01a5900694c02a520069440aa4f00692c10a4a02a91c0aa4600690c0aa3f0068ec0aa370068cc0a96f02e5b40a96b02a5a40a96702a5940a96305a5840295f03656c0b95700a54c0b94f04252c0b94704250c0b93f0464ec0b9370464cc0192f02a4ac0a92700648c0786f01e1b80786d01e1b00285f00616c0985700a14c0984f02612c0984702610c0983f0260ec098370260cc0182f00a0ac0982700608c0981f02606c0081a02605c0081602604c01d6f0075b801d6d0431beb346d02b1ac03c6902b19c05c6504318c03c6100b17c0dc5b03715c02c53046dbeb236d02adac04b6902ad9c06b65046d8c04b6100ad7eb135d036d6c0db57ac0d5402b53042d3c11b4bab4d1c10b4300a9bc02a6e00a9b402a5f00a97801a5b00696401a5300a94801a5102a93c01a4ba609280aa47a2c91801a4302a8fc01a3b02a8dc01a3302e5bc0096d02a5ac0896902a59c00965ab058c0896100a57c0d95b02e55c0295302e53de614b02e51c1094302e4fdac13b02e4dc119330064bc0a92b02a49c0192301e1beab06e01e1b40786c0261ac0986901e19c0786502618eaa0620261840986000a17c0985b01e15c0285301e13c0984b01e11c0984301e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b4a4068078171fc058098130268f003c5d00f16803c5601315402b6e00ada802b6600ad8803b5e006d6801b56006d4804b4e006d2801b46006d0801a6d0069a802a6600699401a3d0068e401a350068c40093d0224e4009350224c40783d0520e8098390260e2a803601e0d4078340260c41481a1f805803d6d00f5a803d6601359402c7e00b1e802c7600b1c803c6e00f1b404c5e00f17401b7d006de802b76006dd401b4d006d2401b45006d0402a7e0069f403a6e0069a803a6600698804a5e00696804a5600694803a4e00693403a4c00692801a4900692003a46006916a724400690801a4100690001a3e0068f40094d0225240094500e5040092d0224a4009250064840384d00e128098490261200384601e1140784400e1040182d0060a8098290260a00182601e094078240060841481a1f005802d6f00b5b802d6b00b5a802d6700b59802d6300b58802c6f00b1b802c6b00b19c02c6300b18801c5f00717801c5d00adbc02b6b00ad9c02b6303ad7c0cb5d03ad6c04b5903ad5c0cb5503ad4c04b5100ed3c12b4d03ad2c0eb4703ad1403b430069bc01a6b0069a801a6700a99801a6300697c01a5d00696c01a5900695c01a5500694c01a5100693c01a4b00692401a4700690c01a410068fc01a3b0068dc01a3300a5bc0296b00a59c0296302e57c0095d03a56c0895902e55c0095503a54c0895100e53c0b94d03a52c0b94702e5140394302e4fc1293b02e4dd931330064bc0192b00649c0192300a1bc0286b00a19c0286301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0182b00609c0182301e07c0981b04e068078171ec0580981300b5bc02d6b00b59c02d6300b1bc02c6e00b1ac02c6a00b19c02c6600b18c02c6203317c03c5e03316c0ec5a03315c0cc5603314c03c5200adbc02b6e00adac02b6700ad8c02b62032d7c04b5b03ed680cb57032d5804b53006d3c01b4e006d3401a6f0069b401a6b00699c01a6500698c01a5f00696c01a5700694c01a4f00693401a4b00692401a4700691401a4300690401a3f0068ec01a390068dc01a330068c40296f00a5ac0296700a58c0b95f03e56c0b95773454c0b94f0025340c94b0225240b9470025140c9430225040493f02e4f40c93b02e4dc0b9350124cc0192f0064ac0192700648c0286f00a1ac0286700a18c0785f02616c0785702614c0784f01e1340984b0261240784701e114098430261040483f0260ec078370120cc0182f0060ac0182700608c0781f02606c1581a01e05c7a01602604c02d6f00b5ac02d6700b58c02c6f00b1ac02c6700b18c12c5f03f16c0fc57a9914c01b6f006db401b6b006da801b6700ad9801b65006d7c01b5b006d5c01b53006d3c01b4b006d1c01b430069bc02a6e0069b401a5f00e97801a5b00696801a57a9495801a5300694801a4f01293801a4b00692801a47a9091801a4300690801a3f0068f801a3d00a5bc0296b00a59c0296302e57c0f95b02e55dcb15302e53c1294b02e51d911430064fc0193b0064dc019330064bc0092d0064ac0892900649c0092500648c0192100a1bc0286b00a19c0286301e17c0985b01e15c0985301e13c0984b01e11c098430060fc0183b0060dc018330060bc0182d0060ac0182a0260a40982800609c0182601e0940782400608c0182101e07c0981b49c068078171d80580981300f5bc03d6e00f5b402c6f00b1b401c6b0071a403c6700b19403c6300718402c5f00f16c03c5900f15c02c5300f1440db6f032db40db6b012da40db67032d940db63012d8402b5f036d6c0db5700ad4c03b4f00ed2c03b4700ed0c0aa6f0169b401a6b0069a40aa6701699401a6300698402a5f02a97401a5b02a95c0aa5500694c03a4f00692c03a4a00e91c03a4600690c0aa3f0068ec0aa370068cc0b96f0025b40d96b0225a40b9670025940d9630225840295f03656c0b95700a54c0394f00e52c0394700e50c0b93f6ac4ec0b9370464cc0192f02a4ac0a92700648c0786f01e1b40986b0261a40786701e194098630261840285f02616c0785700a14c0384f00e12c0384700e10c0783f0260ec078370260cc0182f0260ac0782700608c0781f02606c1981a01e05c7501602604c09d6c00b5b402d6900b59402d6100b1b401c6900b19401c6100edb403b69032d9403b6100ad6802b5600ed340cb4500a9b401a6902a99401a6100a9740aa5500e92803a460025b4089690025940896101e1b41486a0261a409868a841980786501e190098610520687401600b9f802e7d00b5b403d6900f59402d6100b1f802c7a00b1d802c7200b1b802c6d00b1b002c6a00f1a403c6800b19803c65a8119002c6200b18402c6000717801c5d00ade804b7900add802b7100ad9810b6500ed740cb5500ed3404b49032d1403b4100a9f40aa7500a9b401a6902a99401a6100e96801a5900e95801a5100e9180fa450025b40896900259402961002534089490025140394100a1b40286a0261a40986800a1980786501e1900286100e1340384a0261240984800e1180784501e1100384105206872016 19 524287 7 127 11 2047 22 4194303
def cc_44_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcdee38dfbf00b6dc9efb24df5b7269c35cfbf997ef322f9e2939c1aef7ccd2ee765c137b4aef622e6b73a55238a75dd484ce827c4f2651b1672fbce519bc86798d37313bd6191cc1bec8006f 0x2d6f00b5b805d6b0175a805d6701759802d6300b58802c6f00f1ac05c6a01719c05c6600b18c04c5f01317804c5d00adbc04b6b012d9c02b6300ed7c03b5d00ad6c02b59012d5c03b55012d4c02b5100ed3c04b4b012d2404b4700ed0c04b4100a9bc0da6b03699c02a6303a97c0aa5d03a96c01a5903a95c0aa5503a94c01a5100e93c10a4d03a92c0ea4703a91403a430128fc04a3b0128dc04a3300a5bc0d96b02e59c0296302e57c0095d03a56c0895902e55c0095503a54c0895100e53c0e94b03a5240b94700e50c109410124fc0493b0124dc0493302e4bc1192b02e49d5e12300a1bc0986b01e19c0286301e17c0785d02616c0985901e15c0785502614c0985100e13c0984b01e11c038430120fc0483b0120dc0483301e0bc0982b01e09c0982301e07c0981b04e068078173200580981300b5bc0dd6b03759c02d6300b1bc04c6d0131ac04c6701319402c6301317c04c5b01315c04c5300adbc01b6e02adac06b6a02ad9c06b66006d8c01b6202ad7c03b5e02ad6c0eb5a02ad5c0ab5602ad4c03b5200ad3c02b4e006d2c01b4a012d1c01b46012d0c02b4200a9bc01a6b0369a80aa6702a99801a6302a97c01a5b02a95c01a5301293c04a4e00692c04a4700690c04a420128fc04a3e0128f40296f0365ac0b96700a58c0b95f7b456c0b95704254c0494f01252c0494701250c0a93f0024f40a93b0224e40a9370024d40a9330224c40192f02a4ac0a92700648c0286f0261ac0786700a18c0785f02616c0785702614c0484f01212c0484701210c0783f01e0f40983b0260e40783701e0d4098330260c40182f0260ac0782700608c0781f02606c1781a01e05cc701602604c02d6f0375ac0dd6700b58c02c6f00b1b804c6d01319c04c6500b18c02c6201317c04c5b01316804c57b2d15804c53012d9edf366012d9404b5f00ed7804b5b012d6804b57b78d5804b5300ed4802b4f00ad3802b4d00a9bc0da6b03699c02a6304297e9925b04695c10a5301293c04a4b01291c04a430128fc04a3d0128ec01a390128dedd2350128cc01a3100a5bc0d96b02e59c0296302e57dec15b02e55c1095301253c0494b01251c049430124fc0093d0124ec089390124dc009350124cc0493102e4bc1192b02e49d5c12300a1bc0986b01e19c0286301e17c0985b01e15c0985301213c0484b01211c048430120fc0483d0120ec0483a0260e4098380120dc0483601e0d4078340120cc0483101e0bc0982b01e09c0982301e07c0981b4d4068078173140580981300b5bc02d6e0135ac04d6a01759c04d6600b58c02d6200b1bc03c6b0171a805c6701719802c6301715c05c5601715402b6f012dac0cb6700ad8c02b5f00ad7403b5b00ed640cb5700ad5404b5300ed4403b4f032d3404b4b032d1c0cb4500ed0c02a6f0369ac0da6700a98c0ea5f02a9740ea5b0069640ea5702a9540ea5300694403a4f03a92c0ea4903a91c03a4304290404a3f0328ec0ca370128cc0296f0365ac0b96700a58c0b95f0025740e95b0225640b9570025540e9530225440394f03a52c0b94700e50c0493f0324ec0b9370124cc0b92f5d04ac0b92704a48c0286f0261ac0786700a18c0785f01e1740985b0261640785701e154098530261440384f02612c0784700e10c0483f0260ec078370120cc0782f0260ac0782702608c0781f02606c1381a01e05cc401602604c04d6f0135b401d6b0075a40ad6701359402d630075840ac6f02b1b40ac6b00f1a40ac6703b1940ac6300f18402c5f03716c0dc5700b14c02b6f00adb401b6b006da406b6700ad9404b63006d8402b5f012d6c0cb5700ad4c0cb4f012d2c0cb47012d0c06a6701a99806a6500a97c01a5b0369680aa5702a95801a5302a93c0aa4e00692c0aa4700690c10a420128fc01a3b01a8e806a3701a8d801a3302a5bc0096d02a5ac0896902a59c0096502a58c0896100a57c0d95b02e55c0295302e53deb14b02e51c109430124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285301e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b05e0680781730c058098130139f804e7d0435f40cd790335d410d7100b1f802c7d00b1b804c6900b18804c610431680cc5604adf40cb79032dd412b7104adb40db650029f408a7a0229e408a7802e9d800a7502e9d008a6a02e9980ba5e02294808a4a02e9180ba3e0228c80097e0025f40097c0025b80496a0125980296200e5780895a03e558039520025380294a00a518049420064f80893a0464d8019320224b80892d01e1f40987901e1d40987101e0b40082a002098078253080900781d022068098190260600881601e0540781402204404d6f0135b804d6d0431bedb46d0331ac03c6903319c05c6504318c03c6100b17c0dc5b03715c02c5300adbc02b6e00adb402b5f00ad7804b5b012d6402b5300ad4804b51032d3c04b4bb44d280cb47b28d1804b4304a9beda26d0329ac01a6903299c06a6504a98c01a6100a97ec025d03696c0da57ac095402a5304293c12a4ba4091c10a430128fc0ca3b0328dc04a3302e5bc0096d0325ac0896902e59c00965b6458c0896100a57c0d95b02e55c0295302e53dea14b02e51c109430124fc0c93b02e4dc0493302e4bd7312b02e49c1292301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285301e13c0984b01e11c098430120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b4d0068078173040580981300b5bc02d6e00b5ac02d6a00b59c02d6600b58c02d6200b1bc02c6e00b1ac02c6700b18c02c6200b17c02c5e00b17402b6f00adac02b6a00ad9c02b6600ad8c03b5f00ed7404b5b012d6404b5700ed5404b53012d4403b4f012d2c04b49012d1c03b43012d0402a6f00a9ac02a6700a98c0ea5f02a9740ea5b0069640ea5702a9540ea5300694403a4f0469340ea4b03a91c0ea4500e90c04a3f0128ec04a370128cc0296f00a5ac0296700a58c0b95f0025740e95b0225640b9570025540e9530225440394f02e5340e94b02e51c0b94500e50c0493f0124ec049370124cc0b92f0464ac0b92756848c0286f00a1ac0286700a18c0785f03a1780785d01e1700985b0261640785701e1540985303a148098510261400384f01e1340984b01e11c0784500e10c0483f0120ec048370120cc0782f0260ac0782702608c0781f02606c1381a01e05cbf01602604c02d6f00b5ac02d6700b58c02c6f00b1b402c6b00b19c04c6500b18c04c5f01316c04c5701314c02b6f00adb801b6b006da802b67006d9802b6300ad880ab5f00ed780ab5b03ad680ab5702ad580ab5300ed4804b4f012d3801b4b006d2804b47006d1804b43012d0802a6f00a9b801a6b00a99c01a6300a9880aa5f00696c0fa5a02a95c0aa5600694c04a4f01293801a4b01291c01a4301290802a3f00a8f802a3d00a5bc0296b00a59c0296302e57c0f95b02e55dd415301253c0494b01251c0494302a4fc0093d02a4ec0893902a4dc0093502a4cc089310064bc0b92d02a4ac0a92702a4940192300a1bc0286b00a19c0286301e17c0985b01e15c0985301213c0484b01211c0484301e0fc0a83e01e0f40783c0260ec0983901e0dc078350260cc0a8320260c4098300060bc0782d0260ac0782701e0940182301e07c0981b05e068078172f40580981300b5bc02d6b00b59c02d6300b1bc02c6d00b1ac02c6a00b19c02c6601319404c5f01316c04c5701314c02b6f00adb802b6d00ad7c03b5e00ad6c02b5a00ad5ed735600ad4c02b5200ad3c04b4e00ad3402a6f00a9ac02a6700a98c11a5f03e96c0fa57a1894c04a4f01292c04a4701290c02a3f00a8f402a3b0068e402a37b588d402a330068c40296f00a5ac0296700a58c0b95f03e56c0b95774854c0494f01252c0494701250c0293f0024f40293b0224e4029370024d40293300a4c40b92f0464ac0b92756048c0286f00a1ac0286700a18c0785f02616c0785702614c0484f01212c0484701210c0283f00a0f40283b0260e40283701e0d40283300a0c40782f0260ac0782702608c0781f02606d3301a01e05cbc01602604c03d6f00f5b803d6d00b1bc02c6d00f1ac03c6900f19c02c6500f18c03c6100b17c03c5b00f16403c5700b14c03c51032dbc05b6d012dac02b69032d9c05b6500ad8c02b6100ad7c0cb5d012d6c0cb57032d5402b5300ed3c03b4b00ed2803b4700ed1803b430369bc0aa6d0369ac01a6903699c0aa6503698c01a6100a97c0da5b03695c02a5300e93c03a4b00e91c03a430128fc0ca3b0328dc04a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0d95b02e55c0295300e53c0394b00e51c039430124fc0c93b02e4dc0493302e4bd7212b02e49c1292301e1bc0d86e01e1b40786c0261ac0986901e19c0786502618c0d8620261840986000a17c0985b01e15c0285300e13c0384b00e11c038430120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b066068078172e80580981300f5bc03d6b00f59c03d6302b1bc02c6e02b1ac0dc6a02b19c0ac6602b18c02c6200f17c03c5e00716c01c5a00f15c01c5600f14c03c52032dbc04b6b032d9c04b6300ed7c03b5b00ed5c03b5301ad3c06b4d012d2c01b4901ad1c06b45006d0c01b4102a9bc01a6b0429a80aa6702a99801a6300e97c03a5e00696c03a5700694c03a5200e93c03a4e00e93404a3f0068ec06a3a01a8dc06a360068cc0b96f0425ac0b96784458c0395f00e56c0395700e54c0a94f0025340a94b0225240a9470025140a9430225040493f0324ec0b9370124cc0192f02a4ac0a92700648c0786f0261ac0786702618c0385f00e16c0385700e14c0784f01e1340984b0261240784701e114098430261040483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1781a01e05cb901602604c03d6f00f5ac03d6700f58c03c6f00b1b803c6b00f1a803c67b5119803c6300b18803c5f00f17803c5d032dbc04b6b032d9c04b6300ed6c03b5a012d6403b5700ed5803b5300ed4403b4700ed1acf345af09bc10a6b04299c12a6300e97c03a5d00e96c03a57a3895403a5300e93c03a4d00e92c01a4900e91ed324500e90c01a410128fc0ca3b0328dc04a3302e5bc1096b02e59e0f16300e57c0395b00e55c0395300e53c0094d00e52c0894900e51c0094500e50c039410124fc0c93b02e4dc0493302e4bd7112b02e49c1292301e1bc0986b01e19c0986300e17c0385b00e15c0385300e13c0384d00e12c0984900e11c0784500e10c038410120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b4c8068078172e0058098130135bc04d6e0135b40ec6f00f1ac03c6903319c03c6300f18402c5f00f16c0dc5700b14c04b6f042db804b6d00ad7c02b5e012d6c04b5700ad4c02b52012d1c0cb46012d1410a6f0329ac0ca6704298c02a5f03e9740da5b03695c10a5500a94c03a4f03a92c0ea4700e90c04a3f0128ec04a370128cc0b96f0325ac0b96704258c0295f03656c0b95700a54c0394f03a52c0b94700e50c0493f0124ec049370124cc0b92f0464ac0b92704a48c0786f0261ac0786702618c0285f02616c0785700a14c0384f02612c0784700e10c0483f0120ec048370120cc0782f0260ac0782702608c0781f02606c1481a01e05cb701602604c04d6f0135b804d6d0171bc05c6d00f1ac02c6901719c05c6500b18c02c6100b17c05c5d00f16c05c5701715402c5300adbc02b6d00edac03b69012d9c02b65012d8c03b6100ad7c04b5b012d6404b5700ad4c04b5100ed3c04b4b012d1c03b430369bc0aa6d0369ac01a6903699c0aa6503698c01a6100a97c0fa5d03696c0da5703695402a5300e93c0ea4b03a91c03a430128fc04a3b0128dc04a3302e5bc0096d0365ac0896902e59c0096503658c0896100a57c0d95b02e55c0295300e53c0e94b02e51c039430124fc0493b0124dc0493302e4bc1192b02e49d5712301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285300e13c0984b01e11c038430120fc0483b0120dc0483301e0bc0982b01e09c0982301e07c0981b052068078172d8058098130335bc02d6e0335ac05d6a03359c05d6603358c02d6200f1bc03c6b00f19c03c6300f17c04c5e00f17404b6f012dac04b6a012d9c0cb66012d8c03b5f00ed7803b5d00ed3c03b4e00ed2c04b4900ed0c03b4200ed040fa6f03e9ac0fa6703e98c0ca5f01a9740ca5b0069640ca5701a9540ca5300694403a4f00e93403a4b00e91c0ea4500e90c04a3f0128ec04a370128cc0b96f03e5ac0b96703e58c0b95f0025740c95b0225640b9570025540c9530225440394f00e52c0394700e50c0493f0124ec049370124cc0b92f0464ac0b92704a48c0786f0261ac0786702618c0785f0321780785d01e1700985b0261640785701e15409853032148098510261400384f00e12c0384700e10c0483f0120ec048370120cc0782f0260ac0782702608c0781f02606c1381a01e05cb401602604c0ed6f00f5ac0ed6700f58c04c6f0131ac04c6701318c03c5f01317404c5b01315c04c5500f14c0ab6f00adb80ab6b036da80ab6702ad980ab6300ad8803b5f006d780ab5b01ad680ab5701ad5801b53006d4803b4f00ed3801b4b006d2804b47006d1804b4300ed080aa6f0069ac0aa6700698c03a5f00696c0ea5a02a95c0aa5600694c04a4f01293801a4b01291c01a4301290804a3f0128f804a3d02e5be2616b02e59c0f96300e57c0e95b02e55c0395301253c0494b01251c0494302a4fc0093d02a4ec0893902a4dc0093502a4cc089310064bc0a92b02a49c0192301e1bc0986b01e19c0986300e17c0985b01e15c0385301213c0484b01211c0484301e0fc0a83e01e0f40783c0260ec0983901e0dc078350260cc0a8320260c4098300060bc0982b01e09c0182301e07c0981b05e068078172c80580981303b5bc03d6b03b59c03d630131bc04c6b0131a804c67b4519804c6300f17c03c5e01317404c5701315403c5300f14804b6f00adb804b6b012da804b67b40d9804b6300ad8804b57b3cd5804b5500ed3c03b4e00ed340fa6fae09ac11a6703e98c03a5f03a96c0ea5700e94c04a4f01292c04a4701290c04a3f0128f404a3b0068e404a37b388d404a330068c40b96f8945ac0b96703e58c0395f03a56c0b95700e54c0494f01252c0494701250c0493f0024f40493b0224e4049370024d4049330124c40b92f0464ac0b92755448c0786f0261ac0786702618c0385f02616c0785700e14c0484f01212c0484701210c0483f0120f40483b0260e40483701e0d4048330120c40782f0260ac0782702608c0781f02606d3101a01e05cb101602604c02d6f0175b403d6b01759c05d6500b58c05c6701719805c6500b17c02c5e01316c04c5a01715c04c5600f14c02c5200adbc0cb6d012dac0cb67032d9402b6300ed7c04b5b032d5c03b5300ed3c03b4d00ad2c02b49032d1c03b45012d0c02b4100a9bc0da6b0369a40da6700a98c0fa6100e97c0ea5b03a95c03a5303693c0aa4d03692c01a4903691c0aa4503690c01a410128fc0ca3b0328dc04a3300a5bc0d96b0365a40b96700a58c0f96100e57c0e95b02e55c0395302e53c0094d03652c0894902e51c0094503650c089410124fc0c93b02e4dc0493302e4bd7012b02e49c1292300a1bc0986b01e19c0286300e17c0985b01e15c0385301e13c0784d02612c0984901e11c0784502610c098410120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b052068078172c00580981300b5bc02d6e0375ac0cd6700b58c02d6200b1bc03c6b03719c02c6301317c04c5e01317404b67032d9804b65012d7c0fb5e012d7403b4f00ed3804b4b012d1c03b4300ed0802a6f0369ac0da6700a98c0fa5f03296c0ca5703e94c03a4f0429340ea4b03a91c0fa4500e90c04a3f0128ec04a370128cc0296f0365ac0b96700a58c0b95f03256c0b95703e54c0394f03a52c0b94700e50c0493f0124ec049370124cc0b92f0464ac0b92704a48c0286f0261ac0786700a18c0785f03e1780985b01e15c0985303e1480384f02612c0784700e10c0483f0120ec0483a0120dc048360120cc0782f0260ac0782702608c0781f02606c1481a01e05caf01602604c04d6f0135b804d6d00b1bc02c6e00f1ac03c6903319c0cc6300b18803c6100b18002c5f00b1780cc5b0331640cc5700b14c02c520331440cb6f032db803b6b00eda40cb6700ed8c0cb6200ed8402b5f00ed6c0db5700ad4c04b4f012d3804b4d0329bc0ca6b03299c0ca6300a97c0fa5d03696c0da5704295402a5303293c0ca4b03291c0ca4300e8fc10a3d03a8ec0ea3703e8d403a3302e5bc0c96b02e59c0c96300a57c0d95b02e55c0295302e53c0c94b02e51c0c94300e4fc0e93b02e4dc0393302e4bc1292b02e49c1292301e1bc0986b01e19c0986300a17c0985b01e15c0285301e13c0c84e02612c0784702610c0c84200e0fc0983b01e0dc0383301e0bc0982b01e09c0982301e07c0981b052068078172b80580981302b5bc02d6e02b5ac0ad6a02b59c0dd6602b58c02d6203b1bc03c6b03b19c03c6301317c04c5d00716c01c5902b15c04c5500f14c01c51032dbc04b6b032d9c04b6300ed7c03b5d006d6c01b5901ad5c03b55012d4c01b5100ed3c04b4b032d1c03b4302a9bc0aa6e0069ac0aa6700698c0fa6201a95c06a5601a95403a4f00692c0ea4a02a91c0aa4600690c04a3f0068ec06a3a01a8dc06a360068cc0b96f8905ac0b96703e58c0a95f0025740a95b0225640a9570025540a9530225440394f03a52c0b94700e50c0493f0324ec0b9370124cc0192f02a4ac0a92902a49c0192304a4840786f0261ac0786702618c0785f01e1740985b0261640785701e154098530261440384f02612c0784700e10c0483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1781a01e05cad01602604c0ce7e03f9e80ce7603f9c804d6e0135b40fc7a0331d803c6e00f1b403c5e01316403c5201314412b6d032da40cb6504ad8412b5d03ad540ba7e0229c800a6d0229a808a690229a00ba660029940ba640229680ba560229280ba4602e8f808a3200a5f80897a03e5d8029720025b80096d0025b00095e0125680495600e5480094e00e528039460125080193e0224e8119360064c80892e0224b40b86e01e1b40b86c0261a4078650321880986105a1800082a0020980781d022068098190260600881601e054078140220440cd6f0335b80cd6b03f5a80cd670335980cd6303f58807c6f01f1ac07c6701f18c07c5f02717807c5d0271700eb6f00edac0eb6700ed8c04b5f012d7804b5d012d3c03b4b01ed1c03b430329bc04a6b03e9a80ca6703299804a6300e97c03a5e00e97403a4f01292c07a4701290c03a3f00e8f804a3b0128e403a3300e8c804a3103e5bc0f96b03e59c0f96303257c1295d03256c0c95903255c0c95503254c1295101e53c0794b01e51c0794300e4fc1293d03a4ec0e93703a4d4039330124bc0c92b03249c0492302e1bc0b86b02e19c0b86302e17c0b85d02e16c0b85902e15c0b85502e14c0b85101e13c0084d01e12c078470021140784300e0fc0b83b02e0dc038330120bc0b82b02e09c0482302e07c0b81b02e05c0b8130335bc0cd6e0335ac0fd6a03359c0cd6603358c0fd6203b1bc03c6b03b19c03c6301317c04c5e0131740cb6f012dac0fb6a032d9c0cb66012d8c03b5f00ed7803b5d00ed3c03b4e012d2c04b4900ed0c03b42012d040fa6f03e9ac0fa6703e98c0ca5f04a9740ca5b0329640ca570329540ca5304a94403a4f04a9340ea4b03a91c0ea4500e90c04a3f0328ec0ca370128cc0b96f03e5ac0b96703e58c0b95f02e5740c95b0325640b95702e5540c95305a5440394f03a52c0b94700e50c0493f0324ec0b9370124cc0b92f04a4ac0b92704a48c0986f0261ac0986702618c0785f01e1780785d01e1700384f01212c0984700e10c0483f00e0ec098370120cc0982f0260ac0982702608c0981f02606c0081a02605c0081602604c0cd6f00b5b80fd6bb315a80cd670175980fd6300b5880ec6f00f1ac0ec6700f18c04c5f01317804c5d032dbc04b6bb2cda80cb67b28d9804b6300ed7c03b5e00ed7403b4f00ed3804b4b012d2403b4300ed0804b4103e9bc12a6bab499c0fa6304a97ec925d03296c01a5903295c06a5504a94c01a5100e93e9e24d03a92c0ea47a3491403a430128fc0ca3b0328dc04a3302e5be2316b02e59c0f96302e57c0095d03256c0895902e55c00955b2054c0895100e53c0e94b02e51c039430124fc0c93b02e4dc0493302e4bd6f12b02e49c1292301e1bc0986b01e19c0986301e17ec705e01e1740785c02616c0985901e15c0785502614ec60520261440985000e13c0984b01e11c038430120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b4bc068078172980580981300f5bc03d6e00f5b402c6f00b1b403c6b00f1a403c6700b19403c6300f18402c5f00f16c03c5900f15c02c5300f14402b6f00adb404b6b012da404b6700ad9404b63012d8402b5f012d6c04b59012d5c02b53012d4403b4f00ed2c03b4a00ed1c03b4600ed0c0da6f02a9b40da6b0069a40da6702a9940da6300698402a5f0469740da5b03695c0da5500a94c03a4f00e92c03a4700e90c04a3f0128ec04a370128cc0b96f0025b40d96b0225a40b9670025940d9630225840295f02e5740d95b02e55c0b95500a54c0394f00e52c0394700e50c0493f0124ec049370124cc0b92f0464ac0b92754c48c0786f01e1b40986b0261a40786701e194098630261840285f02616c0785700a14c0384f00e12c0384700e10c0483f0120ec048370120cc0782f0260ac0782702608c0781f02606c1981a01e05ca501602604c03d6f00f5ac03d6700f58c04c6f0131ac04c6701318c03c5f00f17403c5b00f15c04c5500f14c0ab6f00adb80ab6b036da80ab6702ad980ab6300ad8803b5f00ed7801b5b006d6803b57006d5803b5300ed4804b4f012d3801b4b006d2804b47006d1804b43012d080aa6f0069ac10a6a02a99c0aa6600698c03a5f00e97801a5b00e95c01a5300e94804a4f01293801a4b01291c01a4301290803a3f00e8f803a3d02e5bc1096b02e59e0d16300e57c0395b00e55c0395301253c0494b01251c0494302a4fc0093d02a4ec0893902a4dc0093502a4cc089310064bc0b92d02a4ac0a92702a4940192301e1bc0986b01e19c0986300e17c0385b00e15c0385301213c0484b01211c0484301e0fc0783d0260ec0983901e0dc078350260cc098310060bc0982b01e09c0182301e07c0981b05e068078172900580981300f5bc03d6b00f59c03d630131bc04c6b01319c04c6300f17c03c5d00f16c03c5a00f15c03c5601315403b6f00adb803b6b00eda803b67b10d9803b6300ad8803b5f00ed7803b5d00ed3c04b4e00ed3411a6f0429ac10a67a9898c03a5f00e96c03a5700e94c04a4f01292c04a4701290c03a3f00e8f403a3b0068e403a37b0c8d403a330068c40b96f0425ac0b96782c58c0395f00e56c0395700e54c0494f01252c0494701250c0393f0024f40393b0224e4039370024d40393300e4c40b92f0464ac0b92754448c0786f0261ac0786702618c0385f00e16c0385700e14c0484f01212c0484701210c0383f00e0f40383b00e0e8098390260e00383700e0d80783501e0d00383300e0c40782f0260ac0782702608c0781f02606d2d01a01e05ca201602604c02d6f00b5b401d6b0075a402d6700b59402d6300758402c6f00b1b802c6d00b17c02c5e00b16c02c5700b14c02c5203adbc0cb6d03adac04b6903ad9c0cb6503ad8c04b6100ad7c02b5b00ad5c02b5300ed3c0eb4b03ad1c03b4302a9bc05a6d0069ac01a6902a99c05a6500698c01a6100a97c01a5b00a96802a5700a95801a5300e93c0aa4d00692c0aa4702a91401a4302a8fc01a3b02a8dc01a3302e5bc0096d03a5ac0896902e59c0096503a58c0896100a57c0295b00a55c0295300e53c0e94b02e51c0394302e4fdaf13b02e4dc119330064bc0a92b02a49c0192301e1bc0e86e01e1b40786c0261ac0986901e19c0786502618c0e8620261840986000a17c0285b00a15c0285300e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b04e068078172800580981300b5bc12d6e00b5b40fc6f0331ac0cc6704318c02c5f00b16c02c5700b14c02b6f00adb802b6d00ad7c02b5b012d6402b5700ad4c02b51032d3c04b4b03ed280cb4703ed1804b4302a9bc01a6b0069a40aa6700698c01a6100a95c02a560369540aa4f00692c0aa4700690c04a3f0068ec0aa370068cc0b96f0325ac0b96704a58c0295f00a56c0295700a54c0b94f03e52c0b94704250c0493f0324ec0b9370124cc0192f02a4ac0a92700648c0786f0261ac0786702618c0285f00a16c0285700a14c0784f02612c0784702610c0483f0260ec078370120cc0182f0260ac0782700608c0781f02606c1e81a01e05c9f01602604c02d6f00b5b401d6b0075a402d6700b59402d630075840cc6f03b1b40cc6b00f1a40cc670331940cc6300f18402c5f00b16c02c5700b14c02b6f00adb802b6d00ad7c02b5e00ad6c02b5700ad4c02b52032d3c04b4b03ed280cb47032d1804b4301a9bc06a6d0069ac01a6901a99c06a6500698c01a6100a97c01a5b00a95c01a5302a93c01a4b02a91c01a430128fc06a3d0068ec06a3701a8d401a3302e5bc0096d0325ac0896902e59c0096503258c0896100a57c0295b00a55c0295302e53c0f94b02e51dd11430124fc0c93b02e4dc049330064bc0a92b02a49c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0285b00a15c0285301e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b0560680781727805809813 19 524287 7 127 11 2047 22 4194303
def cc_44_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x847dafadc5dbf3b7f71691dac559d6ef7aa66f50e7c93fbd185f1f27d3c44070cf8d21f165fd2ab404daf88bdf0dc77149de1b1c41af68006b 0xb5bc02d6e00b5ac02d6a00b59c02d6600b58c02d6200b1bc02c6b00b19c02c6303317c05c5d00f16c03c5901715c05c5500f14c03c5100adbc02b6e00adac02b6700ad8c02b6200ad7c02b5e00ad7403b4f012d2c0eb4a032d1c0cb4600ed0c02a6f00a9ac02a6700a98c0ca5f01a9740ca5b0069640ca5701a9540ca5300694403a4f03a92c0ea4700e90c04a3f0328ec0ca370128cc0296f00a5ac0296700a58c0b95f0025740c95b0225640b9570025540c9530225440394f03a52c0b94700e50c0493f0324ec0b9370124cc0b92f04a4ac0b92704a48c0286f00a1ac0286700a18c0785f01e1740985b0261640785701e154098530261440384f02612c0784700e10c0483f0260ec078370120cc0782f0260ac0782702608c0781f02606c1581a01e05ced01602604c02d6f00b5b801d6b0075a802d6700759802d6300b58802c6f00b1ac02c6700b18c0ac5f01717403c5b00716405c5701715401c5300714402b6f00adac02b6700ad8c0ab5f01ad740ab5b012d640ab5701ad540ab53012d4403b4f03ad2c0eb4700ed0c02a6f00a9b801a6b00a99c01a6300a98802a5f00a97802a5d00e93c01a4b03a9280aa4702a91801a4302a8fc01a3b02a8dc01a3300a5bc0296b00a59c0296302a57c0095d02a56c0895902a55c0095502a54c0895100e53c0e94b02e51c0394302e4fc1193b02e4dc119330064bc0a92b02a49c0192300a1bc0286b00a19c0286301e17c0a85e01e1740785c02616c0985901e15c0785502614c0a8520261440985000e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b05e068078173ac0580981300b5bc02d6e00b5b402c6b00b1a803c6900b19c02c6600b18c02c6100b15c02c5601715402b6f00adac02b6700ad8c02b5f00ad7402b5b012d6402b57bd8d5402b5300ad4403b4f03ad2c0eb4700ed0c02a6f00a9ac02a6700a98c02a5f00a97402a5b00696402a57bd495402a5300694403a4f03a92c0ea4700e90e8223f9e48ee7023792c8cc0296f00a5ac0296700a58c0295f0025740295b022564029570025540295300a5440394f03a52c0b94700e50c0b93f6d04ec0b93767c4cc0b92f5ec4ac0b92759848c0286f00a1ac0286700a18c0285f00a1740285b0261640285701e1540285300a1440384f02612c0784700e10c0783f0260ec078370260cc0782f0260ac0782702608c0781f02606d4201a01e05cea01602604c02d6f00f5ac03d6700b58c02c6f00b1b80cc6b0171a805c6701719802c6300b18802c5f00b17803c5b00f16803c5700f15803c5300b14802b6f012dac0db6a032d9c0cb6600ad8c03b5f00ed7803b5b00ed5c03b5300ed4803b4f00ed3803b4d00a9bc0da6b03699c02a6300e97c03a5b00e95c03a5303293c06a4d03292c01a4903291c06a4503290c01a410128fc0ca3b0328dc04a3300a5bc0d96b02e59c0296300e57c0395b00e55c0395302e53c0094d03252c0894902e51c0094503250c089410124fc0c93b02e4dc0493302e4bc1292b02e49c1292300a1bc0986b01e19c0286300e17c0385b00e15c0385301e13c0c84e01e1340784c02612c0984901e11c0784502610c0c842026104098400120fc0983b01e0dc0483301e0bc0982b01e09c0982301e07c0981b052068078173a00580981300b5bc03d6b00f59c02d6300b1bc01c6e02b1ac05c6a01719c05c6600718c01c6200b17c02c5e00716c01c5a00f15c01c5600f14c02c5200adbc0db6b036d9c02b6300ed7c03b5b00ed5c03b5302ad3c06b4d02ad2c04b4902ad1c06b4502ad0c04b4100a9bc01a6b0369a80aa6702a99801a6300e97c03a5e00696c03a5700694c03a5200e93c03a4e00e9340aa3f0068ec0aa370068cc0296f0365ac0b96700a58c0395f00e56c0395700e54c0a94f0025340a94b0225240a9470025140a9430225040b93f0464ec0b9370464cc0192f02a4ac0a92700648c0286f0261ac0786700a18c0385f00e16c0385700e14c0784f01e1340984b0261240784701e114098430261040783f0260ec078370260cc0182f0260ac0782700608c0781f02606c1481a01e05ce701602604c02d6f00b5b803d6d00f59c03d6500b58c02d6200f19c05c6600f19402c5f00b17802c5d00adbc0db6b036d9c02b6300ed7c03b5b00ed5c03b5300ed3c03b4d00ed2c04b4900ed1ef334500ed0c03b4100a9bc0da6b03699c02a6300e97c03a5b00e95c03a5300e93c03a4d00e92c01a4900e91ef224500e90c01a41a048fe7823b9bc8de4a23300a5bc0d96b02e59c0296300e57c0395b00e55c0395300e53c0094d00e52c0894900e51c0094500e50c0394102e4fdb313b02e4dd9e13302e4bd7a12b02e49d6512300a1bc0986b01e19c0286300e17c0385b00e15c0385300e13c0384d00e12c0984900e11c0784500e10c0384101e0fc0983b01e0dc0983301e0bc0982b01e09c0982301e07c0981b504068078173980580981300f5bc03d6d00b5ac02d6903359c03d6500b58c02d6100b1bc02c6d00f1ac03c6903319c02c6500f18c03c6100b17c03c5b01715c02c53016d9c05b66016d9402b5f012d6c0db5a032d5c0cb5600ad4c03b4f012d2c0eb4a032d1c0cb4600ed0c0ca6f01a9b40ca6b0069a40ca6701a9940ca6300698402a5f03696c0da5700a94c03a4f03a92c0ea4700e90c04a3f0328ec0ca390328dc04a3304a8c40b96f0025b40c96b0225a40b9670025940c9630225840295f03656c0b95700a54c0394f03a52c0b94700e50c0493f0324ec0b9370124cc0b92f04a4ac0b92704a48c0786f01e1b40986b0261a40786701e194098630261840285f02616c0785700a14c0384f02612c0784700e10c0483f0260ec078370120cc0782f0260ac0782702608c0781f02606c1581a01e05ce501602604c03d6f00f5b401d6b0075a40ad6700f59402d6300758402c6f00b1b401c6b0071a40ac6700b19403c6300718402c5f00f16c05c5700b14c0ab6f01adb40ab6b012da40ab6701ad940ab63012d8402b5f036d6c0db5700ad4c03b4f03ad2c0eb4700ed0c05a6701699805a6500a97c01a5b0369680aa5702a95801a5300e93c01a4b03a9280aa4702a91801a4302a8fc0aa3e0068ec0aa370068cc11a3202a5bc0096d02a5ac0896902a59c0096502a58c0896100a57c0d95b02e55c0295300e53c0e94b02e51c0394302e4fc1193b02e4dc119330064bc0a92b02a49c0192301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0985b01e15c0285300e13c0984b01e11c0384301e0fc0983b01e0dc098330060bc0982b01e09c0182301e07c0981b05e068078173900580981300b17c03c5b01715c02c5300ad7c0db5b036d5c02b5300ed3c0eb4b03ad1c03b4300a97c0da5b03695c02a5300e93c0ea4b03a91c03a43a008fe7723b9908de3f23300a57c0395b02255c0295300e53c0294b02251c039430224fc0893b0224dc089330224bc0892b02249c0892300a17c0985b01e15c0285300e13c0984b01e11c0384301e0fc0983b01e0dc0983301e0bc0982b01e09c0982301e07c0881b022068078170220580881300f5bc03d6e00f5b402c6f00b1b802c6d00b17c02c5e00f16c03c5900b14c02c5200f14405b6fbc0db405b6b012da405b67016d9405b63012d8402b5f036d6c0db5700ad4c03b4f03ad2c0eb4700ed0c05a6fbbc9b405a6b0069a405a6701699405a6300698402a5f03696c0da5700a94c03a4f03a92c0ea4700e90e7f23f9d88ee632378f88cc0596f0165b80096d02e5b00596b0165a4059670025940596301658808961bb85800295f03656c0b95700a54c0394f03a52c0b94700e50c0b93f6c84ec0b9376704cc0b92f5e44ac0b92758c48c0586f0161b80786d01e1b00586b0161a40586701619405863016188098610261800285f02616c0785700a14c0384f02612c0784700e10c0783f0260ec078370260cc0782f0260ac0782702608c0781f02606d3f01a01e05cd601602604c02c5f00b16c02c5700b14c02b5f00ad6c02b5700ad4c03b4f00ed2c03b4700ed0c02a5f00a96c02a5700a94c03a4f00e92c03a4700e90c04a3f0128ec04a370128cc0295f00a56c0295700a54c0394f00e52c0394700e50c0493f0124ec049370124cc0b92f0464ac0b92758848c0285f00a16c0285700a14c0384f00e12c0384700e10c0483f0120ec048370120cc0782f0260ac0782702608c0781f02606d3e01a01e05cd501602604c02d6f00b5ac02d6700b58c02c6f00b1b802c6b00b1a802c6700b19802c6300b18803c5f00f17803c5b00f16803c5700f15803c5300f14802b6f00adb802b6b00ada802b6700ad9802b6300ad8803b5f00ed7803b5b00ed6803b5700ed5803b5300ed4802b4f00ad3802b4d00a9bc02a6b00a99c02a6300e97c03a5b00e95c03a5303293c06a4d03292c01a4903291c06a4503290c01a410128fc12a3d0328ec0ca390328dc0ca350128cc12a3100a5bc0296b00a59c0296300e57c0395b00e55c0395302e53c0094d03252c0894902e51c0094503250c089410124fc0b93d0324ec0c93902e4dc0b9350124cd9b13102e4bc1292b02e49c1292300a1bc0286b00a19c0286300e17c0385b00e15c0385301e13c0784d02612c0984901e11c0784502610c098410120fc0783d0260ec0983901e0dc078350120cc0983101e0bc0982b01e09c0982301e07c0981b056068078173500580981300293408a4a02e91800a4502e8f808a3200a5b80296a00a5980296200e5780395a00e558039520025380094d0064f80893a04a4d8019320224b80892d0020a80082601e0740881a026064098180220580781501e0500881100b17c02c5b00b15c02c5300ad7c02b5b00ad5c02b5300ed3c03b4b00ed1c03b4300a97c02a5b00a95c02a5300e93c03a4b00e91c03a4304a8fc0ca3b0328dc12a3300a57c0295b00a55c0295300e53c0394b00e51c0394302e4fc0c93b02e4deea13302e4bd7812b02e49c1292300a17c0285b00a15c0285300e13c0384b00e11c0384301e0fc0983b01e0dc0983301e0bc0982b01e09c0982301e07c0981b4f40680781734c0580981300b17c02c5b00b15c02c5300ad7c02b5b00ad5c02b5300ed3c03b4b00ed1c03b4300697c01a5b00695c01a5300693c01a4b00691c01a430068fc01a3b0068dc01a3300a57c0295b00a55c0295300e53c0394b00e51c0394302e4fc1293b02e4dd9a1330064bc0192b00649c0192300a17c0285b00a15c0285300e13c0384b00e11c0384301e0fc0983b01e0dc098330060bc0182b00609c0182301e07c0981b4f0068078173480580981300b5bc02d6b00b59c02d6300b1bc02c6e0071ac01c6a00b19c01c6600b18c02c6200f17c03c5e00716c01c5a00f15c01c5600f14c03c5200adbc02b6b00ad9c02b6300ed7c03b5b00ed5c03b5302ad3c06b4d02ad2c04b4902ad1c06b4502ad0c04b4100a9bc02a6e0069ac02a6a00a99c02a6600698c02a6200e97c03a5e00696c03a5a00e95c03a5600694c03a5200a93c02a4e00a9340aa3f02a8f801a3b0468e80aa3702a8d801a330468c80296f00a5ac0296700a58c0395f00e56c0395700e54c0a94f0025340a94b0225240a9470025140a9430225040b93f0464ec0b9370464cc0192f02e4b40a92b02a4a40a92702a494019235844840286f00a1ac0286700a18c0385f00e16c0385700e14c0784f01e1340984b0261240784701e114098430261040783f0260ec078370260cc0182f01e0b40982b0260a40782701e094018230260840781f02606c1781a01e05cd101602604c00a4d0229280aa460029140ba3e0228c80296e0065a80296600a5880395e0065680395600e5480094e0025340493e0224e8119360124c80892e0224b40082a0020980781d022068098190260600881601e0540781402204402c5f00b16c02c5700b14c02b5f00ad6c02b5700ad4c03b4f00ed2c03b4700ed0c02a5f00a96c02a5700a94c03a4f00e92c03a4700e90c11a3f02a8ec0aa370468cc0295f00a56c0295700a54c0394f00e52c0394700e50c0b93f02a4ec0a937b984cc0b92f6c44ac0b92704648c0285f00a16c0285700a14c0384f00e12c0384700e10c0783f0260ec078370260cc0782f0260ac0782702608c0781f02606d3b01a01e05cd001602604c02c5f00b16c02c5700b14c02b5f00ad6c02b5700ad4c03b4f00ed2c03b4700ed0c02a5f00a96c02a5700a94c03a4f00e92c03a4700e90e7e23f9d48ee5b2378d88cc0295f00a56c0295700a54c0394f00e52c0394700e50c0893f0224ec089370224cc0892f0224ac0892702248c0285f00a16c0285700a14c0384f00e12c0384700e10c0783f0260ec078370260cc0782f0260ac0782702608c0781f02206c0881a01e05c0881602204c02d6f00b5b402d6b00b5a802d6700b59803d6500b1bc02c6e00b1b402c5f00f17802c5d00adbc02b6b00ad9c02b6300ed7c03b5b00ed5c03b5300ad3c02b4d00ad2c02b4a012d26ec34800ad1c02b46bacd16e934400ad0c02b4100a9bc02a6b00a99c02a6300e97c03a5b00e95c03a5300a93c02a4d00a92c02a4a006926e824800a91c02a46b9c916e524400a90c01a419f48fe7423b9688de3523300a5bc0296b00a59c0296300e57c0395b00e55c0395300a53c0094d00a52c0294a022526e414800a51c029460025140b94400a50c0294102e4fdb013b02e4dd9813302e4bd7712b02e49d5f12300a1bc0286b00a19c0286300e17c0385b00e15c0385300a13c0284d00a12c0284a0261240984800a11c0284601e1140784400a10c0284101e0fc0983b01e0dc0983301e0bc0982b01e09c0982301e07c0981b4e4068078173380580981300b5bc02d6d00b5ac02d6900b59c02d6500b58c02d6100b1bc02c6e00b1b402c5f00b17802c5b00b15c02c5300b1480cb6f016db404b6b00eda40cb67016d9403b6300ed8402b5f00ad6c02b5a00ad5c02b5600ad4c03b4f032d3404b4b032d1c0cb4500ed0c0ea6f02a9b40ea6b0069a40ea6702a9940ea6300698402a5f00a96c02a5700a94c03a4f03a92c0ea4700e90c04a3f0328ec0ca370128cc0b96f0025b40e96b0225a40b9670025940e9630225840295f00a56c0295700a54c0394f03a52c0b94700e50c0493f0324ec0b9370124cc0b92f5d84ac0b92704a48c0786f01e1b40986b0261a40786701e194098630261840285f00a16c0285700a14c0384f02612c0784700e10c0483f0260ec078370120cc0782f0260ac0782702608c0781f02606c1381a01e05ccd01602604c02d6f00b5b801d6b0075a802d6700759802d6300b58802c6f00b1ac02c6700b18c0ac5f03b1740ac5b00f1640ac5702b1540ac5300f14402b6f00adac02b6700ad8c06b5f01ad7404b5b006d6406b5701ad5401b53006d440cb4f012d2c0cb47012d0c02a6f00a9b801a6b00a99c01a6300a98802a5f00a97802a5d02a93c01a4b03e9280aa4702a91801a430128fc01a3b01a8e806a3701a8d801a3300a5bc0296b00a59c0296302a57c0095d02a56c0895902a55c0095502a54c0895102e53c0f94b02e51dd81430124fc0c93b02e4dc049330064bc0a92b02a4a40a92700648c1292100a1bc0286b00a19c0286301e17c0785d02616c0985901e15c0785502614c0985101e13c0984b01e11c098430120fc0983b01e0dc048330060bc0982b01e09c0182301e07c0981b05e068078173300580981300b5bc02d6e00b5b402c6f00b1ac02c6700b18c02c5f00b17402c5b00f16402c57b8915402c5300b14402b6b00ada804b6900ad9c02b6600ad8c02b6100ad5c02b56b7cd540cb4f012d2c0cb47012d0c02a6f00a9b402a6b00a99eb126500a98c02a5f00a97402a5b00696402a57b8495402a530069469f24f03e92c0fa4704a90c04a3f0328ec0ca370128cc0296f00a5ac0296700a58c0295f0025740295b022564029570025540295300a5440b94f03e52c0b94775850c0493f0324ec0b9370124cc0b92f5d44ac0b92704a48c0286f00a1ac0286700a18c0285f00a1740285b00a168098590261600285700a1580785501e1500285300a1440784f02612c0784702610c0483f0260ec078370120cc0782f0260ac0782702608c0781f02606d3701a01e05cca01602604c02d6f0135b802d6d0331bc05c6d0331ac03c6903319c05c6503318c03c6100b17c02c5b00b15c02c5300adbc02b6e00adb402b5f00ad7802b5b012d6402b5300ad4802b51012d3c04b4b012d2804b47032d1804b430329bc06a6d0329ac01a6903299c06a6503298c01a6100a97c02a5d00a96c02a5703695402a5304293c0fa4b03e91c10a430128fc04a3b0128dc04a3302e5bc0096d0325ac0896902e59c0096503258c0896100a57c0295b00a55c0295302e53c0f94b02e51c109430124fc0493b0124dc0493302e4bc1192b02e49c1292301e1bc0786d0261ac0986901e19c0786502618c0986100a17c0285b00a15c0285301e13c0984b01e11c098430120fc0483b0120dc0483301e0bc0982b01e09c0982301e07c0981b0560680781732405809813 19 524287 7 127 11 2047 22 4194303
def cur_44 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_44_23 (Nat.sub p 736)) (cc_44_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_44_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_44_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_44_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_44_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_44_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_44_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_44_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_44_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_44_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_44_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_44_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_44_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_44_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_44_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_44_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_44_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_44_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_44_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_44_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_44_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_44_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_44_0 p) (Nat.blt p 32)
def f_44 : Nat → Nat × Nat := unpackForestF 0x5ead56f54aa00c5fbc9a2de4914018b77736dbb936ddc580018af72348b91a2dd44cee468972248b9122dcc4cee44897214800629dc3156e14aa00b5fb75b35bad5add46a00b5bb6636db29b6d92c600b57b59ab5ac8d4016a769c66b4d22802d3ece8cd67366b39ab59c8d4016976356ab19b558cd9ac64bb63153b182f58c1480168f61b66b0d1a802d0ebc8ab5e365af1aad7c1babd8c95e34f0052fd740fab94895ac5bad53356a95ab548c00a5baaa36d54db6aa6bb55355abc2755d5c2aa68f55163aa837554188014af54036a9d2254914ea44ad5224600529d3b19aa10cd50464a75b7d3ad569d68a00a4fa6c1b534912958d74ab66a553352a95a9548c00a4ba2ab552411a91ae145367a29aed14d368a68b4526aa293351454c0148f4403ea1d2250918e844cd4224600521cf75be7bad7401709eeb3cfc5627bac73db669edab0028fe72adf3956b9dcb84e559e752b1395639c9334e49580147726d6f936b5cd24fa69265360309a41f4d44c269065324709981f4cc0ca6529932170936b3cba4fa5d265300309741f4bc4c25d0652dc5896cac49b58e4d8d526c5a93a2fc9d16e540bd2a05294cb649d15e500752803693ca249d14e4d28000a378a2b7c515ae442dd2216291c304881ba452c1220628fd3e48206a4102d201248fcb845159e382951c1468eca447012a390711c0468d92a46c56228ac71426c8a13346454e284c91425c8a12b45c50e284a914c5f8a62dc5315e298a71412800519c4cd16138b71236d84e2bc44d5a136b71046d84dabc26d3e1369709b4786db2426d0e1647f0b23b8591bc2c8ce132ad0994684c9b00256e106ab081547be2fc1c5320c68b061447be29c13156092a8f7b5f81cae40ad5a05268f7b537bda7bded2e012b8f7b477f5ba3fadb1fd268f7b437ed22be4d35f968af924d7c91fbe48edf58c0f92377cd363e48cdef2acf79467bc9b00254ded68aed46b7adbebb519de96aced36b79e3ebb4d9dda69eed34b769a3bc4dd1da686eea3f7751dbba8dddd466ed166768a33b44d801296ebb6575cb236d1bdd5298e9b4574ca236d18dd08cae81646d9b7b9c571cc6ace61346d9b1b6cd3db6696e415c6d9a3b88df1c46c8e21346d9a1b84955b96bae03556e52eb728fdb9476de4706e51bb749f1b9466db1666d8a336c4d801286d0d6f686b5b4359db16a8d0d636beb2b42dbdadafad0b676aebb342d7da9cf4d0b57684b3342559a2aded156b68ab3b4558da126c0093b5f6b7afb5ad9d2f8bed676662a332d61992a8bed63659b332c4d17d6d6ca16c649b33244d17d6c6c7b7663c9a2fad6d8d2f8c5b7662c9a2fad4d7d2ccbe9565fab7afd5ad856e0bf56760dac2fd58d814acbf26a5fd332fc9697d26c009335a2b7ad15ad68acebc4545a2b1aed595688deba57d5a233ae55d9688beb867a5a22bad0599682acb4d6f5a6b5ad359d69ac6b414600495a895bd44ad6b217c512b3ac1161606a8b0154512b1abb1995d288a246b56cb62b319959288a246355a3b2ac511448b6aa17c54a3b2a4511448a6a2166510ab28b5bd45ad6a6470516b3a9516145ac6a4356515b528cd99456b4a2146004919df17cef8b6a006c3be2ba74d213a6889d2484e922274110ef8a69c0543bdafa6c0d0ef6b677b573bda99ded3cef6969805c3bda3a5c0d0ef68677a5f3bd2da541b0ef4ae940243bd29a4c110ef49e920243bd259de91cef4868dd6f46eb5a3c1f11bace8e05446eb19de8fd14ade8a56b45c3e22959d150a88a5633bd1da095bd04ad687c7043c3e20959d0c8b086054412b1a0b17d058b6843604162ba0cd21058a68204c3bd1b9e15bcf0ad67fa7c3fc3e1e159cfc4a87e0543c2b19e09b0f04c87825c3c12a1e317cf18b67a16c3c62b9e4510f18a6780243bd19802068eb6aa761503ad2a80517ce928073b4539d2280516cd76da6ba6d3601f9b00ece0498702403601b9b00ccd805e6c02b369a41b4d00d804e6c02335cb000515ccf69067b4533da219e920cf48a67a4433ca400514ccb8aa65a5532cac004d7cc66cc633563191a98c4e0026b66146d30936984188026ae601502f5ab17c4c0bd46a013532ecb0173198b948a0134f2ca33164d98b52a0593562cc981648d40269653d6a29db514ed98a74ba539522a02d95015ca80565402729ca8004d1ca36cc51a3528c9c004d0ca12c04dc5526db2936d549d2c04e46426da780497c992604c24424a2d92c580924cc4925624ca0124918024b64046d201b6900d74806aa4557022c361145408068e401622182e10c1408168e4084b204239020ec8106e401600092b8fa9107d2903bc531dd2b0ee918790703c3431dc9400494c6d8cc39c641ccb40dadbc6d6aa36b451bc2c0dcd7c6d2900124f1a9220d4520628d631366189330c49586248c3203818dad8c44a0024962bd6a17ca40bd5c0576ce2bb5d15da68aed14574d42ba6615c2900491c552602a24413e318a45804f4cc2814013d2300490c45ade22d6b12cb808b59c492b022d63115b308c540456ac0123f0eeb78775ac412e01dd670fcac07758c3d2c01da660ed2b0048ec1aade0d56b0d63806c130352e00d5670ca2c0645601aac60d46a06a2d03717c1b8b61586c0ac3003715c280901404406e2983617c1b0b611c6c08e3003615c1b0a60d84f06c2583b5a01dac00d84706c218345000246e01d6f00eb58289f0150480a17000eb3822950112b001d6300d36006998034c801a5c00d2b006950048be0245b01c3000915c050900245300c940048cc0102c0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 fullMask g_44 ep_44 759 bds_44 (dagTraceF fullMask rootStock 10 f_44) (cur_44 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_23 : treeBlockF 736 759 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
theorem nj_44_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_44_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_44_1 h1 h2)
theorem nj_44_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_1 (fun _ h1 h2 => treeBlockF_at nb_44_2 h1 h2)
theorem nj_44_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_2 (fun _ h1 h2 => treeBlockF_at nb_44_3 h1 h2)
theorem nj_44_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_3 (fun _ h1 h2 => treeBlockF_at nb_44_4 h1 h2)
theorem nj_44_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_4 (fun _ h1 h2 => treeBlockF_at nb_44_5 h1 h2)
theorem nj_44_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_5 (fun _ h1 h2 => treeBlockF_at nb_44_6 h1 h2)
theorem nj_44_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_6 (fun _ h1 h2 => treeBlockF_at nb_44_7 h1 h2)
theorem nj_44_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_7 (fun _ h1 h2 => treeBlockF_at nb_44_8 h1 h2)
theorem nj_44_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_8 (fun _ h1 h2 => treeBlockF_at nb_44_9 h1 h2)
theorem nj_44_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_9 (fun _ h1 h2 => treeBlockF_at nb_44_10 h1 h2)
theorem nj_44_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_10 (fun _ h1 h2 => treeBlockF_at nb_44_11 h1 h2)
theorem nj_44_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_11 (fun _ h1 h2 => treeBlockF_at nb_44_12 h1 h2)
theorem nj_44_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_12 (fun _ h1 h2 => treeBlockF_at nb_44_13 h1 h2)
theorem nj_44_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_13 (fun _ h1 h2 => treeBlockF_at nb_44_14 h1 h2)
theorem nj_44_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_14 (fun _ h1 h2 => treeBlockF_at nb_44_15 h1 h2)
theorem nj_44_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_15 (fun _ h1 h2 => treeBlockF_at nb_44_16 h1 h2)
theorem nj_44_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_16 (fun _ h1 h2 => treeBlockF_at nb_44_17 h1 h2)
theorem nj_44_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_17 (fun _ h1 h2 => treeBlockF_at nb_44_18 h1 h2)
theorem nj_44_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_18 (fun _ h1 h2 => treeBlockF_at nb_44_19 h1 h2)
theorem nj_44_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_19 (fun _ h1 h2 => treeBlockF_at nb_44_20 h1 h2)
theorem nj_44_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_20 (fun _ h1 h2 => treeBlockF_at nb_44_21 h1 h2)
theorem nj_44_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_21 (fun _ h1 h2 => treeBlockF_at nb_44_22 h1 h2)
theorem nj_44_23 : ∀ i, 0 ≤ i → i < 759 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_22 (fun _ h1 h2 => treeBlockF_at nb_44_23 h1 h2)
theorem nc_44 : ∀ i, 0 ≤ i → i < 759 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 759 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := nj_44_23
theorem lb_44 : LowerBin fullMask rootStock g_44 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def wg : List Gate := [⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [16, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007716992 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007716992 * 2 ^ 32 + 3938510976)) (12 - 1) := by
  rw [show canon fullMask (4007716992 * 2 ^ 32 + 3938510976) = g_44 by decide]
  exact lb_44

end PEqualNP.Outside.L_meta_87975

theorem PEqualNP.Outside.L_meta_87975 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007716992 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007716992 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87975.table2_from_lowerBin (4007716992 * 2 ^ 32 + 3938510976) 12 PEqualNP.Outside.L_meta_87975.root_lb PEqualNP.Outside.L_meta_87975.wg 17 rfl PEqualNP.Outside.L_meta_87975.wfits PEqualNP.Outside.L_meta_87975.weval
