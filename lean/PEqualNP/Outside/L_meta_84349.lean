import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84349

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

def m_0 : Nat := 0xaa000000aa0000
def s_0 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_0 : Nat := 0x20000002a0000
def ep_0 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_0 : ep_0 = edgePack 0xaa000000aa0000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaaaa
def s_1 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_1 : Nat := 0x22a
def ep_1 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_1 : ep_1 = edgePack 0xaaaa g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaaaa0000
def s_2 : List Nat := [0x22220000, 0xa0a0000, 0xaa0000]
def g_2 : Nat := 0x22a0000
def ep_2 : Nat := 0x280000000000000208000000000000022000000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaaaa0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaaaa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xf0f00000
def s_4 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_4 : Nat := 0x10700000
def ep_4 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_4 : ep_4 = edgePack 0xf0f00000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff000000
def s_5 : List Nat := [0x55000000, 0x33000000, 0xf000000]
def g_5 : Nat := 0x17000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000
theorem epk_5 : ep_5 = edgePack 0xff000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff00000000000000
def s_6 : List Nat := [0x5500000000000000, 0x3300000000000000, 0xf00000000000000]
def g_6 : Nat := 0x1700000000000000
def ep_6 : Nat := 0x60000000000000012000000000000001400000000000000
theorem epk_6 : ep_6 = edgePack 0xff00000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff00000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xaa00aa00aa00aa
def s_7 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_7 : Nat := 0x20022002a002a
def ep_7 : Nat := 0x28000800000020000000000000000000000000000200000008000800020022002000200000000000000000
theorem epk_7 : ep_7 = edgePack 0xaa00aa00aa00aa g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaaaa0000aaaa
def s_8 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_8 : Nat := 0x2220000022a
def ep_8 : Nat := 0x800000000000000000000002000000028000002000000020800000222000002200000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaa0000aaaa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_9 : Nat := 0x2020000022a0000
def ep_9 : Nat := 0x28000000000000000000000000000000280000020200000208000002020000022000000000000000000000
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

def m_10 : Nat := 0xcccc0000cccc0000
def s_10 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_10 : Nat := 0x4440000044c0000
def ep_10 : Nat := 0x8000000000000000000000040000000480000040000000408000000000000000000000444000004400000
theorem epk_10 : ep_10 = edgePack 0xcccc0000cccc0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf0f00000f0f00000
def s_11 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_11 : Nat := 0x1050000010700000
def ep_11 : Nat := 0x20000000000000000000000040000000600000000000000000000010000000102000001050000010400000
theorem epk_11 : ep_11 = edgePack 0xf0f00000f0f00000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xff000000ff0000
def s_12 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_12 : Nat := 0x570000007f0000
def ep_12 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000054000000400000
theorem epk_12 : ep_12 = edgePack 0xff000000ff0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f000000000
def s_13 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_13 : Nat := 0x1050507000000000
def ep_13 : Nat := 0x4020000000000040002000000000000000000000000010000020000000001050504000000000
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f000000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xff00ff00
def s_14 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_14 : Nat := 0x17005700
def ep_14 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400
theorem epk_14 : ep_14 = edgePack 0xff00ff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff0000000000
def s_15 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_15 : Nat := 0x1700570000000000
def ep_15 : Nat := 0x4000000000000000000000000000060002000000000012000200000000001400540000000000
theorem epk_15 : ep_15 = edgePack 0xff00ff0000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffff0000
def s_16 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_16 : Nat := 0x177f0000
def ep_16 : Nat := 0x680000000000000608000000000000122000000000000014400000
theorem epk_16 : ep_16 = edgePack 0xffff0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_16_1 (Nat.sub p 32)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 43 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 43 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := nj_16_1
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff000000000000
def s_17 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_17 : Nat := 0x1757000000000000
def ep_17 : Nat := 0x40000000000000060200000000000012020000000000001454000000000000
theorem epk_17 : ep_17 = edgePack 0xffff000000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_17 : ∀ b ∈ bds_17, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaaaaaaaaaa
def s_18 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_18 : Nat := 0x2020222022a022a
def ep_18 : Nat := 0x28000800000020000000000000002000280028020202000208020802020222022002200000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaaaaaaaaaa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8), (m_1, s_1, 4, g_1), (m_9, s_9, 5, g_9)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_8
  · exact lb_1
  · exact lb_9
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x3530ea01d381a6819719280d5c3aa051714281a380c6874e069a103828690d3dda5a3471686193c32586470c8618fc31d86370c66353c6a70d4b1a8e350cea10d3f1a7674e869b8d361a6614bc297052b0a4e148c291144f2896511ca21943f287650dca19842f085c10ac21384230844307ca0e8c1b182e3054609801f 13 8191 6 63 10 1023 15 32767
def f_18 : Nat → Nat × Nat := unpackForestF 0x74f3a5d9428a074751c20e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 9 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 9 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 9 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 9 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccccccccccc
def s_19 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_19 : Nat := 0x4444444044c444c
def ep_19 : Nat := 0x8000800004000000040000040000000480008040000000408000800000000000000000444444404404440
theorem epk_19 : ep_19 = edgePack 0xcccccccccccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 5 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0f0f0f0f0
def s_20 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_20 : Nat := 0x1050507010705070
def ep_20 : Nat := 0x20000000004020000040000040002000600020000000000000000010000020102000201050504010405040
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0f0f0f0f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 6 f_20) (cur_20 0) s_20 6 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 6 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff
def s_21 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_21 : Nat := 0x570077007f007f
def ep_21 : Nat := 0x28000800000020000000000000000000000000000200000008000800020022002000200054004400400040
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 5 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000ffff
def s_22 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_22 : Nat := 0x57770000577f
def ep_22 : Nat := 0x800000000000000000000002000000028000002000000020800000222000002200000544400005440
theorem epk_22 : ep_22 = edgePack 0xffff0000ffff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff0000ffff0000
def s_23 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_23 : Nat := 0x17570000177f0000
def ep_23 : Nat := 0x28000000000000000000000040000000680000060200000608000012020000122000001454000014400000
theorem epk_23 : ep_23 = edgePack 0xffff0000ffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 7, g_16)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_23 : ∀ b ∈ bds_23, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 7 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffffffff
def s_24 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_24 : Nat := 0x177f577f
def ep_24 : Nat := 0x40000000000000680028000000000608020800000000122002200000000014405440
theorem epk_24 : ep_24 = edgePack 0xffffffff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 7, g_16)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_24 : ∀ b ∈ bds_24, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 7 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffffffff00000000
def s_25 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_25 : Nat := 0x1757577700000000
def ep_25 : Nat := 0x4020000000000040002000000000060202000000000012020222000000001454544400000000
theorem epk_25 : ep_25 = edgePack 0xffffffff00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_15
  · exact lb_17
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28e063808c0a2c18b022c0861614185021407f19f425b896c05b016c05b016c05615580560140650013c14f013424b08b5e01b0001 0x2b4414144131340285002b48019381b1340b05c00a381823401938171340403401a4c1424a132460093d009350081a008160b244018281e45a1d4561c35e1a35a193561635202b4e02b4d00a3d00a3900a3500a310393d0393a0193901938151360393512134019310092a009261105e028520284a02849020460284102036028350082a008260281a038160d25c00a500c15c019500b05c02b4400a380923401938081340403402b50043500185000a4c018280f45e0e45a0a456074520635a0535602b4e02b4d00a4d00a4900a4500a410394d0194903945019410092a009260285a030560204e0284d0203e0283902832028310082a008260181e018129c34f9334b7a3475334300a4f00a4b00a4700a4300a3f00a3b00a3700a334e14f0194b48147019433913f0193b2a137019330092f0092b0092a0092700926009232504f0284b1f047028431003f0283b01037028330082f0082b0082a0082700826008230181f0281b03817018130001f 14 16383 6 63 11 2047 20 1048575
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701dc07701dc07701c857201c806c19b006b05ac069099c2497924049012404414a1c28009c126048842008020 0x1a9220282805478f0d29d9a30092d0124a02068040b4745a8c8ad14d7a19ad423567e6a406d380da680a3d01472028d40518be15e032a4065280ca4ab14603282ac4d80c9a8092a0124c0e0f41c1d0283905070f40d81c1aba03405062020a804130181d0702ad897005283515c680b80a1400da200a3864468b44d0141c31034036a0b4d40142800a4c05050e1179ba2d33456608a4bcd6971ab01b4e0369a02934052480a45014820656960ab2b14e0329aac4f80c9c8193203262024a804930384d050920e11414208082a0104c0a0640c08a825c014a09c5700ca80b05c058bc0b17479a6a93494c68a58d04052680a490148a029041ca6819490728a06504049500926050b40a165002b028514008c0a114881f0283201054020980c0f018120806806d70049e80935010340205805ae01850058bc0b17521ae9a359146aa8cd44052e80a59014aa0294510af0395d422b8065641caa83952032a206540049500926400bc0a175002702849050840a104141d030360105402098140d03816 14 16383 6 63 11 2047 19 524287
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c086161808602180801a00080020007a195a4560158056014453570d403404c823104b440d802c20908201080018205041400500005 0x28e2f11a03938ba268100d2b12602a3c012516c492d01459024ac69554d18049680925010340205ba22ef245af08add9157a9af7435de669dc8d34051e80a3a01472028e3891b00a35ce468028c5f89ee513a03272064e3189b62135be268064c40495009262c07b700e8141c82838b006d5c0d6a01a02831010540209a892e00a506a2b940170142801c5e038bae0d3691a4cf3457e68202934052480a4501482065680caccb156032a32c5180ca2be13e03264024a804930384d050920e11414208082a0104c0a0640c08ad134016b80a140162e0094d0128a02068040b01c5e038bb34d7619acb3355986a202974052c80a55014a32c5780caecb14e03292065080ca08193a5826c024a804934a05e070bb24170142c83855070a40a14414280082a0104c060741c0a81b447808806541d81a01b4805071100d1a8ae00a3882468b44d0141c40034 14 16383 6 63 11 2047 19 524287
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25f02f816855d62e01508a8050128013049804421b1cd806c03601b00d806813401a00c824482200c146001860c00600300006 0x94d009450081a008167d25c00a507c15c039500b05c9145e7345d9235e7535d9234e9134978342763419025e00a5d8a25c00a5900a5500a5200a5100a5000a4d00a4500a3d00a358815e8715d8615c01959331558415201951019504613d2e1350092a009268005e7f05d7e05c028590a0557b05202851028501d03d050350082a008267935c6e23460134550347735c6d23400b547023400b446f23461134560347025c6f24c00a3c66128641245e0285b02469014690147034d6f34a6e3466d3456c12a6b1266a02a6802600a38662342d134038385a0346124c01a3c00928641245d028590246134a603460092d009250081a00816 13 8191 6 63 11 2047 20 1048575
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00cc299a9619419408868807c67c07c041e3e13c13253013003002e12e02642601c51c01441400a50a00a00a0005000 0x9e14c019409645e7445d9b35a9a3599235674351923469834500a5d00a5500a4d00a4900a4500a413814d019499f145019410092a009260f04d028499d045028410082a0082679344773549925c00a503515c019500b05c0285000a3897234019382d13402838040349b45e9a45d914557245298356913559634e7234d00a4d00a4500a3d00a3900a3500a314714d2f1454313d0193995135019310092a009261e04d060451a03d0283994035028310082a0082600b5c00b5c00c5c8915c851508305c7d0508d04c8d04c8f14e8e1428c04e8b04201c5c8915c009508205c7c0500094d009450081a008168525c00a503515c8105c0385002c5c8315c009508205c81050 12 4095 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xa04c02c0 4 15 2 3 7 127 16 65535
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_5 (Nat.sub p 160)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x5004c9d28b3c532742280b4f948bd29176652e4a3569746928d3a509aca03501696f6d39eda4bda5e8b29d1650a34264584e8b084f697224ae3d95e7b2baf6572152e3d952812b90217204283d85e7b0baf6171f12e3e15c7b0a402d1de5ae2a456776b8a915551af2a35d5469ca8d35511b3434d68694d0d19a1a2b412a6824cd00a9a40a3402654468cc8d1509d321245426ca84d581a53034654268ba8d1749a2a03a59248b20a164122a0365406aaad2955a32a034016869ed25412e2805c4f68a0253d25aea4b514929c92179242e009473a8b475158e9af220343a6b474d59011a200343a6a474578e81b1db4a3b68c740d0049f95c5e2b8b468970d0ae1a05c2b8ac628d0c41a15c522b6b456d58b5a8159562b27c024dc99a493a5c272b84cd1404279035d206a24057880ae1004e0108e23168462b08b5e1b26822d6845ab0ba341726822d48449b09a4a1348c224d0442f0083f028bc051682d2e0595c0b0b805158211a04134028a404d6809ab02350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 161 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 161 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 161 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_5
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x6666666666666666
def s_26 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_26 : Nat := 0x646466606664666
def ep_26 : Nat := 0x20000000004020000040000040002000600020060202000600020000000000000000000000000000000000
theorem epk_26 : ep_26 = edgePack 0x6666666666666666 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1a2d06834173b85c2e152a85428340a04c66130984c2070078bc03c01 0xa2348934a24c812450248a4c812468145124384c30342814184cbb4db345aa3a9a36913a7936704e6042583a4836402e2022101a0816001f 9 511 4 15 10 1023 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0xe9a1d1431d524c0c6c14ea12641240a6c1139a0a04420874a49021b042e289850d0a0a04221898106820b001f 5 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 24 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 24 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 24 (dagTraceF m_26 s_26 5 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 24 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 24 (dagTraceF m_26 s_26 5 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x5555aaaa5555aaaa
def s_27 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_27 : Nat := 0x155502221555022a
def ep_27 : Nat := 0x800000000000000000040002000400028040002000400020810000222100002200000000000000000
theorem epk_27 : ep_27 = edgePack 0x5555aaaa5555aaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_1, s_1, 4, g_1)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_1
theorem sub_27 : ∀ b ∈ bds_27, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f163818b0e2c08a06280890624081220017f05fc07f01f817d05cca7205c417101c407005b826e01b416d01b01690da015e28c6d01c0001 0x3a8c000c4c03e1000a03001a0800482003ad1000c2c0080800d9280324f000c460031140d03e0260c80c02e0180880041e02e07400c3401208000d3c0030f00aa3d0288d40984a02411800c3e0030f40882e0080880041e02007400c2401208000d280100d00301c010490031240128d00384400a07000c2c01c8e806a36018128058460140f8020320030b800c2d0010780181d06cd3c1ab4b066d1c1734305893c15a4b05291c122430448fc1023b03c8dc0e23300153c0054b00151c005430014fc0053b0014dc005330014bc0052b00149c0052300313c00c4b02c12800c4700311800c430030fc00c3e0030ec00c370030cc078320030bc00c2e0030ac00c2700308c0102200107c0041e0030768bb4fa10d2e7db4798ed0e5e24f95a92e502478d890e2ca3f8808ee0ea377e08cc0054f7bc52c0054779850c0053f75c4ec005377324cc0052f6ea4ac005276b848c00c4f6a612d8404a00311d6a04659a10c00c3f5120f93e03b0030dd3483339e0c800c2f3120b8bb82b00309ca90230f408800c1f0700780041b00105c00c130020480001f 14 16383 6 63 10 1023 22 4194303
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0dd0ae81701b21cb38f5a7803811a08d006023001800c0060024312008043821c00c086003001800c0030c1800618300006000 0x34a1e1340c061e1247a8d1d9440a0624a4e8c90a2a3a888da194a7e519f13e744c80d2e034b4042901084041901047c34feed2fab47e0d0f724fda92f5a47cc90f223fc48ef0237b88cc054f0152c05470150c053f014ec0537014cc052f014ac05270148c0c4f0312c0c4a0311eb8460310c0c3f940f80c3b030dc0c33030c80c2f720b80c2b0309c0c2303088041f010780c1d6e1200c44030f0983003171a050648e18a34604e005345e0e00c345a1200c44030b06020031715050509313a444c4a005244a0a00c242a1011838030d07030420a00c24 13 8191 6 63 10 1023 18 262143
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8782cd730c8720c467a9c2619461484210841f2749c16c5a1338c02c4a119051104401004008802 0x3014bc8d02814bed12e92801491d02c03082d928b24f00f4e03d369249b49061949b05040449011040439010c68a34a08d27b44038d2a924a80a28924a00a00e409e8c00e347a4800d3cacd3a9b42a492a7246038f80e3d9a4f66135964a5d121010e40431010a40421844d2093480912413403492381803491e920844920818035020130 10 1023 4 15 10 1023 18 262143
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1ee06f217025b7ad01506a025002609300941480a400e8e7403419808c005822c01504a025001a38d005062800e1870010a002 0x40a443f9340282800c2c4623a45a364414a005464313a005360052e429224184a410463f03e3e8320042e00c220041e0181d0192c00c3ca7b4fa634ba4347a1343a024f9fa4b9ea479ca439ba3f9b23b9a23a992379523693a330054f9194b00547901430053f8c93b005378a9330052f8a12b00527899238904f8784b8204a8184776846738437283f6c03e6a03b68837628334703200c2f00c2e00c2d4681f3e01e0041b004173d8130101200c483c8442b03c2903c00c303b05c00c502a83c2a13c3a23839a3439138005342984c00c383883400c48378442482c2182c00c203605c00c502402c2392c3524c34a4434128005242303c00c28338242684c00c38328342283c00c28318242fa303084c00c402603c2202c2f1281e82c 13 8191 6 63 10 1023 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd43a8340e61c83696c0d61ac1582b04c590520230c03366604c0142280484808e1144280500620c010420002 0x27c924e924062480c492811a4f04c9c089360f268160312406249304b65c954b1269524b28492441a0301c91249248d240220281cc447b868eb051b5fa35bc46974136d42559846b108b56112a81f5403da705d460b6840f4c81d930391e05410090182087250fe0b228924482c060290e8d0140a4203c0185900492009a03018 11 2047 5 31 10 1023 19 524287
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360ab28294e3288620845e3781d16c9655454150140500f5384d128c911c870184330c02100800 0x2ec1edc83ab406d640d6b01a5f02ebd05b4407a800eca01c9202a1204a941a4f81cbb46970112780e52834b70394a492dc925ca34b80896c072d0924e81c91029648d2a41e5202c9c03920052949252924b025b5e4aab89356925ac248034a2949253234a908936070069e52834060394a492991a520449a039448d27c1e4e834 10 1023 4 15 10 1023 19 524287
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009008c28c08c08c06736226015a35435215204854804233c33c03c03a13433403403212c31c81440c40c0063060003 0x1a794c4b391a571b46e2495c291b551f5423de0275be4e7709b6f131dd254034a406946e12601a43b60e76818ec8297d042030f2980e00e34a646970110140e6bb44d6079aa072981000e48d3489a48e2a82667030cc089a00f3201653234cb0898e072949266234a9079960d01892642349b0798e0d33da25414cce2899a173282a6483cc605801092991a580440186930072991a57844018492e072b8226103c960395a113001e4a81c 12 4095 5 31 10 1023 19 524287
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa47482714e09c1382514a094118a20c02801001f0bc1780740e01c0380700e01061c21903006008210010801 0x5c2447a9347f8285c3407a1247d1347c818529347b01852a307a9407a134789247802c8034e7434d712497f2417ea3d7e23500d4900d417d9397c1317b92a79926418497904177839770317604c758447503c7482c004247401c682347324800e3869a345404000d286112460134 11 2047 5 31 10 1023 20 1048575
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0b00bc6c3b027598651941f6785b3685915c952505314c1304852044501388e0128310c02104401 0x8e8340301c8e9248f2348e0440281c8fb446d84c4302c8d8188d0140481000c248c3448b93c8b1346d04c3e81c0201000c144282c00c1c00410860448103488a3480844801548803c858245c820859288493c8103483a34808448723a86a3686046800458503e5a8328402e8302d8281e0601280048811248082c7b124 10 1023 4 15 10 1023 20 1048575
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ac1ac0aa1a819a79819238a48a06cf6c06446216205e25a25815615413313012e12452021841800a70a00a0043002 0x9f05c7d0447c8449e24c9da449d128005247c0547402800c2400e3069a34620409c03496b446f84c6a82800c2469a3696a358704a7b8467003e7303d690356183200c2d6182a9a82600c2500c244601e0701296a3894a309984c5f8305c820528349801c978407a034530285312800e3498a4a9724696a3e9423d8f9298c1218684a798469603e9583d6e02e6b82960822678215e0204581e068125302000c2494b449423c6f04c00c2c6a820788344501c932347804400c244481c0065c9293c92134778544402c4181c060107705491018908144382c8f018 12 4095 5 31 10 1023 20 1048575
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0ce027012c39214902481201900470610b0413b21d00e80683320990098c4c02408f0c50a2801400a005002800830400182003 0xaf81c00c4cae840ae030ac044ab02cac234ab234ad344ac85cab854aa82c0042400414bb34abab4600d5eba15a00d56b995200d4eb894a00d46b714200d3e00d3d00d3ca993a00d3600d3500d2e0052a0052600d22b605eb585ab4056b1852b004eaf04aad846aa04200c3e00c3d00c2e0042a0042600c2200c1ea981d7e854a8848a804400c2498a44a7238a6a347204c7103c5a8309812497a345c044a501c97234a585ca48507e0447183ca3a38a3234a293800534a2038a1834a08447d85400c2c74020 13 8191 6 63 10 1023 20 1048575
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61b41aa5a81a42a218ea55d5024844043a33622e42c12c01e71e01a21a01a0181123120120120120085080080004000 0x5302000e34bf24400e34be84000c3c6a830ae81c00c4caf840b081c9423a69a367404a860465503e6a83200c2e00c2d00c1e00c12c434ac3b46c315a00d5600d4ec214200d3e00d3d00d35a993200d2e00d22c185ec105ac0056bf852be04ebd84abd046bc84200c3600c3500c2e0042a0042600c2200c1ea981dbc01c00d3c00c3400d4cb9138b8130ad0308813cb4854b6814740107513c74018b501400d3c53018b93446b13c6a818b081453010b83446493cb7934b104cae044ae8146a810b684800c448082c00c54b5050b4848b384cb3044b282c00424b201c00e38b104000c3cb0838 12 4095 5 31 10 1023 20 1048575
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0f603a83c05e007003783b42da06c07601ac1cc2e603301941ca064071837858cc16c0a044041a18b083881420808400086001 0xcfa34cea34d0b44d0128cf124ce02800424cb930cb124ca018cb134ca134cba448493cca934c98180041453120529240312453234c704cc6844c601c00414d223fd1a3bd1237cda33cd13fcc93bcc137c9133c892fc812bc7927c59230043f00c3b0043700c330042f00c2b0042700c230041f00c1b0041700c13e6b4fe634be5347e2b43e224fe1a4be1247dda43dd23fdca3bdc237db23300d4f00d4b00d4a00d47d894600d4300d3fd293e00d3dc513c00d3b00d3700d3500d3300d3200d2fbc12e00d2d0044f00c4b0044700c430043f00c3b0043700c330042f00c2b0042700c230041f00c1b00c190041700c1300c1100d349401cc293000c4cbf03c6981cc095474018b201400d3c53018c2b44be94c6a818af814b204800c44b501c7405800c54c0848b681c 13 8191 6 63 10 1023 20 1048575
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619418e37c97827046846615e45c15c05c05a142c4204204204013653603603222e22e02e0074060060041002000000 0xdf93cca12cdea44d9944c993ce0b54d9254c924ce014cdf14400d2c84124de01800414c894c99934d3a4c9423c00d2c53924dba309c14cc793c6992c53128dbb44d324c6a92800d2085928d981800f4e00f4dd5a49daa417414984141da139d913100c4900c4100c3900c31d5234d4b4400e34cf124d682800424cf924d502800e40d4a30d834ed7b4ad7346d6342d5a4ad424600e3e00e3dc893dd3939c7935d3131539296a9210043d00c390043500c3100c2900c21d0a30cf924ce828 12 4095 5 31 10 1023 20 1048575
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ed07681b01d416a03405a00cc16603283883c20d14278482f3e09c0cc866012a19500a025002608c1c5041840618108002000 0x3be491de0780301476d1a00a05001878ec82c7549a00c061d5248eb234750a200a06001878f0a3d7811abba52800a8c0053e770993b44a800a4cec04a75c230010f801864e982e748110010781003a0812c006264ced3e6669732347981a1cba93e5a4972b24794121c9e8fe4e47b2623b9291bc848d63f4660054f8eca580151e382860053f8dc9d8014de362660052f8bc9580149e2b2471504f89c25c3c12a1d08f03846804218030fc0187c00c3d7fc17be60b9f1056f702778c1191c089e203ee881e0020d80105dd0026078120071c003521ce288d813c6bca63564f001a6000e4072cae003541ae278cf13c6b49e3928e1c8468d614c0069c38e4d1c6070004344f8a23344f1b44a8cca4c3a094003481c1480a095c6609e32e8f1bd0308493c 13 8191 6 63 10 1023 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01e03b0f41e81c87906e2dc1b8370493884f8de0bc064ac8161a634c0981209e33c0704b186808210001000 0x611246013400d3c00d3c5312cff24afea46fe23efda3dfba35fd232fc94afc14600d3ec813d00d3cfb93500d326a92e5192dfb029fa821fa019e901100c3c5301cf9344be84c6a81c5302000f4cf8344f7a4c5383cf5820f4844f683cf302c53234f4044f281c52924f4a345202cf402403124f32344d02cf2824f63445193cf5934f505cf3854b104cf202c0042408020ed928eb02c 11 2047 5 31 10 1023 20 1048575
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb55606c0561a83502a0540a0538641c80885102204027c2e89d03a0702d85b01702c0580b01602c029840804 0x44c8f62546b1204686822c460fa2107b1002e2d41143e078130250d048870924360f2182490b8288409241e8d0b82890a8182e1a041c490a5269080182951841e5020e269059248281e434d3a0269a00e4900720c328e616462fc949850a0c264f61226b0892d83492bb01260c0830483982018c0c132050790203480c1600109202038f6a34801a6003931f048851830 11 2047 5 31 10 1023 21 2097151
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1613014fa4522672989c09e4f074b4da0ad50a65306e30964943a188a450210c8280200 0x20b068ef81c8f91a41411001868ef01c0032e47a5323c28904854774163b007013021040548e80c47205001828ee02c0060e001041db0591a0188cc1a00c072332491a2348c82200a07235688fb03c7681646206230028048100061a45cd122d299161447d41e3a407004021120448701a4528d21b0890d1548a0262120d0b9040859288701a4448d21b0888493c 9 511 3 7 10 1023 21 2097151
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a23a01a009469409218c38258208208208208207666e450f4e14834804043e13e03a23623413213010f10c10a1005 0x84c2a4be1225e08800c34925a24b89325b488ff03c7e41616a0824824923a342e0224b0072464692c85c95c28424111fd0592aa4c951224a64a000a49290289441248a910d507000c347f01648a8d9f046b1304a844230030f4c4074c88360061a8030d1fb05d0002d7bc12988089e103c0a812006903e0910c3061268249151e4828c24b098608202e41014a0d248039238408381a14c0a0a625000e349252548c91a4547d2023d8d494c5c48625095068469101f4860f5f705cf90292fc113d8084bc040f001e0500914c0800186920b44901263f40f0018586a820 12 4095 5 31 10 1023 21 2097151
def cc_27_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf216f2a93b402982481228714086143021810817e1bf01f80fc07e03a15b08cc36408e907003411418a00482240100870400e000 0x30f1610612023d7c11ac0412a2408c00c3e0061e94e0b8d504400c1e00609510d368768b4315a006ab00353801a9a00d459a8a10034f97126400d2e0069150a17a840b541056a04290031180188b3f83e5ec1d4fc0d95e06400c2e002150010980184400c1e9a80ecfa07001a9800c44006a630a4e170260ad0308a0a64e61527702901010818a6404062740293b848006224360f0018a93a0509cc244e20f2700693782c002124dc07001c9864830006162be0a001878ae8305bc100010527b69b3d345006af4f256801aad3c152006a700353401a993514a006a300351401a7cc213a0069b2dc4c801a5c0052a0029300348a760bd3a85a9c82b4da1480189c00c4d9b01f2f20ea6b06caa032006170010a80084c00c220060f4d4076680890c8540061e4040c2650b90c04485c224c68e262469309380029a42c1520207000c34 13 8191 6 63 10 1023 21 2097151
def cc_27_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07607b01d41e02f003801bc1da16d03681b01d806b0730b941ca064071837858cc16c0a044041a18b085022800e18604282005 0x53c8d29c4694fb4442c9453a4929b05000424a5898528492920314a134a489a52c9129527949934a440c001050a6240529240189214c8d28e09946844a300e001052a247f50a3ba811bd348ce9927f4c13ba5c9bd204ccdd25e9a92ba3c93d1648c0087e00c3b0021b8030cc0085e00c2b0021380308c0083e00c1b0020b80304ecc69f65b4bb29a3d86d0c01c9e00e4b0072500391ebe48c00e430071fcfa8f801c7b5e14faeca5d7251eb42875993fac89dd624deaf26600d2f006958034aaa3253451280069380349801a4600d210022780312c0088e00c430021f8030ec0086e00c33002178030ac0185200427006118030840083e00c1b0020b80304c01a892001c5c89800313280078f801ca0caa4040626e02937048006224e8072020b000c54a0c244ee070a604140344007221ac0c0018586a820 13 8191 6 63 10 1023 21 2097151
def cc_27_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x88c8618037a37817237207017006e16075845424c44a14244204204204013653603603603603222e2074060060041002 0x7a7003d360249311a41b091cd808c6a72935f941006248031040187200c31006a4003922bd48957128ab51c54e4e001a6000d30ae92e003942ac25149928aac945548e2b82995b9440069e56c4d2b503000414901a60038f0aa469549384d51c4964d24d498f823cac09851e4a0a625158244aa11c1aa4e001a6153134a95225264d001a49558180020a528492a603000d40a949855c93aad49556246aa9215528f93547547a36aa11954e52aa428c5513e354990034b801a5a0042d006148010940184200c1900608d3e8c29e2494e028 12 4095 5 31 10 1023 21 2097151
def cc_27_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8716142830a0c08205fc37f01f817c09dc54ab51c345090834008fc1372071b1a08584130c44210044000f043810b0c08902000800104001 0x6d62e1350b80942df150b74482dc140b5c4d0a5134b6c062db124b708d0b8144b68060a52302e0d02d7124b748d001958b64542d814cb5851001b4f006d3ace34d00693c01a4b00692401a4700690f06241c108ff0223bc008def823300653c0194b0065240194700650ef6141bd04fef213bbc04dee8133b944bee212bb7849ed512300213c0184b0061240084700610c018410020fc0183b0020dc018330020bc0182b00209c0182300207c0181b00205c018138181000183c8080c00184c9d0100ea0300060b0e80200060f16a030002050018460061162303e8080c90802e3a00880181e0060480195db3c568019560065540194e9e05080193e5cc4c80192e0064880185e006176d304ea0412ad20469b410ad103e5fc0ead003658c0c80182e0020a8008260060880181eb3c076ce01c994912a2128b08d52022380068c2a1138b24d026825ca804a29f138b140a10b128b1c4a29c128b14d12c1244a6c4a2c9454b00d5001a3c88c8d29a138b204a2c6124b100a000824b040a10913c 14 16383 6 63 11 2047 22 4194303
def cc_27_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc330cc321c8311adaa1739c06c5b060d805112248120481114410129891240631445008c2004401 0x2fc234be88d2ff344bf8972fd128bec492f902800209001928bcc92af1246b908eadf2363a05290c146bdc4fad91320064b80192d0020b40082500606401811bd4d72f3250006560e81500071710c450bc4502ef130bb0492ea018bb04d2ea134bbc912ee15cbb44f2eb134ba4060008140068d2e7350b9897001a54006492e4250b8c57001954b70482dc120 10 1023 4 15 11 2047 22 4194303
def cc_27_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b03581ac0d60690b3859c0b46d80ab83542a80d402a01500a60d3029814819054608cda6011470a004822400c18600108002 0x10913c41c4b10913c42c4b31e24ac749180194a00651b1c13ec6c4f71a13cc644d7181323a04b90612dc5c0670b011604150e801c4200f10613c5a415017020c3c0b30c03cc445280094600612800846c400fb0e032c340bb0b0220020781701d05c4b001854d48d3f5134bd40d1f4c343d2c93f4a24bd2491f45243d088ff3f23bcf08df3a23300253f3914b00251f381430024ff3513b0024df341330024bf3112b00249f3012300611c018460061172d03fc940fb2403bc8c0df220338780cb1f02fc580bb1502bc5009f1302341008b1201fc280780081b00205f090130580480193cc0cd2b0134680892a242460068f801a3db9c4f6e0135c1c4a6d91210020f4008350060a401821c14d73033500069620225000717224450c04902ff230bf0492fa028 13 8191 6 63 11 2047 22 4194303
def cc_27_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8320b56c1a4e54906409022280a00801e2709c06c5836018060180601625809d1c861108400c403 0x33b4619f04ccf42044a0c10d0405c820ceda26300b0b50400065cc44160030700082000c14cdc0c66c0530e03809810ccc0c6640530b038060108881065e8e32e4691084042c9e4444b32c69595b460072500391a0247d10a3dca8956524a72825193926c6090e4c0a70e043418548080e446132212993985441c106429332048883030 10 1023 4 15 10 1023 21 2097151
def cc_27_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf20f60e949480a20cc16505280920c4161048223e09c0cc866403201900a0a4c12018d0c6803401a008144001c10818400182003 0xa4800c3c21416003073746b5b9b56dc9a56e2d1800c7baf23a0031b0018d76f2bdb715adb0ab6ce54b6529db194ad84a36be50800a7c0053d002976bc4b7300b400c56006274561080187c89832002170010880183c00c1d0060e0030640182bae8120060880404229041ada38d691a4501000187937038006264ee10111041aba4cd59222200c001858b20280061e2da0c001abc00d5d006ab00355401aa967952006a750c52801a8d3c9420069f30c4e801a6cba132006970014a800a4c00d220062b0031575909d4204ad60234ea10b5507cc103ad501b2d60c80185c0042a002130030880183d6781dbf82265813001879010300062e4041432b079a7a38d391a69a4e000a6982834bb82263c0f001858740200062e1d01431d059a424cd1d2268c4a000a497a8244251844c10344071a183442c9021c0c341051a0024 13 8191 6 63 10 1023 21 2097151
def cc_27_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa815402905441a2050068013c18a51f98f02780381190cc80583281140090448024012009003451a009104801c20e0040c182003 0x1899bf840df40c003050018291a020006946f48eb7946d9984ade0236ee0fa3106400c2e0021100107800825cc35ae5dab72cd2b9568dc9a5a0032b0018f800c7a00635d791971a57b892b5c4156e18a970853b80295bf146df0a10014d800a6a0052ed7896e62168018ac00c4e8bc210030f9140640042e002110030777b03400c19dd80c0030580182a00c14006088014d000a6807010d809845c0c00d02000648dc02400311001838060100062e6da1436b299b5144da4966d006001828006388b4206cc0e001869b20180060a0031336208116030024086c0d100183802010 13 8191 6 63 10 1023 21 2097151
def cc_27_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa425202787381961a7913809424809f14f026c33601a04d00602300111c8804402200d105842c012108042081000800400008000 0x293117030e7c0a0018240060f39d03045808000924006131dc02c006073ad45aeb115bab34dea8d1400a4de6c92800a46002917a815ee9c56ba5156e805480094e0025379e13edf04eb9c136d7c4c80092ee6c4b73405a0061580184e8d81080183e4540c80082e0020880181e0060740181c00606401815e680480181103c043942480025737a0180029300094ce144f235030de406000a4ce50d538f25cda449390138e40d1000a44e48d23913440029138f158da45238e0480061138c14ce2c5138a018006053330580061538701800605234020e1491000a340060f231030e0c57382154e0406001814 13 8191 6 63 11 2047 22 4194303
def cc_27_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8054028093829c04c0a5831c48e0450a203100860c302102e0a25311048803c21818c004861c20e005082801400a0050000a000 0xefc4f3be134ef406001814cdc16001854ee806001814478083b83440029100182c46c0800183ced80c0018144780800193cecc8f7b2235cdc12bb10460060f800832ec00b91b02200207800812f2d16bca456f24d37c8345f1896800a5600293800a4d0029179b242f0057bbc15aeec55bb915200251800945edc4fb8013aed44db631320024bb9b12dcd41680185600613a370420060f9190320020b800822006077b401a006067af018006058018150060500181100251000944054043601304600c014010002d23a90480061100181c04c0400185ce98143a413ce8c4d3a212ce8406001814 13 8191 6 63 11 2047 22 4194303
def cc_27_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa74d206901441a204e0e701302921c902385142880c4021830c0840ba20b48580281130470a3411418a004822400e1070000e000 0xfbd177ee455fb4d77ec35500297800a5d00297000a55f4c94bc624a00291b9323a0028d800956002557e814eef052be6146e9c50be213ee244ebe0136db84c80092ef4c4b73905a0061580184e8ec1080183e48c0c80082e0020880181e0060740181c00606401815f7c048018110580400095400255000b5c0060f23a030006133d80400029700182c4880800183cf540c00095c00249001814f444a3cf13c00212801846f400fa3a032f380b92202200207800812f75177dc455f6cd77da355002977d325a00295800a550025780095df6453bb914af5c51ba0142f584fb8613af504db671320024bbd312dce01680185600613a380420060f9200320020b800822006077d201a006067cd0180060580181500605001811f1c9200095cecc06000a4c002533b813c47c0c3b2018002933c7454f08973a2124f0c4e000b44f0c91000b44f14923c4244f08563a2148f0412001844 13 8191 6 63 11 2047 22 4194303
def cc_27_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc215d12e816c2ae25606a05500a21d102707380961c3211428413c19d04d06680320990090e4801e18f007023800e38700206004 0x1ffa3400a072003440ba0b1ff018003051fe13c14c4b1fdb4434c5315413c1aa4b05301c7f2d106a81c7ea111fb83c7e6071faa341604f05792c7e68d04c13c12e4b1fb34418893061a3c7e81506f04c3f40f000c2c7e40720234d802d2a0db46832d1609b4482297a07a5a81695a0325280a93a0224d8068fa00a3d0014b5fe929001495af9216741696a85655e1391f84236c0f8938327f40b800c2d0030b1fc029003095f88222a8084470200b80780e0120019700065c78e9200055c0019700065c7288e00055c47c080007547d68e1f52347444e11e8407d20e000c34003131f38404780c093020001951f2a4c7c8911b492824a0c1f182800309000c3c7c20c09202000197000c546220b000c1c 13 8191 6 63 10 1023 22 4194303
def cc_27_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2442be100f847c03a11d00e417203805b829914c0230d1027c33a11c04d045842c01600b005802030d0c5061c30c0830c084001 0x33d04a84008c0060f800c1900182e00304507c0780f80943e45e87a8b50e915a1ba2943635a8606ad094d3a019a6c2f25a8524ad09c93a02926c2723e84a47306c8ca0c918c1323000129ae00524004a2c24141790272ea84c5ca894b711216780b4b7815a1182700184d0030985ec12400c22c220428420830781015881f2870394940649e80c5210181b802e30e0524c8088ba81092a0200c003c07804a0e1262b003c4820603040820d1261b703c2520602fc0820c0140a612814c04104092a0712341723e82c47b0004a5b0090b3b04a5ba08d0540fa0a0193fb02e7f2052fd8088ad0108bc0200be03c0740496c02a4120480030882e4082081a200182c16a0410341016b81a0a503481a4682e01120711a00185c8180a0b581120512640923c810250002492038140018244800805840e000c1a4023440014883100809401815f028003048298082011a2000a341860401780b1ff80c00601c 13 8191 6 63 11 2047 23 8388607
def cc_27_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8b82e0380d1322c82a89ce709c261946417d5c3701c06c5a1645454c4f4384a4208440100000000 0x87e09000611000c1e33d0300012b90f054000c2e43b0508686890b491219a2a4353448584a90b88d21c89c0009348700700060d2081182250302620410d04e09781012f02086a6a10ccd021912843105025c0410408c12481810d02085a25091c0812381042e3508586810ac9421502824602014c0400029320111e2450308500502980800052640223c25a0610980a000c0e01f0102ba6987c08e06989c415120828460006130f80180d3020 10 1023 4 15 11 2047 23 8388607
def cc_27_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x86021808601f0a7a094e7510944050054004e093024c0124349011c2450914045010053b14e033608cc33300cc03300cc029289c2009c000 0x22a91d4282366880951741185501f0d503200305c00608a2e00f0230123226805848f235a2d4694568ce6bd194d6a321ab46135289269d010d362a12545324984e48d0109061391b44a235792292eac5040049ec6013900126adf04c5a102d2e505656609ca201252782127b04149c0800060f62f81d45e0398b60711680d800c1a8018342f20626e80b89b81106401e0440250248d0870104570508384691540e20d12244502881249114812000c22450028003048d0416000c2a43524489a25000249226014001824804460006130ae8201f00301a6041008d1000c160d5020003038084042131220c30300030491148f61311ab4104a88808c0060f800c190a702e1aa04510c078108091352302be259160d6a2b1ab45434e8a669b094d16009a145125e89e4b513895a2592944a24684a48b1248fa0091eb961396e42620024b6240948009256c6242cfc1697102b2b204e4980846e40f8c401c9360322ec0624d00c000c16c4702a88c0531080a2208130018250030485780843100f020012 14 16383 6 63 11 2047 23 8388607
def cc_27_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xc005432a015009e2cf027813c09e04a1650124192041220810408203c14a5048224011048803831c00c085042801400514184003 0x90893641a4a90491a40a4568c1297484656a0f9298323780b89d0228fe07a3f0128f85323d9446d24b23b0180030523ca4c8f09123b9288ec49000c242164a000c4a00311a3983e4a40c88402e1d008a3901e04a04a3814c8de510b212c8dc06000c14934d7644b5a93cd5a4e35593697a4d25d93293a4c24d92893225a4a92491a48a45918912032429168fa44a3d0014b64312a90a4a63e9288f449800525001491b392168a16974056568139280423760f89c8320030b63a82a8e80a6388288da09800c25003090b18210cc07812012814d11130308d4142053488d012000c448cc0e000c3468816000c5485c8d2319380014d2310380030d000c1c0460421423418810000c34 13 8191 6 63 10 1023 22 4194303
def cc_27_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x88910209bf27a4e51a2b40662cc15c2b04e8859009f13c2780a51222403cc780f010e1102004006208408801 0x93e972482349044a17784493a972409283820f0b6848003110006549084a15c04c4aa10000c3c4a40c21aa449104a23e1248f20a23802492e4a1a404a5da11a4b03e92a0c8e002e2780883501e05004800c4c9261015b83c4a80c20524c9148f2439288f64923c0288de091760345284d24792891492a4824668e1297584691c0fa4683237c0b89d8220d2078138120030b074020914910006349064a24225c91093243a449068f0005248ee0a2370240d00b013020003070128105d40d0de82c0824d24002c 11 2047 4 15 10 1023 22 4194303
def cc_27_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f227817c89ec17a05e027801d047401c436b19ac06909a406511901610cf643d00ec23710d813504cc23204c413100c01300098a0098000 0x612800c234c003e4be0640060b800c114bf01e05a0245b4d325a22f49a45d87c69b318d26621a2c613419764b52e89665492b49a25195248d2e4915f68acbdb15100129b30c524004a2b861416960b4bd015800c26cc204a9820932f81225e8230018450030885fc1055e01f25d03238805c5000883700f02c01293e48927495000c2e16a0508124709701025c01c0018340030992d81012d81840a24c86a488da44a0004921640280030492cc06000c0a1b4154962298bcc4f0740960e801c1f60a8c780f000c164bb35e9746bb2a0d56449a945834a85e68d2e495a5412acb724e89e4952d491a079214b423e91247ae604e5ba09880092d964252002495b7090b4a05a5e40acaec1392d0211c303e27e0652c00b800c1680182c95e0520060965701116b0212080401b4078158094ac0480030890ac9121711a00183c4ae060002d700052e00181c0540205a917000c2e0019288ae4750a88d87402510c04694607c95c0c800c1700182294403c0a804a5422f48b45d9566bb194d661d1aacaa3519524bd26c976549274a824993c4852709062b11d4292360012bae24564004aaca71517d8292f68505cb894b7312194c0bc00617400c2e1820590030ab29414a52028ca1050692094bc01195c81f25603238405c4f40883580f029012 14 16383 6 63 11 2047 23 8388607
def cc_27_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005706b03541a80d40241920090043161810c08604301f0af807a0bd01a90d406a0350180a2280c106002040820208100002000 0x5f4068b140f02811a4db03c9be69b378d2a6e9a34dc34569a094be41196201f26103238c05c51408a6d00f4d901274447935c4a26b0924d10280030493508e26991a4d21389a22680060d08489e00184a00308c88c0f9010194ce02e2880453340781780926e23c996251328492648140018249ea8bb3cd16a7ca2b4f74559ec6bd3d4d767a1a74f334d8c247b3c88ea7891cced2389d846d3a88d67211a40623100127b3844ea7009ccd81389aa26c0024d40049a3a01316980b4be01596182726004200307b3400ea6781cccc03899006c0060d400c1a26d03138a05c5080883800f02e01200307897c0c000c2e4c50500030380b404000c22001928 13 8191 6 63 11 2047 23 8388607
def cc_27_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80f4035151268804012000f437613909b84d035e2ab11580a815402220e0c7003021800b825812a095005942c0160041c008000 0x193c8d447b0c48d50102522404600307c0060ca7f0171490229fa03c0d004a8322f4f445da0e6bd3d8d76839a75063499f26853dcd068212ec4f2598744ab40c9463491ec302350012baef0564004aad021517dc292f70505e509cbac131a020bc00617400c2e2840590030ab40014a7f828cfc0506a0094c001196501f26403239405c5200883a80f0330129f46b93a08d26e89c2ff0449f06b93704e164826277048003088002d526f89c00183c404060002d127491a4de13885c46938c4e26b89a4d40389960687240f0a381800182c2880413c04f1a78252fd04659007c98c0ca778174ee0220e803c0c804a7492640923c9c4251358492698144ca0240030793ac0c0e40161460205f806867c8d27389e4e934a9d068cd381297d8232c603e4c40653980ba7281107301e06202537cd726f1a64e32389c44680024d26901c4c90340e40580c008000c0e02f010 13 8191 6 63 11 2047 23 8388607
def cc_27_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xf017707b81d81ec06e236832e2940c9063850468203d11e80e837403809c00d04660b00c6482c11408a004041040410104002000 0xc0e0370100030880064f000c2500184600307c0060ca8d817151022a3403c0dc0493b9a651345e9ea8bb458d6a8a9acd073569ea6a341cd1a8a1a2c3e24da4249347c91625920bef1597ba2a20025368f0a4800945772282d481698202b00184da3a0954701268c82451804600308a00611140820acc03e4ce0647340b8a781107801e06c0253e8d127c1aa00185c4e80a10248e21711a3a21380012689b80e000c1a40a24c29c0614480a000c1200183ca200605340828700c0018145844a8c0c9310111e50c1284040388641519602600183ca2c8bd4551768322acf3452a286ad418d56899a74f334d8d649b0d89163291ed11239a1e46b03c8c5e58a4bad14100127b4344e40049aba71316a20b4c0815965827266042a1607c0060f400c1e50a03900306b4240c93a818a1e03039805c5300883b80f0350120016b8002d728282c0018548646890d491000c161490200030380d00413a22e00185c 13 8191 6 63 11 2047 23 8388607
def cc_27_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82 0x3585448000e652040 4 15 2 3 7 127 19 524287
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_41 (Nat.sub p 1312)) (cc_27_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_27_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_27_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_27_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_27_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_27_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_27_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_27_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_27_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_27_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_27_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_27_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_27_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_27_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_27_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_27_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_27_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_27_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_27_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_27_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_27_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_27_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_27_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xa3092690040a309168c149a3012a8c049a340ba8d01ea301228c046002d3e84c5ea1317684b56a12d3a89028a128e688030a128d687018a124e686128a120fa84839a120c800b4b9f8d3a7e349a0a1627e25d9f89467e1519f817a7e0529f81467e82e9fa07a7e050002d1e7d35c99115a7c35c9911566435e990d766434e990d366423a9908e67813c9dc0ba770229908e2642369d60c2642359cad2a72b469ce4f27282e9ca08a642349c48e2712349904ea641399b2d366cb4a9b2d1a6cb459b60f26c81e9b204a641389ac4a26b1249904da68a389a28d2689389a24d26403a9900e66682e99a07a640389924a2649249920a264036002d0e5eb4998a1425eb4597a5265e84a97a1265f83e97e07a5e84897a11800a4f95cd7a5735d95c95a5c03895c93a5b04095c91a5723e966062571299625325702e95c0a65702200292e56048942d7650b5194293a50a499425465085e94214a508519440fa5101e94214000a4793e97236b5693a97236b558da97a36a5d8da93a36a4d92e4a24a83e92a0ca36a4c92610236a468da91646a4691e4a24683e91a0ca36a448da8fa452448da8f643a4c90e9123692a8da4a63f24d8fc92a3f2468fc9164002c8fc07a3f0128da4a23d94c8f6512369268ec9323b2448ec4a23b1248da0aa368298e40fa3901e8da0a23714c8dc512370188da09800a438b516a350508b515a340488b4d7a330388b4d6a2d3568c44e2310388b4d4a2d1398b40ea2d0398b811a2e01e8b40e22d0360028fe20b5a8ae14220b568aa0e220b4e882d362904888297a2802888296a20a568984a22602888294a20a468828fa209298820aa208298868f62184688607a2082888209800a3b87e1220f45e83d16a1d9508761420f4568704e21c03883d14a0f35a862d421a138862d0218a508621420f35683c96a1535085a4a2153408549421505083c95a1402883c8fa1302883c8e60f14183c13a0f04283c1060f84683e07a0f0400028de0e24c7e2d1a0d24c7e2d160c0288288fa0a23d8280fa0a0327e2d12090487e297a083447e296a0623481a8d2060507e295a03a4c80e8f20392880e0a1f8a527e2939f8a4d7e28fa013447e28f5ff3447fe8d1ff0187e24a5fe13c7f6d11f882e7f2d11f88297ee0f1f93447ea8d1f90547e68d1f901c7e208800a337bf175efc557bed75efb557d28e1f4a347d20e1ef94e7ce101ef9467c6931f1a447c60a1ef93e7c20c1ef9367be0480094b79b175e6c5579ad75e6b5579a539ec04079a519e693e7aa0c1e693679a4b5e681a7a24a1e703e79e4f1e702e79a0600094375f169d7c5675ed35d7b4578f151d7a5a782921e0a44786911e0958782121d795e77a4f1de93477a061d795a75e559dd01875e549dc34475e4f9db03075e4d9d781a7608f5d8235760119d802e75e0600093b735169cd456734d35cd345752121cd15e734569d3050734559d093c7424d1d092c742061cd15273e0a1cd13e73a0c1cd1367344b5cd0120024cdbb35a6ecd59bb34a6ecd19ca3546ec969c734871cd11c834471c561c70486ec579c514c714511c50186ec569bb15670e061bb15270a911bb14e702571c0954702061bb14a6fe101bb1466fa061bb1426ec069bba3a6ee8d9bb8466ee0f9bb0180024adaeb5a6bad59aeb4a6bad19b80486ba579ae95a6da141ae9566d0531b41446d04b1b40186ba549b30386ba539b20186ba529b10406ba519b03446ba509ae92d6ba048009236b48e1ad2346a8139aa0466ac931ab2446a80f9aa03600212d84b4f612d2d84b4769a8e1a6a3469a4e184b4361293d84a4b61291da324c68c911a312861290da18386860d184a3f6800a1a00246128ed9e84c67a10184a37676d1184a3361252d8494366c0619b0146124ed84933664061990146124ad8492365c8e1972346120fd9334a64cd199312a64c4a59312864c499930296120f98483b6120dd84833640931902446120bd8ba4a62e9198b93e62e4f58b93c62e4d58b93262e0658482e6120ad8482761208d8481f6165298583e61e0b1858326160b98603c6160898481e61204c0084a60e4a56aa4160ad716aa3f606d416aa3b6029016aa375f2d117ca5c5f24a17e2345f24917d2345f20a16aa335ee4f96a9415ead716a93f5e69416a93b5e25016a9375d29117495c5d24f1761345d24d1751345d20616a9335ccd417325c5aa4bd71a505c65716a92b5bed416fa505be5416a9275ac8d16d2345b64916d0185ac5416b14c5ae4916b1445aa48c0084659c1396704659c0f96703659c0756701c00210d4534f514d2d453475891516212858e4a16212458ad1162028514d0d5fa395820a15fa3157e5054524657a9114514f51452d5d25c51451d5a94c56a5115a93456a061451435144fd4513b5144dd582445144cd5224e54892952246556061522425488f9522325485295301854a4c1521465144a545a3f5168ed45a37536d114f2345364914e2345360a145a335164fd4593b5164dd48a445224f14a1345224d1491345220614593351649d4604c5181114601c51648d451280020f93eb4d4fad153e95a4fa1793e85a5061213e8564fa149403444fa0f93e8364fa0700083b4d4d35353454d4569351524ee1213505e4d4169398504e6121350564dc0f1370344dc0b13701c4d41493503e4d40d93501d0020cd340443a0d3ce834b4ca170e83474c28e130a344c24e0e83434bc1212f0443a093d2da4c4b6910e824b4ae1712c01c4ae140e82474a293128a444a24a1288284a2090e82433a08fce823d49a090e823b496130e82374869292401c48e10121a464868f92183e4860f4e8235480d112024c3a08cd1f2344785311e1443a052d1c818472050e81433a04ece8133460d111923446649119044460061180143a04ad16344458531161443a048ce804f4528d11404c3a012d0fa3d43e8d50f84643e0f91123443e0f50f82e43e078e804a3a011d0e1244360f10434e4108e50b92442e0a10423142a061041414104f5041354104b50801841c50107134410495040414164910503c4100e5040313a01190104c4040f1010344040b10101c3a010d0034c3a00bcfa24a3e8918fa23e3e88f4fa2323e8528fa1463e84d4fa0293e8084fa0193a00b8f93443a00acf7b443de930e80273da0f0f23443c84d0f205c3d08d0f40243c8150f2a343ca090f202c3a008ce801f3a48f4e92353be490ef03c3a4528e91323b68d0e912a3b20b0e904a3a4118ea2343aa490ea1443a40b8e90223a0078e80130020c8e7144314d3cc534b396570c534738c8e0e323438c4d0e3038314d0cc524f31492cc5247378d50de14c37e4f0de14437a910de01831490cc523f3148ecc523736ed10c5233364904d9139366060d9131314518d334e34cd28d334635a0a0d334234c928d50283528c0d324634c4e4d31313144f8c5a3f3168ecc5a37338d10ce12833e8d0ce12433a8d0ce0283168ccc593f3164ecc5937326910cb1343264d0ca134326060c59333164bcc592b31649cc604c318110c601c31648cc513c0020b8bc34a2f0d18bc15a30ad10bc1422f0178bc05a302120bc0562f0148bea442fa100bc04e2f0128bc0462f0108bc01c0020aca9b4a2a6d18a995a2a6548b93442a6528b7b442de4d0a99422da120a985e2a6168b48502d2120a98562c8130b20442c80b0b201c2a6148b08402c20e0a984e2be070a984a2b8100ae0302a6118aab442aa170ac2342aa150ab2342aa0b0a98422a6074008232a0120a80440f6d3ca6a3829a8d03db4b292170a501c2921403db472868e0a1a342864e0a18382860d03db432821103da4f0f692c9f05c0f691c9d24c2749109d1280f690c9c0340f68fc3da3b26a0983da3a2661303da372569289801c25e10095a462568f89583e2560f43da36250d109423c0f68cc932342484f0921340f652c908182420503d943234d108e23423a4908e0442340608d0140f64ec8b34422c4f08b1340f64cc3d92b0f648c3d84f2228d08803c0f612c82a3a20a8d8828462164a08283e2124f08282e20e8d08282d20a0783d84a0f611c811242020b07734e1fe0a0772411dc8f4772351dc4e47c9341f2060771311dc4a87b0181e85007a1341dc498770411e24907802c1dc0e4770310f61187404c1d01107403c1d00b07401c0f610c732480f60fc6cb4a1b2d186ca4a1b29186c93a1b24e46c9311b24a86c9261b20e46c8311b20a43d83e1aad106a83c1aa0703d83b1a4910692380f60dc6803c18cd106314418c17065a341960d06305418c0f063a3418e0d06302c0f60cc47a3d11e8e86103c11e8d86003c11e8d45e82e17a0b447a341768d04784d16c8d05b04416e4905b01c11e1285a12411e1185923411e1145612d1584a8561261584945612411e1104783e1521104783d11e0b85223414a4905204411e0b45123411e0784d23413e4904d04c13a4904d0441340f04d02c11e0744a12d1284a84a1261284944a12411e070482341224904804411e0543d8320f607c3ea3a0fa8d8451241120b03e94a10e8d03e93a0fa4884203c0fa1283e8460fe910401340fe4d03e83e0fa0c83d81e0f604c008220f21101cb4f072d2c3b05c072d1c38a380e28d0389380e20d01cb430de1101ca4f07292c3605c07291c33a4c0ce910339280ce0901ca430ca0d01ca3f0c60901ca3b0c21301ca370bad102f2340ba4a01ca330b64a02c2410b24f02c14107211825b4e0a84902a028096d0825a4a0a04902802809e8c025a460964f4259350964a41c83e0749382393408e0601d2420748e81d23607452820924082060201300745181d13e0768d01e1240765101d1320720b80081e06e1200134f004d2c1a050004d1c17a3805e8d01793805e0e00134305a1200124f00492c1505000491c12a4c04a9101292804a0a0012430460e00123f0420a00123b03e1000123703ad10012330364a00b83e0324f00b82e02e0740104a0208f408235020128080460200b80801d0040c801a3a0068d80184a0061180183e00a8d00412400a1100312400a07001832006074010220020480001f 11 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 1314 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 608 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_19 : treeBlockF 608 640 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_20 : treeBlockF 640 672 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_21 : treeBlockF 672 704 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_22 : treeBlockF 704 736 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_23 : treeBlockF 736 768 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_24 : treeBlockF 768 800 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_25 : treeBlockF 800 832 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_26 : treeBlockF 832 864 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_27 : treeBlockF 864 896 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_28 : treeBlockF 896 928 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_29 : treeBlockF 928 960 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_30 : treeBlockF 960 992 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_41 : treeBlockF 1312 1314 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nj_27_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_18 (fun _ h1 h2 => treeBlockF_at nb_27_19 h1 h2)
theorem nj_27_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_19 (fun _ h1 h2 => treeBlockF_at nb_27_20 h1 h2)
theorem nj_27_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_20 (fun _ h1 h2 => treeBlockF_at nb_27_21 h1 h2)
theorem nj_27_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_21 (fun _ h1 h2 => treeBlockF_at nb_27_22 h1 h2)
theorem nj_27_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_22 (fun _ h1 h2 => treeBlockF_at nb_27_23 h1 h2)
theorem nj_27_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_23 (fun _ h1 h2 => treeBlockF_at nb_27_24 h1 h2)
theorem nj_27_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_24 (fun _ h1 h2 => treeBlockF_at nb_27_25 h1 h2)
theorem nj_27_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_25 (fun _ h1 h2 => treeBlockF_at nb_27_26 h1 h2)
theorem nj_27_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_26 (fun _ h1 h2 => treeBlockF_at nb_27_27 h1 h2)
theorem nj_27_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_27 (fun _ h1 h2 => treeBlockF_at nb_27_28 h1 h2)
theorem nj_27_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_28 (fun _ h1 h2 => treeBlockF_at nb_27_29 h1 h2)
theorem nj_27_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_29 (fun _ h1 h2 => treeBlockF_at nb_27_30 h1 h2)
theorem nj_27_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_30 (fun _ h1 h2 => treeBlockF_at nb_27_31 h1 h2)
theorem nj_27_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_31 (fun _ h1 h2 => treeBlockF_at nb_27_32 h1 h2)
theorem nj_27_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_32 (fun _ h1 h2 => treeBlockF_at nb_27_33 h1 h2)
theorem nj_27_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_33 (fun _ h1 h2 => treeBlockF_at nb_27_34 h1 h2)
theorem nj_27_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_34 (fun _ h1 h2 => treeBlockF_at nb_27_35 h1 h2)
theorem nj_27_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_35 (fun _ h1 h2 => treeBlockF_at nb_27_36 h1 h2)
theorem nj_27_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_36 (fun _ h1 h2 => treeBlockF_at nb_27_37 h1 h2)
theorem nj_27_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_37 (fun _ h1 h2 => treeBlockF_at nb_27_38 h1 h2)
theorem nj_27_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_38 (fun _ h1 h2 => treeBlockF_at nb_27_39 h1 h2)
theorem nj_27_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_39 (fun _ h1 h2 => treeBlockF_at nb_27_40 h1 h2)
theorem nj_27_41 : ∀ i, 0 ≤ i → i < 1314 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_40 (fun _ h1 h2 => treeBlockF_at nb_27_41 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 1314 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1314 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_41
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccc3333cccc3333
def s_28 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_28 : Nat := 0x4441333044c1333
def ep_28 : Nat := 0x8000000000000000000000040002000480020040002000408020000000000000000000444100004401000
theorem epk_28 : ep_28 = edgePack 0xcccc3333cccc3333 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x951250193064c093024c0910a3c28e0600e8001fc17e05e847905e017801e007801d827409cc17109c407005c006f05b035e38c6d01c0001 0x1023403e4d00c0440030d000c340100800d12403209000e400308c000d3c042d380f34203a8f40e2350014f4005350361280b8460030f800c3d02c0b8018220010680041601a0d0060340268d00912401611000c240030900402001a49006014003500059300034a00383400a0500392400a4900423400c1100201402893808a420208e807a360014b40052501c128050460120f8018320030b800c2d00106800416086d3c2134b080d1c1db4307293c1c24b06c91c18a4305e8fc16a3b0568dc13a3300353c00d4b04452800d4700351800d430034fc00d3e0034ec00d370034cc0a9320034bc00d2e0034ac00d2700348c0112200113c0044b00111c004430010fc0043b0010dc004330010bc0042b00109c0042300107c00c1e0010768bb4fa10d2e7db4798ed0e5e24f95a92e502478d890e2ca3f8808ee0ea377e08cdef94f00152de614700150ddc93f0014edcc9370014cdc112f0014adae12700148c00c4f6a612d8404a00311d6a04659a10c00c3f5120f93e03b0030dd3483339e0c800c2f3120b8bb82b00309ca90230f40880041f00306c2281a00305c0081600104c0001f 14 16383 6 63 10 1023 22 4194303
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xec7b0e8737cc303b8ae0b0ac0ac6b0a86378c203801d374185589514c8e5380d1340c10a82004401 0x80983e0c3f471f23478a07a4e01a680438f01a745201a88a12006961c4801ab9b9504c90240835499a2444498664a01a480428c8123a50302700d3440985c4a01a49523006a658501c260792020905209050214a34100854d101a5819200214500926251213c02a681514188c0c45941f360ca305c7022020d01059a068c834 10 1023 4 15 10 1023 17 131071
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01e002f837c0bc0de02b11541a80d402a014c1a40c82a3831818c046022830c28604205f86f8168507b43801030410200004000 0x2fb44030b24020ba4a2d93c031180c45b80faa832b40ba70220105ac815030d25820034f00c3cae8f6b235aa12aa046030f80c3da60ba40220105a9015030925820034a250340a0525124968d24844080500c2ca08ea7a369c12a6846980fa4032030b80c2d0105a3815f0d3fbb4bead1f8343dc93f6a4bd691f3243c88ff123bc08def2330153c054b0151c0543014fc053b014dc0533014bc052b0149c05230313c0c4bb01280c47031180c43030fc0c3e030ec0c37030ce8832030bc0c2e030ac0c270308e30220105c0416030562148035110930034f0d930035720950 13 8191 6 63 10 1023 18 262143
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e30b1814d0497a4011048024001e08f007803c01e00c0c6002c11408a0048224012009004801830c004862400c1860008a001 0x28103f1240203045a3a452364494a439464313e4113200d2e005220044a3f8460043a3e8363e02e004222381e0041da7b4fa634ba4347a1343a024f9fa4b9ea479ca439ba3f9b23b9a23a992379523693a339214f0054b90147005438e13f0053b8a937005338a12f0052b89927005238904f8784b8204a8184776846738437283f6c03e6a03b68837628334703200c2f00c2e00c2d0041f4681b2301a460173d816004133c84800c4400c3c2a83000c5c3b0503a23839a3400538391343883800c343784800c4400c2c2702000c5c360503524c34a4400528341243382800c242b8403283800c34280303182800c242fa3000c4c308402b0302782025820 13 8191 6 63 10 1023 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81a8731660c8390310e01bc351690d01a0140280465426708d09a02c4580b0122202308600a108610010801 0x2791a4d83c990693649264920292405249388d268264c044970792c0b01492029249425b264aa48934892590249888f70d1d60a36bf46b788d2e826da84ab308d62116ac225503ea807b4e0ba8c16cf81d480353a05a540ac781447248030f11c0c429207e0491090006a000d28840680a052109242a348308808052049240140 11 2047 5 31 10 1023 19 524287
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b72b2a0e6294650906138420178995605715c1705c1254450134cc1288a024463108400c403 0x5d83db9075680dac81ad6034be05d7a0b6880ea581a9e02d38056400a528349b029768d2e0224d014a50696e05294925b924b946970112d80a5a124a103932052c91a5483ca405940072600a52924a5249604b6bc9557126ad24b58490069452924a6469521125c0a00d3ca50680a052949253234a40892c052841a02814a1249448d2802202014 10 1023 4 15 10 1023 19 524287
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009008c28c08c08c06736226015a35435215204854804233c33c03c03a13433403403212c31c81440c40c0063060003 0x1a794c4b391a571b46e2495c291b551f5423de0275be4e7709b6f131dd254034a406946e12601a43b60f7681ac302dd904a030f2980e00e34a646970110100a6bb44d6079aa072981000e48d3489a48e2a82667030cc089a00f3201253234cb0898e052949266234a9079960d0149264234970798e0d33da25414cce2899a173282a6483c008598c092991a580440186928052991a578440184926052b8226103c920295a113001e48814 12 4095 5 31 10 1023 19 524287
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa47482714e09c1382514a094118a20c02801002003e1782740e01c0380700e01061c21903006008210010801 0x5c2447a9347f8245c3407a1247d1347c814529347b01452a307a9407a13478124779408034e7434d712497f2417ea3d7e23500d4900d417d9397c1317b92a799267904d438457883d770357604c758447503c0042c748247401c682347324800e3869a345404000d286112460134 11 2047 5 31 10 1023 20 1048575
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8720b1aa2a8282a027190df570db1685915c952505314c1304852044501388e0128310c02104401 0xc248fa448f2388ea346d84c4303c240308c8203f0148c034028148c1248ca348b844020148da348d04c8b0406d03c3e81400c2c004203e01400c3c860448103488a3480844801548803c858245c820859288493c8103483a34808448723a86a3686046800458503e5a8328402e8302d2701a8281680048811248082c7b024 10 1023 4 15 10 1023 20 1048575
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0aa1aa0a81a619879619038848806af6a06246016005c25825615415213112e12c12252202201c31c0182104027001 0x9f05c7d0447c8449e24c9da44005289d1247c0547402800c2400e3069a34620409c03496b446f84c6a82800c2469a3696a358704a7b8467003e7303d690356183200c2d6182a9a82600c2500c242801a4581696a3894a309984c5f8305c8205283498014978407a034530285312800e3498a4a9724696a3e9423d8f92d8d9258684a798469603e9583d6e02e6b82960822678215e0202781a450165302000c2494b449423c6f04c00c2c6a8207885493048928447803440814912347784400c244001491a5c90a50005402705843854770443f81425820 12 4095 5 31 10 1023 20 1048575
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0ce027012c39214902481201900470610b0413b21d00e80683320990098c4c02408f0c50a2801400a005002800830400182003 0xaf81c00c4cae840ae030ac044ab024ac234ab234ad344ac85cab8540042caa82400414bb34abab4600d5eba15a00d56b995200d4eb894a00d46b714200d3e00d3d00d3ca993a00d3600d350052e00d2a00d2600522b605eb585ab4056b1852b004eaf04aad846aa04200c3e00c3d0042e00c2a00c260042200c1ea981d7e854a8848a804400c2498a44a7238a6a347204c7103c5a8309812497a345c044a501497234a585ca48507e0447183ca3a38a323400538a2934a2038a1834a08447d85400c2c74020 13 8191 6 63 10 1023 20 1048575
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61b41aa5a81a42a218ea55d5024844043a33622e42c12c01e71e01a21a01a0181123120120120120085080080004000 0x5302000e34bf24400e34be84000c3c6a830ae81c00c4caf840b081c9423a69a367404a860465503e6a83200c2e00c2d00c1a00c16c434ac3b46c315a00d5600d4ec214200d3e00d3d00d35a993200d2a00d26c185ec105ac0056bf852be04ebd84abd046bc84200c3600c350042e00c2a00c260042200c1ea981dbc01c00d3c00c3400d4cb9138b8130ad0308813cb4854b6814740107513c74018b501400d3c53018b93446b13c6a818b081453010b83446493cb7934b104cae044ae8146a810b684800c448082c00c54b5050b4848b384cb30440042cb2824b201c00e38b104000c3cb0838 12 4095 5 31 10 1023 20 1048575
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0f603a83c05e007003783b42da06c07601ac1cc2e603301941ca064071837858cc16c0a044041a18b083881420808400086001 0xcfa34cea34d0b44d0128cf12400428ce024cb930cb124ca014cb134ca134cba448493cca93400418c981453120529240292453234c704cc68440041cc6014d223fd1a3bd1237cda33cd13fcc93bcc137c9133c892fc812bc7927c592300c3f0043b00c370043300c2f0042b00c270042300c1f0041b00c1700413e6b4fe634be5347e2b43e224fe1a4be1247dda43dd23fdca3bdc237db23300d4f00d4b00d4a00d47d894600d4300d3fd293e00d3dc513c00d3b00d3700d3500d3300d3200d2fbc12e00d2d00c4f0044b00c470044300c3f0043b00c370043300c2f0042b00c270042300c1f00c1d0041b00c1700c150041300d349401cc293000c4cbf03c6981cc095474018b201400d3c53018c2b44be94c6a818af814b204800c44b501c7405800c54c0848b681c 13 8191 6 63 10 1023 20 1048575
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619418e37c97827046846615e45c15c05c05a142c4204204204013653603603222e22e02e0074060060041002000000 0xdf93cca12cdea44d9944c993ce0b54d9254c924ce014cdf14400d2c8412400418de014c894c99934d3a4c9423c00d2c53924dba309c14cc793c6992c53128dbb44d324c6a92800d2085928d981400f4e00f4dd5a49daa417414984141da139d913100c4d00c4500c3d00c35d5234d4b4400e34cf12400428d6824cf924d502400e40d4a30d834ed7b4ad7346d6342d5a4ad424600e3e00e3dc893dd3939c7935d3131539296a92100c3d0043900c350043100c2d00c25d0a30cf924ce824 12 4095 5 31 10 1023 20 1048575
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d03585a81d016803383903c806307103880c20df0a7a082f3e09c0cc866012a19500a025002608c1c5041840618108002000 0xe40774a00034f1d906802814764923b48d1d808802014758923aa90005020e9134010103c08f5df46aef14a770a30034f800a64ed92e75c91001129d408ce983e002190010a9d104c2901e0020ecced3e6669732347981a1cba93e5a4972b24794121c9e8fe4e47b2623b9291bc848d63f4671e14f002a5c7051c00a871b93f0029dc6c4dc00a671912f00295c5649c00a471504f89c25c3c12a1d08f03846804218030fc0187c00c3d7fc17be60b9f1056f702778c1191c0880083ef101b1440d3c205dd002c004130071c003521ce288d813c6bca63564f001a6000e4072cae003541ae278cf13c6b41e3928e1c8468d614c0069c38e4d000870e30344f8a23344f1b44a8cca4c3a094003481c1480a095c6609e32e8f1bd0288493c 13 8191 6 63 10 1023 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03d0f81f01d87b0722e41c83904d390508e00c006cad8181aa3540a8140a23440804d18a80c410420002 0x611246013400d3c00d3c5312cff24afea46fe23efda3dfba35fd232fc94afc14600d3ec813d00d3cfb93500d326a92e5192dfb02dfa825ed81dfa01500c3c5301cf9344be84c6a81c5302000f4cf8344f7a4c5383cf5820f4844f683cf302453234f4044f281452924f4a345202cf402402924f32344b02cf2824f63445193cf5934f505cf3854b104c0042cf20242912400c4c29018ed120e9024 11 2047 5 31 10 1023 20 1048575
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb55606c0561a83502a0540a0538641c80885102204027c2e89d03a0740e05b09702c0580b01602c029840804 0x44c8f62546b1204686822c460fa2107b1002e2d4110aa06a1f02d0d048870924360f2182490b8248409241e8d0b82890a8142e1a041c490a5269080142951841e5020e2690512482520434d3a0269a00e4900720c328e616462fc949850a0c264f61226b0892d83492c18135dc08b0583d8201ac0c13205079020340021640609202038f6a34801a6003931f048851830 11 2047 5 31 10 1023 21 2097151
def cc_28_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd86c33798c55b26f1b88c2603006b30980b2582a5266d30964943a188a450210c8280200 0x20b0a91f0488f4224140d1d60291d234824220030d1d50291db5c8e5a8001500550b0ee054820223a8050018780043074c0a0031304b04000c348d5a246893233488fb03c76c160900822f040e90148b81a00a0522e24917a348b422008052314891803c8b0183ea0b1d1029120448701a4528d21b0890d1548a0262120d0b9040859288701a4448d21b0888493c 9 511 3 7 10 1023 21 2097151
def cc_28_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a23a01a009469409218c38258208208208208207666e450f4e14834804043e13e03a23623413213010f10c10a1005 0x84c2a4be1225e08800c34925a24b89325b488ff03c7e41616a0824824923a342e0224b0052464692c85c95c28424111fd0592aa4c951220014a253249290289441248a910d507000c347f01648a8d9f046b1304a844230030f4c4074c88360061a8030d1fb05d0002d7bc1298808857034f0016006903e0910c3061268249151e4828c24b098608202e41014a0d248029238408381a14c0a0a625000e349252548c91a4547d2023d8d496c6249625095068469101f4860f5f705cf90292fc113d8084bc0402b01a77c0b14c0800186920b44901263f40f0018586a820 12 4095 5 31 10 1023 21 2097151
def cc_28_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf216f2a93b402982481228714086143021810817e1bf01f80fc07e03a15b08cc36408e907003411418a00482240100870400e000 0x30f1610612023d7c11ac0412a2408c00c3e0061e94e0b8d504400c1a0060b510d368768b4315a006ab00353801a9a00d459a8a10034f97126400d2a0069350a17a840b541056a04290031180188b3f83e5ec1d4fc0d95e0640042e006150030980084400c1e9a80ecfa07001a9800c44006a630a4e170260ad0308a0a64e61527702901010818a6404062740293b848006224360f0018a93a0509cc244e20f2700680042c9bc124dc07001c9864830006162be0a001878ae8305bc100010527b69b3d345006af4f256801aad3c152006a700353401a993514a006a300351401a7cc213a0069b2dc4c800a5c00d2a0069300148a760bd3a85a9c82b4da1480189c00c4d9b01f2f20ea6b06caa032002170030a80184c004220060f4d4076680890c8540061e4040c2650b90c04485c224c68e262468005389849a42c1520207000c34 13 8191 6 63 10 1023 21 2097151
def cc_28_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07607b01d41e02f003801bc1da16d03681b01d806b0730b941ca064071837858cc16c0a044041a18b085022800e18604282005 0x53c8d29c4694fb4442c9453a490008514d824a5898528492920294a134a489a52c91295279499340020c522050a6240529240149214c8d28e099468440020e518052a247f50a3ba811bd348ce9927f4c13ba5c9bd204ccdd25e9a92ba3c93d1648c0187e0043b0061b8010cc0185e0042b0061380108c0183e0041b0060b80104ecc69f65b4bb29a3d86d0c01c9e00e4b0072500391ebe48c00e430071fcfa8f801c7b5e14faeca5d7251eb42875993fac89dd624deaf26600d2f006958034aaa3253451280069380349801a4600d210062780112c0188e004430061f8010ec0186e00433006178030b40085600c270061280108c0183e0041b0060b80104c01a892001c5c89800313280078f801ca0caa4040626e02937048006224e8072020b000c54a0c244ee070a604140344007221ac0c0018586a820 13 8191 6 63 10 1023 21 2097151
def cc_28_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x88c8618037a37817237207017006e16075845424c44a14244204204204013653603603603603222e2074060060041002 0x7a7003d360249311a41b091cd808c6a72935f941006268031140187a00c35006a4003922bd48957128ab51c54e4e001a6000d30ae92e003942ac25149928aac945548e2b82995b9440069e56c4d0008315a814901a60038f0aa469549384d51c4964d24d498f823cac09851e4a0a625158244aa11c1aa4e001a6153134a95225264d001a4800418aac0a528492a602800d40a949855c93aad49556246aa9215528f93547547a36aa11954e52aa428c5513e354990034b801a5a00c2d002148030940084200c1d0060ad3e8c29e2494e024 12 4095 5 31 10 1023 21 2097151
def cc_28_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8716142830a0c08205fc37f01f817c09dc54ab51c345090834008fc1372071b1a08584130c44210044000f043810b0c08902000800104001 0x6d62e1350b80942df150b74482dc140b5c4d0a5134b6c052db124b708d0b8144b68050a52302e0d02d7124b748d001958b64542d814cb5851001b4f006d3ace34d00693c01a4b00692401a4700690f06241c108ff0223bc008def823300653c0194b0065240194700650ef6141bd04fef213bbc04dee8133b944bee212bb7849ed512300613c0184d00212c01847006114008430060fc0083b0060dc008330060bc0082b00609c0082300607c0081b00605c008138181000183c8080c00184c9d0100ea0300060b0e80200060f16a030002050018460061162303e8080c90802e3a00880181a0060580195db3c568019560065540194e9e05080193e5cc4c80192a0064980185e006176d304ea0412ad20469b410ad103e5fc0ead003658c0c80082e0060a8018260020880181eb3c076ce01c994912a2128b08d52022380068c2a1138b24d026825ca804a29f138b140910b128b1c4a29c028b14d12c1244a6c0a2c9454b00d5001a3c88c8d29a138b204a2c61240020a2c4024b040910913c 14 16383 6 63 11 2047 22 4194303
def cc_28_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc330cc321c8311adaa1739c06c5b060d805112248120481114410129891240631445008c2004401 0x2fc234be88d2ff344bf8972fd128bec49000828be409001928bcc92af1246b908eadf2363a05290c146bdc4fad91320064b80192d0020a40082100607401815bd4d72f3250006560e81500071710c450bc4502ef130bb0492ea014bb04d2ea134bbc912ee15cbb44f2eb134002062e90140068d2e7350b9897001a54006492e4250b8c57001954b70482dc120 10 1023 4 15 11 2047 22 4194303
def cc_28_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b03581ac0d60690b3859c0b46d80ab83542a615206901441a205102803400a004628cda6011470a004822400c18600108002 0x10913c41c4b10913c42c4b31e24ac749180194a00651b1c13ec6c4f71a13cc644d7181323a04b90612dc3007717015604150e801c4200f10613c5a41505912400615059018c404a30d13c00252801946c3c4fb0e132c304bb0b12200212b0a0461640780081dd48d3f5134bd40d1f4c343d2c93f4a24bd2491f45243d088ff3f23bcf08df3a233ce453c0094bce051c00943cdc4fc0093bcd04dc00933ccc4bc0092bcc049c0092300611c018460061172d03fc940fb2403bc8c0df220338780cb1f02fc580bb1502bc5009f130234100880081fc4806c5801ac4405f0901600204c0193cc0cd2b0134680892a242460068f801a3db9c4f6e0135c1c4a6d91210020e4008310060b401825c14d73033500069620225000717224450c04902ff230bf0492fa024 13 8191 6 63 11 2047 22 4194303
def cc_28_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8320b56c1a4e819122288220809e2781e0709c06c5836018060180601625809d1c861108400c403 0x33b4619f04ccf42044a0c10d0405c820ceda26300b0b504000c44002a0001160018a985014c3c1e0aa0c3360999a840c301609c08332079988308881065e8e32e4691084042c9e4444b32c69595b460072500391a0247d10a3dca8956524a72825193926c6090e1e0b72604b418548080e446132212993985441c106429332048883030 10 1023 4 15 10 1023 21 2097151
def cc_28_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8205e0a529948051053054a09280490510542088221f04703190c640190064014144c1100c3430d003400d0020508001c1040c1000304003 0x34a361475b0236cc4256be11b5e07d16032006170010880083400416e01af6fed6b7b6adbbb52dd5a76e6d2b6f68db7342db52d6d895b6b495b4a460031f0018f400ab5b2156d8c9f0014f76325c0052900291001487300b400c56006274561080187c00c3d0061e0030e40186bb103200618eba0c00185c898220020d00105a29041ada38d691a4501000187937038006264ee10111041aba4cd59222200c001858b20280061e2da0c001abc00d5d006ab00355401aa967952006a750c52801a8d3c9420069f30c4e801a6cba132002970034a801a4c005220062b0031575909d4204ad60234ea10b5507cc103ad501b2d60c80085c00c2a006130010880183d6781dbf82265813001879010300062e4041432b079a7a38d391a0014e34d26982834bb82263c0f001858740200062e1d01431d059a424cd1d220014a3462497a8244251844c10344071a183442c9021c0c341051a0024 14 16383 6 63 10 1023 21 2097151
def cc_28_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8542a134984a650f778389c0d268341a0b44a24104793893490481d0c43611048200200 0xdf8d737d3500061737c050d9c5137a24cde491000a34d9855368124de00a001824dd80e001834dd00a001824dc91637145000613370040da8d1000a340060b22c02000294365144d840c22f0200029036a23000250231030d800836713400249000940da094366240d945100093c0060f22f020 9 511 3 7 11 2047 22 4194303
def cc_28_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807b07d81e81e054a9a4832408e1440e2010437e13f01e84f407a03d01c0ae006823401904c805e1ae05586a030920400104002 0x4640800193ce788f79d235cd412b9c0460060f800832e6c0b91602200206800816edd17bb645aec915bae452eb4d6bac356002d3800b4dea893788249dbc917a9241ea08f7a623500256ba1156e805380094de804f8009390024c800931cd0168018560061380184d006130018490061179f0420061079a0400060fa360320060b915022002068008160028d000a341400c3852308d40c04f020002923940480061100182c1380800185ce441438f24ce3891368124e340a0018240028e234040e2c0e001834e240a001824006133870408cc0c04b020e14d100182c1200800183c0060b07c014e60d6b97356e58d2b95346e4c97b9225ae4095b8c252e2893b8824ae1891b842420028f800a3d0024e800939d8c4d800931d8c49800925ccc1680185600613a320420060f9140320060b80182d0060b001829006097830220060844602000206800816e04120018440060b331020 13 8191 6 63 11 2047 22 4194303
def cc_28_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05112881383961a79138094246123011808c03e21f00f027802e39700a845402610f1070234110288004001820a0820c082001 0xa4c4780c3be0280060900184cef01011d0200061300183c74c053cb45af2915bc835ef1cd6bc5356f04d4800b4e002d37c024defc9177523def48e7bb235e108c40094a002527a0146002507a01360024d73705a0061580184e8dc1080183e0060f40183c0060e401835ee80c8018311440c00182e4700880081a00205bb80480061100183ccd40c3b525ced09400185cecc143a4144002d13b1238ec08d3a3154e944d3af0380060d000b50e88513ab0380060d3a73440029100182c4580839e04046408000b40e9c8c000940e740c11b0200028d3a4124002903a5350e8cd03a22440029300184c 13 8191 6 63 11 2047 22 4194303
def cc_28_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05c0ee016c1b60541e983403a004d0e681301980451e2030437e13b1095244122011007063021800a085002801400514184003 0x3de0480061123b0308e80c000b54f708e3db234e944d239040f680e00183400250000c50002543a2134f581200184448c08122020002953d424cf4c913681244840c3d20280060900094000314000950d9449000b5c002d300094000615001844c2805000c5e003177dd35df1cd67b2355f64d47d834df5cd17d525de489677b255f44947d024df3c917ce15e002577ce14e00252400942002504009400024eba11360024ab64126006177cd05a006164580580061580185500615001851ce0128018460060fa380320060b92002200206800816002d1000b48f24120018440060f055030006173c6050f108e3c3234e944d3c20380060d000b4415c103852301580c11f020 13 8191 6 63 11 2047 22 4194303
def cc_28_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xf417613b01d02e026f07685b40d41ea033879c0c81dc21dc2e81740370db80d42680b401886c405e12e05700b415a02c05210024 0x7fe468010052001a200182c7fc0400a0051fe09e0a612c7f66886985315409e0d512c14c038fe4d106a80e3f50447ee078fcc051fa91a0b013c15e258fcc8d04a09e09312c7ec6883109306191e3f40541bc0987e80f000c163f201480869b004d2a0d9a341934582668904497a0792d40b25680c4a501493a02126c0323e80247ae104b400494bfd125001242ce81696a82b2af04e47e0846d80f8938193fa02e00305a0060b1fc0148018257e20445500844701005e01a04e02c003150005ae00183c47c060006171f6028000c540014b80060b09301000185c7ce0a0006111f20943e213c001094006119f181f23e0327c205c4980880040d0008160018bc003175f79aebee35576e69afb4d25f59a2bc13417d44bafa4955c0126be82497cc48ae30904004ad00095979c2ac002545e70a30009456720b400615800c26be504a003092f8012000c2300184500308800610400c1f23c03200305c4900880040d000816 13 8191 6 63 11 2047 23 8388607
def cc_28_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2442be100f847c03a11d00e417203805b829914c0230d1027c33a11c04d045842c01600b005802030d0c5061c30c0830c084001 0x33d04a84008c0060f800c1900182e00304418406a0f80b43e45e87a8b50e915a1ba2943635a8606ad094d3a019a6c2f25a8524ad09c93a02926c2723e84a47306c8ca0c918c1323084829a002525b78a280094177e27ae984d5ca896b691256780b4b7815a1182700184d0030985ec12400c22c220428420830781015881f2870394940649e80c5210181b802e30e0524c8088ba81092a0200c00340ac05a0e1262b003c4820603040820d1261b703c2520602fc0820c0140a612814c04104092a0712341723e82c47ae144b600092b3b04a5ba08d0540fa0a0193fb02e7f2052fd8088ad0108bc0200be0340a80596c02a4120480030882e4082081a200182c16a0410341016b81a0a503481a4682e01120711a00185c8180a0b581120512640923c001251020492038140018244800805840e000c1a4023440014883100809401815f028003048298082011a2000a34186040ffc0801480a005014 13 8191 6 63 11 2047 23 8388607
def cc_28_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8b82e0380d1322c82a89ce709c261946417d5c3701c06c5a1645454c4f4384a4208440100000000 0x87e09000611000c1e33d0308782b800254000c2e43b0508686890b451219a2a4353448584a90b88d00049c4391348700700060d2081182250302620410d04d09781012f02086a6a10ccd021912843105025c0410408c12481810d02085a24891c0812381042e3508586810ac9421502824602014c0400029320111e2450308500502980800052640223c25a0610980a000c260610402ba6987c08e06989c415120828460006130f80180d3020 10 1023 4 15 11 2047 23 8388607
def cc_28_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x86021808601f0a7a094e7510944050054004e093024c0124349011c2450914045010053b14e033608cc33300cc03300cc029289c2009c000 0x22a91d4282366880951741185501f0d503200305c0060883280d45c0163226805848f235a2d4694568ce6bd194d6a321ab46135289269d010d362a12545324984e48d0109061391b44a23578029aea0515ba89e8009398c026a0024c5a102d2e505656609ca201252782127b04149c0800060f62f81d45e0398b60711680d800c1a8018342f20626e80b89b81106401a05e02d0248d0870104570508384691540e20d12244502881249114812000c22450028003048d0416000c2a43524400125113449226014001824804460006130ae8201f00301a6041008d1000c160d50200c6050006092131220c30300030491148f61311ab4104a88808c0060f800c190a702e1aa04418c06a2180b1352302be259160d6a2b1ab45434e8a669b094d16009a145125e89e4b513895a2592944a24684a48b1248fa0091eb9613d6d626ae204b400494c48125001242cfc1697102b2b204e4980846e40f8c401c9360322ec0624d00c000c16c4702a88c0531080a2208130018250030485780843100d02d016 14 16383 6 63 11 2047 23 8388607
def cc_28_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0dd02e036c19e64f027813c09e04a1650124192041220810408203c14a5048224011048803831c00c085042801400514184003 0x37a0b0060348f848240a4d90092a3fa468fc915a304a5d21195a83e4a60c8de02e27408a3e81a8f605a3ca4c8f09123b9288ec49000c242164a000c4a00311a3983e4a40c88402e1d00883381a8e405a3814c8de510b212c00306237014934d7644b5a93cd5a4e35593697a4d25d93293a4c24d92893225a4a92491a48a45918912032429168fa44a3d7184b64312a0014a40052890649a411258f44900052168a16974056568139280423760f89c8320030b63a82a8e80a6388288da09800c25003090b18210cc06818816814d11130308d4142053488d012000c448cc0e000c3468816000c5485c8d0005388c64d2310380030d0328380030d21423418810000c34 13 8191 6 63 10 1023 22 4194303
def cc_28_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c918219c127e4ed1b2b606a2d416c2d05288d910a11402800b514228044c8811018a3006005702804008001 0x93e972482348fe4917784493a9723f1243820f0b6848003110006549024915c04c4aa10000c3c4a40c21aa449104a2429248f20a23802492e4a1a404a5da11a4b03e92a0c8e002e2780883501a06a05800c4c9261015b83c4a80c20524c9148f2439289084923c0288de091760345284d24792891492a4824668e1297584691c0fa4683237c0b89d8220d20681a0160030b074020914910006349004924424c90e911b41248ee0a000c249025724294c9085124013c0014b23b0188dc050338280030903401806405175034 11 2047 4 15 10 1023 22 4194303
def cc_28_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f227817c89ec17a05e027801d047401c436b19ac06909a406511901610cf643d00ec23710d813504cc23204c413100c01300098a0098000 0x612800c234c003e4be0640060b800c1106f01a97e02c5b4d325a22f49a45d87c69b318d26621a2c613419764b52e89665492b49a25195248d2e4915f50aebd015570029a002526618a28009416960b4bd015800c26cc204a9820932f81225e8230018450030885fc1055e01f25d03238805c5000883700d03901693e48927495000c2e16a0508124709701025c01c0018340030992d81012d81840a24c86a4880024a1b40921640280030480060b2598101b4154962298bcc4f0740960e801c1f60a8c780f000c164bb35e9746bb2a0d56449a945834a85e68d2e495a5412acb724e89e4952d491a079214b423e91247ae604f5b689ab9212d0012532c849400490b4a05a5e40acaec1392d0211c303e27e0652c00b800c1680182c95e0520060965701116b0212080401b40681c00b4ac0480030890ac9121711a00183c4ae060002d700052e00185c0d80a05a917000c2e0019288ae4750a88d87402510c04694607c95c0c800c170018220d803528805a5422f48b45d9566bb194d661d1aacaa3519524bd26c976549274a824993c4852709062b11d42923694e2ba002565bd8aa8009517d229af3c515cb896b6c12594c0bc00617400c2e1820590030ab29414a52028ca1050692094bc01195c81f25603238405c4f40883580d036016 14 16383 6 63 11 2047 23 8388607
def cc_28_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xae3d3129814c0a40d1068814019e0c3321810c08604301f0af807a0bd01a90d406a0350180a2280c106002040820208100002000 0x26e12e4db24c0014793804a26f8924d10289920481c40e000c1a072018078028be80d16281e0191349ae461370d366d9a54da3469b268ad341297c8232c403e4c20653600aa6b0131c601e28a0253508e26991a4d21389a22680060d08489e00184a00308c88c0f9010194ce02e2880441c406a6680b26e23c99625132849000c144c90249ea8bb3cd16a7ca2b4f74559ec6bd3d4d767a1a74f334d8c247b3c88ea7891cced2389d846d3a88d67211a40623178227b3844e80049c8009389bc26d3744d66a89a0009316980b4be01596182726004200307b3400ea6781cccc03899006c0060d400c1a26d03138a05c5080883800d03b01600307897c0c000c2e4c50500de09000611000c22001928 13 8191 6 63 11 2047 23 8388607
def cc_28_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee03214fa67c03a11d00dc36a13309884b83522a5112809014801c20b0c58024212008824011e08f002941400a00014000000 0x64f23511ec3123540409489011800c1f0018329fc05c5240883b00d4fd016a0c8bd3d1176839af4f635da0e69d418d267c9a14f7341a084bb13c9661d12ad032518d247b0c08d6810ae8009597642aa002545f70a6bd714579427aeb04d68082f00185d0030b8a1016400c2ad000529fe0a33f0141a802530004659407c9900c8e50171480220ea03410005a7d1ae4e82349b4268bfc1127c1ae4d91345920989dc12000c22000b549b82680060f101018000b449d246936c4d21711a4e31389c02693500e26581a1c903c28e0600060b0a20104f013c69e094bf41196401f2630329de05d3b80883a00d03f0169d24990248f2710944df1249a605132809000c1e4eb0303900585180817e01a19f2349ce2793a4d2a741a334e04a5f608cb180f9310194e602e9ca0441cc0681f00b4e32389c4468e944d26901c001834 13 8191 6 63 11 2047 23 8388607
def cc_28_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xf017707b81d81ec06e236832e2940c9063850468203d11e80e837403809c00d04660b00c6482c11408a004041040410104002000 0x3c8240018440030880064f000c2500184600307c0060ca8d8171510220f20354680593b9a651345e9ea8bb458d6a8a9acd073569ea6a341cd1a8a1a2c3e24da4249347c91625920bef15d7b02aaedc534004a4d1e145001282d481698202b00184da3a0954701268c82451804600308a00611140820acc03e4ce0647340b8a781107801a08602d3e8d127c1aa00185c4e80a10248e21711a00093874a2689b80e000c1a40a24c29c0614480a000c1200183ca2006053408000c1e50e0305844a8c0c9310111e50c1284040388641519602600183ca2c8bd4551768322acf3452a286ad418d56899a74f334d8d649b0d89163291ed11239a1e46b03c8c5e58a6bad14578e27a0024e68689a8009316a20b4c0815965827266042a1607c0060f400c1e50a03900306b4240c93a818a1e03039805c5300883b80d0420160016b8002d728282c0018548646890d491000c161490200030b81d81413a22e00185c 13 8191 6 63 11 2047 23 8388607
def cc_28_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82 0x3585448000e652040 4 15 2 3 7 127 19 524287
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_41 (Nat.sub p 1312)) (cc_28_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_28_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_28_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_28_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_28_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_28_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_28_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_28_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_28_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_28_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_28_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_28_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_28_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_28_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_28_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_28_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_28_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_28_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_28_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_28_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_28_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_28_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_28_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_28_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_28_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xa3092690040a309168c145a3012a8c049a340ba8d016a301228c046002d3e84c5ea1317684b56a12d3a89028a128e688030a128d687030a124d686128a120fa84839a120c800b4b9f8d3a7e349a0a1627e25d9f89467e15d9f817a7e0529f81467e82e9fa05a7e050002d1e7d35c99115a7c35c9911566435e990d766434e990d366423a9908e67813c9dc0ba770229908e2642369d60c2642359cad2a72b469ce4f27282e9ca08a642349c48e2712349904ea6f9289be492641369904d66b34d9acd2a6b3469acd166b02a9ae8c26b0269904d268a389a28d2689389a24d26403a9900e66682e99a05a640389924a26492499209264036002d0e5eb4998a1425eb4597a5165e84a97a1265f83e97e05a5e84897a11800a4f95cd7a5735d95c95a5c03895c93a5b04095c91a5723e966082571259625325702e95c0a65702200292e56048942d7650b5194293a50a499425765085e94214a508519440fa5101694214000a4793e97236b5693a97236b558da97a36a5d8da93a36a4d92e4a24a83e92a0ca36a4c92610236a468da91646a4691e4a24683e91a0ca36a448da8fa452448da8f643a4c90e9123692a908532421448da49a369258f69363da4a8f691a3da458f606a3e1208f605a369248ec9323b2448ec4a23b1248da0aa368298e40fa390168da0a23714c8dc512370148da09800a438b516a350508b515a340488b4d7a330388b4d6a2d3568c44d2310388b4d4a2d1358b40ea2d0398b811a2e0168b40e22d0360028fe20b5a8ae14220b568aa0e220b4e882d362904888297a2802888296a20a568984922602888294a20a468828fa209258820aa208298868f62184688605a2082888209800a3b87e1220f45e83d16a1d95c8761420f4568704d21c03883d14a0f35a862d421a134862d0218a508621420f35683c96a1535085a492153408549421505083c95a1402883c8fa1302883c8e60f14d83c13a0f04283c1060f84683e05a0f0400028de0e24c7e2d1a0d24c7e2d160c0288288fa0a23d8280fa0a0327e2d12090487e297a083447e296a0623481a8d2060507e295a03a4c80e8f20392480e0a1f8a527e2939f8a4d7e28fa013447e28f5ff3447fe8d1ff0207e2495fe13c7f6d11f882e7f2d11f88297ee0f1f93447ea8d1f90547e68d1f90147e208800a337c0d75f03557c0d25f60507c0d15f025d7c0955f02497ce141f02457c0129f21287c20f9f113c7c20b9f004800253def04879ad75ed2387b48d1ed03879ad45e6b4d79ad15eb04879a975e924c7a4911e902879a945e6a4d79a915e694e79a16800947775169dd456792121dd35e774d69e3050774d59e12387848d1e1038774d49dd24d774915df0287748e5de0407748d5dd0320024fddc048735179cd45a766971d9a50766141cd45675e8e1d7a3475e0e1cd452734d69cd3567560e1cd24d734905cd23d74e8c1cd235744d41d2124744d01d1244734559cd13e734109cda3d7368d5cd8467360b9cd0400024ddc1b5a706d59c1b4a706d19ca048706979c1a5a722141c1a5671a931c6a4471a0a1c1a527160e1c1a4e7120a1c1a4a70e101c1a4670ad11c1a427060880092f702121aeb5e6bad69be35c6f8d41be0506bad59bc24c6f0911bc0286bad49bb0386bad39ba0286bad29b84586e1141b80406bad19aeb426ba969aea566ba929b52306ba919b2a506ce4d1b2a406ca511ae9566ba4b9ae8326bc8e9af2366bc119af03e6ba0c0009276b48e1ad2346a8139aa0466ac931ab2446a80f9aa03600212d84b4f612d2d84b4769a8e1a6a3469a4d184b4361293d84a4b61291da324c68c911a312461290da18386860d184a3f6800a1a00246128ed9e84c67a10184a37676d1184a3361253d849476124fd9a84c66a101849376124bd9883c6620c18492765c8e1972346120fd9334a64cd199312a64c4a59312864c499930256120f98483b6120dd84833640931902446120bd8ba4a62e9198b93e62e4f58b93c62e4d58b93262e0558482e6120ad8482761208d8481b61205d881286144f98513261a4f18512e614489850466120580084a60e4a56aa4160ad716aa3f606d416aa3b6029016aa375f2d117ca5c5f24a17e2345f24917d2345f20916aa335ee4f96a9415ead716a93f5e69416a93b5e25016a9375d29117495c5d24f1761345d24d1751345d20516a9335ccd417325c5aa4bd71a505c65716a92b5bed416fa505be5416a9275ac8d16d2345b64916d0145ac5416b14c5ae4916b1445aa48c0084659c1396704659c0f96703659c0756701c00210d4534f514d2d453475891516212858e4a16212458ad1162024514d0d5fa395820915fa3157e5054524657a9114514f51452d5d25c51451d5a94c56a5115a93456a051451435144fd4513b5144dd582445144cd5224e54892952246556051522425488f9522325485295301454a4c1521465144a545a3f5168ed45a37536d114f2345364914e23453609145a335164fd4593b5164dd48a445224f14a1345224d1491345220514593351649d4604c5181114601451648d451280020f93eb4d4fad153e95a4fa1793e85a5061213e8564fa149403444fa0f93e8364fa0700083b4d4d35353454d4569351524ee1213505e4d4169398504e6121350564dc0f1370344dc0913701c4d41493503e4d40d93501d0020cd340443a0d3ce834b4ca170e83474c28e130a344c24d0e83434bc1212f0443a093d2da4c4b6910e824b4ae1712c0144ae140e82474a293128a444a2491288284a2090e82433a08fce823d49a090e823b496130e82374869292401448e10121a464868f92183e4860f4e8235480d112024c3a08cd1e84847a110e814f472d711d234472d40e81473a04fce8137466d1119a4c466910e812f4589111603c45a8d11712445a111160303a049ce804f4528d11404c3a012d0fa3d43e8d50f84643e0f91123443e0f50f82e43e058e804a3a011d0e1244360f10434e4108e50b92442e0910423142a051041414104f5041354104b50801441c501071344104950404d4100f505124412901040353a01190104c4040f1010344040910101c3a010d0034c3a00bcfa24a3e8918fa23e3e88f4fa2323e8528fa1463e84d4fa02d3e8094fa0153a00b8f93443a00acf7b443de930e80273da0f0f23443c84d0f205c3d08d0f40243c8150f2a343ca090f20243a008ce801b3a005ce8a3d3a28d4e894a3ba500e89463a24b8ec2343b2490ec0443a2488eb1243aa900e88463a20f8e91343a2098e80160020c8e7144314d3cc534b396570c534738c8e0e323438c4d0e3034314d0cc524f31492cc5247378d50de14c37e4f0de14437a910de01431490cc523f3148ecc523736ed10c5233364904d9139366050d9131314518d334e34cd28d334635a090d334234c928d50243528c0d324634c4e4d31313144f8c5a3f3168ecc5a37338d10ce12833e8d0ce12433a8d0ce0243168ccc593f3164ecc5937326910cb1343264d0ca134326050c59333164bcc592b31649cc604c318110c601431648cc513c0020b8bc34a2f0d18bc15a30ad10bc1422f0178bc05a302120bc0562f0148bea442fa100bc04e2f0128bc0462f0108bc01c0020aca9b4a2a6d18a995a2a6548b93442a6528b7b442de4d0a99422da120a985e2a6168b48502d2120a98562c8130b20442c8090b201c2a6148b08402c20e0a984e2be070a984a2b8100ae0302a6118aab442aa170ac2342aa150ab2342aa090a98422a6074008232a0120a80440f6d3ca6a3829a8d03db4b292170a50142921403db472868e0a1a342864d0a18382860d03db432821103da4f0f692c9f05c0f691c9d24c2749109d1240f690c9c0340f68fc3da3b26a0983da3a2661303da372569289801425e10095a462568f89583e2560f43da36250d109423c0f68cc9284824a1103d94f242970912342429403d94723a9108ea3823a8d03d93f22c8d08b04c22e8d08c12422e1108b0400f64dc3d92f0f649c3d84f2228d08803c0f612c82a3a20a8d8828462164a08283e2124f08282e20e8d08282d20a0583d84a0f611c811242020b07734e1fe090772411dc8f4772351dc4e47c9341f2050771311dc4a87b0141e85007a1341dc4987704d1dc0f4781241de500770350f61187404c1d01107403c1d00907401c0f610c732480f60fc6cb4a1b2d186ca4a1b29186c93a1b24e46c9311b24a86c9261b20f46c8351b20943d83e1aad106a83c1aa0703d83b1a4910692380f60dc6803c18cd106314418c17065a341960d06305418c0f063a3418e0d0630240f60cc47a3d11e8e86103c11e8d86003c11e8d45e82e17a0b447a341768d04784d16c8d05b04416e4905b01411e1285a12411e1185923411e1145612d1584a8561261584945612411e1104783e1521104783d11e0b85223414a4905204411e0b4502341424905004411e0744f23411e0584b2341364904b04c1324904b04412c0f04b02c11e0544812d1204a8481261204944812411e0503d8320f606c3d8170f88e83e2360f8528442400f85183e13e1068d0421241061103e132102490401400f81183f1240f80d83e02e0f6058008220f21202334f08cd2c3b05008cd1c38a380e28d0389340e20e0233430de1202324f08c92c3605008c91c33a4c0ce910339240ce0a0232430ca0e02323f0c60a02323b0c2100232370bed10232330ba4a02c83e0b64f02c82e0b20542304a0a48f4292350a4128290460a40b82901508c0c823a3a08e8d82384a08e1182383e0928d0251240921102383208e0542302200206822148004d3c0134b082540013470788e01e2340784e01e034004d0c1d14800493c0124b06e54001247064930192440644a01902400490c181380048fc171280048ec161400048dc143440528d0140240048cc131280460f81213c0460b80114a02cd380fa3403e4d00b34202c8f40b23502c1280c9240320900c23002c1180b02e0044c801a4e0248d00912400690801a3a0068d80184a018490060140164c0018460060f80223400e4900204400a490020140060c8011220020580001f 11 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 1314 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 544 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_17 : treeBlockF 544 576 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_18 : treeBlockF 576 608 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_19 : treeBlockF 608 640 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_20 : treeBlockF 640 672 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_21 : treeBlockF 672 704 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_22 : treeBlockF 704 736 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_23 : treeBlockF 736 768 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_24 : treeBlockF 768 800 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_25 : treeBlockF 800 832 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_26 : treeBlockF 832 864 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_27 : treeBlockF 864 896 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_28 : treeBlockF 896 928 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_29 : treeBlockF 928 960 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_30 : treeBlockF 960 992 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_41 : treeBlockF 1312 1314 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nj_28_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_16 (fun _ h1 h2 => treeBlockF_at nb_28_17 h1 h2)
theorem nj_28_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_17 (fun _ h1 h2 => treeBlockF_at nb_28_18 h1 h2)
theorem nj_28_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_18 (fun _ h1 h2 => treeBlockF_at nb_28_19 h1 h2)
theorem nj_28_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_19 (fun _ h1 h2 => treeBlockF_at nb_28_20 h1 h2)
theorem nj_28_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_20 (fun _ h1 h2 => treeBlockF_at nb_28_21 h1 h2)
theorem nj_28_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_21 (fun _ h1 h2 => treeBlockF_at nb_28_22 h1 h2)
theorem nj_28_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_22 (fun _ h1 h2 => treeBlockF_at nb_28_23 h1 h2)
theorem nj_28_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_23 (fun _ h1 h2 => treeBlockF_at nb_28_24 h1 h2)
theorem nj_28_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_24 (fun _ h1 h2 => treeBlockF_at nb_28_25 h1 h2)
theorem nj_28_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_25 (fun _ h1 h2 => treeBlockF_at nb_28_26 h1 h2)
theorem nj_28_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_26 (fun _ h1 h2 => treeBlockF_at nb_28_27 h1 h2)
theorem nj_28_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_27 (fun _ h1 h2 => treeBlockF_at nb_28_28 h1 h2)
theorem nj_28_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_28 (fun _ h1 h2 => treeBlockF_at nb_28_29 h1 h2)
theorem nj_28_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_29 (fun _ h1 h2 => treeBlockF_at nb_28_30 h1 h2)
theorem nj_28_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_30 (fun _ h1 h2 => treeBlockF_at nb_28_31 h1 h2)
theorem nj_28_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_31 (fun _ h1 h2 => treeBlockF_at nb_28_32 h1 h2)
theorem nj_28_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_32 (fun _ h1 h2 => treeBlockF_at nb_28_33 h1 h2)
theorem nj_28_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_33 (fun _ h1 h2 => treeBlockF_at nb_28_34 h1 h2)
theorem nj_28_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_34 (fun _ h1 h2 => treeBlockF_at nb_28_35 h1 h2)
theorem nj_28_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_35 (fun _ h1 h2 => treeBlockF_at nb_28_36 h1 h2)
theorem nj_28_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_36 (fun _ h1 h2 => treeBlockF_at nb_28_37 h1 h2)
theorem nj_28_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_37 (fun _ h1 h2 => treeBlockF_at nb_28_38 h1 h2)
theorem nj_28_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_38 (fun _ h1 h2 => treeBlockF_at nb_28_39 h1 h2)
theorem nj_28_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_39 (fun _ h1 h2 => treeBlockF_at nb_28_40 h1 h2)
theorem nj_28_41 : ∀ i, 0 ≤ i → i < 1314 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_40 (fun _ h1 h2 => treeBlockF_at nb_28_41 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 1314 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1314 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_41
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff0000ffff0000ff
def s_29 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_29 : Nat := 0x170000771700007f
def ep_29 : Nat := 0x800000000000000000000000000000000060000000600000812000022120000201400004414000040
theorem epk_29 : ep_29 = edgePack 0xff0000ffff0000ff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa02a02a706942954254095024c2930248191063838e023028c0228289061c27741dc07701dc07701d817601d417501cc2604cc6f01c0001 0x8680f0240031803a1001c0680074e003a684a9341748a1223d08d1a80e524212821013d07c9a8011240088200439002188010681b02c0c14000220001100100280a1440029a01e09000c60070140401a00109000a400783003812032d281768c0b24a055230018f800c7a0293904c988244b41124a00439002188010a4008420041a0340b001060008300042c0020e0169280a48c04a3a0211b00e5280628c0293a0109b0014b800a5a0042a00214806098008420041a0020c8010600302c0041113da789ad2c4b68e213431012787c92c3c48e1ba430d51f8668ec3146e16233002a780152c00a8e005430029f8014ec00a6e00533002978014ac00a54005270989300148c0089e0044b0022500111c1a08c004430021f8010ec00874004370301b0010cc0085e0102e0021580109c00846004220020f8010780083bbeb4fdcda5ed0d1f0f68783a4fbf125dde91ec24875aa3fa951dd1e8de5a4672994f002a5c8e51c00a871d13f0029dc4c4dc00a670a92f00295be249c00a460044f00625b961280088ecc046006218010fc01876b903a0021ba7e0d8018660042f3b8170030ac0084e00c232d41100107c5103c0041b0020b80104c010240001f 14 16383 6 63 10 1023 21 2097151
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8df0392f20e41c8390666cc180f00546a81296504a0941281f33c1704d85913011e2380700c114210c20002 0xac9a014a3f248583c1c1601082a249e85c02283e110a059da4ce922014a392480428e012241100871b034a49a014a34248483c1416010828249904c0220220d08059825cbd2a014a2e2480428b412010400880e0340208010c0e0480418aca55451a927541360297014b40894d846021d1a0da705c042d0c0f0106408240411020801101e0280544889a3a0900e80e014 11 2047 5 31 10 1023 17 131071
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80ef17781bc0dc0ec0b601b00d60eb035039459ac1dc0e80683340170cb804071a18d006803011800b045802810638300006000 0x5f134632446213c60134008185e0145912057134550145712455124592345814c5614400818540147023f6f23b6e237672336613f6513b641375d1335c12f5b12b5a127531230083f0083b00837008330082f0082b00827008230081f0081b0081700813b334fb134bb0347a5343a324fa224ba02479b2439923f9823b96237912330094f0094b00947009430093f0093b00937009330092f0092b00927009230084f0084b0084a008478c046008430083f0083b0083a0083786036008330082f7102e0082d5202c0082b008270082500823008220081f0081e0081d24054008485004416044008384e0344a3404c15c00950008581705423044150344823446134440344834446344443444a454492384723400938451340083843034200540084841044 13 8191 6 63 11 2047 20 1048575
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01803005e1a8b502a050298530260482884750e01c0342588b0160282500908851002003082204008000800 0x74248e68d1f0a63d94400a48a8051e0922f81400a80ee4c1d09a2a81400a60e648215274224a8348d00909fd1f3f23a7d46cf48c9e4a53b14675274e44d802970052d0085a010a40212804210083201045b5183592469048d68d1a51a36b446c250d449002143402463260c24917c0a30934 11 2047 5 31 10 1023 19 524287
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf47c1f0357d0713b8ed1a8e91a06719c20780200801f14f1304c1304c1211b060180601805101400 0x204162f02c9f4993c91002944e92480078010a270120052800871340d1fc163f03c750580108002984b84c00880fa0b1f0163d82c540592a972512a0052893248f40f00214490240083001d3803a6c824d8a48b1e8f6391abc9498d2820112402208043900862010622da5453468949510918031f0063d752730e4c4021c804310085201085e09a3ba4482279024d002922f014 10 1023 4 15 10 1023 19 524287
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607303903c41e207103881bc2be830bd800b04580281110c7843a09c04e006c13211804b045802810c205822030a18404086001 0xbd014bc140b9144b8014c034abf346be24abb24601a3e01a3d0093900931ba129b712100839008310182d018250181d01815ec34fea34be6347dd343db24fda24bd8247d4243d223fd123bcf237cb2330194f0094b01947009430193f0093b01937009330192f0192d0092b0192701925009230184f0184b0184a01847c1046018430183f0183b0183a01837b6036018330082f0082e0082d0081f0081e0181b0181700813008128f05400848b40447002c8904400838b20346f02caf340008588a0548e044880346e02cad234a9134a70346d02c6c02cac02cac234ad344ab02c6901ca93446801ca73446c128af454ae238aa23400938a813400838a60346702c0093800848a40448502c8403c7902c0082000940a105c008508302c8202c 13 8191 6 63 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4391f20621b87702d0da0b0358643c808c300e003e17c0f05d0ac7580b01602a1502a014028048414020002 0xdf344e5454e4238e223400938e013401838de034dc044c50540082c01820d905cc4044c3044d724cd624400928d5124c20540182800824d3034ba0440082c01820d004cb9034b8034ce25ccd25400928cc124b70440182800824c8014c7140c4134c301401b4e01b4dca24dbf245c923dc62350094900941c5139c213100849008410183d018350181d018150094000840 11 2047 5 31 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe207007801bc1d42ea03501a41ce16703381981cc0650700b2183181800a8654024192008043040a3820c1000800208100002000 0x7f1347e134802447f93c7e934004187d8147b1207a134790147a124791247b2347a94c79944004187881486a3f8623b85a37822338193f8113b809377d1337c92f7c12b7b927781230043f0043b00437004330042f0042b00427004230041f0041b00417004139eb4f9db4b9d34797b439724f96a4b962479324392a3f9223b91a378ea330054f0054b0054a005478b146005430053f0053b0053a0053787136005330052f00d2e0052d0044f0044b00447004430043f0043b00437004330042f0042b00427004230041f0041b0041a0041977818004170041600413004116485400c48768445f04400c3875834640345e82474124638445e0340042472b4074a5c73a5000c585f854630445d83471a34709346f83471b4470b44 13 8191 6 63 10 1023 20 1048575
def cc_29_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc06799c2709c2709c2616b1a0681a0681a068191370d0340c1288a028091240810d4300c02100800 0xc189134487a449095c8f9540052c00d2478028004188f0148c1340074e0074d8e24d8a2458da3d8d23500d4900d418c9398b9310044900441881448ab4a8a34689a4a892460063e0063d00d3900d318892987921004390043185230841248302484234832348534484928839240042882824801307f1247e014 10 1023 4 15 10 1023 20 1048575
def cc_29_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c12925046480cf11d8ba1704e01b13516a0d05912a8504911099f23c2744d1991212388520730a410418803 0x2362a8009489f0a243406226288009389e09a43006272680009588a0aa468512242690b0189b91a4d44d2660690a018848144200626e689070189a9a20020a26405932234999a24c40b2728a9382389b11a0024e268268008389801a410061b2289030188c92a0064a00124102028959203705720203129134800143fc061fc031292448c0a23f4060030312b3548b92a4a8532502880092c00c923e80a001031270146809a3e40622248801928004903e00a244460d314c7b80c480511ec050f50187a00c4808d220268f3018 11 2047 4 15 11 2047 21 2097151
def cc_29_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40600b001800be0de06b8f5c0ac0d506889440a2051027853427e73f01f02f80761bb01b88d426a03501a02d00680330568c02d 0x75caf350ab120aa930aa240ae14c00544ad93cad13400418ac814a9134a8834ab234a814400524aa824a9124a881400540a8130aba4eaa242a5a3aa4a36a994aa794600d3a00d360052e0052d0042d004250041900411a6a4ca5a400054800d400074c00f40a4930a3920a2944a1014a2924a1124a3a34a315ca2154a194c00418a08140074f0074bb834a007470074600743b724fb624bb5247b12430063f0063e00e3db014faf94bae947ac1430053f0053b005390053700533a7131a612fa512ba4127a01230044f0044b00447004430043f0043b004390043700433004310042f0042b00427004230041f0041b0041700413 13 8191 6 63 10 1023 20 1048575
def cc_29_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06917481a40d205f2af817c0bc0de02e053cd456a104b945c028194009824c01e20d086803401a00c046002c10a30500106002 0xc025cbfa5400528bf124a682400f4e00f4d0064d00645be23dbda35bb149bd1410044900441004180042c00c1cbc23abba36bb14aba9460053a0053600d2e00d2d00c1a0041900418ba01600411cbb4fcb34bcab47c7343c624fc5a4bc4a47c2243c1a3fc123bc0a37bea3300d4f0054b00d470054300d3f0053b00d370053300d2f0052b00d270052300c4f00c4b00c4a00c47bc84600c4300437004360043500c2fb982e00c2b00c2700c2300c220041f0041e00c1b00c17004130041200418b7b4db5b45006460064500e3a00e36b8929a99210042900421b7b5800f4800744b6a4c00f5800754b5b48b4a40b3124b2024b3244b2244b4b54b424cb3928b292400428b1824b0b4800744ab93000548a9940 13 8191 6 63 10 1023 20 1048575
def cc_29_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80db06d81681b20d21d2da8834209d10d846c03601a04d0064126313008843c21e00d086803401a00d0038c181061800c000000 0x19f124cf09867049336281a2250d08ae002553402999d1440040c6680500169e00b4e00da680293f9249a00a4b0052380291401487c723fe291df0c8df764660094f004a58025240128e00943dc8a0edc4ff6a277b3137d5899ea04bf4c257a4127cc89180213c01096008490042380210c010820083f0041d8020dc010660082f0041580209c010460081f0040d80205c010277c05400c24002112d00699434000c2c002152f608992234c809a648d132068994454c991c6448d0012718f134b681a0061231a0897602c00c10628170030a18824cc39220024a30c24801828c281250c0d2f00780082c00c10002130030817702c 13 8191 6 63 11 2047 21 2097151
def cc_29_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8760d46f6b49fe7c1e1781b36c1745495054150505404c4d6340d028ca020880188420100000000 0x6fc8d37a469c2344e092e7004a37c24800828de0120024c346241b624ada1236a48fb444640194a00ca369c4eb7426c0092e004968020b40104a0081900408ee0d736c4a00095800ca8003170038a1b4140d90986bc4935a029af134d689a6c8913622b9b013cd709a00206358029aa25c0052a6a4540012b1a7150005ac694d433e2699c014d191a678510012499b014 10 1023 4 15 11 2047 21 2097151
def cc_29_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1640b201882c406203101880b835c02e01700a455202901441a204f0a11a56d2808a28500241120060c3000840010000000000 0xc1c77c0d39e05801820ee026006103b44b9d92540049476049003051d7024005a5002d1baa495d424600d1f0068f79e273d31310041c8020c4010300082c00c0e74492ba048c0094a004a373c4eb9c26c0192e00c968060680103200818e680b002047e069fef34bf71a3f9cd0fcc49fe524bf2123f8090fbc47fdd23bed91bf588cc0329e0094b00ca380250c0327e0093b00c9b8024cc0325e0092b00c9380248c0108e00846004228060fc030760183a00c1bf480d8030660182fe60170060ac0304e0182300c1100207c0103c0181b00c0b80204c010240081800da5006d1b8c495c42460051b0028d794273a71310041c8020c7906b9c635c00d2e002950038b000c54e21267088c37e249bd024 13 8191 6 63 11 2047 21 2097151
def cc_29_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80df16f817c0bc0dd06c0b600b005706b034459a21ebce826832c21408a005002609300902306160880c2861400a0050000a000 0x1ff244002901fe230002500018400a0041fb134006041fc2507e8901f9150006140018107d8510018107dc901f52307d0500018400060400093c0024b0018200060621435e84cd6a10356834d4a0c34e82cd2a08346814d0a0425a80495a0024a7f491800a3e0028f40095a7e05580094a7cc519f213e0024f5f212e0024a4009220024840092000616800856006128008460020f80083d0020f0008390020d4018320020c4018300020b800829006088008210060800081e0020640081200204426010704111d50440060e0008347b4d0001858002151d40347ac8d1e91347acd11e93447b5151ec2387a88d0009387a04d1c80346c4111d103c0020b001820002170018507400b1e324c78891000928784491b8024 13 8191 6 63 11 2047 22 4194303
def cc_29_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00680318b803bc15c0ae01700ae2b09d704b025802c01408a004c11e20e046823401a00b085802810c204862401008314006000 0x8789321d2447f04900182800209000a380060e0008340060a00082400612000844860972172547dc490018280020922535a890d5a2334a888d1a2125e88096a1f25687094a1b24e86892a1924685890800a3e0028f40093a0024e5f21360024c5f21260024940185a0021580184a0021180083e0020e4018320020c4018300020b40182a0020a401828002098008250020900082100207800812006120008440020b001820848d72113500021700185080c911fb144808d520f24c83891000a347e8551fc1240060a0008240060e0008340020b00182082916209450002130018407fc8d1f61347f8d120725c81895000a347d4511f71240060a000824002480018200ac0420323400294202240002540018500a80400092000608029010 13 8191 6 63 11 2047 22 4194303
def cc_29_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0f91bb85d42a71510a7853c09e04b12581281863c3021810427c1bc09c08dc16e03605a04cc11b30b085022020e0840c104002 0x8fcd12414549008e23e2348ac4d0018380020d00082c0060800084c0061024645a91515a4435e90cd6a423568f4d4800b4e002d360c23d8f08e63b2358588c40094a00252627146002506271360024d40185a0021580184a0021180083d0060e8008390060e0008360020d4008340020c40082e0060880081e002048018480021100083c0060c23725c8d89400085c006142303448bd15000b448d08e2332348ac4d0018380020d2302348a84d000b508bcd02291440060e0008347d04d1f71240020b0018208a8d122a2308acd42292440029323945e8e116a354568c914a3135a8b8d5800b4e002d362d24d868926082458b09040095a8a055a2714e0025362713e0024e4009320024c40092a7cc4980185a0021580084e0021340084c00212400845006108008410061000183a0020d80082e0060880081e00204800a34006080018500028d00182000610000a48006120008440060a00082400616000854 13 8191 6 63 11 2047 22 4194303
def cc_29_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa102840a10270574a1cc17205bc36d09ac269091e245091404404f473d00f403b08e033608c8431042e60a04241060c10202080020000000 0x25e15c9745500192c0020625c0149ccd367034aa34d1a8b345a2897a8925da189728325aa0895a812559ec952762529d493a7324d9c88fa7023d8584b66d12a0024a4009289a849a6912598c49000921758169990565f4129400464740f8cb0320020b65f02a0060a40182896c09800825002090018212440782c01200315241340002d70018380020d0018580021500082c0060800085c00614000c5e0031765935d960d563934d95cd26563458f4d061424d954926542458709040095a00256648156002546481460025140185a0021580084d0061280084900612000846002114008440021040183a0020d80082e0060880081e0020480084c0061024d34493115000b549448e2502348ac4d0018380020d24d2348a84d000c50930d0229134006120008447e44d1fc1240020b001820002d7000c5e0031765235d90cd663535593cd464e34d92cd164a25d880966102559249464815e0025764814e002524009420025040093a8a04d80092a7e04980085e0021740085c00216400855006148008510061400184a0021180183a0020d80082e0060880081e00204800b44904d0000b48006120008440060e000834006160008548fc8d22a134 14 16383 6 63 11 2047 22 4194303
def cc_29_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3e1f471cc4310c4310a9e82a026290a4084e10841c5701c05992448111404f13c05a1405014005 0x33e4927d2813a23d9c51d5008da7f46b3f04a9f0232fe0e94406c8f82e334111280782f0253d25c9e5264f08f000a513b9240061400109001870004349d12a0019100085800c209c52a0018d26824937a5c9b92a3ee49001850004249b0ae4d6552682780052c9800c4b80500085800c2024c0e05c041420482a924998164d08ea6746cec04a668232fc0e94106c8f02e330114ca07a640253125c9852a0034a26024800424 10 1023 4 15 10 1023 21 2097151
def cc_29_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02f81742b41da02c83640b00d60aa83501a415106802aa654026113008c33e21a14d006802441200900345122021c082001 0x297234a704d29d350a6cd0296244a5cd1297230a60d429624400293000a4c00612000844006d300084ca9117aa345aa8515a9f452a78d6a9a356a4cd3a7234da6496a95256a5093a7524da508fa93239a348ca8b231a4853400949820514009418884b5fd12576c169a4056a441380084d0021300184900211690042006104018406040e94803648c0b8cf02225807831012a009528e24c99c491470349fc9528c24c4880f1da05868015001848002112852549bc4a26c1249880a25e024a2012a870466000e9460364840b8ce02225407830012a1495000928a104900182800209001858002151d90486741127a25c9d09327123c9b84a26b1249840a25d0245140912002c 13 8191 6 63 11 2047 22 4194303
def cc_29_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x860a102820a0808105ec67909e017705562540550053054814f0d3424b092c046151023e18ec33b00dc4340c4240e083020c002040704007 0x60e00083400616000854a5c8d2bb134aecd12bc454a608d000938ae84d0018380020d00083c0060c0008340068f2c145ab0115abf35eaf8d6abd356ae4d4aaa34e9ccd36b224aac4926942469cc90694236aac8d60c13d0024e6b81350024c5de05a6a01598304a5301180083dadc0e8018390060e2b60360020d4008340060c52502e3480889901e0d404a78234a388d28c2449e0920018480021100082c0060800085c0061429d2440024a2ad1240060a000824002130018409e8972852540024a1f71240060a0008240020b0018200d00411114452c4f00192caa0060ba0445e00f00082cad0d6ab3356ac8d3ab134da4cd1670342ac097aaf25aab895aac252aac91a93245aa88fa7023d88c4f6001358684b400929aa449400921774169a60566081294a0464900f8d1032a9c0b80082d0020b001829002096a60220060840182026007833012006120008440020f001830a885700095000217001850a70d129b454a74d12982340024e2a01340060e000834 14 16383 6 63 11 2047 22 4194303
def cc_29_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0650720360cac156029874c0a604e1670138090344122010c1840c106080dca6e03701b80c856403201900b450b40404182003 0x1522696e930b8526db292ae048d6fa457882535c11ade0756e0364a0171ac0889e03c1d01200216003082d948800634b40925ae932d6488fe12400614001092d429969944b409e0014b2c803162014002160030809d0381c8106b41a0be4d2ce0596824ab3d233c2129ac08cc303a5641b24e0b8d50456681eb3009594932c948800d28b2092001092c62996294400696001062c402974b5db61ad5dad5aeb6ab7525eba52edd093ae749b7224cab1255c691ae248b6da449d9215b48fad847b0e12db54950014a400a5169126b4492d9649000a42f005a6ac2b3081295808c9303e350190010b6c705400c29006145860980084a0042400610936078370253cb44af1a04f2d200189000444 13 8191 6 63 10 1023 21 2097151
def cc_29_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b12203649188261056875a01680580954354054c151094014f04a662900944250088320087821a1054515005400d20244021c0800104001 0x1191546d84f00192cbfc060c50547440f00082cc18d7b0535dbccd56d8352ad0d2a99346c1095af3255c0c93aaf24ac0891a83242c048fad823d8944f6041358804b400929c0049400921794169b505662c1295f0464b40f8da032bf80b80082d0020b001829002096fd022006084018202880783e01200213001840bdcd12f6454a14d52982340024e2fa1340060e000834a5c8d2f7134a15142f6340a588d000b5c0029700185800215001c5c002172f345eb69176fb35daf8d66a1355be4d46f834dbd4d16f425eba8976f424ebcc926ed242bac906b323aa548daf215d002566101550025462412d804496f105e0021740085c00616400855bc014801851006141e404a6cc1198903a5740d92c02e360088a001e0f004aee25cb808d2cf1246c8112ec25cb7c9112b03c00612000844002952e12446201215b0440060e000834a74912d7128b50492ca028b18091e304a6c011ae603ab940d92a02e35c0889f01e0ec04801848002111870385680d2e125c9e4932d923cb584a2d3124b240a2c50246bc0d12902c 14 16383 6 63 11 2047 22 4194303
def cc_29_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf86fa0bd01e80f20f903c03c86e017003801bc1de06e0740cfe97c0bd05d06e026c13505a024a222090047042c31210318006000 0x32d34dcb0d2b2b346ca8d17253447a0129bc04663c0e963036c840bb1f0224c0078e0012c6c8d319134c6cd1319344c751531c238c688d001938c604d000834c5049312024c50d1312344c5915001a3cc544a3131240020a311024d651775645ad9915b64455d6d1535a35ed64d775834ed58d36b923dd508eb53239d3c8e34d236d2c8d73b2349d88c63d13dcd84e8009390024e330136cb84d71e1340024c5e705a6ec1598e04a5881180083dc5c0e8018390060e3100360020d4008340060c52f02e374088a501e10804a7a454af0d027a35c0060e000834006160008540021300184000211001b4cc0517ae945dc38d770d355a90d370c349c2cd16b9341c1896b05259bd095ae9251bd091b0424585053400949c2851400941798169b70560021370904a00612401848c2011800845002110018416300e9600364b80b8db02228c07840012bb8912ec254002170018509e08e0018380020d00084c0061027924ca74910009287f0490018280020900082c0060803f010 13 8191 6 63 11 2047 22 4194303
def cc_29_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcbf0f871dbcaf0bc2e1a1a44902318c2216a1824d521444f2348d0340d02c856104400c41204001 0x341344cfc0633d344d28d374934ad20d1b47345d08d11ea04a6f81199103a5940db3e02ecf0088aa01e11c04b382348a84d338344ce915339238cdc8d22b1340060e000834cd04a332124c640a312024cd0d1332344cd51532d25ccb093000a3cccc4a331124c600a3110242a407046010cbd1500083c0060c0a801c1140422a3448a8d11e90386f40d1900385900d328130c9c0c32903ac980db2402ec800893301e38404b23018c8c8d324344c8806320344 10 1023 4 15 11 2047 22 4194303
def cc_29_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc22be2b458d48828047c27827046c26065845805615604683e42e82a22051e11c1182142140140140102046021020001 0x345124c9c09344124ca00935f24cd7850343124d7410326024d8cd3b6234daf08f75523ad388db4c235d088d24113dce84eb35136cbc4d725134d8012b5c046c740eb160364e40b8e50222bc0784a01200612000844d5d15000b54d288d32d1340060e000834a5c8d22a134d5d15000b44d248d32c134a5c8d334134d5515298234ce44e333134c700e3150344e00f0e40300020b001820d48061ec04a7001199303a59c0db5102ed40088ae01e12404b38128cc84931b028c500934e454d289734924c9e08f337128cc44931a028c4c0913702c38c0834c4540020f0018304d80b0e2020a5cd12973447ac0e1bf0346480e166034d144c344030d180eb43036d040bb3d0222b407848012d0006340234 12 4095 5 31 11 2047 22 4194303
def cc_29_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1063648c062c1880e0477e0df027a09e41780552452094024d0d301451d0833e10f413c04d860da4340081420003140c003000c0000c000 0x6d337945ed651777c35adecd6772356d64d4772346de8d170e25dbe0956a424de0892781245ab09065915d9385563914d00252780145002505f005a71c1580084ddfc128018490061237e046002114008440061059703a5b80d93d02e3b0088b301e13c04b67344d94d535734000616000854d5d15278238a608d0009388ac4d0018380020d27924c0020b0018200020f0018300020f0018300020d001a3cdf117b7b45ddc515756452de8d5b71355de4d3b5634db049369e245af88f778239ddc8d6832319185363114590c4f400939dd84d4009317bc169c50566581296c0460020f77503a0060e401838dd00d8008350020d0018314ec0b8ea0222c40784d012002d735734c002d735734c006160008543a4080e8020a149529d2440024a36f12439c0c001828002090018580021504c010d80d00008545ec111d4034d788c35d2300071716b35c7109735c230dac5436a050dc517b5845ddc8d7b5a35ddc8d3b71349d98d0b64341d6cd037025dabc966a1255db89470d24dbd4916c023da688d76d15d002566351550025465814d92c5164513d8b84d40085ddb0168018590061636905600215400854006145ee04a70c1199503a5a80d93a02e398088b001e12c04b6735cd208d32b1347b4121c2044d94d7347234ca84d1940485a411346234ca44d361034 14 16383 6 63 11 2047 22 4194303
def cc_29_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb8c1 0x9e92e0010b0018400044c006200011300188000444 5 31 2 3 10 1023 21 2097151
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_28 (Nat.sub p 896)) (cc_29_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_29_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_29_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_29_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_29_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_29_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_29_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_29_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_29_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_29_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_29_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_29_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_29_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_29_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_29_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_29_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_29_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_29_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_29_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_29_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_29_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x6fc9277e48bbf145df8256fc1180169fba45edd22eee8d5b7469dba239dd11aee84d774075ba036005a5ed2d3b69693b4a5ddbc926d2947692bbb485ada8a86d4143690ac00b47d9dae62115b656b988455d71a76b8d3761069ae04ad75266ba5035d081ae046c422a620d7b106bb8834ed5e2a620d37558a98823ac411cea40635005da8022c411c69d1531046da6454c411ae78d373c6959e346cf1a2e860eb44261a2030d0c1b678d133f689a0234cfc0c6780bb3d6899e022c411a66f153374719c344cdd1a6204eb318a99a344cc494664d133124988136cbe2a6204d71f69b8fb4ac7da363ed172607593930c9c1864c0db1f68991344c8d1a6440631f05d90344c7c116204d3188a98c238c6da26308d3196898c134c401d623153112518a344c4492624d131104988036005a1e10d77086ab84349c21a2e10517080958404600527dfad7afd6bb7ea56bf5275fa91afd47d7e925bfc0c5fa0bafd04400a4bbc1aedf44d2f06a37834dbdc9a5ecd02f068b7824ebc124de0576f00bd7805200523ddc972c36ad7625cb0daad8697ac34bb61a4eb0d26dca0eae506d61a4cb0d23586916dc49b6e246b7122db80eadd2616e036b0d225868fad948961a3db59265ac912c32556994cb4ca258649ac324b6624ab312359c0b2cc03d66012b0c92590932c848964124b0c15588532c428962014b0c1300290eb68b55b456ad9af56cd6ab66ad5d454aeda25744d2b66a55b135ad81d56c0d80147f5335aa99ab54cd3aa669b5325ea992d54c95aad24953252a992354c8faa624b54018a981754c088014774845ea422d544572908ad50134a4229520d6a9b6a14e134a6da0520d5a904b54b350a5d1852c912904ad4823ea411cd205369009d480420051bd1c9325b68d4624c96da2cb697a5b4bb4384aa1c234b6972844a94212496d2d4b695a5b4ab3e2369f11acf812a7d2813e04696d2a4ee972774993ba3c9dc924b694a5b49d3a25496d26cb68fa714a92da3d9b92e4dc9525b2553595c9acaa4b649a5b24b3223a9911b4cc0b26403d3201296c924c0972604a93012496c154b85725c2a92e01496c130028ce546bb2a355951a4ca8d16544932a245004a7c90d765047128234921a8c90d364d46926340921a2c90976484a32414e004a3c7716a3b8ad1db5e8edad476d5a3e8a91f2388fda247c8d23b6a51da398ed1a8024fe278bd13c5a8d92e46c942278ad19a388cd1a44f14a276b5182348bda044ed5a2749b13a418a5a84548c2294891395689c9f0024de166b50b356859a542cd1a164bd0b25a8592b43a9321d4890b2528592742c92a1648d0ba5c85d2a42c9080125ef935e7c9ad422d72116a0f93568392641c911f26a4f934e7c9a5413162098a0f93468192e40c951f2684f925a80d1a404901f24acf924a7fd223fc8c1f248cfca507ec9a3f2901f92a0f91567d1203ec511f4460fa1407c8a33e44b80124ee634f731a5b98d1de88a8f42387ada23d08d1e9688f4134731a1b9893dcc496e6247785263c2911e1248e624377c1a3988fdcc476ee04c7311bbae971d74a8eb92475c123988cdd3494e9a4674c98b980d9cd494e6a467349d39a4d9cd02ce602e004253944e59949ae435c6651fb8cd7199476e224c6651bb78d11bc4b8de1286fd1a378491bd468de02466519b744d999282dc35c6649fb6c94199276da1406649bb58911ac2b8d613c6bc9a3584d1ad268d601466499b52971a92a0cc92f69ca83324ada56a0cc92768d1a3349419a2b8cd14c67c9233c4c19a288ce12466ca033405199246008465cda7ae6d2d7368ec7c5463d1c324d118f468c834463c9a2e6d0d8d088b9a4f5cd25b141717348ec2a4c6152230a49185048b9a435cd1fae68ed7346ebf25c5f92a2fc49173466bd23d5e91aaf45057308cba23a5d11b2e85297428cba0165cc170020e971252a034a5bdac28093d6d498a024b5ada428091d636a8b1a4c58c942cc91163248b224458c1228090d61690a014f500a5abcd414028eac94c5649e2b24d159028a014353d272aa8d155048a7a4253ca52a249151028a813053ca32804c54d498a012f52d202804ad49260a01275051a28257145248a0954504a628449141028a01230041b27c510ef69e9e1343bda59ded1d308a8982384dda22608d135688981344c5a22648d131058980343bda19de93cef49677a4749daa24e531294889394449c0a1de90cef47e77a3b3bd1ba3cd111e2b890234478aa23c050ef4668ba4d45d1ea2e8d5172728c13445c989de5190f69487b4643d2521e9190f2528814443c909de4d8f047e7823b3c11ba0ad1105250842344149220c8d105048782333c09f9e04ecf026e7da443ec9e1fc4d0fb2687e1343ec0a1e04ccf025e7812b3c0939e28d0f12987a1243c4a21e4490f1028781233bc0c0020b8ed0885b34f3ac1a16cd2ce74b87412439d2816cd1cde8a86f23838da21bc8d0e16886f13437da21bc0d0b66866e0442d92796c92cd90b85b247355261aa910d52485b24334c1a16c8fcb64766804c2d91b998970cc4a8661242d919984934c247a6401431ca01848d4c22726193430c0a1844c4b608c5bb4a2dda316e928bd0285e1402dd2316e4a4b82885c0142dc9096c0d8010445a044149a79640d0526962934729a2a14c8e0ab688562342ac1614c8d0a96885313429da214c0d05268652044149278a492ca10b829247271261389109c2484e024149219340d05247e2923b25c260a48dc924b849254248921240905246646a4d2351e91a8d48d2822904621da510ed188749443a4621c988a40d87249c3924a1c9231024f081268392421c91f0e48e87246c3d94c1eca20e48c8722943c1241dc980e4518722743a1341cc900e44d85205c29a3f14d1d8a68dc68688341281ad1a0d0490694683402414d198a64fc5327629937179220bc4f0612682f13417c9a0bc050532662992f14c958a649c544682a14c15c920a8510552482a01414c918a40b00103c28044009a789c0d0026962615c009a3887150434702434410d1a08cd10432682234410c1a004d0c410880124f0fc9200492c3d0b8012470e126070910382481c0240092186c0d00247e1a1240091d8641300246e16a5c0b52a05a4902d0480123309ca504e518272741393609c170044981b49a0da3d06d1a8444d01b2820d93d06c9a83c0901c0800e03406c0b0041180d6940c140035a301a9280d48c0a1440349881a4b40d24a080340381801c0900d02c0103600d250069180347401a3600ca5006518032740193600c0b0040b8010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 899 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 256 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_8 : treeBlockF 256 288 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_9 : treeBlockF 288 320 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_10 : treeBlockF 320 352 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_11 : treeBlockF 352 384 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_12 : treeBlockF 384 416 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_13 : treeBlockF 416 448 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_14 : treeBlockF 448 480 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_15 : treeBlockF 480 512 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_16 : treeBlockF 512 544 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_17 : treeBlockF 544 576 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_18 : treeBlockF 576 608 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_19 : treeBlockF 608 640 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_20 : treeBlockF 640 672 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_21 : treeBlockF 672 704 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_22 : treeBlockF 704 736 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_23 : treeBlockF 736 768 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_24 : treeBlockF 768 800 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_25 : treeBlockF 800 832 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_26 : treeBlockF 832 864 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_27 : treeBlockF 864 896 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_28 : treeBlockF 896 899 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nj_29_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_7 (fun _ h1 h2 => treeBlockF_at nb_29_8 h1 h2)
theorem nj_29_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_8 (fun _ h1 h2 => treeBlockF_at nb_29_9 h1 h2)
theorem nj_29_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_9 (fun _ h1 h2 => treeBlockF_at nb_29_10 h1 h2)
theorem nj_29_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_10 (fun _ h1 h2 => treeBlockF_at nb_29_11 h1 h2)
theorem nj_29_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_11 (fun _ h1 h2 => treeBlockF_at nb_29_12 h1 h2)
theorem nj_29_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_12 (fun _ h1 h2 => treeBlockF_at nb_29_13 h1 h2)
theorem nj_29_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_13 (fun _ h1 h2 => treeBlockF_at nb_29_14 h1 h2)
theorem nj_29_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_14 (fun _ h1 h2 => treeBlockF_at nb_29_15 h1 h2)
theorem nj_29_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_15 (fun _ h1 h2 => treeBlockF_at nb_29_16 h1 h2)
theorem nj_29_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_16 (fun _ h1 h2 => treeBlockF_at nb_29_17 h1 h2)
theorem nj_29_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_17 (fun _ h1 h2 => treeBlockF_at nb_29_18 h1 h2)
theorem nj_29_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_18 (fun _ h1 h2 => treeBlockF_at nb_29_19 h1 h2)
theorem nj_29_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_19 (fun _ h1 h2 => treeBlockF_at nb_29_20 h1 h2)
theorem nj_29_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_20 (fun _ h1 h2 => treeBlockF_at nb_29_21 h1 h2)
theorem nj_29_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_21 (fun _ h1 h2 => treeBlockF_at nb_29_22 h1 h2)
theorem nj_29_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_22 (fun _ h1 h2 => treeBlockF_at nb_29_23 h1 h2)
theorem nj_29_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_23 (fun _ h1 h2 => treeBlockF_at nb_29_24 h1 h2)
theorem nj_29_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_24 (fun _ h1 h2 => treeBlockF_at nb_29_25 h1 h2)
theorem nj_29_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_25 (fun _ h1 h2 => treeBlockF_at nb_29_26 h1 h2)
theorem nj_29_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_26 (fun _ h1 h2 => treeBlockF_at nb_29_27 h1 h2)
theorem nj_29_28 : ∀ i, 0 ≤ i → i < 899 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_27 (fun _ h1 h2 => treeBlockF_at nb_29_28 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 899 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 899 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_28
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def g_30 : Nat := 0x17575777177f577f
def ep_30 : Nat := 0x28000800004020000040000040002000680028060202000608020812020222122002201454544414405440
theorem epk_30 : ep_30 = edgePack fullMask g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 8, g_24), (m_23, s_23, 8, g_23), (m_20, s_20, 7, g_20), (m_18, s_18, 7, g_18), (m_21, s_21, 6, g_21), (m_25, s_25, 8, g_25), (m_19, s_19, 6, g_19), (m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_22, s_22, 6, g_22), (m_26, s_26, 6, g_26), (m_27, s_27, 8, g_27), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_29, s_29, 8, g_29), (m_28, s_28, 8, g_28), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_5, s_5, 4, g_5)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_23
  · exact lb_20
  · exact lb_18
  · exact lb_21
  · exact lb_25
  · exact lb_19
  · exact lb_7
  · exact lb_14
  · exact lb_22
  · exact lb_26
  · exact lb_27
  · exact lb_8
  · exact lb_11
  · exact lb_29
  · exact lb_28
  · exact lb_10
  · exact lb_12
  · exact lb_5
theorem sub_30 : ∀ b ∈ bds_30, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8283c1402011300807fc13fe01ef20f7807b80bd60da68abe2a5f0029cb9245491024840a4200f950768c2fd717e00bb085d802d4316a00b402540c21120870401840001 0x2046c09a6c01a600796c1f1600086c058601a45403b5c02b540da3803a341d13807934058380083403a340793402c5902c5103b5e03b5d1b34e1a3420ca5e0ca59192520ca5109a3d09a350793d079350081e058121715407a640d93c0393402c5f02c5e02c5d2335f2135b1e3571c35303b4f03b4d03b4b03b471834503b4303a5f01a5b01a5901a5701a5301a5103a4f03a4b0ca4901a4703a4303a4109a3f0ca3b09a370ca330795f1615b07957151530394f0394b03947039430793f0f13b07937081330792f0992b079270c9230085f0085b00857008530084f0084b0384a0084700846008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581202b6a03b6601b4e01b4d03a6e03a6d04a6503a6208a5a07a5608a4a07a4602a3a02a3603966049650695e0895a07956069520794e0894a07946089420293e0293a02936029320392e0392d0386a008660082e058220081e0081d0081c008190081505812008110581004d6e03d6d1246d04c6904c6506c6104b6e09b6d09b6c04b6904b6504b620cb610db6002a6d02a6902a6502a6102a5a03a5601a3e01a3d0396e0396d0395e0495903952039510e14a049460993a049360292a029260086e0086d0086c00869008650486200861058600385a008560081e0481206d6a07d6603c6e04c6a07c6603c6206c5e04c5d04b4d04b4a0db490db4804b4609b4509b4404b4102a6a07a6602a4d02a4902a4502a4101a3e01a3d0695a04959049560495104946049450586a008660084d0484a0084905848008460084500844008410081e048120d93c099340993402b6a0f36601b4e01b4d08a6a0e26606a5e04a5d04a5506a5202a3a02a360396e0896a0d1660396204956049550d94e0894d0d94c0894a099460894509944089420293e0293a02936029320692e0692d0586a008660082e058220081d00819008150081107c5a07c5607b5a07b5601a3901a310795a049560585a008560081e0481203d6e07d6a04d6603d6207c6a07c6604c5e08c5d09b5d04b5904b550db5102a6a07a6604a5e02a5d0b25c02a5902a5502a5202a5102a5001a3e01a3d0796a049660495e0495d0494e0494906942049410292a029260586a008660085e0085d0085c00859008550485200851058500081e048120916c041640395c0715409b6c0db6002a6804264072540085401a500535a0435601a3901a310694a069460585a008560083e058320081e0581202b6a0836601b4e01b4d04a5d06a5a06a5604a550396e0696a06166039620495e0495d0d94e0694a09946069420293e0293d0293c0293a029360693503134029320892e0692d0586a008660082e058220081d00819008150081103c5f2645b2445703c5303b5f0cb5b09b5703b5309b4f0db4b09b470db4302a5f02a5b02a5a02a571425602a5302a4f02a4b02a4702a4301a3f01a3e01a3d0395f1315b11157039531014f0c14b0a147021430d93f0993b099370d9330292f0292b02927029230085f0085b0585a0085700856008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130581203c5fb945baf45703c5303b5f02b5b9735702b539134f02b4b6f34702b4303a5f6c25b6025703a535d24f4c24b482473c24302a3f2b23b2723702a330195f0195b01957019530194f0194b01947019430193f0193b0193a0193701136019330192f0192b01927019230085f0085b0585a0085700856008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823058220081f0081b00817008130003f 17 131071 7 127 11 2047 20 1048575
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb100d2eb62cd7160088854400a1c09070e83803e66dda32ec0275c0b5ea1af00d7806b80b5c018a488c7245c09d6b0d1342cf80cd306208045a008300400000400000000 0x3b60078dd011a9fa3303c62098bc0b168162b02c52056d4f8d9835af02b520d69c0ad34352d06a560549a22924152282a41114720a8c40ca6819490328a065040c9e8193a0526c064d4189a0586a010cc0213804268084c01092021142c21008410b080020f4041a8082e0b0440f5bc36b586d6707ac60f1bc1635c5467058c61b17c162d86c57058a60edbc3db584b67076c612d7c25ae86b5b0d6b412d5c35ab04b550569e22d2c25a382b43074de0e9b8353586a6a0d4cf049981d3183a62094be12978252e82a4f0549c1a92c352506a477a48c0a90c152106a3f1147c1a8f40cb78196b032ce0658c0caf8195b032ae0654c0ca78194b032940651c10a3019430327e064ec0c9b819330325e064b40c95819290324e064940c9181921010de021ac2c3500867010cc0218c042f8085b010ae0214c04278084b0108e0210c041f8083e01076020dc0419858320105e020b40415808290104e020940411808210103e0206c040b808130f6c822d6025aa06a6c5e4c81a970452c3b2540d4a0160c0253205830054d0161a0043205820728f80b1c045bc04b740f6a8e09f0453c0aa74114e01a971712a0b97c032e0160c026b703d6d6c8da1319415b482b61094dc229b41d2f03a5211494b4918151b04a35092dc065880c9d029360325a06494043700869090c4021842c300385a010ac1f5a826b307c6a0f8cc13178462e82b59056a21e9a83d3304a5e114ba1a938352102a360946a064e8149b0586a010cc02178042c84852010a2161402c2c0085403ad8235b81eb6b346d0d8d22b194363082b6d056d20ad9415b082b5d056aa0e9b4153482a65054c21e9641d2888a4a0f48c0a8f4251ab216e032da265b00cb481965032c4065840cb00193a0526c021b4043480865010c20e168042b0082e0b0440f1801eb73056a15acc0f5897a352e466118bc2317415ae82b59056aa0ad4415a682b45114d4b4998252e82a59054aa0a944452488a41032ba065640caa81951032740a4d82c3500866010ba02164042a808510105c160881eb7ba56b6eace0f58c163782c6b058ce0b18c162f82c5b058ae0b14c1db787b6b116d412d9da9b303b63096be22d6c45ad04b57686ac22d4c15a782b4e0569a0ad1c25a282b43056840e9bc1d3708a6b114d42299d893303a63074c42297c352f08a5b114b42295d612b08a530d4a40a91c152304a450547e0a8f8151e8196f032d60659c0cb18195f032b60655c0ca98194f03296065280ca38294603286064fc0c9d8193703266064bc0c968192b032520649c0c928192303242021bc04358586a010ce0219804318085f010b60215c04298084f010960211c04218083f0107c020ec041c8083701066160c80418858300105e020b40415808290104e020940411808210103e0206c040b80813034780f5b81eb102c6a0f8cc0b174162a83b6e0f6d41ed981db104b56096aa0ad3815a502b46056841e9a8253304a5d094aa0a8f4251c82a3505462065740caa8194a0528c064f40c9d0193903270a84d80c9a8993403262161a804330083d01072020d404188082e090441f1a8263304c5e0d8a40ada83db304b4e0569a1e9a83d3304a56094aa12938452682a3e05464064e8149b0192a1124c161a804330084e09084020a4041083d6f0fad61f59c1eb183c6f078dc131ac3e3504c67098cc0f18c1e3104c5f098bc1316d4a2d04c57098ac1314c362902b6f056d60ada815b387b66056c60ad7c15ad82b57056a60ad3c25a702b4d074de129ac3d3504a67094cc0e98c252f84a5b504b41295c252b04a530549e0a938152682a3f0547c0a8ec251c82a33054640a8c40cb78196b032ce0658c0caf8195b032ae0654c0ca78194d03296065240ca38194503286065040c9f8193b03274064dc149b019330325e064ac0c9381923010de021ac2c3500867010cc0218c042f8085b010ae0214c04278084e0109a021300425808490108e021140421848420108216100041f8083b0106e020cc04178082e01056020a404138082309044020842c100081f010360205c040983d6e07ada1b5941eb103c660d8ca0f1781e2e86b5d136aa1ad3465a489b450d6820a9a81d3302a5d054aa0a934152482a4505482068f80d1e8695d0f2aa1253444a4849450d2820e1a804330084d010920211404208081e0b02464d504d3606d6e07ada0f1b81e3683c5e0d8b20f1481e288cb6e136da26db065b489b654a6c432d846db009b4d1368a0a9b4153482a65054c20a974152d03a56054aa60950152682a450347c068f424b688969092ca225843ca687945010da021a4043280861070b402158040f05812058b00b140d9aa22354 17 131071 7 127 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa09541bd6001aff817f01bdc39e11af080718db8809a048cf026740b36099806cb8165412d6a8f8e667a93380984304dea2680130087e343d041d820e41014bc07060007 0x7adc1f5a83eb303d620d8d41f198162e86c59058aa0b14415b507b66096bc0ad7435a702b42054ba0a964252a82a510d49412918151e84a35032ba065680cac81958be2ac065544caa01951032740a4d82c3500866010ba02164042a808510105c120881eb786d6b0dad41b59c3eb303d63078de0f1b8263584c6a098ce1f1981e3183c62098be1b178262e83b6f056d61ed9c15b186b5f056b61ad5c15a984b4f0969a0ad2c15a484b47bc68a0ad0c15a083a6f094d61299c1d3184a5b0d4b412964252b84a56094a612944252384a460948a0a8fc251d84a3705466065bc0cb581967032c60657c0cad81957032a60653c0ca68194b03294065240ca4019470928c065147ca20194303282064fc0c9d8193a0326e404d80c998192f032560649c0c918086f010d6161a8043380866010c60217c042d80857010a60213c04268084b09094021242c24008470108c0211404220084301082020fc041d8083701066020bc04170082b0104e0208c24110081f010360205c040984b7c116e00e9f01d3c04a74074e00e9b0553204a54172f8065c00c940c924094a81a9a02c3400864b6af81b5c045bc04b740f689689f0453c52274114e00a93289220f1440325032490162804b6c116c00a9b0153404a64054c00a9328122019281d248021b02c3004d6e07ada131a43630d736d096ca129b8453683a5e074a412918252288a3a9e46c125b80cb10193a1c26c064b40c95089260324a32490043704862070b4021582c2c0085411adc0f5b41e3683c69098ca0f1841e2e8ac55aa6da0ada691b282b61074da1a9a41d3283a610f4b20e944252684a45114741e8d80cb681969032ca065840c9d0d136010da021a4043280861070b40215804170582203270264d0263603b601326802d404528058501326806d30952603c6ea68d5491981e3102c5e058b413158162902b6aa26cc0ad6a81ab08b4e0569a229aa793302a4d0d4920a914152088a3905462065340ca50194903291385180ca28994403282064e8149b0586a010cc0213404248084501082020e404188082e0b0440f5bc36b5dc56707ac60f1bc1635d9467058c61b17c162dd8457058a60edbc3db588b6a096cf58d981db184b5f0d6bc12d7425ab84b550d6a61ad4815a788b4b1169412d1d41a302b43074de0e9b8453588a6a114cf509981d3183a62094ae12958252a82a4f0549c2292c452508a479a48c0a90c152106a3f0d47c1a8f40cb78196b032ce0658c0caf8195b032ae0654c0ca78194b032940651c60a3019430327e064ec0c9b819330325e064b40c958192a03252064a00c93889260324a3a4900c9181921010de021ac2c3500867010cc0218c042f8085b010ae0214c04278084b0108e0210c041f8083e01076020dc0419858320105e020b40415808290104e020940411808210103e0206c040b808130fad41f5981e3707c6a0f8cc0f188162f08c5a058ac0b1481db702b62056b528d5825a302b450f4d412998252682a490548a0a904151e84a350329a065240ca2819410327a064e8149b0193516268161a804330084d010920211404208082e0904402d7016b608d6805ac80b58251ae02b50094d822980043605860010b8161401eb783d6e09ad61f5a826b384d6607ac60f5881e3786c6b0f8d41f19c3e3303c63098be13178462e83b6f056d61ed9c15b184b5f966ba0ad6c15ac84b57096aa0ad4c15a886b4f0569724d1c15a183a6f094d61e9a8253384a66074c61297c252f04a5d0949e12938252584a49094861a908252082a3f09476d08e8251b84a3605466065bc0cb581967032c60657c0cae8195b032b20655c0caa81953032a20653c0ca58194703286064fc0c9d8193a0326e284d80c998192f032560649c0c918086f010d6161a8043380866010c60217c042f0085d010b80216c042c80857010aa0214c2429008510b0a00213c04258084701086020fc041d8083701066020bc04170082b0104e0208c24110081f010360205c0409891348eaf81b5c025be08b708c4f81a9e1f93a06a70074d90c99015263e24410288265700ca802d600e268075b0042206d6e07ada0f1b4263483c65078c21b1641e28c436d056d2fcd9415b083b5d866aa0e9b43d3483a65074c21e9641d2884a4d0d4941a9182522c216e032da265b00cb481965032c4065840cb00195d032aa064e8309b0086d010d20219404308085d070b402158042a808540105c1608828a20083c0b0601318045300996c032c0104d0043605860 17 131071 7 127 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9280c8e0e47011896845041e0a0613020280813ee2df602f6897b403d805e50eb9735a842c028ebea750131921860cc1044ca82640130048c18450221c18f63002f20002 0x2b5402d6003c5006b5806c5e02c5902c5202c5103b5e02b5902b5202b5103b4e06b4903b4203b4104a3d04a357c15e019520193d019350083e058320082e0582202d6e02d6d03c6e06c6903c6203c6103c6003c5e8045903c5203c517f36e06b697e36206b6103b5d03b5a03b567d3557b35402b4e02b4d04a4d04a450194d019450385a008560084e058420082e058220085c0585008d6c7726804a6401958791540086c058600585800854722540e92400c5008a507736c08b6004a647625450244019280e9240086c05860058280082400b5c08d6c7446c4a36c04a5c712500086c058600085c058507225c08b687136404a6c0086c058600082c0582003d6f03d6e9056b8f56a8b5678956603d6303d6203c6f06c6b8746a854678146603c6302c5f02c5e02c5d02b6f02b6b02b6a02b677a36602b6302b5f06b5e02b5d02b4f06b4e02b4b02b4902b4302b4202b4103a6f6d26b6126703a637825f04a5d7525b08a597325704a557025308a5106a4f5824b4924706a4302a3f02a3b02a3702a330196f0196b01967019630195f0195d0195b01959019570195501953019510194f0194b01947019430193f0193b0193a0193702936019330192f0192b01927019230086f0086b0586a0086700866008630085f0085e0085d0085c0085b008590085700855008530585200851058500084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823058220081f0081b008170081308b5804b5406a5c08a5807a5406a500082c0582008b6804b6407a6c08a6807a6408a600086c058600082c0582003d6f03d6b03d6703d6303c6f02c6b03c6702c636e45f02c5b6d45702c5303b6f03b6e03b6d03b6704b6503b6303b6204b5f07b5b08b5a04b5707b5607b5302b4f07b4b08b4a04b4707b4602b4303a6703a6604a6507a5f06a5e07a5b08a5a07a5707a5607a5306a5202a4f02a4e07a4b08a4a07a4707a4602a4302a4203a3f03a3e03a3d0196f0196b01967019630195f0195b01957019530194f0194b0194a0194713146019430193f0193d0193b0193701935019330192f0192d0192b01929019270192501923019210086f0086b0386a0086700866008630085f0085b00857008530084f0084b00847008430083f0083e0083b0083700833058320082f0082e0082d0082c0082b008290082700825008230582200821058200081f0081b008170081302c5c03d6e03d6a03d6603d6203c6a03c6604c5604c556335d02b596b35502b5102b4902b4103a5d04a5903a5503a5104a4d04a453623a04a360195d0195901955019510193a121360386a008660085d0085900855008510082e0482204b6c0996c0196001c5c11a4402d6e03d6a02d6602d626345d06c596945506c5102b6a03b6604b5602b556534e02b4203a5d02a5902a5502a515724a04a4602a3d04a356815e0195d0995c01959019550195201951019500193a029360386a008660085d0085900855008510082e0482204b546647c04c7804c7406c706537c02b7008a4804a440b97c019700087c05870058580085403a440084c058406357c04d7804d746257008a5804a540b97c019700087c058700085c0585003d6f04d6e03d6d04c6f6a46d04c6b04c6904c6704c6504c6306c6103c5f03c5b03c5703c5304b6f6736d02b6b02b6904b6704b6502b6302b6103b5f02b5b03b5702b536434f02b4b6134702b4303a6f03a6e03a6d03a5f03a5e03a5b04a5903a5303a5203a5104a4f04a4b5624a04a4704a4604a4302a3f04a3b3523a04a3704a3602a330196f0496e0196d0b96c0196b019690196701965019630196201961019600195f0195b01957019530194f0194b01947019430193f0193b0193a0193711136019330192f0192d0192b0192701925019230086f0086e0086d0086c0086b008690086700865008630486200861058600085f0085b0385a0085700856008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823048220081f0081b008170081301c5c10a5c 17 131071 7 127 11 2047 20 1048575
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x86c24320a1606f8a57bc13d219e012b6745b002d8015234a8814ad317db4b11a46a423009140888043d8d1ec00ae9057001e9a0ec1054442902140109810049001020001 0x3b4407a440c9441a13403b5c0c95c02c600ca5c7c23406d6e02d6902d6202d6102d6003c6e03c6d9f45e06c599e45206c519d36e02b6902b6202b6103b5e02b5d02b4d02b4a7d34602b457b34407a4d07a4502a3d07a359c16e019620194d019450193d0193a0293601935181340082e0582200d601713407b7c08b7004a749a26407a441614408b7807b7407b4404a7c02a4c03a4415144019280c92402d6f02d6e02d6dae46fad46da946b06c69a546789465a046306c6103c5f03c5d03c5b03c579b45503c5302b6f03b6e02b6d02b5f03b5e02b5b02b5902b5302b5202b5102b4f02b4b02b4a02b477a34602b4307a6f04a6d9926b08a6907a6704a659826308a6103a5f03a5b03a5703a5307a4f5924b07a474524302a3f02a3d02a3b02a3707a3502a330196f0196d0196b01969019670196501963019610195f0195b01957019530194f0194b01947019430193f0193d0193b0193a01937029360193514134019330192f0192b01927019230086f0086d0086b00869008670086500863008610085f0085b0385a0085700856008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823058220081f0081b008170081306d6e03d6d9646e06c6d03c5e06c5903c5203c5102b6902b6102b5d02b5506b4602b4504a4d04a459516e019620194d019450193a029360385a008560082e0582201d6c06d6e03d6d03c6d02c6902c6502c6106c5903c5102b6d02b6902b6502b6102b5d02b5502b4a06b4604a6d08a6904a6508a619316e0196d0996c01969019650196201961019600193a029360086d0086900865008610385a008560082e0582203d6f06d6b06d6a06d679456603d6303c6f03c6e06c6b06c6a06c679246603c6303c6202c5f02c5e02c5d02b6f02b6b02b6702b6302b5b02b5a02b5902b5706b5602b5302b5102b4706b4602b4503a6f6e26b6426703a6306a5f06a5b06a5706a5306a4f04a4d06a4b08a4906a4704a4506a4306a4102a3f02a3b02a3702a330196f0196b01967019630195f0195b01957019530194f0194d0194b01949019470194501943019410193f0193b0193a0193702936019330192f0192b01927019230086f0086b0586a0086700866008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082e0082b0082700823058220081f0081b008170081303e7c0ae748457403c6c02c5802c508037406b4c02b400086c058600084c0584003d6d0ad6503c660ac6503c5e02c5a02c5602c5202b6d02b6502b4d02b4902b4502b4104a4d08a4904a4508a410194d0194901945019410193a029360386a008660084e0084d0084c00849008450584200841058400082e0582200c580084c058400085c0585003d7c0ad6803d608e47c8637c8d27c8c2700b97c019700087c058700085c058500ad6e03d6d0ac6e8a46d0ab6e02b6d0aa6e04a6d04a6c08a6904a650aa6208a6108a600a96e0196d0996c01969019650196201961019600193a029360086e0086d0086c00869008650586200861058600385a008560082e0582203d6e03d6203c6606c658845e06c5d02b6a03b6606b5e02b5d06b4e02b4902b4202b4104a5d04a550195d019550193a029360386a008660085e058520082e0582200c680584003d7c02d7802d7402d700ad6803d6006c6803c608637c02b707d36406b4c02b400b97c019700085c0585006b4c06c5c02b607c24406d6e03d6d03c6e02c6902c6202c6102c6003c5e8445903c5203c518336e02b6902b6202b6102b5d02b5a03b5602b557b35406b4e02b4d04a4d04a458216e019620194d019450193a029360385a008560084e058420082e0582202b4802c58 17 131071 7 127 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xda26a1f19b0d9a0286288189800380007e047d026aa52f772a0a192218811782170114061302120210830a8c0a800a800982090101100002 0x3d6d06d6502c6e02c6a03c6602c6203c5e02c5a02c5602c5202b6a03b6606b5e02b5206b4e02b4d04a4d08a4904a4508a410194d0194901945019410193a029360386a008660084e0084d0084c00849008450584200841058400082e0582203d6f03d6e03d6d03d6706d6503d6303d6203c6703c6606c6503c5f03c5e03c5d03b6f02b6b03b6702b6306b5f06b5d02b5b06b578735502b5306b4f06b4d02b4b02b4906b47ba34502b4302b4103a6f03a6b03a6703a6306a5f06a5d06a5b06a5707a5506a5306a4f04a4d06a4b08a4906a4704a4506a4306a4102a3f3a23b07a3702a330196f0196b01967019630195f0195d0195b0195701955019530194f0194d0194b01949019470194501943019410193f0193b0193a0193726136019330192f0192b01927019230086f0086b0386a0086700866008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082e0082b0082700823058220081f0081b008170081302e7c06d6c02d6003c6c02c6002b780ab749d35483344b417c019700c96c0196001d6cb325403d6d02d6902d6502d6103c6d02c6902c6502c610ab6602b6502b5a03b5602b4a8634604a6d08a6904a6508a613923902a31b716e0196d0996c01969019650196201961019600193a029360086d0086900865008610385a0085600839008310082e0582208b7807b7407b5404a7c04a5c03a54b117c019700583001d6801d60b326401d6801d60b325c02a50039440582001d6e01d6d01d6c06c6e03c6d03b6e03b6d03b5e01b5203b4e06b4903b4203b41b426d02a690aa6502a610ca5db225503a4d9c2459523d822350796d0a96907965b11610793d079350086d0086900865008610384a008460081e0581203d6f06d6e03d6d03c6f03c6e03c6d03c5f03c5e03c5b06c5903c5303c5203c51b836fb636d02b6b02b690ab678936502b6302b6103b5f03b5d02b5b03b579b35502b5306b4f9434d02b4b853478134502b4307a6f04a6d0aa6b08a6907a6704a65b526308a6103a5f03a5b03a5703a5306a4f07a4d5c24b07a4707a4506a4302a3f3723b07a3702a330196fb016e0196d0b96c0196b019690196701965019630196201961019600195f0195b01957019530194f0194d0194b0194701945019430193f0193b0193a0193724136019330192f0192b01927019230086f0086d0086b00869008670086500863008610085f0085b0385a0085700856008530084f0084b00847008430083f0083b00837008330082f0082e0082b0082700823058220081f0081b008170081306d7c02d6802d60ac4780ac749f46403b5c02b507f3442313403d6e02d6a02d6602d6203c6a03c660ac560ac5502b5d02b5902b5502b5102b4d02b4504a5d08a5904a5508a515b249472410195d0195901955019510193a029360386a008660085d0085900855008510082e05822a445400d602213400b60ac57c06d700ac74ab464aa3442113400c6c2013400d680996c0ac6ca34601f13406e7ca857c0ac6ca2460a737c07a7ca62700b97c019701e1340087c05870a446ca32601d13406d78a25749e5648a47c03c6c02c647e35402b4803b44a124807a44019480c9441c134058480084403b4c1b134 16 65535 7 127 11 2047 20 1048575
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_5 (Nat.sub p 160)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x174d14062dd836fb72dd60db6c131d8a6db34b962956c4b0d816e018af311be6236d557caa8c954d126235d357ca66f94c9c26233d1c6ca34c1435d285244c4639c8bd3914a71b74e16e988ab349926135cc263016af2b1ba54b749566932dd2519805a7b856b70ad5191f2313e4627070acf151b5c2b34445e708d50cdf1c233c1459826dd045b9c2333dc597b6dcf6d89edaabe15e7b6a8e0d99e4aa3825f766d8ec951c12dba46c704aee4971c5b2382530168edb17db62b80a5b6b6aac31b5a22ab415e616dacb1f195be30b4f62af8c55c185a380a575f2acbcd140527a6d675aaf8b49f13633a6c57576da9ad9955b6a6a664e8d49d19939b3273564e4cc9c519352300a4b496ba94d7125a380a4746af88c9f0f633a136d426aa845b8f5331f46a3e8cc7cd98f52300a433b4a8595ace23e1c27c2cace6d1b4b1b316356328da645b8b13316d6a2d8d45b198b5331625601476544d8a22d1425a0146e0516c95b101457156be44d5055ad8fc6c1f2c02ad5c749c0ab531969c32d0865290ab45172a82a56c54a981256022b6251b408ab8114f0d6cc1a99834b30114b0b4b80451c24b601b66074a80659811ad02356032680450c049b0003f 8 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 fullMask g_30 ep_30 187 bds_30 (dagTraceF fullMask rootStock 9 f_30) (cur_30 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 187 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 187 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 187 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 187 (dagTraceF fullMask rootStock 9 f_30) cur_30) i = true := nj_30_5
theorem lb_30 : LowerBin fullMask rootStock g_30 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def wg : List Gate := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.and, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3903367304 * 2 ^ 32 + 3900745856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3903367304 * 2 ^ 32 + 3900745856)) (11 - 1) := by
  rw [show canon fullMask (3903367304 * 2 ^ 32 + 3900745856) = g_30 by decide]
  exact lb_30

end PEqualNP.Outside.L_meta_84349

theorem PEqualNP.Outside.L_meta_84349 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903367304 * 2 ^ 32 + 3900745856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903367304 * 2 ^ 32 + 3900745856) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_84349.table2_from_lowerBin (3903367304 * 2 ^ 32 + 3900745856) 11 PEqualNP.Outside.L_meta_84349.root_lb PEqualNP.Outside.L_meta_84349.wg 16 rfl PEqualNP.Outside.L_meta_84349.wfits PEqualNP.Outside.L_meta_84349.weval
