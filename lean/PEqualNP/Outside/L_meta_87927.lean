import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87927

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

def m_1 : Nat := 0xa000a000a000a
def s_1 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_1 : Nat := 0x20002000a
def ep_1 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xc000c000c000c0
def s_2 : List Nat := [0x40004000400040, 0xc0000000c0, 0xc000c0]
def g_2 : Nat := 0x40004000c0
def ep_2 : Nat := 0x40008000000040000000800000000000000000000000000000000000000000000000000000004000400000
theorem epk_2 : ep_2 = edgePack 0xc000c000c000c0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc000c000c000c0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xc0c00000c0c0
def s_3 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_3 : Nat := 0x40000040c0
def ep_3 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_3 : ep_3 = edgePack 0xc0c00000c0c0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xc0c0c0c0
def s_4 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_4 : Nat := 0x4040c0
def ep_4 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_4 : ep_4 = edgePack 0xc0c0c0c0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_6 : Nat := 0xc0c0c0c0c0c0c0c0
def s_6 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_6 : Nat := 0x40004040c0
def ep_6 : Nat := 0x40408000000040000040800000004000400080000000000000000000000000000000000000004000404000
theorem epk_6 : ep_6 = edgePack 0xc0c0c0c0c0c0c0c0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_3
  · exact lb_4
theorem sub_6 : ∀ b ∈ bds_6, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_6_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_6_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_6 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_6_1 (Nat.sub p 32)) (cc_6_0 p) (Nat.blt p 32)
def f_6 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 43 bds_6 (dagTraceF m_6 s_6 6 f_6) (cur_6 0) s_6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_0 : treeBlockF 0 32 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 43 (dagTraceF m_6 s_6 6 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_1 : treeBlockF 32 43 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 43 (dagTraceF m_6 s_6 6 f_6) cur_6) = true := by decide +kernel
theorem nj_6_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 43 (dagTraceF m_6 s_6 6 f_6) cur_6) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_6_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_6_1 h1 h2)
theorem nc_6 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 43 (dagTraceF m_6 s_6 6 f_6) cur_6) i = true := nj_6_1
theorem lb_6 : LowerBin m_6 s_6 g_6 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xaa00aa00aa00aa
def s_7 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_7 : Nat := 0x22000200aa
def ep_7 : Nat := 0x2008800000022000000a80000000000000000000000000002000000000022000200000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaa00aa00aa00aa g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcc00cc00cc00cc
def s_8 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_8 : Nat := 0x40044004400cc
def ep_8 : Nat := 0x40008800000040000000880000000000000000000400000000000000000000000000000004004400440000
theorem epk_8 : ep_8 = edgePack 0xcc00cc00cc00cc g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf000f000f000f
def s_9 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_9 : Nat := 0x500070007000f
def ep_9 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000005000400040000
theorem epk_9 : ep_9 = edgePack 0xf000f000f000f g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf000f000f000f0
def s_10 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_10 : Nat := 0x100070005000f0
def ep_10 : Nat := 0x40008000000060000000a00000000000000000000000000000000000100020000000000010004000500000
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff000000ff0000
def s_11 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_11 : Nat := 0x15000000570000
def ep_11 : Nat := 0x42000000000000000000000000000000000000000400000002000000100000000200000015000000540000
theorem epk_11 : ep_11 = edgePack 0xff000000ff0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_11_2 (Nat.sub p 64)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 64 bds_11 (dagTraceF m_11 s_11 5 f_11) (cur_11 0) s_11 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 64 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccccccc
def s_12 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_12 : Nat := 0x44444cc
def ep_12 : Nat := 0x40880000000000400088000000000400000000000000000000000000000004444400
theorem epk_12 : ep_12 = edgePack 0xcccccccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f0
def s_13 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_13 : Nat := 0x105050f0
def ep_13 : Nat := 0x40a000000000004000a0000000000000000000000000100000000000000010505000
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff00ff00000000
def s_14 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_14 : Nat := 0x15007700000000
def ep_14 : Nat := 0x62000000000000000000000000000400000000000000100022000000000015004400000000
theorem epk_14 : ep_14 = edgePack 0xff00ff00000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xffff0000
def s_15 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_15 : Nat := 0x15570000
def ep_15 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_15 : ep_15 = edgePack 0xffff0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xcccccccccccccccc
def s_16 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_16 : Nat := 0x4040444044444cc
def ep_16 : Nat := 0x40408800000040000040880000004000400088040404000400000000000000000000000404044404444400
theorem epk_16 : ep_16 = edgePack 0xcccccccccccccccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 7, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 7 f_16) (cur_16 0) s_16 7 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 7 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f0f0f0f0f0
def s_17 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_17 : Nat := 0x10101070105050f0
def ep_17 : Nat := 0x40408000000060000040a000000060004000a0000000000000000010101020100000001010104010505000
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f0f0f0f0f0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 7, g_6)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 7 f_17) (cur_17 0) s_17 7 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 7 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff00ff00ff
def s_18 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_18 : Nat := 0x150077005700ff
def ep_18 : Nat := 0x42008800000062000000a80000000000000000000400000002000000100022000200000015004400540000
theorem epk_18 : ep_18 = edgePack 0xff00ff00ff00ff g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_9, s_9, 5, g_9), (m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_8
  · exact lb_10
  · exact lb_9
  · exact lb_7
  · exact lb_14
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01ea27a01622580160054114434e0cae301a8001 0x1c5e1c5d4b5e1b5d4b4e1b491b421b416a5e3a5d3a5c2a593a557a522a512a501a3d3a35095d095909550951094d0945093d0935092d0925a05d585940555851183d30355c5e4c5d835d1b5943551b516a5e3a5d3a5c2a593a558a522a512a50095d095909550951094d0945092d0925485e485d484e584948424841583a2036382a3826081a08163a5c2a50515c09504b502a5058501b501a5029504c5e645a44564c521b5a33565b4e1b4d3a4d2a493a452a412a391a31094d094909450941093d0935092d0925585a2056184e184d183e5839183218311830282e2822081a08164b4f1b4b93471b433a4f2a4b3a472a431a3f2a3b3a371a33094f094b09470943093f093b09370933092f092d092b092709250923484f584b70474843183f583b10371833282f382b38272823081f081b08170813001f 14 16383 6 63 11 2047 16 65535
def f_18 : Nat → Nat × Nat := unpackForestF 0x141745a3c35d108e51694ae145626ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 11 bds_18 (dagTraceF m_18 s_18 7 f_18) (cur_18 0) s_18 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 11 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 11 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 11 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffff0000ffff0000
def s_19 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_19 : Nat := 0x1515000015570000
def ep_19 : Nat := 0x42000000000000000000000000000000420000040400000402000010100000100200001515000015540000
theorem epk_19 : ep_19 = edgePack 0xffff0000ffff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_19 : ∀ b ∈ bds_19, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 6 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffffffff
def s_20 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_20 : Nat := 0x155755ff
def ep_20 : Nat := 0x40a800000000004200aa000000000402000000000000100200000000000015545500
theorem epk_20 : ep_20 = edgePack 0xffffffff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_13, s_13, 5, g_13), (m_12, s_12, 5, g_12), (m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_13
  · exact lb_12
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c022828906240890210583060c08301f465b896c05b016c05b016c05615580560140650013824e013414b08b5e01b0001 0x185100a9e09a4401a4803940489a00d4802a9834510312e0154c172880c4d0020c0b01402a982652848a30043d0086a010b402128f35e01ea403d280fa30ea5a1c4ac038f8071e8123501c643657864ad0c156152a4055380ea68154c03a940751850a28894402a84034d8089a80d2e01a5a0113402228043d0086a01074020c80415008221ad700ba80625c0b0b8011400b2604a44064680349002140402402ea00c94007280154c00a781ed7839ad05356076a405d380fa501f4602e8403968152b0164e01c84048f8071e8215a032ac034f8069e80d2e022520348806908044d0088a010f4021c8043500862010b40212ce34f02e972cd1c0ba1c8a4f01c971691c07218163f01c76078dc0719c314f7d296c851cf4a18153f2e2763e4dc0a9980d2f102560249c06918044f008960111c02218043f0087a010ec021b8043500866010bc02168042b0084e0109402118041f008360105c02098001f 14 16383 6 63 10 1023 19 524287
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a219a4640988260097c15f017425c057005c015c5560558056014062e88b802e00b802e00b802914a4029008c6230084221008011e0801e 0x238a6c614a8a28d10516181ec20358205afc096f12ecd25ac44ad80956f8af5e15d0529d7453414a63314ab828d6c516c8a2029420327d5c4f40c9e1513aac26d4c4d6889a01932a025d344b40426808450107a020d4040e8081a0103202062400b008157c0280204558a20193c624680a49015a83012405290064f1c09a2b35c48288064f1a89a0081868028064f188a5301460107a020d4041680825788bc0b14815a683b45764b4e8958152702a4d4048a0a909c8af3715a6c2accc54814a3201450327c0e4f40c9e0393a0726cc84d5789a019320525c0a4b40426808450107a020d4040e808190102a0204559ae2a25c034a0a4170042824344034709c8d0149a008384c06890d400d2802b5001298064f16a2f2c45a508ac9514815ad233564069c0ad341d2681a490748a069040d1c81a31442b48455814a70294d0527c804e41499029310109a021240422808410107a020d4041680825 14 16383 6 63 11 2047 19 524287
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd556a126903d9e0cd64321909e4c1b8d068341309048241202e10080402010048201001 0x3548e0a245101e795534010c4c0501699613ca89a4f4b004312c149ea55a518047a02350116808941e9961440c9a008625029554ca8a201cf272580218920a4e52a928c023d011a808b4044b3d449c9a00c9230291c5c98264b112507924348c160087200490034 9 511 3 7 9 511 17 131071
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf235b7ab0b580a424d16681340902c8022091007e2be05e82f407a03d01e80e056e0b701b80d816c032103581800420200004000 0x294c241440193c06134008187f0148525e8425d702554d2523b24a222461d23a0423682156701550294e3714a81146029420193e1913a80136019327e12e4d12d0084d008450083d008350082d008250081d00819008150081102b5c7825c732506f05c008500083d008350082d008252b35c7725c03a506e05c0085001b5c7825c772506d05c008500083d008350082d008257335c03b500c25c6c05c0085000b5c0095c00c5c6f25c6e2506d15c6c1506814c6814c6a24e692426714e661427045e5045d7c35e7b35d7a35c02b59283557935202b5102b507625e7525d7425c01a590a2557225201a5101a507115e5f15d7114e7014962142601413a13a211361c12a031266b05e0085d6505c00859008550085200851008500084d008450083d008350082d008250081d008156315c5a13452124450146115c44014 13 8191 6 63 11 2047 20 1048575
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb802cc59772542940640490023c16f81bc06f01bc06a1539c4d0524447091c046049a02600902240088208681c1060418000180000000000 0x2b34c9f24c01a409e04c0084002c5e02c5d02b5a02b599b35602b519b34602b4503a4d01a4903a4501a4101a3901a312d14da01499d145331413c139029310084d0084900845008410083d008350082d0082500b5c01a5001c5c0084d008450082d008252414402c5e02c5d9b35e02b5d9b34e02b4902b4202b419a25e03a5d9925c01a5903a5503a5201a5101a5002a3d03a359815d3715928155971510293d231350085d0085900855008510083d008350082d008259434c02b400c24c9304c0084001c5e01c5d03b4d02b4903b4502b4101a5a01a598e25601a518e24601a4502a3e01a320f14d9514992145151411e129019210084d0084900845008410083d008350082d0082502b5c0083d008350082d0082500b5c02a500613401c5e01c5d9035e03b5d8f35c02b5903b5503b5202b5102b508e25e01a5d8e24e01a4901a4201a4101a3a03a368d15d191590a1558c1510192d051250085d0085900855008510083d008350082d008258a25c01a508835c02b507e45e5e45d2d34d02b498934502b410f24d01a498724501a418515a84159711565e15171146821450085d008550084d0084900845008410083d008350082d0082563144611542b35c02b500c25c01a508305c00850 14 16383 6 63 11 2047 20 1048575
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_5 (Nat.sub p 160)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x4e9499e4993c13274a280b4f9769d2e97a5d2e4b95d972a202d1e48a4c9b4c93099245140527c635e8c6b91893a30aec61510148f149721da2c435c8748a0253df92f3f25d830b8fc559f8a33f1367f028fc4b804a5b2b5e656bacad7195a93ba5c774a0ca979952eb2a5c736b8ca94994a7329496c4b8d8941b0ae36150650bccc93999213414c6629ccc509942e00947632b87c95984ae1f2553e2bc7c574f8a69f1463e28ab4518f8a22c1443e27a7c4d950a62a1443e26aa4518f89a1f12e4e2889c4d0f896a484c49088920f1241a1f0163f29a7e528fca31f9453f07a7e0d4fc16a00343f04a7c05004a197c5e2f4b45e958bcaf1c1342f2b45e558d09a1a0142f2a45e4d4c0a5181462f268024ec822f1045a296b852970a42e10456264684c0d0822912350206ac4056880ab101390126e22d78452d08a56112bc3451044ad08956162882c05044a908945122942451844a20092b026bc04d682dae05a5c0b0b804d58212204024026a40c940092b0115a022ac044a404938001f 8 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 161 bds_20 (dagTraceF m_20 s_20 7 f_20) (cur_20 0) s_20 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 128 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_4 : treeBlockF 128 160 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_5 : treeBlockF 160 161 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nj_20_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_3 (fun _ h1 h2 => treeBlockF_at nb_20_4 h1 h2)
theorem nj_20_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_4 (fun _ h1 h2 => treeBlockF_at nb_20_5 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := nj_20_5
theorem lb_20 : LowerBin m_20 s_20 g_20 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xaaaa5555aaaa5555
def s_21 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_21 : Nat := 0x155500025555
def ep_21 : Nat := 0x2400000000000000000000000004000020000000004000002000000001000000200000000000000000000
theorem epk_21 : ep_21 = edgePack 0xaaaa5555aaaa5555 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2069034819c2ce06703381942ca06503281940c41da22d01680b405a02d01680a8354029834c0a6053029814c09e229980d0001 0xea4c01c2500325300609e00a94001426002648007c2700f04201b07c0340c805c1700b0220040340240580402e00785400e09801a1100301e00581c00304800c1500142200203400302812e578258a904914e09128411a4f82309900412d00225410e4982149284205e0830ba1041701f02d03c8560780aa0ce1501802902f84e05c09a0b61301542502904604f08a07c1100dc2101b03e03107a0600f00a81d01383602206a0220d00281900482e00805a00e0780080ed1cb4fa16697402d1e741a1cd8a4f9824972d091e4c921c8023f8bc4771228de10919c1394f808296f8c51ddc8a1ba813f72a276db04dd9cc99b2512f61d256b7649d51491a8684f4c509694011d17c21a0883f3b10766f60dcc841995e82f2450563fc09c62c118ab81f11f03613605c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc6c361b0d86c36156a8542a150a841601008040201005aac16083402010080130804002 0x2604e9610a403e8e0ca202e86088281a7e059e85c78151d84c740f1c83470071a85c68151984c6411158345e17170545a1316044560d148302e0b140204c1712854481311844180f0201c428e10138 9 511 4 15 10 1023 18 262143
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0bdb8b8b8b8b8b89590907b78784e48483a3838382a2828281a1818181803 0xbc172e854b0111983c480d2d05cb2152c044ae0f2b034a8102403ca60c2885ca0151d84c640f118340a07272389a4e2524c924a2314c8a4f21140824c20120 8 255 3 7 10 1023 18 262143
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9425081600801d35d9705c15254150541324c1304c112441104411038c6818060180601806001800 0x4085480098fe111f81e3e8347b0a0ea131e8203305c5d098a0110d01e1283406038ee8e1d89c39a4c72250de531b89e359406a260d2481d4273a0427107ce00c9b4173602206034d0059982e3284c64088c60f1881a3081c 10 1023 4 15 10 1023 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe206d136031a6861c00e000e866c2330d806c0054326111868034001a18b084c32018d0c6801870c005042800050000000000000 0x502504fa404f2300182c0182c8d25e8ca5a8ba598b2588825687a5286a5185a508324e82a4a80a49802487d2467ca427aa4179a407723e76a3a73a3973238702366fa326ca316ba304e12e0392d6505a628565c04a598465303a508364e82e0482d4e81e4e01943812428113b84427034108243b04426834100244d3484ca483a8544c044260340f8243d054258440f0343d81439844250340e82439044248340e0244ab5c4a2383885424044498340d82438054298440d0342a01437844230340c82437044228340c0244825c47a4c36854220440b8344702436054218441403414814210440a83435814350440a0342081434844200340981445a504524044a30340541f844090344402c4302c408542f04c288441a83c13034 13 8191 6 63 10 1023 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8dc62311881c01acd068341a0b451249048040200d668341a0a650130804020100100000 0x304a060130bf2417a502f0985d920c44a18690309185f054ba069720b2dca85b140b526168482ac2257814ae08954052b42254834af2815c4c2b49055940aa26152482c92858a40b046158152a0225382ca52a1485028c9851120 9 511 3 7 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a0a8246901c86898258960581604cd304c13040d00298a0280a028064108220080000000 0x379ac6eb50dc691b6d03689e4f03cd40958c11b081d5a0369e05d1208ac00d6c016d30899e0d3381a69014d10699a0534ca069130d12419e503389866920d64a1aa903511868044cc069960b324a864140c72618c482f41a60814c0089780d2fc225d814 10 1023 4 15 10 1023 19 524287
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a091a1384210841b66c1384c1304c130394e0380e0380e0380952409024090240900d803 0xff458fe450f634cfd24cfc240fb04cc3048b5044b6014f8358f7350e9348db340f613c9f03cd504ac7046b103aa40369f02e8a022c301af4016f225cf1254f024cef244e823cec358eb350ea348e9340e813ce5358e4350e3348e2340da23ce103cb0038a2034a3014 10 1023 4 15 11 2047 20 1048575
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0ac2b099660982158421084210842106d98360126480a8280a0280a015450140501400500000 0x4611723c6911d3448e12446c912086b0f8350761a4378d02302790e45c8a9ae450d42264b9122508882e358161900a8c9014819ac3dcd41d6690dd3408709e2800f188094b70465901d2940d94005c8b0226b00d43005a146b909354811a64208e20e46904358819a83a8d21b86810213c 10 1023 4 15 11 2047 21 2097151
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e83c0f80f01e03c06e5dc1b83706e0c8b90320621c4188310620b0b602c0580b01396704e0983019a301a 0x9e9549db5c9d3549ca389c2341c0389b05c9a8549a03c998342a01c981449725c96a549624c95a44058289485c940549384c930441481c91934872588c2507b248812406d238742303305c408541d84c2c0440603c15834aa15aa9956a814aa7946a613aa5936a512ea492d4e12501122a205e9f85a9f0569e0529b84e9904a98846978429503e9283a9203691032908264e0259001e0101d 11 2047 5 31 10 1023 20 1048575
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d0ba0740dc7b835137a6c0d8181ac2580b0131a22440880e19822c2504a0140280500528a014028050005 0xaf1485c814ae25cada4c70824ac93853814c515ec495ac2156bf952bf14ebe94abc146b9942b913eb893ab6136b39329012e0412db205eb1052af84eae842ad03eac032a502aa48294e826040214e81690815ab044aa834308144c05c9e840a9054a88341c0144984c98030a7054a6844058144703c918204401443024a4348a3b44a3248a2a4430848a184ca1044a083ca00343d81c 11 2047 5 31 10 1023 20 1048575
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0e9e8e8e8e8c5c0c0c0c09d9891909090906d686868684540402b281a181803 0x2bc0817c458bda285e8932f2480fb04cbb8ae5d8552ea279741345b00a5640c2e06b16f350b71a45b4d01c20796b15cb50aa5a4532d0288a3014b31a459492222089631586580a584d72c0470fb034 8 255 3 7 11 2047 21 2097151
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8024002000fc17e03e05f00f80761b41da00d006803401808c0060030016082e11600a045002801400a0028a1400a00500280005 0xd0354cfb44c693401834cc034cb834cc140cb93009920ce258cda50cd248cca4074230cb03414820ca05cc9854c904cc8844c7954c7144c693401814fdb5afcb56fb34afa346f9239f7231f515af3956f194af0146cf13dc613aef136ee135e6134ac12e46122e205edf85adf056dc852d884ed604ad5846d3042d083ecf03dce82e9102aca82605022c801ec601db1850c435cc3b50c325cc2a508885cc194cc1144c093cc013464814 13 8191 6 63 10 1023 20 1048575
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0d9d1d0c9b3a9a8a8a8a8a89a75707070705450494140392320202020040000 0xdd944dda44dda44deb54de154dd134da024da24cd9928dc35cdbb54db238da838d9024d805cd7854d703cd681cd4134d4234d4234d5344d4944d3934d2a5cd2254d1a4cd1244 8 255 3 7 10 1023 20 1048575
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa06809c67094a419022284610841e3781e0709c0701a2338b12c0b02c0b02c092114401004010004 0xef83cee83ceda34e3024dd830ec244d9824d4020ea944ea13409814e914ce893ce7a44e7234ed24aeca46eba3aeb236ac929e9921e284edd042d903ed3832e802ee682d9181acb016e3824e3a38e3138e5b48e5344e4a48e4048e2824e184ce1044e083ce001c 10 1023 4 15 10 1023 20 1048575
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a1980980884880784780780684680584580502500500500404400400400304300300204200200200104100100004000 0x480d7a3d6b51e3568eda946cd3a33695193468c5a145a97a2a4a51324e88d213fe8f99047b1113d5c49c9c04d61d2630d92d85c92c2417a0e0a50484e814214040f9a107b0102e7fc14bbc089dc042e602052c0d142059fd688f49547f09a3920d1d92a8f69487e82e37a101f86a8f11447dc9a36c0d1d6288f31387d4263540c159258f98247c52a3e0911ef248740247b5aa3d8511eb268e40147652a3d2921e80b8de040799a23ca551e4268da814759223c48e1e1098d4830 12 4095 6 63 10 1023 21 2097151
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cc1e00f2783c1e0d468341a0d05a2a550a8462211088441b0c260301108040120804004 0x75010442572202a90f94c878a20564d1d3060518148711e2460821a6a10cb400ad184300c2166910aa48850a8426521bb04108b548412e41e0f1ba04106b5c8311c4165020a270d4020821a240e93206078d3820810ae40653003278c692c8042e40013003078c681c 9 511 3 7 10 1023 21 2097151
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0c76070080402010072381b2b54da6130984c1f0e2702a140a0501a0a4500c040200200 0xed8208fd2647c9122f468ed0308541245890211080ec8208e9ae472d52384691b8347601046a972344a91423475c18418092254610403075810460d222f491080508b8243760822c6a915a3c8502e374082296b91423881c2044e0e1a804112b448911e416131a7040ea820 9 511 3 7 10 1023 21 2097151
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x92249023071808c0421210108080140020010007c13e01f00f807813421a00d006022f05702b4158084a02001000800400008000 0x13005c97c2a32211228068d68409481e4ba0c25b0b92d0546482631c072584712b938951264a64a2502992793c958274aa10a5207d288329381731c0894d034540169302e49615192098da81c63410016060da470c6934ae9ad572d5ab66955ab46ad11cd608c6ad2bd55952aa0a754c50aa327d5013d7fc9ab184c94c25453126a782f53a1768c0b94485aa1c2b50c1567a0a93b8529d4274e4136610992f04a970234b21164d089250429241b3fe0d64805c9282a91c1305408a4603cc601d911a4486d124248920844 13 8191 6 63 10 1023 21 2097151
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9826098242721c070184601535415045110440f23c0f03c0d2340d0340d0340a3280a02080800000 0x27d2993e13ca0c2750410a7f07d3f0329ec1731e0894e034560166502e4f213278088e401c9ad244ec912384693a05c9cc2a3221120006938a349c0124da9126c0493414499c9a4cc0526448931a349bd254dc91a6b475352369a494cca4866205b00025 10 1023 4 15 10 1023 21 2097151
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x90e0480200789e0781e0709c0701c0701c064d90641723e0f03c0b42c08311040100220802008002 0x5349629f4a92124464c2a4e81325b08900834a711a536092984894b824a4ca25244d29102947a44a391a53492a9948d4b23aa551b5284a6902434682d80412b261528b099450448bc1a38014283099440406502e4e61325a088c781ca151c5084e28149940128 10 1023 4 15 10 1023 21 2097151
def cc_21_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa255a2985442982c8123051027e2bb11c06d82681320960ca8250123151807c43a11b08b0a58024210087042450e1050800a000 0x160a30b00ae46e532bf2798f35ec75a9634d3b196858c25ec5d2ee2a973124b588256c3d2ae0c953034a58124ebfd26dfa932fa4957c246bd522dd8912e94852323e6791edcc4f6da26a7712db6494db0495672436785ab2c2b58412abe08d5183aa801cc040d99e0630102692412ab40788d0254e04c9c41e536132700795e344aec9a5341726f09915834ab0a04841729f0993703ca60264da0f2970993603cae1aa56e4d2960b93584c8901a54e4c2950b91c04c9d81e528172690986d024a4c264d00f2920993383ca44264cc0f2b34a959244ac492520172650990e024a14224b00d2840892b834abda455c922830a8f40449581a558d52882a92a9447000a502112540694004494c1a554d72a94713f854948223c20d2a76893f154974a235a0527d089280349f02249e0d2a54b95224c9ec2a49c111df0494784c9901e51c1326307951354a85a251a17262098ee834 13 8191 6 63 10 1023 21 2097151
def cc_21_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1d028132833e5e2e269341a0c260301648d44221106c2d12890481d0e0702a028000000 0x5c0902df4616e020b75225b88d2e56a172340b852a5bc911f34796d8300309e1c20f2d506969024b501a5a2092d52996a13cb48a65a24f2d74b96b24cb4c225a00d20f04967240904ae59a532cc27964044b141258e112c40496414cb1c9e58a532c42796525cb252658c152c306903024 9 511 3 7 10 1023 21 2097151
def cc_21_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4258942508521078de0781a4681a06098060180589603a0e0380a4280a01cc520c8300c00300000 0x16b04ab30235920eafe06d5202a80c132b60788f0257e25cbed2a3449120c048d7240bb91e5f28c2f74b97b25468d2633e8f2f447179838bc1265de0a2f249d78a42bb91f5da8cae725b6f125a8414b3e086eb4b97525468d2636c8f2e86a973b440311a5c0d12e346971344b7d1a5c6902e24616e820 10 1023 4 15 10 1023 21 2097151
def cc_21_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x84af91e13a26aac5171aa45408a1102203c8780d99742e05c0a91502a0540991301702c05807408610020004 0x640d230c4a8fd244bc91a63e123116a978b447051a59c1530a48978234c25225de8d31c6b984254bb9223ea8d31b07183b54be5a235c8d2c10896b858b342a482111a44a980a4cbdd22408092d70958b046b281d5800daa5055020265700f120049a44a98a24cc4d2242a091c14a18624cc452034a973004997b2446811e61c8e30d0718524cc241461893b0b4858423ec1d195d04b6e124b5102968010b4a97305499822447251e592122bf0891b834c052e600951a248901824 11 2047 4 15 10 1023 21 2097151
def cc_21_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x921c9024811448a045020890018004001f04e457203901c80e017003705b80dc0681ad1d680b405222901480a404a20484104002 0xd0915341154cfc5133d35ccf0d51b62388e08d33a454ce4d132414400c11335034cd45324f13ccdc9733625468c933340446b40a32c044cac0d32c1401044c32b120cc09632f2504089032e238cb48c32a0441500832805cc9c151ae03c8a00d325154c905132313400c0537845add915b7334ddc4d176f249dac9076715ad9055b3814dc8852b62146d8051751144a984ea051365744b891122d2417b4405ad0c15b3e052cec13b3804dccc0fa4a03acc80d9a6032cc40b92f02aca409837022c9807b2201dc38912f4234c34912f3234 13 8191 6 63 11 2047 22 4194303
def cc_21_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ca61982429024084e10841f27c1f0748fe3c0e1380e0380e0308751c0701c0700d0300841104001 0x1afa34d301a6800c35c68927834d68a26b24d041029aba4cd58946a8d1353469af34ad75a36b68f60846aaf139d6098e9413b3f085aa83ed481ee680b9a90449801aca80b6960d34c471a5938d41a469e9234e489a6848d281a69013347079a3034d140e68051340689a0344 10 1023 4 15 10 1023 21 2097151
def cc_21_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045020888214002000e087003021800c0050428010108003821c00e007002841400a005001840c006001080800208100002000 0x37e05c00c1337d03cc90073ac45eea516ba8456e9d14ba335ee80d4b7c34ec98d379d24dbe892632245e7090799239e5c8c79614d5f4524fa145e445078f13de2c4d78605ee0814b7f04ecec1377f03edf00e762032d800c751030af80b9e002253c068b3016de8d1366154de451350044d745536a148ddc17342040dd51537414481c4d1a3044820512a7138dc8131aa0305784b370024db89536d244db049102024da915369144da04d34d014d74d5366348d9417341040d8c1336104c 13 8191 6 63 11 2047 22 4194303
def cc_21_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4c9641209041200e470381b2d868a7d308a44221106c341a0d068261048040120804004 0xd700c39f35ce78d5191344d6c10237034e6c9719124c7880c39a028894d139824cb040f1a9020d680c359030e54573941541605139313ce484d3580402d80539034c4c00c38e450160d038d240e301038a348e2494388248e1c52340030e151538435ce0c1333f030e049700324cc908f380128 9 511 3 7 11 2047 22 4194303
def cc_21_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204d126813409614b025812429204122002fc17c096a0b005802c016009084802208c1448624012009004801440808400008000 0x3bf05c77c0a86b80f19180e3bc238776270ee0930d98943ba04e772084edc0f9918192c302e76c0445440685d00b0380181ec490c905120722d40d45681469b024d1604124c042418022bcffc549fe0a73f914d6f828ac885096109f1e31322a02542e0499fb82f3f605d7ca0b8f88169f002b3df0557ae0a8f50149e982337c0457a207cf380f5e081e25e03a78006cef40d5da81a1ac03276805c4c80a9d981305502276403cc88075d81a23af24875c488eb4111af8183a6344756470ea88d1af02038a034744680e14101ae8183a634874a490e10141d20243400307448a8e84d31c482e33f030 13 8191 6 63 11 2047 23 8388607
def cc_21_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02c0a8aa0a82a0a0a0880200711b16c18360180511404892048120409004010034cd02c83800c00 0xf791c7ba4e3da499ec928f70277b610bd807d92832b18173ca089520345f016ca02e7ac0f3d5069a681cc9018790d33d2688d1244f402e79e1537d08914034bd11a79a0d3ca689e4834f18a25be4d3c5029e1b4498d1a798d2bcb68de423dbb51af8e4e7c4263e103ddf41ab6a0c2c3058f2020 10 1023 4 15 10 1023 21 2097151
def cc_21_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xccb12b16a2a0a358c203711c0701a2681a068182601806018060153541504c8b82c0b01d07010c04 0x3da044ee0093d90446cc093fe35cff48e3d8054d8c0d3b7024fa0133c303cf9c1326303cfed153fa344f9817361044f080f3f3358fe0d53b0344c9c1537e044f400f3bf034fd48d3f4034fc4d13f0034fb0513eb134fa8053e8344f9c8d3f334afc8d1bef23dfb88d7ed139fa44c7e603ddf80d727054e98113e403cf8c0d345050f70133e1040ca0173cf03cef80d32501c 10 1023 4 15 11 2047 22 4194303
def cc_21_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xda16b0b581ac0d2169034819c2c42e203101880bc236a1a04c825a2a9113849424029c10c865c22a1130868c2c21210414200004 0x10700d20c81241b0348300490709320d89441924c830251078d720e91c41a04470606905c0920a9a03ad25c82849904c4a22e22f45b4528b46bd164d762b9ae45435a8a46ad144d56261aa44935276469cce0d3621924c4124146c47b0f88ea1e91cc3b23887046d0d88d61791a2e923185829b0845148309ec2013983e26a5cc4c60b02d4120567f8094fe4125bf8233380416fe06cf4c0d5540152090262be03c248049fa8262f403c7e8098f340b2081a240f1447e60b8e84111e601e4001407600b8fe0131e581e3f104c794078fc0131e481640c454816288fbc171cc0223c803c3cc260fb8170d10263d203c7da0b8f1c1307b0123ec04c78c078fac1316f81e3ea04c78a07901c952031224051247d20b8f10131c80123de044778048f74111dd812403348804490f70151b28223ba0248008a8f84551dc89a345014 13 8191 6 63 11 2047 23 8388607
def cc_21_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5323c82a8a82a0992608ce3084a10842107c9785c17050d22480f33c0d2340a3280a02082604401 0x44035c87e6a88e08d1c001a2a90384140688300920e8254130467fa074e000d95481543c0262c003c25004a1d12e43925436c498ce48f0c91a043023886e4609c48e21a81c43224c8620510d093a1992143023e4d44650b44b612892bfa0296720430b91501d9a242d244854689098912151a04282308480610a0d113391a4262404ce46108c082121a24232348568a10a4d51b81a642724084a4690881001d8a60fb04c 10 1023 4 15 11 2047 23 8388607
def cc_21_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x845009dab74686c1180288500a0122240426750e81d03646c09c1302603d0690d01642c04904508001000000 0x8a06889c48d2279a243523489c6a8ddcd122f1244342348ba09114d151a41a243324482a0a90781620a02a3ad0446786a91008e21d11a38103483c095160119ff01d381036554054834098b080f0950126786a91588e22a91a38a0346906a1138d32299a033d35c6746990fc8e21c91a45023889e071138d3a269a14482398844630b84f61489abfb039674062cf4d71a81a644b23889446911c93222814447344864469114d121891a448454860689118971b91224440288848a90dcd10c912220b034 11 2047 4 15 11 2047 23 8388607
def cc_21_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a749124812408a244062011008413d15e80f017803c01d04d456a03501a80d016803305980cc0601a91d2889404a02501088021 0x1228d35c29a2c8824d42248a58c526428a0c8204e8fe09b1d80f9a081947002e3780444f406a3300b3503487606887249212112247c4548f66a918c5500182a4770447b44991dc4a19e9ae4792388f04691d8151a281c4710444fa2991c44f0d292e47324c8e44891c0150e00144680448ce0881ac502340984671202304a11b09223592046a2388d24611981503d81034804c74c0887040f11781a4631548c42891844d00180a49d45d9368ab260d764b1aac942599204a31e8576300ad48e1569182ab1f8551ff8a53821465562748384d8b10970961228fa0bd1e81763a8273d404a8e808ccf810a3781f27703a8dc06c6e40ca3681713c02a8ca04c18008a3200f46001d 13 8191 6 63 11 2047 23 8388607
def cc_21_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c3f1f0dc6c36178b84e261148844220d86830980b2582512074381c08c4020090402002 0x127cd524f0aa38414467a0a8e14552000a449c05c6840812691524c8aa21013434a0a88445515609c49705c37a06058c4b24a8124932549244892444908c01248f05c91a0b922c911ed0224893444fa08921c5124309a06b01490847120c4e2409a2480244 9 511 3 7 11 2047 23 8388607
def cc_21_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9424a023091808a0c0160010008003c11e00e047003801b82dc06c0af1d780b425a02d01680a4452029012889404a02110042000 0x1939ae4c02386cc0812fc0e1d122a4bd35c82a098d040c2448181934549766912e8d12440282410443264b92dc930f48184b60284586a92d09716701e1bc02090e081218100408aa4b114c9602892bc4f25709a4850501920292b11709e8200814509546a12a49425402800335c8c66992988e25289c00305c9460992880f23180e4a145e8c88bb308d762a1acba83559826a32f8d265e1a0cb925d6244b28f09565c128cb52499664832c8574c48ac91015595a2a32ac536538a2ca405e8fa0bb29013a50824c8e0429180831f81020901f36403259605c79c088a980d0c5016 13 8191 6 63 11 2047 23 8388607
def cc_21_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa625302885440a2051027853c09e04f026073009414221f86fc07e03b11d80e427203121802bc15c086a03001410028000000000 0x1288152700264df04445e068c289126e8224da3449b20893585117189a4d50149a6688a3c9126e1a6cdb3459b049ac2c9166b8a4cd41419a409b288114e40182d002c3d604133c132670221c103c8c20393308e0e309c4cb04e8c208505c0f9b40192d002e9940445540686600b06101821c4b118c5528522ed09455a0c6bb414d568212cd002519fa2bd3e8576508aac6015282c29cd9c5096789f1ea1322a825432849a7c82b4a10559ee09d3d8136748263e204a9d008d39c116718223440429c207d3780f66881e28903a9a006d3340d66481a1bf03299005c4fc0aa6381307c02298c03d1800764582032745498849130c912450283ad044 13 8191 6 63 11 2047 23 8388607
def cc_21_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xecb65d0b22b56c1b029395250942328c212842108421078de07094844cd4340b22c0380c00300000 0x4e603438c0493fcd227f12448f0449ca06932c091f40264d303c51e0993ac0f27e22a4fb35491a0a93a81326901e4630409e68b93e11519e1aa4a305474c0893800f26781a4f52449e808911cd127902242a1449dc2693b4051f41a24eb2449e669b134d1678926cf02459de2933b050675026ca304569a0810680f1b481834804c9be0793380d23100e34c2389cc27139413a3102141a03e9c8064b4c0b8f601115601a1a002d360d72711aa1a4254 10 1023 4 15 11 2047 23 8388607
def cc_21_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xe406a23501a80ce1e50b107880c016002e87740ba05b0aa8d501a60aba14849c24429e10e046822a29110706302141080810c002 0x2909a7299342a3e4734788c68d89ed141359f60731ec0c43322a51c354a364a8fb0d128a9223ec340a2e46144c0c28b9a22932445266814548c289018513344a244892551728c9a8518344a2c4a14509128882806615c2220b931917a3d22ed42359a826a2eb0d36a01a553f349a7a6914f0d1a9d1a2d363448926834c496697928a4024da584954ac92694924526246a4848b47491181920d1a15da202aa468536878a4d0e1452fe2833f416a7d02cca40568f40a329011a7c822c0103a70c06cab40a90901316401e12e024c281327a81e4f403c9ba059430d52858aa4bd0549e60993700f1b50a033c05c9f009936c0f2238264da03c9e40793640b28422a5071549680a93c41326c01e1ed1303480b93c01327101e4ef05c9ae098438092150264d603c9dc098b8c0f2768264d503ca064a9408912808924ec05c9a80992b0091a601a4cc024 13 8191 6 63 11 2047 23 8388607
def cc_21_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x840ea1b2360666cc1983125309c929250464794f01a4340680b21332602e0580b00e81c02184008008810002 0x27f8254a60468060754f80d9578152160262cc03c268049a81ae47c34ca5a47149c8d194228537348a766814e48e29c01c53734e7e46854d48e698118d1c13da3026b3f00e63e018bf124ca66050fc4d1291922533344a444894d5152909aa497254a684994c80a29822a5253543284a88500d2971a452d3444844892941115701c21303442a0493f812a5282340203a70e06cab80aa9501316501e132024724d723d9a6528238a4e46865114290924525240a464794880a14c126520028 11 2047 4 15 11 2047 23 8388607
def cc_21_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0d702b815c0ae05216901480a405202901480983490e4811c28e047022851408a0450228108374414989044021628710188003 0x6249574572ae0aa55b14cab428828c052ab02e555054aa809954c112a501e00b01c1d0260ac40e0f781855023819a0715349305d814549240a9046004c082a792754e242a9847d52c8caa5096d47125562052360086db9af5b6352b6469d6c4d0ab011ed5e23ab5e46d6a88d6d48af5a815db4e2b968456acf0ab59d155b202a962454ac40a758514db082995f852abd8a3578145ad628959050ab189f56013dabe25d5784b55801c9ee0312ce03b56406aac00cd57018aa402d544056a300a00a011a72688a609129c1a2520244a6e8a9270d528f92a544238a860714ed151941aa51e254712088ec0d129712452824494c08900c121c402238a034 13 8191 6 63 11 2047 23 8388607
def cc_21_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x89620881f37c1f065990641725c1705c152541505415048ca8280a0280a0280a0118401004001000 0x2c195cb04552c0944b00062bf814afa902b8a3caf88c2bd15caf2552b414cac24f2ad018aa6052bba38aec0e2b9a4cae40a2b7a40adc8c2b6820aea93aba242ae28fab8232ac24b6b61255640a4f8021ad4572b4954ad0532b393cacc062b2814ac4552b09440064d2a5014 10 1023 4 15 10 1023 22 4194303
def cc_21_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x80da6681a060980601805896058160581332e0b02c0b02c0b02c0561405014005000000000000000 0x2d0250b34932cfa40b1e572c314caf2512b113cab8062aa814b388e2cd838b30932cb828b28902c9a30b24082cd24eb3290acb23eb2a8cab112db22495598293e2086c795cb1c532c6944b184f2c5818b14052c395cb0c552c0944ab6062aa014 10 1023 4 15 10 1023 22 4194303
def cc_21_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd206903090ee6701b801a86bc6562280d4009433e31b10d806812e1940ca004431438a0028a1400a005002801400a00014000000 0x2e124ab8291adfa3ab7c8dade929b564856d82d02c0970c35ec2ed6b0ab59c28d6307356c1ad4b05b51c12d430234ec06d2affb49bfcd22fc346beed0af9b41be2d02f3a5abc695aeca4abaa91ae8a3eabe8f6ea13eac64f6ea12eba24a6d7922b54486e603eb960f6e503c24a0e470035b8a0cae2031b780c16d02d42e096ce144aee4d2a8014b36512bb13419a052dd348b34552dc944aea4d2dc048a9e052cf954ae8512d0134a9c052cc144ae64d2a6814b2e512b9134176052dab5cb2c552b8944b684d2d9838a98052ca954af8512be934a96052d813cade512ca134a92052c9944adc4d2a4014b24512b6934026052d7350b5ad02c8954ad8512d613cb560c2a3814b4c552c394caf4512ae818aac052d3154b4a532d2144b46062d1014 13 8191 6 63 10 1023 22 4194303
def cc_21_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c82412085b79b0d86c2f162b058251209048240da68341a0d068340f84620090402002 0x2f0240bbe8c2e0020bb8902eda30038482f1350bc2d02ef254bba8f2df830bb4092ec250bae902eb230b7c0800193cba6d42e93400064f2de830ba0d62e7b50b9cd22e6b400528f2e4b58b90d42e3b48b8cd02dea3c1c20f16d93c4304d015834b868d010024b809100e024 9 511 3 7 10 1023 22 4194303
def cc_21_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2f0bc2f0bc2f0a5a63982609820680188589425014044d104411038c8620080200440880200000 0x17f5162fe2285f434cbf64997e8132fc8205e1348bac68975c8d2fb22c5f5450ba46997d0932e68265c6040bde695790d1af091edf2235ba42736b44c57201ea19035bdc6897a80d2f691a5e9034bdc4817b48c2e18105ea240bd2460080482f81a85ef340bd84897ac8f2e10185e8024bcc4a1794902f21185c1020bc04697700d2ef9a25db034 10 1023 4 15 11 2047 23 8388607
def cc_21_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a557a5605605605604c54c04c04254204204204204204203663033002462401481401401401400a50a00a00a00a0005 0x3110ac621150c4029187c5006d09c64735ec8c6a590cd3b211a164123ec8047b7448d6af11963f15ec7a2b58e055b198a963214ec602958ac51b130a1625136ba226b8904baaf096ab40393e40625c40771180ce1e0150540238591730e1a461b344c340918641130122c5f6450c2c499740132e482060c45cc266b9848d430892e61005cc1e0a17c0d62f29aa5e6234c028b17d5142e99a660c24cb9e099720102f11a55d8346be047b8288d6e989cdae1315ca07a8680d7041ae607354c006998180e30281a602458c028a1800932e70265c7040 12 4095 5 31 11 2047 23 8388607
def cc_21_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x88426110884421cae070381c0bd5c2e162b0582c1608d442211088328d80c00000000000 0x31f1a863c35cc766a18449731d02e639050c6e2998d8512f309a635018c680298c4d0317a2c62e450bf64998b41331602062a15cc522a975c4d31400c627014c186b1858d42fa1a46003401c20780a40c2c78ae5a6154ad02996045100580c0a3014 9 511 3 7 11 2047 23 8388607
def cc_21_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83b03606c0d8189710620c41882c2d80b01586b0560ac158262cc0334600c01231c43807008308408400800 0x32fb54cbad732e354ace8e32d838cb40d32c25ccae952bea3ccac0a32a824ca4d132805cc9e1532704cc9a1100603cce0d6b37b56cd8d2b35b46ccc97b30a5acc095b2f252cb293b2a24aca691b28a42c488fab023dc824eb20139ba84dab0131ba849b129255cc0f50d8351dc0b726029c9609491021c92d2308944c901231f158bd64d322b5cbf64d322038c62522ee934b60492d6134 11 2047 5 31 10 1023 22 4194303
def cc_21_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x920470a3811c08a145022811408a0420dd1052628014008863c21e00f006062821400a005002800a285002801400a00014000000 0x67e2381a40719ec93055014677340cec4601040c33e9a767c342cf44739e48c73c09ee7513580a0723d00c76a22f6d3452d9e693b38d0751926e8c24ad9848db1c917630af6c515dd882b9af856b5d8ab6ba155d5a2a9a9854b528a76a314dd4427da7c4f74f09e62613ad3826da644d74709a564132d1a25da304b602024b6b0412e603ba1c06b4300ce85018d0002d9fc0573a00a037011ce44896308d3388125b925ccbe4819b8952b391a66d024b684999488c3351a4669344b184919a01233382266524ccc84896808f331814662024 13 8191 6 63 11 2047 23 8388607
def cc_21_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c27090e40901e6781c2701c0701a2681a0681733e0f0384e0380e0380952409024090240900d803 0x300340d269234ea40d365734d154d24532b393cd1006340814bda8e34c038d2a9334a028d22d02b7230d200c34bb4ed2cd0b49a39be48c74913dd1e4d6030396da0c401924d1657345154d124f34413416c0534205cd061533c04cd040f3408340700708114080a121b6040 10 1023 4 15 10 1023 22 4194303
def cc_21_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6709c243799e0781c2701c0701a2681a0681a05ccf83c0f03c0f03c0f025890240541405014005 0xd865536113cd824d360018d7e0535eb50d6ed335e340d585735214cd404f34d134d1406341814d728e35c038d6a9335a028d62d0358230d5e0c35bb4ed6cd0b59a39d648c75213dd5c4d6038396dc0c75615cd565335513cd524d354018d4e0535215400651349134cf00535095cd40552eb934d1206341014 10 1023 4 15 10 1023 22 4194303
def cc_21_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc06603205900c805c21b4ccc3660300d50c984461a3010066862c21600a824831e18f006061470a000140000000000000000000 0x36e9a2045034dbe695b78d1b6e11eedb235db4273b204c61101e847035e4a8bdc9116b9122cf21458e368adc6914b8c228f16450e1e6b5c30d5b771a768d34de1249dc2093783926654249bf048bc1090b81920eff240dea47bbc88d7788a76a514dde227dbb84e7660996c7131dd209dba0137738261320491f408bb8810b70820ed904084207ae2c0d75c8a25ed134cfc029ae05134c09a0d2014dae691adc5536b0a2697134daa0919f40535e0aa6bd144d2c2699f00535a8a2695134cf6029ad05134a09a0aa014da46b9acc553498a26d1134da00719e8053590aa69d144c002699e4053668a66b1144d222699dc053580a256e134cec029abc5134809a041014d968a1b28d03570aa6c914cd1e269b201033a80a6c3154d42279a6c4d34580c684014 13 8191 6 63 11 2047 23 8388607
def cc_21_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d4e247209044a21107db3990c85628540a042201008040174b0582c160b0581704c2002 0x6fd344df0089bf4d037d1186dd030df4689bdc0d37c1a0045230dee261bf91437e1aa6fb34cdf2481b701037b01a6f4350b02681bcc8c36d81800324cde08a1bbcd00018a66da040dda8b1bb11402a1a66eb14cdd4281b9916372a286da34cdc8499b8c9007d82642214c7182881601137011a04e034 9 511 3 7 11 2047 23 8388607
def cc_21_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x821042083b6706e0193320550a09402804a6941119c6380700c21803004d4981302604c06b0a314020840008 0x71945ce406b9c7c9738f12871d05ce380a1c5516386a2a70e344de08b9c64d738512e705250dd80b9b941438a9a6f17345dfc49bbd0917780a4ecb14185609ae3811789922711044e266815dc8c37001871134009c461c084c38aa2871434ce02481c488d36f820710034e1c6a1c34d03801186de030e168b1c29142be9266eb04cdc8081c1916382a286ef34cbf6499ba8133718206f934cde6689604912bb91a702034e02695c00d1b7c91ed70235dde273b284c61381eb8d035 11 2047 4 15 11 2047 23 8388607
def cc_21_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcbf83f07e0fc1d1743680d01a0340680bcb49a90520a41482904852b4500a0140280294500a000a00000000 0xe406b9d08973a092874005ce7e0a1c385139e89e73c134e76031ce80538ca2c723450bf64995f49007d826054040e6c6b1cd4d42fa1a473403ce66061ab0573618aa56713cbae2680e00605b00a72f158e5c2a03d85239689c72c130e9a8bdd3114ba49a4f48341e8e49dd1893777122e8c242e8a2bdd0c56b9f0ab739152e7028dbb85179b89f63013ae6426d5f84cb9889768c12d810092dbc104be80ef30019e5602a15404791a2e729248e50489c9c1239302272335ce164b9c189437682e6e6050 11 2047 5 31 11 2047 23 8388607
def cc_21_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc788b10620c41882c2d80b01602c05809cb380dd1a034050c8110020028c310410420801000100000000000 0x3b01aa568344ebe069b44d332911875c25ceb64a95a0933ad014759024eac0b9d541501d82675403cea6069dbd16bb722b76935eec86b5d8cd5bb09a973134ed4669bd78937ae922e0423deb0473d5c8d728918f4714ae8c293bc451b518a0ef1136e7026b0b0135c782290603dea4073d440d497818f4f348e40289d38123a20ac714144e966b97d04d3a501c631148df6269b344d3648a2744450 11 2047 5 31 11 2047 23 8388607
def cc_21_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a1c5021850c0860410a0810408204101f06d8821310008003431610b005802c016006143001800c0060008a0400200004000000 0x2302a14041624882877d238182071de893057814776340eea4801ac103be1a4f7b341ef2493de0907bb8a6f74145a02092430107e122cfc1451f7a6b3ef0d47d992ef8b25af744aded4957da0af7b315df6429dec4537d80a673914af5c28deb4517d10a26a6142f4227de784f7ce89e63313af3626de604d7c689a589132f1825de2c4b68002cc900512fe03be1806bc280cf84018efe02ddf8057b980a060011d56689dc48d3b801a6d635cec4681aacd23b692476c244ed6091da81135e9a6768238ece469d980e3b281a762454 13 8191 6 63 11 2047 23 8388607
def cc_21_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x9164090213842106d9b064990641905c9705c17050cc8300b12c0b02c0b019460180601806018006 0x3d014cf3e512f3134f10063c0814c2cd43c9258f38943c895cf34533cc944b184f3c3818f00052f0238f2e0e3ca24cf260a3c8340b28903c7840f2cd27cab41f2492705241f22537c7145a0412649041006493c514cf12513c413cf0e4d064814eee173c184cf04113c083cf000d03081c 10 1023 4 15 10 1023 22 4194303
def cc_21_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f66c9320c46e3aceb0a0e17841d4741856018054cf63c0f0348d02c8b02c0b02c0830200000000 0x1ea4513c989a0af014f806b9ea0553c90a27bf134f7c071de4053d38aa79c144c2c269de0053dd8ae6b1144f20269dd8053d28a2594134eea029e90513c789a06b014f728a1ee0d43db8ae7a3144f1c269ed8143ba00a003154f4c289e444d3bb80a70e144f40279e684d3c500c783014e468a1ea8d63d79a87a615cd56299e7c4f3cc89a789018f04029eb08e3d581c6fd24cf52051ac4d03d29207a4040f54693c5cd07d4124fa7241f4c29be8c51681824c93041 10 1023 4 15 11 2047 23 8388607
def cc_21_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xae057029894c0a6053029813859c04e027013809c04e0240d1438a0430a1810c08214102080e48273100c8003430e30310006000 0x7de4507dd35000315c7c805007b45c7db25c7da2507d915c7d81507c845c7d435c7d33507d225c7d125011105c51115c4a81540810547ce2440730447cb34406f0447cd34d7cc3457ca24d7c92457c81497b614151104d0740457dc45e78c45d80735e80635d80535c76435971b3558043528033518023507fb34d7f93457f625e7f525d7f425c66125960e2557f12527f02517ec2507e324d7e02457df15e7b415d7df14e7dc1497ba1427b51417d705e7d605d7d505c13f0591100557d00527cf0517c705051004d4a70457ac1445e013477d0147ab1447971340c10147c53487aa1547c41447961347c304877c0147af15472314479513477b0146fd14479413477a014 13 8191 6 63 11 2047 24 16777215
def cc_21_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8fa0dcf16c42d4b42d0a1680a0280a02267cdf0749d0561504c903400e2380e02cc561405005001 0x5983407ff2407ce0400733407fd2407ef14080145c8003507ee2507fe2447cd0507fc0446c34507fa3407ed2407cc0405a035c7f825c7f72507d905c7d20507dd45c7f335c7f235061125c7d805c7d10507e735c7e13545a62545982447ef0447ee34d7ed3457e724d5992457dd1497b814151604d4a90456b53447e60446b53407e82307cb0307e83447e504406f3407e62407e51407eb45c7ea3507e93447e72507ca0507e40445a64507e23407e12407c904000335c 10 1023 4 15 11 2047 24 16777215
def cc_21_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c19a18e68e08e08e08e08e08458408408408408407a56e66e06e06e06e06e064531a2652602601a6143048040002000 0x7bb1447b715472035c6bd35061125c5a025011105c07b05071945881a24c81924081804c81704060c35881434881334081203c8110306ab14c70e14458c13c5e61340610180c901410e15880d14880c14080b13880a13082445982345182035981f35181e25e81d25d7dc25578b25281c1567dc15581b14e74314a8161466be14281513e63d13a8101365a113280f12e78b12d50405949405118901d80e01980901507c0116bd35c7f825c7f32507db05c7d40507de45c72035c7f725c7f22507da05c7d305080045c7fa4546c335480034d6b63457ea24d7e22457de1497b914151904d4aa0457ff2447fd044 12 4095 5 31 11 2047 24 16777215
def cc_21_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05c0380700e0199730660cc180ee15c0b81702e0525a4148290520a412164015a280500718a214028021802 0x7c445c7623406ac35c83d23883c23483b03883a03458f4548373448360447bf45c65f24058f25c83324c83224483102883002406605c82d04c82c04482b03c82a03480f45e7b345d83f35d83e35572534d83934983834576134183525d83425561824d82f24982e24565e24181e15a81d1597df1567b31517df14681c14551a05d4ab05511a04d82904982804513c04182634871914482504874415880114482235c60c13482103863e1487eb134 11 2047 5 31 11 2047 24 16777215
def cc_21_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x900480220910088040120010007823c01e00f007023801a86d406a03405a00d00660ac1d504a80520a90120a9000708300180003 0x85e35c85d3541b503823703485b45485434400324485a04485825c8572541ad02820c02485535485434400323485303484e24056e23084b02084e34484b23485034484f25884d25060024057d23084c02c84a02084704c26303c84723484834484605c84505419204c1ae03c88e45a88c45688835a88535685934d85234a88334688134587234486a25e86525a86425685f25285c24e85924d85623e85223d7481496ce1416421395b113165112d85112984912556412144104d39704531903d2230352e902d8440298430251a60216ac454841244840044 13 8191 6 63 11 2047 24 16777215
def cc_21_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42729c27094a5094223882024b92048120409003c4f0294a0280a02806418051104400c403 0x86123087d24c87c02887a34487903487714456e13487601487434426323487f34a87e34686e24e86024287b23e87823d63113987513165212d85012587303d2250358480291aa02186f23886d03886d23487134887024886e23486c04886b04486924c86823c867028866024861344861344861344863454862354860344 10 1023 4 15 11 2047 24 16777215
def cc_21_68 : Nat → List (Nat × Nat) := unpackCursorV4 0x90048022091008804306181081763bb01d02d456a01484a0050020210006083001800c0040820010004102000c10600204100002 0x89e25c00324c85423c89d02887723087623087534089a15c8991545811445d713489801889701487423089545c8944541a23442382448732308b745e8b445a8b34568b24528ae35e8ab35289c34e85634d8a625e8a225289f24e85c24d89f23e89c23988323288123187223089b14d6301495f814589614175d13d6f213566b12d5d512589304d25e0492320458920414090393710312b50291f402188735489034487124488f04487e35488b34888d25c86324088b45488a34487023488903487e35488734888625c86224088424c88224c86f234880034 13 8191 6 63 11 2047 24 16777215
def cc_21_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xa614b211d08c046023011807c43e01e04c8a5832c01600b0058024211048803441a00d0068034012208044002000820400200004 0x8bf24c1b31288c124e8c02428be23e8532322b712943c12166d02d5da0258fd45a8fc4568f935e8f73528f434e8f134d89c3458523428ef25e8ee25d8e625c8e325a8e12568e02558d82548d52528d424689c2458d323e85223d7491496cf14166c13d5d913565412d8d21298d112557e12144304d3990452b60391f60312fa02d8ce02a8cd0298c70288c40268c30258bd0241ac0218bb3448ba2448b90488b80448801308b134487f2408aa2348b60388b50348ad3408a524087e2308b13488a42508b02488af0488612308ad4548ac34c8a925c8602308aa3488a92508a82488a70488612308a54548a435c8a324c8602308a125c00324c85423c8a0028 13 8191 6 63 11 2047 24 16777215
def cc_21_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02e2b82e0b82c292240902047c5e1745c1701c061153541324c1304489824090150230800200000 0x8df4711bc0e236d2646d0288dd49d1b890a3651f42aa3266e25abbc494ae0148fc0218584b90e08f235c1446b0248544610a8d1159c9e2fa2488d04b919e9522752210602444429873451064422466234258069192d1093c1a465b4a8ca68d1908f62751aba51396d02628880f49441ac6315c8c52a90a64f06b4960db2302b70703ee0c23091c20c138 10 1023 4 15 10 1023 23 8388607
def cc_21_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c5055ea3b2724d15a03045c4b093aa52464794f01b32e85c0b81522a0540a81321702c0580740e010c02000 0x8ec14c25813c8ff3448eb25c8ac2448fe0448cb0288f83408bb25c8f024c8ca0288df2448c20248de2444180248fb3488dd2548862448fa0488c10248f84548e23548682348c00348db2448bf0248da2441b30248f635c8d92548842348f50388be0248e924c8c90288e814c24f13c8f34548e725c8822448f20448c80288eb3588f03548bb34485725489e2448d00288c60248ed2348ec0348e93448e80348eb34a8ea3468e723d89e23574b1396d213144603d39b0358572548b12448e50288e40248682508dd24c8e224085825c85523c8cf0288c5024 11 2047 4 15 11 2047 24 16777215
def cc_21_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xc206102e896c2b60590ac815c2a42d2029013849a0cc06601300902450e2810c28603b21d80ec06e2340da00c826402a20150002 0x85e35c87134c91e03891d03491a23491802491a24c90c02891824c3bb12891b35c9192448a323490b0389170249153408ba25c91424c90a02856814c5fb23c91035c90f3548a023423703431b13c22713422803490c2343bb02490b24a90a2468f523a8a02366441295b312131b02d3b602590825c90725485a24c1b523c1a334040b0483740402d423890413890334e90234240b2392fe2318f213985a13175f03d6f603592f45e92e45292d35e92c35d92a35c92735a92535692435591f35491c3528d334e85934d91625a9132568f424a8f124989f24685924189f2368d423575e14d6f514560413d9121399111356261316431295b212140a04937304123603d90e03a90d03990903890603690503590103424a03131a02d2260258ed24c8cc028 13 8191 6 63 11 2047 24 16777215
def cc_21_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606207101880c20da1ec05600ae0d70290b480630af09684a05482210ce887402a41500a804442200e0c5082801400808400008 0x93e34493b24494035461625093f24893d2405a023093c02c93a02028f04c93703c93724493835419405c93604c9350441c103c96545d96345594d35d94235a96135695f3559513548f734a8a234695025e94d25d94824e8d524a94724685f24294623e94223d81f1597bc1516461395b613165e12d94112993912558912152f05d4b305531d03d22a03530302d9340299330251b90219233449040349223442d403492135488d34493124893004890303492645486934491525490204491b2589142548ba24485d3548a123491003890803491b24a92b2468f623a8a12366451295b512131c02d22902585d3548aa23492903892803486935092134c92634085e35c85b34c90f03890703492323892203892134e9203428f323985b23176013d6fc13540c039375031 13 8191 6 63 11 2047 24 16777215
def cc_21_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0322c8320c0b00c02e2b82e0aceb0a49be5d1705c13444910405002d4b01d0701c0700d03000c00 0x8db24495e04495c23895b03895934495804495614459413495501495334428f24495d34d8a534595a24e95724d94c23e86223263e14995414165f12d94012595204d22c0459380291bd0218713488bb3441c804824104494f45494535400325494e0548db24c94b02894b24485e35c94c25486823894a03894903486924c8b12441c002821502494535494434400323494303459424093e23093b020 10 1023 4 15 11 2047 24 16777215
def cc_21_75 : Nat → List (Nat × Nat) := unpackCursorV4 0x9404a025011848c042121010807c23e01f00e847403a01c82e40700b11d880c01562ab0054228014006103000840400104080001 0x85735c88724097d23897c0388ad45497a35c91524c86223000335c94534c97823897703800325c97524c94523c9740289562409552409543505a615497114c9701445e613496f01896e0149532301a445496c35896b35424225495224097345e94645d97f35d9273598b335597e35197b34997934197625e95025d97624e97324996124295f24195124091323e88523297215d63d15960e15596d15183414d7e014566f12d5e312596a05d28905923c0559690515050494960412b90291f90219673548a434485e2549660548a53548f834896425c86324096225c96025c 13 8191 6 63 11 2047 24 16777215
def cc_21_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc166231877c4be05d0ae81548a80d306903480a404e125872c092149024811c27e43f01f80ec4701b801b04b880d40600282005 0x8e934499f0449a034d92034599e24d9752458221497c014153404d4b704587024091923c88a23086924c94423c99202898802486f23899a03899924e94424291923e99823267212d5ec1252bc0291fd02194535458c13c60c25897425499324c99224421502453215c4b615419305498f24428104498c34427d04498e34d98d34598b24d9742458211497be14153204d28204598914c98814494313c1c012c1c92302bb0381fc0309852381c613898424e94324291723e8892322bb12952a12167102d5e80259ae45d9ad4559aa35e9a735d97335594235291634e8883429a62569732559a424e9a324d99d24c8e324a99c24699b24599724486524299623e94223d8201597bd15167013d5e713566112d9951299941255a112153105d4b50552ba0391fb03131202d99102a99002998a0289870269860259830241bf02195e14085745495d2508ba244981048980044 13 8191 6 63 11 2047 24 16777215
def cc_21_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xe207103689a83c446203101784b61db02c85640a2429a13849424029c10d04602262910878428512089003060840400200004000 0x9be3489bd34497724424104431f13c22e13422f0349ab24a9772468fa23a8a72366481295b812131f02d4ca02594e35c1c834c9b92389b82341a54505070584990502c824c9b51285073493163419b42499b32419a814994e14183604d7e404599645e94d45d9cd3599cc3518b734d9cb34a9ca3499c83489c73469c53459c134491c3419aa25a9a725997625694d2519762469a62458f923a8a623683515d7e315561814d9c01499bf1456331416471295b712150605949805124004d9bc04a9bb0499ba0489b70469b60459b204427704131e02d22d0259a223c98f02828114c9a113c9b035497a2549a024c9af05498e02888b34085d25c9a524c98d02886f23498502499a2341c60249ac3489622449992349ab0489840248e924c98c02827d14c99f13c9a945496025499e24c9a805498b0289452409a045c9a545485d3549752548b12449930289890249a22449a1044 13 8191 6 63 11 2047 24 16777215
def cc_21_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xc21e103081801c006002f83607ac15602a83540a02d0017c2b4256126151087843619b009903c41e00c0c6003001410220082001 0x6b13409dc2309d90309dc3449d93449de4547233506bd3409dd23c9db2309da03c9d80303e804c9d503c9d53449d645432805c34804c9d403c9d30349eb45d9e645a9ff4569fd4559ef4549ee35e9eb35d9ea34e9e634d9cc25d97925592e24d8ab24591c23d9e12399e023585f2318231597c115174c1496d314176113d9df1399d71356a613154105d4bc05545b04d3a004544903d9d20399d103533e0319c43449b50449c33442c80449c24549643549cf2389b40549ce0389c64548583548a92449b30548bb3449782449be0489b90448fb2488a82448aa2349ac24a9782468fb23a9c92366491295ba12132002d23002587135c94f34c9bd0389b80348584509c23489c63409c42389c30389c234e8ea3429a923994f23183713d7e913550803949a03158f15c61124c 13 8191 6 63 11 2047 24 16777215
def cc_21_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8311c4310bcaf0bc2d2b42b2ac2b0a0e809898e5114050104310c0300c021062180511400500000 0x9fe35c9fc2389fb0389f92449f80448e93449f60446b11449f41349f30143e83449f12449fa34e9f734d9f524d8ad2459e52398632317441499f214176213d9de1359f004d3a20459d60393420318702488ba24434d0483ad0449e94540033549ed2549ec0548682388aa23434503838a0349e94540033449e82449e70448e924c9e40289e43449e545485825c86924c9e30289e2024 10 1023 4 15 11 2047 24 16777215
def cc_21_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xf047803c01d04e21f1037859c87f43f01f80ec47603b01b88dc06c0b115880c406203005800bc1503a8013828854400184080001 0xa1f34da113459ce24d97c2458251497c314154304d3db0459e724c34523ca1d128a1c12435034040f04837904034c238a19138a1834e9e734240f23953e2318fe13988f13177003d710035a3645ea3345da104559e6452a32356a10355a3134e9e634d9cd25d97b2558fd24988e24192723da3023aa2f239a2c238a2b236a2a235a272348652318241597c215176f14d70f14576413da26139a251356be13154205d4be05540e04937804145403da2203aa21039a1e038a1b036a1a035a1703434403100335c9e934ca15238a1403800335c9e934ca12238a110389f623085d4548bb3549f5340a0f058a0e0549f43409f33409f24506c315470e144a0a13ca09134a08018a070149f123033c4543b03549f0340a05258a04254a1045e9ea45da1335e9ee35da1334ea103499ff3429fd3419ef340a0d25d8e32598b3255a0c2519ad2499632418fc23988c231a0b15d74315971b155a0615183e14d7f914576e13d70c135a0305d3e20593a8055a0205150904949b04140d039376031a0035c 13 8191 6 63 11 2047 24 16777215
def cc_21_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007803a09c43d2441a1f84f42702b609a04bc55c0ad054889834c02408e106042a195009842c814089044802400a2020c100002 0x9ec35c34d34ca3e138a3d13433d45050b05849e05050b349458341a342499ec2419af14996614184004d7fc045a3145e9eb45da3635aa33359a133569eb351a13346a323459ae2599652518b724da4b24aa4a249a49248a48246a47245a462448d524192f23d8ae23583f15d7fb15572514da45149a4414573914174d1396d413150a05949d0513ac04da4104aa40049a3f048a3c046a3b045a3a0443d404145c03d3a303586f234a19034a2923434c034a00344a38248a28234a37048a180348db24ca200283da24ca2e1289fe354a35254a2d238a34054a1f0389e93409e9454a123548aa234a24038a1d0349cf35c97d3548572548db244a2e044a2d34da123459cf24d8dc2458261497c514154404d4c00459e824c86823ca23028a1c0248713408ff24889024086f238a29038a2834e9e83428ff2399c923177113d71213541003937a0316ab14c719358a11354a24238a2323438a03454315c4bf154327054a202443da044 13 8191 6 63 11 2047 24 16777215
def cc_21_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x2b4a0e0871193461013c4f03c0b420c08 0xa153448ba244a43048a3e04493134c8b03448b1244a3834aa1534693123d99823574f1396d713145e03d3a50359ed35c87034ca42038a3d03485e4509b02589672509b034992b341a352499ed24184114d7fe14550c04949f0416ac15c72034ca14344a43248a422443ad04445d14c3a41443a6044a3734aa1434693023d8af23574e1396d513145d03d4e4035 10 1023 4 15 11 2047 24 16777215
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_82 (Nat.sub p 2624)) (cc_21_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_21_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_21_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_21_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_21_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_21_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_21_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_21_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_21_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_21_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_21_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_21_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_21_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_21_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_21_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_21_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_21_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_21_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_21_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_21_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_21_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_21_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_21_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_21_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_21_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_21_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_21_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_21_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_21_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_21_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_21_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_21_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_21_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_21_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_21_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_21_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_21_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_21_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_21_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_21_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_21_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_21_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_21_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_21_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_21_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_21_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_21_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_21_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_21_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_21_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_21_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_21_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_21_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_21_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_21_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_21_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_21_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_21_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_21_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_21_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_21_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_21_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa3a4954749268e92451d246a3a48b4749128e8a4d1d145a424914849128e82551d049a3a09147a4e28f49a51d046a3a08b474110005a7d1ba48a3709142f17a8d12a51a054a178bb42ed5a85da750ba3aa1747345c1128b5a6d0ba38a1746d42e8d68a41c51434ea1746942e4e685c9ad11a38a2346942e0ea85c1cd10244a1f69b42e0e28709450e124a1706d42e0d68649c50c34ea17068002d2e8511c50a038a0269d4228e28441c501349a0e0b141c1528092ed01251a022bb40e4f281c9a503818a070294045468112c502254a020bb404144005a3d0035c9d18ad3fcd727462acfda389fb0713e0d3a7e1224fc0449f069b3ec1127c126cf99349f30293e05067c5224f804d9d18a93a2d7a7b12a4f60549d16bb3a2d3a79e2a4f3a449e70893a2d3678a2a4f23449e20513c40927451cce8a359d12733b11527611e4ee3449d84613b00f2765a24ec0309d126b3a7152755a24e983c9d30693a20e67441a800b439ce47139c0e26c9accd93519b2695364d267251b4d93489b268d38cd026c9a2ce1a389c3071384d3a6c9a24d91499b228b37ad226f5a24d904a9b20933641226e11c4dc2349b208d3641166d4944d9a499b348336411000527cd7b549af0a930717660e2acd5b489ab091306d7a6a22a4d40549836bb30695a6962a4c1a4e98349b342912684224cf34d99f08933c93660d264c1a4698348b3340e2661274cc2329834893068fa60c94cc192599249932491260c154c182998f489316d3662da2cc634498b49b3060a2620a64c414498304d3060966151c4c224e98304800292e600244c00449696bb2d2d465f11c4be0389696932f4d725a5a0cbba389770712d293a5d1264ba0289694932d25765b8a64b714496e0312dc0525a4a8cb5b5896b6a92d21765a428800a479666a92cc1524ce2ecb225c9338ab2c49724cdab4b025c9336ab2bc112549a6cada3895b0712a493a561a24ac04495249b2aa5125540a4a91419536892a41364cdaa499a5e94e8a929c1524cd2eca4a5494b4892920e25241a499a4e93348d2668fa50daa4a1b449430692668f64cc94c9d35493a49127cd124e92049d02c93b4892740824cc92c9ab5493748926a1324d42249982993304a00290e4c1244980489018bd20314a405af480b5d92b48d202d724a01c4940349016b524cd02405ab480b559224712440e2481a74903429016a923a0e24741a480b529176b923493245d2248c24c91704920296a451a048a24c9014ad2024e64049ac87b5c90f6a92020ea4041cc8623490a49521491a4041c483a5c9074a92020da4041ac8213890269d204d0a4041a000a3f8fe6891fc1122f62d45ec568fa6911f41222f5af47c4548bd6a51ead723d41c45eb4e8f28a91e41122f5a6c783548bd4bd17a9763b11a4760348e76951ced1a3a1a24740348e747b17a972390144720248bd4b51c49022f52b45ea558de4711bc0e23652746ca428da4991b40a23651f45ea548d60511ac0922f52945ea468bd47d17a4a62f492c67a5c8cf4a917a0aa2f414c662348c8695190d1a325a246423d8bd05118a572314aa45e8268bd04b1848e22f92745f2428bf49917c8fa2f412000a3b8b86891709122e02445c0448928bd16a0e22d41a44945a8928ad12514a2bda4457a488af091124d7a2b22a45634c8926a514ed2229d28453a488a709112497a28e2a451b5c8a349912494a2812e45002889247d13a9722741444923989229b12e57225caa44b8188970291245062522e44a45489209b1241040051bc47b4488f08908716a2352e421c568898a9112d122241a421b5a88669110c97210dab44224c84368d10493210da2c400348736950e6d1a1f12643e02887347d0f2d121e41a439a3d8762890ec0521cc98c3a34487307b086d121ada4435a4886f4710d68d21b51a43584886b08908697a1992643323c8660510cc09210d2d421a568608a90c0d52185a24303448434a50bad72175aa421a4e85a8a90b411210d26c2ba5c8574a90868fa14daa429b448530690868f610c94c2534484a4b109cd121292842502c84b46909408210c92c22b4484746908a1721142a42182984304a0028ce101224200448286bb050d560e91c41d23483a0710740d20a1a4c1434583668906c1120a12ec142558304990609120c0144180248284930509160a82641504482a0790540d20a024c1404500129f04ad2209424404c598098a3042d720841c404b598096a301297a0252ec0495680929d02e93205d2040b84c81708101251a0249f408b488116810220f20441840493680925d012066028a440514080a2710144c20240a80094b7c76bcf8ed75f1dae3e3b527c76a2f8ed41ff22e3fe3507ff480ff8911ff5203fe0447c769aff4d01f1da2bfba5c7f74a0f8e979f1d2ebe3a5c7f26b8fe4d41f1d293e3a517ef088fdad35fb5a2be3a507e48b8fc8d41f91a23f43447e44a0fca901f94a03f20447c749afc2d01f85203e3a457c729cfbb141f75a83e39497d84b8fb0941f60ae3ec1507c70bcf8e175f1c2e3e8b5c7d16a0fa2971f45283e38527c70a2f9c911f21a6be43457cb688f90935f2122be41497c70a000251df0da43e19447c3090ee7165dce28bdf35c7be268f7c0e1dcdacbb9b517bb2b8ee6959eda283db3507b62b8f6c141dcd2abb995e7732baee6539dcca6bb994c7af6a0ee6519dcca2bd5a387ab070f46d25ea4143d1a497a3482f46535e91203d20407a328aee6511dcc9f3cf94c79f288ee64f5dcc9e3ce25077326cf32531e64a23b9935797070f1cd25e39a0bc9a4c793050f1c925e38a6bc7b4078f080f1c515dcc9a3b992e77325af0e531e1ca23c393c787268ee6069dcc0cbb9818780098f00111e001e3c003477302cee6055df51c3ba349774682ef4931dd124bba24177429aeead01dd5203ba14577302800250ddc11a3b80347518b4ea3159da9243b524476a090ed4111d45af3b2a38765468eca0e1d941a3a8b5a7516acec5151d45a93afb5475f068ea2935d4522baca5c7594a8eb20a1d64123a8a3975146aea6171d4c2a3a983c753068ea20e5d441a80093f74e690e9c121cae2f395c5274a6b8e940e1cada4b95b4172b49ce56935cacaf3a245072b2b4e7e971cfd2839f85c73f0a0e56559ce89e39d13473a030e74051caca939594672b27ce66d61ccda839983c733060e564d9cac9739581972c2b0e58541cb09c39613072b02a0024edc9924393244726090e4c111b662f36cc5a7236b8db3165b662c38e35c71c4b8e38941c702e38e0506d98acdb3149c65ae36cc5171768adb3141c422838834c713680e208d1c45a03880346d96b4e1ad41c35a036cb5670a8b0e15141b652736ca4d6d9498e0b161c162836ca426d9482e040d1c01a53803466d9480ded141bf5a037b3546f6698df4d11bd92037bb406f7260dec0d1b651eb79b506f3460db28d5b649f377c506ef680db24e5baa2c3754506ea298dd4501b642736c84d6d9098dc7161b8e28371a4c6e3480db2109b6420b702346da694db4d19b75a236d23d6da46adb44e5b64200009376d5690daa511b542433a45e6748a4da0d71b409a368038674692ce8d05b34a633a2466c88a0d90d01b20a636404067448ace85799d0aeb3a15c6bf2a8d7e4f1afc9a35f8186bf028ce8569af1a835e3406742acce8555ae11c35c0386ae69cd5cd09ad12635a0286ae472d5c8c5abda0357a306af060d5c4d59d0aa35395c6a7298d4e4f1a9c9a3538186a7028ce85499d0a735215467429ace84f9a80ae35015467427ace84f1a752033a13669a2b8d345519d09ab4c03868f69cd1ed09a512634a02868f472d1e4f5a41a034803068f26ace84d19d09733a12d6882b8d10551a209e344134674034ce80659d00c34085c6810a8d020f1a041a33a01667402acfc8e19d5a733ab4267b498cea8e59d518b3a93d676680cec8c19d49ab3a014001266ce29119c412325b5a64b6accda9519b412325b4a64b68ccced2199da2333848667088c9697998926331244662050cc409192d2d325a5665f6a8c96949969ae32d35465a070cb40d192d2732aa5c6554a8caa0a195412325a4a64b48cca4d1192d2132685c64d0a8c9a1319342232582964b04a0024bd921a432404861e6bcc3cd49911ae32203861e69cc3cd098791f30f23d61e2bcc7cd41878ad31cb5c6396a0c721718e42830f156634298c685118d00c31a01461e2a4c3c5398c5a030f14a62c8b0c591418b02631604061e28cc4e57189caa313818627028c3c5098789b30f12e61e032c3e56187ca830f94861f280c3c05400495b0cb48619688c32121864222de35e5bc6b4c2c9316f1acade35860f6b8c1ed4183d2e30785c60f0a0b78d596f1a930624c5bc6a2c148d56f1a8302b5c6056a8c0a0e18141a2de34e5bc694c011618022830024c5bc692b78d217e62c2fcc505f9498bf21317e4202de3465bc684be91617d2282fa24c5bc682be48d56f1a02f43505e8680bda9017b5182f42445e8478bd29017a5182f40245bc4b4bc8941791202f22305bc4acbb4d41769a02efa405df460bb49517691e2eda405db460bb40916f1252eb2505d6480bac8c16f1232de12e5d26a0ba4d016f094ae6b585cd6a0b9ad21735a02de03e5bc07ab780f1719ac2e33505c6690b8cd016f0192de0315c3468b7a9296f5232e02445bd474b7a8d96f494ade03000124eb70d216e0a22dc0485466bca8cd496cdae2d99345b3070a8cd39519a12d813c54646cb56d416ada02d593c5ab060a8c8d5518af2a315d5462b8b44551688a62d11445a2030b44051518ad2cfa5059f480a8c559518aaacda3859b070b22939645212cba4c597050b228f9645192c9240592460b2408164492aa315458a2b8b14531628a22c513c58a030b14051518a92a314e5862b8b0c551518a6aa314c57f2b8afe5515fca22bf81857f028a8c5295f1202be23054628caf25715e4aa2a3145576470aec0e15b1272b6242572498ae40a15b11f2b623256d480ada8c15b4102b6125546288aca571594aa2b294c565278aca0615940a2a314254627cac2551584a22a313d54625ca8c4b5568ae2ad15455a298ab45115180d2a3019546030aa617154c2a2a984c553088a8c0595180aaa823854749ca8e909535262a3a3e547464a8e4b5521202a423054724aa8c05000491aa1a38543070a1cd65439a8a8734a50e692a7c0d9439a428734653b680a1cd154e11c29c03853769ca1cd114ca2a29924c533688a640a14392ca9845450e4a2a5ad214b5a228724a50e492a5409943924293a38527468a1c91949520287245522478a440a1479a729002851e472a3c8c54392228db5451b4a8a1c575445a8288b44517688a2294145518288a44512688a249114442828715550e292a1c51400427a85b5450b2a898d17531a2aa83c545072a898cd75319aaa632595014a8a02911404922632514fe6909fc921318af27dc544fb6a898c5753182b27c4544c609c98c1353d12227a0444ea69a9e41113a926a752454ea2929da4d13b40a2751414eb4889d4135318262630464c608a9cc4e1390272720324c60889c4d513181f26f84c4df08898c0f53742226934d4d268a9b2d113642226924d4d22929aa5113540a2691414d36889a41353181e2630364ce09899c1113181aa662384ca09c9940893181a26302e4c604c98c07800425a61a484c3488942d75285a8a5fa384bf070942d252f5ae250b414ba690974d112852ea50a514b649896c0a128524a5a25c4a14829425752b8a62571444ae27895c4d1284a8a5645c4a129a950d412a1282540504a128a94a8e12949c25084e4a20989440f12842480084749e6a893c5511822ea4e05c4608aa933151264aa23035d4970b88c0d55254122302594914a89229112449223025148f0b88c05592342e23015548b4888fed35225a223fa4d48628890c4d11fca0a41a384832708fe139201a224024447f09a8c05511802f23dc5447b6a88c01751d91c23b2344772508ec151180272300464704988e09111c49e23805446007c8c00d9180172332484664808cc8e1199182339304672408cc1511801323001e4612a88c25111849a23001d0010868ba9211742420945e4128a4824d79049aea2c0464126b88aa8e11551a20935a453680824d59049aaa27a3844f07089ad39135a120935444a4708948d1049a9222454447688888971115a222202841249288515104920a1fb5c43f6a88248e90491ca1e0264124708729710e52a2092364374608248d50d41c21824e4304848629310c41421823e41246885b1510b52220914d4228a0854d01089aa21434442248084c9010891a211b44423468844101048a2a0913941226a82ed7105d1c20da4c41b25082e1110612620c12841704882416904da0209a4c4132508241580041fa07b4440f288765168eca2b205c5440b288764d34ec9a29d92494054a880a911014921d9241402690804920ec8af2004543b22a47fad70ff51c1d914e3fa8a87f4d10ec8a69fc3543b20bc764174fd11a1fa0343e66947ccd18fc1a21f80343e647a7cc8d4f989c9f51443ea2687d4050f98989f3b443e74687cc0f4ec82e1f183c3e3068764168f84201d90563b20aa7ba8e0f749c1ec04e3d80847b2930f64941ec03e3b20a87aa0f0f541a1d90523b208c7a4d10ec81f1e785c3cf0a87640f4f341a1e134a3c268c792d10f241a1e123d3c227278a510f140a1e11313c36887840f4ec81e1d90363be0b877c150ec81a9dda383bb27076c138ed8211dc24c3b607c76c088ec81a1d902e3b204c7640780041d9d6b443ad49075a910eb4221be45e3aa4707548d0df22d1be45637c8a4748d20e91241d204837c6bc743150e85a61be35239e6b873cd50df1269be24139a4b87340a0df11c9cc24c37c4626f8534e48ae1c91543922787244d0df0a09c834c37c27a719140e31201c604037c26a70ed20e1d281c3a483872906f8178e0e2a1c1b5c3830986f8148e012e1c012837c07c6fa170df41e1be03900106e6f2d10de4a219145a3770b8645158dd22a1ba14432269a6e4130c89a29b80243224926d8950db1221b61243224826d1150da0a21b41343222b46cad20d942e191156363098644518d842619114535f4686a4d28d49a31ae34435247a6b2510d649a1a91313564986ac4a0d481f1a9b443534686a40f4c88a21a534834a490694910d28241a5a3834b2706940d0c882f1a284c34507868a0d0d140e19105a3220ac67f150cfcaa1a034433f288644148cf1ae19e35432209c673150ce5a219104d3344b8668950cd4a619a04432207c6440d8c881719525832a4a06548e0ca91819594032b240654110c881319385c3270a8644078c8caa1919443232686440740041998fb4831f09057cd78af9a918db5c31b07057cd38af9a115f25e2be4ba62c118af92e189a4c31348857c968c452015f2562be4aa61a8e0c341c183a4e307484612930c2414183a3e30746457c950c11261822442be4a457c938c012e1802542be49a5fc0d8af92617da5c2fb4a857c928be51815f2462f64b85ec950af922979a382f30705da938bb521177a4c2ef0505da8f8bb51915f2442ea4b85d4950af921173b542e768857c4f4b6da816db402e24805c48c0b6d2a16fa402df4605b6910b712216e2342db06057c4d4af89495f1252d04b85a0930b50a616a13c2d00885a2530b449e1680342be0b4598900b30a616613c2be0ac586970b0d2616394c2c7278586150b10a616213c2c306857c128afd1815f95c2bf27857c1180041795db442bb26848cd68919ab15bb542b726848cd28919a31232392b14a8562910ac4921232312ae69055c920918af1563542462a4552d70aa51c12314e2a768848c508a912e15224c24627c542d50a85a212313d29f4a848c1789182e94da3429b04851a928a352314ba4429704851a8e8a351b1469292912885224d0a440a14692128e48851c8d0a341692305c28a0985141109182d1440402460ac48c154a111c14213827b09c4f6108a012614012827b07c4f60c89f0a613e13c27b05c48c1509e02613c0442460a44ec9109182713985c2730a848c1349c11a1380242624944c49189b1221360242624744c48d8988949331442662684cc05098890931a442634684c40b49182612f85c25f0a848c1289741812304625a0b84b41509182292ba3825727049c13893821129a4c25325049c0f89381912794c24f27849c0b89182212585c24b0a848c1089181b12302e24604c48c07800415920b48241688482910904220ffb5e23e49847c9107fdad0ffb561ff6a446ed708ddaa11ba342370683fed388d12e11a2541ff6943fed187fda111734822e49045c1207fd2f115b5422b4783fe94889dae113a382270703fe938891a211223c1ff4843fe4f4878ae10f15421e29843c5107fc9890e23c1ff25a430d40861a010c0301ff24a426d2084d241099502132903fe17883daa107a5c20f0783fe148829ae10523820a2804144e07fc2710334420649840c0f07fc2110195c2032983fe0b88002e10004c1ff05200209c7f1a20fe13418c6b43f4170631ab0fbb541f7268318d287d4260c63461f30483188e47bd2a0f7a441ef2483188c47adaa0f59441eb2683185687a1240f405c18c2ac3c8d10790aa0f213418c2943c28e0784260c61461df0783184d87741e0c61351db46839a928735230ec2441cd47439a8d8750a20ea1341cd2423a25307449e0e682e1ce48839c8d0734168c61341c569038ad10715240e28481c647038c4e0714120c605e1c00983801107001e0e001c18c0b43181586e9aa0dd1541bb4883744d0630290d935c1b26a83648e06c81c0d9a4c1b3250364090630270d685c1ad0a835a0f06b40e0c604a18c08c34ed1069ca20d42341a72683181086892e0d12541a24983449106301f0cfb5419f6883180f4630170cb2581964a032c920659200cb94019726032c0d0630130c885c1910a8322130644220c601e18d2a831a5106349a0c601d0010462b0578560ad0c2b5c1856a030a970615280ac1561802983005106009e0c01341582a42b0538560a50bcc581798a02f29305e5200ac1461742b82e85505d09e0ba1341582842b04f85609d0b6b5816d6a02dad205b5a00ac1361682b82d05505a0a60b41441582642cad20595240ac05e1632b02b0148581ae0b023815809c2bc520560210ada5c15b4982b00f85649c0ac03200103e2aa1105541a09015a1202ac2a21505441a09014a12028c29a1505342209013a12026c2404b8480968a2b4814568828a9205152209005e1400982801105001e0a00341200b42401584f4aa0900521386b8270d504e11c09c23412009c2661704cc2a09983c133068240128480230981441200842569704ad2a095a4c12b4882400f84982e09305412609824c1104801d0900361232682400c84801309001e001036236d2046da208da4811b4881389782712d08c13c09c4b2138960445ae088b501114b82229404442e04e25609c4a421c4f02712888601609c4a020ed7041daa083a38107468138938271250813581026a02044f02712484e2480fb8b01f71403ed2607da400fb0981389182712107b3580f66a01ec4f02712087a01609c4801de9703bd2a077a4c0ef4881388f82711d0743580e86a01d0d203a1a007413c09c4721388e0385ac070b500e16901c2d003841e04e23609c4641b4d60369a806d3480da6801b44f02711886c01609c46019694032d20065a300d12801a24c0344900658440cd28019a4c0334900658340cb058138168318a80631400c626018c4802702b05ca500b94801728c02fca005f9300bf2401721502eca005d9300bb2401720d02e41604e04a0b42a01685002d09805a12009c08c14e94029d20053a300ad28015a4c02b4900538540a92801524c02a4900538440a70581380e8288a80511400a22601444802701b04f25009e48013c8c02700f04e01900102e130d202612404c0440022bc00454824dae049a38093068004538008a104725c08e49811c0900089f0011320884a01109002211804402c00224c10c0b00089280105e0020ba0041701f42a03e84c07d0880fa0f01f41a00105a07a0a00f41000082b0010550764700ec4e01a0270340420724980e44a01a01f03403206e2980dc4f01a0170340220692800d24c01a4900340160020a80c2170184260308440610780c20d01840e00105200209c0ba1701742a00104d0020980ac1701582a02b0440560780ac0d0008250298400530600041181402e02805400208a09a8e01349c01f84e03f0840929301249401f83e03f06408a5301149e01f82e03f0440805001009802012003f02c0041100e02e01c0540380980700f00e01a01c01c0020840040f80c82e0190540320980641100081e80103c02b0b80561500ac2601584402b0680040e80a01801402000206c04617008c2a01184c0230880040d40811c01013801209c0241080712600e12801207c0240c8060a600c13c01205c02408804ca00099300132400240580081a00585c00b0a801613002c2200583c00b0380040c80081700102d00203c00615000c220018340030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 2636 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 672 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_21 : treeBlockF 672 704 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_22 : treeBlockF 704 736 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_23 : treeBlockF 736 768 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_24 : treeBlockF 768 800 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_25 : treeBlockF 800 832 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_26 : treeBlockF 832 864 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_27 : treeBlockF 864 896 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_28 : treeBlockF 896 928 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_29 : treeBlockF 928 960 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_30 : treeBlockF 960 992 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_82 : treeBlockF 2624 2636 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nj_21_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_20 (fun _ h1 h2 => treeBlockF_at nb_21_21 h1 h2)
theorem nj_21_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_21 (fun _ h1 h2 => treeBlockF_at nb_21_22 h1 h2)
theorem nj_21_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_22 (fun _ h1 h2 => treeBlockF_at nb_21_23 h1 h2)
theorem nj_21_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_23 (fun _ h1 h2 => treeBlockF_at nb_21_24 h1 h2)
theorem nj_21_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_24 (fun _ h1 h2 => treeBlockF_at nb_21_25 h1 h2)
theorem nj_21_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_25 (fun _ h1 h2 => treeBlockF_at nb_21_26 h1 h2)
theorem nj_21_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_26 (fun _ h1 h2 => treeBlockF_at nb_21_27 h1 h2)
theorem nj_21_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_27 (fun _ h1 h2 => treeBlockF_at nb_21_28 h1 h2)
theorem nj_21_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_28 (fun _ h1 h2 => treeBlockF_at nb_21_29 h1 h2)
theorem nj_21_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_29 (fun _ h1 h2 => treeBlockF_at nb_21_30 h1 h2)
theorem nj_21_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_30 (fun _ h1 h2 => treeBlockF_at nb_21_31 h1 h2)
theorem nj_21_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_31 (fun _ h1 h2 => treeBlockF_at nb_21_32 h1 h2)
theorem nj_21_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_32 (fun _ h1 h2 => treeBlockF_at nb_21_33 h1 h2)
theorem nj_21_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_33 (fun _ h1 h2 => treeBlockF_at nb_21_34 h1 h2)
theorem nj_21_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_34 (fun _ h1 h2 => treeBlockF_at nb_21_35 h1 h2)
theorem nj_21_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_35 (fun _ h1 h2 => treeBlockF_at nb_21_36 h1 h2)
theorem nj_21_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_36 (fun _ h1 h2 => treeBlockF_at nb_21_37 h1 h2)
theorem nj_21_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_37 (fun _ h1 h2 => treeBlockF_at nb_21_38 h1 h2)
theorem nj_21_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_38 (fun _ h1 h2 => treeBlockF_at nb_21_39 h1 h2)
theorem nj_21_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_39 (fun _ h1 h2 => treeBlockF_at nb_21_40 h1 h2)
theorem nj_21_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_40 (fun _ h1 h2 => treeBlockF_at nb_21_41 h1 h2)
theorem nj_21_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_41 (fun _ h1 h2 => treeBlockF_at nb_21_42 h1 h2)
theorem nj_21_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_42 (fun _ h1 h2 => treeBlockF_at nb_21_43 h1 h2)
theorem nj_21_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_43 (fun _ h1 h2 => treeBlockF_at nb_21_44 h1 h2)
theorem nj_21_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_44 (fun _ h1 h2 => treeBlockF_at nb_21_45 h1 h2)
theorem nj_21_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_45 (fun _ h1 h2 => treeBlockF_at nb_21_46 h1 h2)
theorem nj_21_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_46 (fun _ h1 h2 => treeBlockF_at nb_21_47 h1 h2)
theorem nj_21_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_47 (fun _ h1 h2 => treeBlockF_at nb_21_48 h1 h2)
theorem nj_21_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_48 (fun _ h1 h2 => treeBlockF_at nb_21_49 h1 h2)
theorem nj_21_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_49 (fun _ h1 h2 => treeBlockF_at nb_21_50 h1 h2)
theorem nj_21_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_50 (fun _ h1 h2 => treeBlockF_at nb_21_51 h1 h2)
theorem nj_21_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_51 (fun _ h1 h2 => treeBlockF_at nb_21_52 h1 h2)
theorem nj_21_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_52 (fun _ h1 h2 => treeBlockF_at nb_21_53 h1 h2)
theorem nj_21_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_53 (fun _ h1 h2 => treeBlockF_at nb_21_54 h1 h2)
theorem nj_21_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_54 (fun _ h1 h2 => treeBlockF_at nb_21_55 h1 h2)
theorem nj_21_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_55 (fun _ h1 h2 => treeBlockF_at nb_21_56 h1 h2)
theorem nj_21_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_56 (fun _ h1 h2 => treeBlockF_at nb_21_57 h1 h2)
theorem nj_21_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_57 (fun _ h1 h2 => treeBlockF_at nb_21_58 h1 h2)
theorem nj_21_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_58 (fun _ h1 h2 => treeBlockF_at nb_21_59 h1 h2)
theorem nj_21_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_59 (fun _ h1 h2 => treeBlockF_at nb_21_60 h1 h2)
theorem nj_21_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_60 (fun _ h1 h2 => treeBlockF_at nb_21_61 h1 h2)
theorem nj_21_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_61 (fun _ h1 h2 => treeBlockF_at nb_21_62 h1 h2)
theorem nj_21_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_62 (fun _ h1 h2 => treeBlockF_at nb_21_63 h1 h2)
theorem nj_21_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_63 (fun _ h1 h2 => treeBlockF_at nb_21_64 h1 h2)
theorem nj_21_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_64 (fun _ h1 h2 => treeBlockF_at nb_21_65 h1 h2)
theorem nj_21_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_65 (fun _ h1 h2 => treeBlockF_at nb_21_66 h1 h2)
theorem nj_21_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_66 (fun _ h1 h2 => treeBlockF_at nb_21_67 h1 h2)
theorem nj_21_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_67 (fun _ h1 h2 => treeBlockF_at nb_21_68 h1 h2)
theorem nj_21_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_68 (fun _ h1 h2 => treeBlockF_at nb_21_69 h1 h2)
theorem nj_21_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_69 (fun _ h1 h2 => treeBlockF_at nb_21_70 h1 h2)
theorem nj_21_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_70 (fun _ h1 h2 => treeBlockF_at nb_21_71 h1 h2)
theorem nj_21_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_71 (fun _ h1 h2 => treeBlockF_at nb_21_72 h1 h2)
theorem nj_21_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_72 (fun _ h1 h2 => treeBlockF_at nb_21_73 h1 h2)
theorem nj_21_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_73 (fun _ h1 h2 => treeBlockF_at nb_21_74 h1 h2)
theorem nj_21_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_74 (fun _ h1 h2 => treeBlockF_at nb_21_75 h1 h2)
theorem nj_21_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_75 (fun _ h1 h2 => treeBlockF_at nb_21_76 h1 h2)
theorem nj_21_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_76 (fun _ h1 h2 => treeBlockF_at nb_21_77 h1 h2)
theorem nj_21_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_77 (fun _ h1 h2 => treeBlockF_at nb_21_78 h1 h2)
theorem nj_21_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_78 (fun _ h1 h2 => treeBlockF_at nb_21_79 h1 h2)
theorem nj_21_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_79 (fun _ h1 h2 => treeBlockF_at nb_21_80 h1 h2)
theorem nj_21_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_80 (fun _ h1 h2 => treeBlockF_at nb_21_81 h1 h2)
theorem nj_21_82 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_81 (fun _ h1 h2 => treeBlockF_at nb_21_82 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 2636 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_82
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def g_22 : Nat := 0x15151577155755ff
def ep_22 : Nat := 0x42408800000062000040a800000062004200aa040404000402000010101022100200001515154415545500
theorem epk_22 : ep_22 = edgePack fullMask g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 8, g_16), (m_17, s_17, 8, g_17), (m_18, s_18, 8, g_18), (m_20, s_20, 8, g_20), (m_21, s_21, 8, g_21), (m_19, s_19, 7, g_19)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_18
  · exact lb_20
  · exact lb_21
  · exact lb_19
theorem sub_22 : ∀ b ∈ bds_22, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x7ba4178001 0x26b7cd6e9ada31bc6368c6b18d2319c6328c6318c2317c62d8c5718a66dbcdb69b6b36d26d9cdb29b6336c26d7cdad9b5736a62d3c5a58b471686a9bd536aa6b54d2a99d532aa6354c2a97d52daa5754a6293c5258a47148668fcd1d9a37346725be4b7496d92bf257a4adc95992a7254a4a8894f129625284a38946128664fcc9d993a326e64d8c99a92f5256a49d491b86f70dae1adc34b86770cae18dc30b85f70b6e15dc29884f1096211c421983f307660dcc19a82f5056a09d411b81f7036e05dc098c5f18b6315c6299b5f36b66d5cda98b4f16962d1c5a1aa5f54b6a95d5298a4f1496291c5219a3f347668dcd19c95f92b6455eca9894f1296251c4a1993f327664dcc99a92f5256a49d491b85f70b6e15dc29884f1096211c421983f307660dcc19a82f5056a09d411b81f7036e05dc09803f 13 8191 7 127 11 2047 15 32767
def f_22 : Nat → Nat × Nat := unpackForestF 0xd5c3f 1 9
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 fullMask g_22 ep_22 2 bds_22 (dagTraceF fullMask rootStock 9 f_22) (cur_22 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 2 (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 2 (dagTraceF fullMask rootStock 9 f_22) cur_22) = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 2 → (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 2 (dagTraceF fullMask rootStock 9 f_22) cur_22) i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin fullMask rootStock g_22 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def wg : List Gate := [⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [15, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936922112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264008 * 2 ^ 32 + 3936922112)) (11 - 1) := by
  rw [show canon fullMask (3941264008 * 2 ^ 32 + 3936922112) = g_22 by decide]
  exact lb_22

end PEqualNP.Outside.L_meta_87927

theorem PEqualNP.Outside.L_meta_87927 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3936922112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936922112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87927.table2_from_lowerBin (3941264008 * 2 ^ 32 + 3936922112) 11 PEqualNP.Outside.L_meta_87927.root_lb PEqualNP.Outside.L_meta_87927.wg 16 rfl PEqualNP.Outside.L_meta_87927.wfits PEqualNP.Outside.L_meta_87927.weval
