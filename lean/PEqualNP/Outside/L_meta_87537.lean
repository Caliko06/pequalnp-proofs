import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87537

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

def m_0 : Nat := 0xc000c000c000c0
def s_0 : List Nat := [0x40004000400040, 0xc0000000c0, 0xc000c0]
def g_0 : Nat := 0x40004000c0
def ep_0 : Nat := 0x40008000000040000000800000000000000000000000000000000000000000000000000000004000400000
theorem epk_0 : ep_0 = edgePack 0xc000c000c000c0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xc000c000c000c0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x22222222
def s_1 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_1 : Nat := 0x20222
def ep_1 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x22222222 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa0a0a0a
def s_2 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_2 : Nat := 0x2020a
def ep_2 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa0a0a0a g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xff00
def s_3 : List Nat := [0x5500, 0x3300, 0xf00]
def g_3 : Nat := 0x1700
def ep_3 : Nat := 0x60000000000000012000000000000001400
theorem epk_3 : ep_3 = edgePack 0xff00 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xff0000000000
def s_4 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_4 : Nat := 0x170000000000
def ep_4 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_4 : ep_4 = edgePack 0xff0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff000000000000
def s_5 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_5 : Nat := 0x17000000000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_5 : ep_5 = edgePack 0xff000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x2222222222222222
def s_6 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_6 : Nat := 0x2020200020222
def ep_6 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x2222222222222222 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xa0a0a0a0a0a0a0a
def s_7 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_7 : Nat := 0x202020002020a
def ep_7 : Nat := 0x800000200000002080002000000020008000000000000000000020202000202000000000000000000
theorem epk_7 : ep_7 = edgePack 0xa0a0a0a0a0a0a0a g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_7 : ∀ b ∈ bds_7, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_8 : Nat := 0x40004000c0
def ep_8 : Nat := 0x400080000000400000008000000040004000c0000000000000000000000000000000000000004000400000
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

def m_9 : Nat := 0xcc00cc00cc00cc
def s_9 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_9 : Nat := 0x40044004400cc
def ep_9 : Nat := 0x40008800000040000000880000000000000000000400000000000000000000000000000004004400440000
theorem epk_9 : ep_9 = edgePack 0xcc00cc00cc00cc g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf000f000f000f0
def s_10 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_10 : Nat := 0x100050005000f0
def ep_10 : Nat := 0x4000a000000040000000a00000000000000000000000000000000000100000000000000010005000500000
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_11 : Nat := 0x17000000570000
def ep_11 : Nat := 0x40000000000000000000000000000000000000000600000002000000120000000200000014000000540000
theorem epk_11 : ep_11 = edgePack 0xff000000ff0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaaaaaa
def s_12 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_12 : Nat := 0x202aa
def ep_12 : Nat := 0x2a800000000000200a8000000000002020000000000000202000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaaaaaa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x33333333
def s_13 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_13 : Nat := 0x11131333
def ep_13 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_13 : ep_13 = edgePack 0x33333333 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f
def s_14 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_14 : Nat := 0x507070f
def ep_14 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00
def s_15 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_15 : Nat := 0x15001700
def ep_15 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_15 : ep_15 = edgePack 0xff00ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff00000000
def s_16 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_16 : Nat := 0x17005700000000
def ep_16 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_16 : ep_16 = edgePack 0xff00ff00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff0000000000
def s_17 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_17 : Nat := 0x1500170000000000
def ep_17 : Nat := 0x200000000000000000000000000040006000000000010001200000000001500140000000000
theorem epk_17 : ep_17 = edgePack 0xff00ff0000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff
def s_18 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_18 : Nat := 0x17ff
def ep_18 : Nat := 0xe8000000000000060000000000000012000000000000001400
theorem epk_18 : ep_18 = edgePack 0xffff g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffff0000
def s_19 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_19 : Nat := 0x15570000
def ep_19 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_19 : ep_19 = edgePack 0xffff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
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

def m_20 : Nat := 0xffff00000000
def s_20 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_20 : Nat := 0x175700000000
def ep_20 : Nat := 0x4000000000000006020000000000001202000000000000145400000000
theorem epk_20 : ep_20 = edgePack 0xffff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff000000000000
def s_21 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_21 : Nat := 0x1517000000000000
def ep_21 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_21 : ep_21 = edgePack 0xffff000000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaaaaaaaaaaaaaa
def s_22 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_22 : Nat := 0x20202000202aa
def ep_22 : Nat := 0xa800000200000002a800020000000200a8000202020002020000020202000202000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaaaaaaaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_12, s_12, 5, g_12)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_12
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x3333333333333333
def s_23 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_23 : Nat := 0x1113131311131333
def ep_23 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000001110101011101000
theorem epk_23 : ep_23 = edgePack 0x3333333333333333 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_13
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccccccccccc
def s_24 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_24 : Nat := 0x4040444044404cc
def ep_24 : Nat := 0x400088000000400000008800000040004000c8040404000400040000000000000000000404044404440400
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c511c6b8da50682e321416040b818540a2411106b87a5038ae1a540a240582c241206080546010100c9004492069cf94f74a5b051d4286984f44259811c8086381f180d8805c1026001f 10 1023 4 15 10 1023 17 131071
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_24_1 (Nat.sub p 32)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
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
def g_25 : Nat := 0x50707070507070f
def ep_25 : Nat := 0x800000200000002080002000000020008000000000000000000020202000202000504040405040400
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_14
  · exact lb_2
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
def g_26 : Nat := 0x10101050105010f0
def ep_26 : Nat := 0x4000a000000040000000a000000040004000e0000000000000000010101000100010001010105010501000
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_0
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c511c6b8da50682e321416040b818540a2411106b87a5038ae1a540a240582c241206080546010100c9004492069cf94f74a5b051d4286984f44259811c8086381f180d8805c1026001f 10 1023 4 15 10 1023 17 131071
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_26_1 (Nat.sub p 32)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 33 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 33 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff
def s_27 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_27 : Nat := 0x170057005700ff
def ep_27 : Nat := 0x4000a800000040000000a80000000000000000000600020002000000120002000200000014005400540000
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_11
  · exact lb_16
  · exact lb_0
  · exact lb_5
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21b30b20b20b20b20b208198008008008007c27c07c07637417405505405405405405025005004a3481480290033001 0xf9ae03c5e078ba58d3501a28b24d3c48a165742caa8594d0b28a0e1681c2c98056070a2601181c2283c5e078ba70d7491aa9b25d0e4aa685782cae9915c0b2aa165482ca685945300bc0e174c02703849070840e1041c1d0d03607054080981c0d05816284b84c5701da211234202680ed40b22f1545a248ac3d14871ab03b4e0949a129142ca6859450b26a0e168682b03839070541209849ae0815c0c4880e8d0289203a50166bc28d6839ab043520969412d18192b03a3e0b27a164d42c928385a040ac0e128242303829a869f38d1e4927c32470946ef853dc0a3ad1374424e7413c1c2597047070860e0ec601b8382b0204e0e06c2c0b8001f 12 4095 5 31 11 2047 19 524287
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x84d8408408218018005b35a05a05a05a05435405404e34e04c12ef2e02e02e02e028328028022322020102f020001000 0xdcd3609a2ac24d7e48aec559d8a30585d0b0aa161341c2485845070820e0641c2803c5c7a6baccd55e12ea8255762bcec539709b23126740bc16175c82e038590b0aa161481c28838500b09a161142c0ab525c680b80e141911a03838620680e141ba2f3645a668acc114979ab04a4d0948ab855824930584d07092161141c208583507032a8d71482e038504e4880e0a1301203850586bcacd6941ab253520969412d19212b231560928c160f41c1c8583507062160941c0ca125c 12 4095 5 31 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808428408216ac6a06a06a06a06a047246042242040128c280280280280280052040021020001 0xb01301c40ac5329b56a6d18265d09954264d09915b94dae514b04d07126a845071069b5ea6d3a925e099768a5c099542652099342645098d6815d6655579359e1741c59241541c511c0d6684c07102594c09d74275509d3427458c95a3246585366145161341c49941141c4190d78275d8ed70275509d48274d09d16325e8c93826368a575415548496205d07164385507144182584972035c 12 4095 5 31 10 1023 18 262143
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_27_2 (Nat.sub p 64)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x2c04caa516b14caa1140b4f9ed3a7a5e9e972795d9e1740b479a13251459653250450293e235e88d72224e88576205d0291e125c7ed16035c7e914094f72d75ca5d72539c85e7217009475d179745a68971a05c5d1598a34620d174525cd597156024dd1b5e46d694b5c521711b564c911302446d491a5646558092742970f3453ed70f2450213cc35d30974c15e30570c04e0211c6c5e1b1689a5c265706c56208d081341b1486b561a158083704d78135a10d70415c04d582a440a49013520495810560209c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 89 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 89 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 89 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_2
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff
def s_28 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_28 : Nat := 0x1757000017ff
def ep_28 : Nat := 0xa8000000000000000000000040000000e8000006020000060000001202000012000000145400001400
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_3, s_3, 4, g_3), (m_20, s_20, 5, g_20)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_3
  · exact lb_20
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1e0f0783c1c2e07038193c86432190b95c2e170a1d02813190c824111883503801 0xca5cc250b238aa34a134835c7b506a4c6244592432302244223433442a5c1a541124db4fd34bbb479b43924f8a4b724752434a3f423b3a370a33001f 9 511 4 15 10 1023 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0xe9e1d2f12e62500e8f48e291a51340e86193c325bf5c7ea0191d7262e445a48190c31f863b0c6e2d1052e123414a82490319801f 5 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 28 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 28 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 28 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 28 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff0000
def s_29 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_29 : Nat := 0x1517000015570000
def ep_29 : Nat := 0x40000000000000000000000002000000420000040600000402000010120000100200001514000015540000
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_11, s_11, 5, g_11), (m_21, s_21, 5, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_11
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 6 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff
def s_30 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_30 : Nat := 0x155717ff
def ep_30 : Nat := 0x2a800000000004200e8000000000402060000000000100212000000000015541400
theorem epk_30 : ep_30 = edgePack 0xffffffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1), (m_18, s_18, 5, g_18), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_12
  · exact lb_1
  · exact lb_18
  · exact lb_2
  · exact lb_3
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x99025c28a362418902240860e141840610084020828105c507005c007001b436c05ac16b01ac06909a0167059c0660588452408ef0188001 0x1e24c00e4a008a5d0229540695601a5541f14e0545081d13e0284c80392e01a1580685400e0b80381e01a1101a3440649100694401a5100613001ad401425001a9301b45e0611481734d058d1408a4d0229140495e054568131560125480694e01a5341213e00c4c80685600e0b80684403cd100e23401a4d0069340184c00935001a94006a3801451005234018d100495c01055003814040d780d352030d280b3460228f408a350125780a15a0205580495201c5380314201a4f80693d01a1580382e10917c4145b0f515c384530d8d7c3535b0c4d5c2c3530a8d3c2834b098d1c2134301a97c04a5e01a96c1c25a01a95c06a5601a94c04a5201a93c06a4e01a92c06a4701a90c1124201a8fc06a3e01a8ec06a3701a8cc0223202257c0395b02255c0395302253c0394b02251c039430224fc0393b0224dc0393301a1580382e00e07a4f34f938d2e3b3478c4d0e2e24f8b492e1a24784090e0e23f82c8ee0923775c8cdd514f72452db61476c050d7b13f5dc4ed7213756c4cd1612f4484ad041273a848ce904f35c128cb0472901189303f2440dc8002f1f809c4401f00405c0001f 14 16383 6 63 11 2047 22 4194303
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x800f11e03b1760e8585300588a114028050091120231460884c51802a6540919201aa2c8580a11400a010002 0x806d8fcd8035363e2603448064501e1a43b344304a012931d12406a44094800e521c8a2068446e4b01a9508118068540d4781e8e0351a0a230688d8cd1803536322601e460384c181ae2f3541a480128f1711c06a34094600e4e1689a068342e4a0ac92035220c240524701a8d129a006a5c4e4a0589005918242380c46090d112a2a06a3c464701a8d0191803938442681a0d1011c03938 11 2047 4 15 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0f703b03b0ad60ea06d9f681b405906c81640b205902c8128f920c9024032009004802401200900393c4622000820010000000 0xbe2981a0b2f22a03a38ba4694457250a64613c07271704d01c980683c09268124901e2f03c5da86b368d46492cd9251072ba0e5241ca0868560d08c1a110341f0682e0702c0ed12b1285745aaa8ac12d7aa1ad53356096a40ed381da6d2249a2483408e6311883949072821a1581d1a4d3509c6b530d5a59a74a342094bd2496a412b04a528e49d189081d1f03a3d072720e4c4342b7c45ff68b7dd15f9229f035fde6b7acd5f31a9e434fc469780d1ed9a183a5f074b60e95c1d2983a4f074960e91c1d2183a3f074760e8dc1d198395f092bc0e56c1cad03957b02ac0e54c1ca90394f9e29c0e52c1ca383943072840e4fe289f0393b0726e0e4cc1c99068560d09c1a0f81c1303816864b01a950d920068540d498169202d2215240 13 8191 6 63 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe7f83c1ec6d81a87505e6bc1782f05e099330231ba6740e05c02c6580b01602c03526809212014820402000 0x3e2f87c5b0f8ae1f14c3dad04b52fe6841e57c3cad879570f2a62253c44a58894711286224f41c988892d0d0ac0e563e8aa06854ae2b9505301ca405944072801a132b0a67a36cf26c1e05b01cb05514c0d0d9d8d23a9a203a48e8488125301ca473144072801a1101cac711540d0a938532489e039380f2680e4c0341e4d13cdc8d9b518360b603960982781a1b351ae6935407471a08d0249e03938ce2680e4c0341a03948ca2892c4f034225215c072718c4d0341a5f230bc681845701ca80685c 11 2047 5 31 11 2047 19 524287
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd813543d30b481d203441d103401d003400bc5242c8239bd36a15a416901944620d802600144f50054004f053c04f013c04e04e940eb000e 0xa04609f36c06b609923806b4c9824806834973480682404a349a350068249b35a993569834e9734204a5e9625a9525604a5206a3e06a3d0894d0894508939089310892d039290892503921068560681e05c5b05c5305b5f04b5e06b5b06b5a06b57a235605b5304b5205a5fa125b9e25705a539d24f9c24306a3f06a3b9423906a3706a3306a310595f0895b08957059530894f0894d08945089430693f0693d0693b03939069370893506933039310892f0892b0892708923068560681e05b5e05b5204a5e05a5a05a5604a520894d0893d089350892d0392908925039210585605c5a04c5205a5f05a5b05a5705a53922410595f0595b05957059530894d039410893d0892f0892b0892708923058568825c8524c05a4805a4406a408734c8f3608e26c06a608624c8335c06a3c068248235c0682406c5e06c5d853598a35107a4907a410895d0395908955039510892d0792506846068440681e04b4487250068248845a8645604b5e8535a8435604b5206b4e06b4d832498224108949089410893d0393908935039310892d08925068560681e07c5f9045b8d45707c5307b5b07b538c34b8b34306a5f04a5e06a5b06a5a06a578925606a5304a5206a4f8124e06a4b06a4706a4306a420795f0895b08957079530894f0894b08947089430893f0893d08935089330692f0692d0692b0392906927089250692303921068560681e07c5e07c5204a5e07a5a07a5604a520894d089450893d0892d03929089250392106856 14 16383 6 63 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9081123e2404345773ec89954f2a415306a505441a8805100a2013639bec37806e04dc015982b005504aa0154029843b602b30540031e01140008000 0x4a4e07a4205a3ec02320494e059420793ebf13205924be04db2045ae02d05825aa01d0781506958bc1500494cb2144b104405b5ec635204b4e04b4207a5ec525204a4e04a4205a34c415e0695a06956c21520494e0594d0494c0594a05946c1145bd144049420584db0045ad03d05835a902d07825a601d03819bb0150381104b4f08b4e04b4d05a4f05a4b05a4705a4304a3f04a3b04a3704a330794f0694b06947079430493f0493b04937049330592f0592b05927059230884f0384b06847038430483704836088350582f0382b05827038230781f0381b078170381303c5d06c5503b5e03b5d05a5905a5104a3d05a3905a3504a3107959079510493d0793907935049310485e0485d0884e088420483e0483d0483c0383904832038310582a058260781a078160582405b5405834048240781407a54078240481405a34b315cb2154058340782403818b101403b4f06b4708b4305a4fb724b05a47b624305a3f06a3b05a3708a330794fb514b07947b41430793f0693b06937089330792f0592b05927b01230484f0484e0484d0883f0883e0383b0683703833088320882f0382b0582a0582705826038230881f0381b0781a078170781603813ae14406b5a05b5605b4a05b4608a5e06a5a06a5608a5204a4e05a4a05a4604a4203a3e03a3d05939ad131ac129a61210885e088520584d088450383903831aa1440494ca714406a5a06a5607a4a07a4607a3ea92320895e0695a06956089520494e0794a0794604942a813ea61320392e0392d0885e088520784d08845038290382105a4f06a4b05a47c924304a3f05a3b05a3704a330794f0694b06947c71430493f0793b07937049330792f0592b05927ba1230884f0684b06847088430483fb903d0883bb8037af03504833ab02f0582b0582708823a501f0781b078170881306c5e05c5d05b4905b4196259a32510895d0395908955039510893d0593505846068440681e9b34806a4c9624807a4406a409a248 15 32767 6 63 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf903e40f903a8fea037cbb99a819a0023928e01f127b05e817905e40760dd416a2cd3634007d51f0029508081820504140020c0020000000 0x7b5a07b5607b4ede34204a5e07a5a07a5604a52dd24edc24203a3e03a3d03939039310785603a3d03a350495e0395a0795603952da14e039420793e0393d0785605a4f05a4b05a4705a4304a3f04a3b04a3704a330694f0694b06947069430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483d0483b0483708835048330582f0582b05827058230781f0781b078170781304b4f05b4b05b4704b4304a4f07a4b07a4704a4307a3f05a3b05a37e62330494fe514be414704943e113f0593b05937df133db12f0792b07927d9123d804605c5a05c5605b4e06b4d05a49d2241d6239ce23105949089410893d0393908935039310585605836048340681e07b5a07b5607b4ed1342d424ece24206a3e06a3d07939089310892d0392908925039210685606826048240681e06824068240484403928cf1240482405a34d2460d136005b44d026c06a6806a64ce26004a5ccd2540682c0682405b5f06b5b06b5905b5706b53d535104b4f05b4b05b4704b4306a5f06a5b06a5906a5706a53d325104a4f07a4b07a4704a4307a3f05a3b05a37cc2330695f0895d0695b03959069570695506953039510494f0894d0894b0894708945049430893f0593b05937089330892f0792b07927089230485e0484e0683e058360682e068260681e0681606b5a05b5605b4a05b4604a4205a3e06a3d05939c6131ca129c212106859088510584d0884505839088310882d03829088250382106a5a06a5607a4a07a4607a3ec523204942c813ec21320692e0692d06859088510784d0884507829088210881d03819088150381106954c014406954bf14404b400494c03818c301405a340495c 14 16383 6 63 11 2047 20 1048575
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xff03e85fa03d06f10fc01d95f601d8035c1d7035c0d7035c0d703056c103040c102c8f81c543150013c13d48b111a486801a002cf0b0000b 0xe8e1fc468f215c01c9c3c04d007470fc234788ae3b8531d82780393001daa0124d00d06803c5001e2f00f175e86b2fa35103da6be4d140f4b207a5103d2481e904072ba0395501ca480e5040725a039250342e81a1540f09a0784a03c230221141108803b447b1283dd169ea8ac04b5e7a1ad3ccd58096a403b4e01da6bc8925e2482f02397611880e524072820392d01c92b68168110ac0884d0442281a0f40d06a07b5a771a10129780f4b407a56025293b4939d848403a3d01c9881e1680f0ac0883d0341681a0940f8bf0345b7fa2b81f14c0f6b607b537e9a5becd0c074be03a5b01d2b80e94c0749e03a4b01d2380e90c0747e03a3d01d1a80e57c092bc0395b01cad00e55df02ac0395301ca900e53dde29c0394b01ca380e50c072840393f7589f00e4f40f0bed905a0442b8221581109e088470441f80e0bc0704e0381f01c0e80e05c0d02a04b5f025ad812d5c096a604b4f025a5816d240968e04b43025a081297c094b604a570252981293c0949607a490252381290c0948205a3f02d1d8168dc0b4660495f024ae81256c092ae08955024a981253c0929a0494b01ca481251c1128a0494301ca08164fc0b2760593702c9981e4bc0f2560792703c918121580908cd804474016013178098a404b5e025a9016d10094bc05a5a02d2b012949c629a059456f09e81e4d5b825a039297389280e4840b0ac04a5e01d2e80e954074a403a4a02d2300e8e80f46c0495601caa816538072840793e01c9900e4b80725a0485601e2f00f1740b6b205b5103d2c81e944092bc0495d024a700e524092840394102c9d0164d80f25407926024230221100b8b405c56025af016d680b6ac04b5201da700ed340b492e32417111cb708c4072920394102c2b00e9340748a0495e01cad016558072a40594e01ca6b804f80726405856 14 16383 6 63 11 2047 21 2097151
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x848109021204144828105020a0400564eeb4553eaa4cc3abc6738ce015912b005600ac0144528025000a0013c123902e641d002450480060c0c00006 0x11e3508e9a4470971d84811a3508c9a03b0942304980885c03e2fd6916eac8ae07c5303dadd54d6a9e6ac07b53a69a7530d2e966874634203d2f81297a8a4b74225aa012bcf49580f4a604a529d927ccc93a604972e24795121c889080747e03a3e01d1e81e57c072b71f15701ca9c6c53c072971714701ca180e4e4072660393103c2fb6c168110aea50560442782211c1107e0883d0441a8220bc0d05a088270341280e07c1102e07c5e03e2d01f1580f8a404b5e03dad01ed58096a40394d01ca480e514072820393901c9880e4b40f0b407856044268221140d07a0683503da781ed2c0f68e07b4301ca780e52c0728e0394301c9f80e4ec0726e0393301c9681e13c0f0940784703c230220fc1106e0381f01c0b80e53c072960394a01ca3816518072860584f02c2501611c0b08c0381f01c0b81f17c0f8b607c5703e2980e97c074b603a5a01d2b81e958074a603a4f01d2580e91c0748603a3d024af01e55a2a29d1414c898a200e4b80f0be0785a03c2b81e1581109e0884701c1780e09c0d02a07c5e03e290129780f4b407a56025294385361228aec12d8509281e1680f0ac0682d0341281f1780f8a404b5203d2d01e95a2047a0795a03cab4345360e28aee13d01c9480e4840f0b4078560341681a0961c6a0ec34086928430920110780682c01c90428d4212681082508392000e500072400885c0441e01ed3c0f69607b4703da181a93c0d49606a4a0352381e9180d48606a3f0351d81a8dc0d4660784f01c2581e11c070860883f01c1d8220dc070660682f0341380e08c0f8be07c5b03e2b81f14c0f6b404b52889a101e96a1e4840795f01cad81e5680f2ae0795601ca9c2c53c072970614701ca1bac4f4072420785f03c2d01e15c0f0ac0884f0442381a0f60a0780882d01c0f82205dee2b8f414c01ca40165100728102234024ae3d8532026c10016c01cb0012571f22a8f514c 15 32767 6 63 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa418508407c47a17a07817807807807615325015004654603e43e03c13a13243203012e12c12c02c02820ce0c00c0006 0xe4e27e8bc07c5d9b9accf8d44074b203a5103d2481e904072b20395103ca6c805140d0ba0685503c2501e11a786a003b409912c49c9400968939250928924e916a708ac04b5e9b9ad4d8d58096a4ec34e939a6cd49266848203a3901d18c705363028add05a5402b01a0f40d06b2d244991ae468931d8479311240441200ed425e680ed25c961204b49324a4992735c961aa47493256248a7044928924904924a2992413c0252f4a496a504ac04a527692749c935e047d2623d91893428495b80b4a60560341681a096426c007a6802530012972404a808854 12 4095 5 31 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb02ec0a559d316d1db016c01b00671551353054c053013074c0108a4200dcb3118b052b04a812a00a801650445110044005301400014000 0x58cd6ac26ad6034eaf9a101297abc4b55d256025293b4939d848403a3e01d1e80e5340728a0393901c98b80168110ac0883d0441a81a0b40d04a05c5b02e29816d7ee26b76d35702da9dacd3ed268603a5f01d2d80e95c074a603a4f01d2680e9140747e03a3b01d1b80e8cc072be0495e01cad80e568072af6615601ca980e5480729f6414e01ca680e4feb827c0393b01c9b80e4cc072640585f6f82d02215c110ac0884f0441f8220dc0705e0382701c0f80e0740702e0681503dae528d02744b93724c02d24016912524813934cac9b001ed32b04d9572609c126012d780f6bb41355025a901e93a9448404a3d01d1d00e8d80946a03a3403c9500e4a40f24c0392103c2d01e1580d05a0682502d1a0129380948405a36a989d5484d80f0940784603e2ed50d46a26a15025d02527012908072a20685d03c2501e1180f8b407c5603dab3b8d38094bc04a52a711a80e4e40f0b4078560341acd4d71dc498ec23c01d1a00e4a2622493435c01d1c3b08c0072512b12401d1a2a81100f8bc07c52025af012d4a7869b2f345a512d5249580747403a368f0a6c645169025403929a389300e485bc0b4a90560341681a0940f6d93f364909260128f00f24807a569f92ad1093a5248407a3ea191e81e4980f24a0785a03c2b01a0b40d04a03b68a09ac0129b27e4b007a50 14 16383 6 63 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x97012e025033c776e2ac755766275e479c8f00fc8995922c040148000f431e8037186e00c8519002c185218a0108ae11000478041008000040000000 0x2fc8c005b68025b0012d72fa6a80885402e2debd16b528ac05c5302daf812d7b506b7a535ad19abe80d580b6a604b5201da780ed380769a05a5fcf92de6c95c0b4a79a24fcc124e5c90f244839023fc691de148e70646f7f2339111881657c072b77c15701ca980e52407286039418d89780e4ae1624e0392302c2fb84168110aeab056044278221341108a0883f0341e8220dc0d06a0882f0441380e07c1102e05b5e02dad016d580b6a404a5e02d2d016958094a40394d01c9e80e4e40726a0393101c9480e4840b0b4058560441e8220d40d05a0682502d2781692c0b48e05a4301ca780e52c0728e0394301c9e80e4bc072560392701c9181613c0b0940584702c230220bc1104e0381f01c0b80e53c072960394a01ca3816518072860584f02c2501611c0b08c0381f01c0b816d7c0b6b605b5702da980e97c074b603a5a01d2b816958074a603a4d01d1f80e8ec0746e03a33024af01655af427d7913cbc09a00e4b80b0be0585a02c2b8161581107e0883701c1780e09c0d02a05b5e02da90129780b4b405a56025294684f61026aec12d850928161680b0ac0682d034128131480b6bc05b5202d2d01695aea49a0595a02cab5945363227b0713501c9480e4840b0b4058560341681a0940b69e05b4b02da5016d1c0b68c05b4302ca781652c0b28e059430349f81a4ec0d26e0693302c2780e12c0b08e038430341f81a0dc070660881f01c0d82205c0702605c5a02629016d680b4be05a5b02d2b81694eec4837423102caf80e56c0b2b40595702cab00e54ec829a039318b89780e4ae0c24e0392302c2f8161680b0ae0585603426dcc1301107a0882f0441380e07c1102f6314caf09e00e4e00f26803930b8122012572c42796f460b70b600e580092b967154b089e00e922d848803948768a25804f0074716a234b28ae57c531d82780393001d2a0124900d04803c5001e2f00f1740b6b205b5102da4816d06bc4b36825102d26d9c914072ba0395501ca480e5040727a039350342e81a1540b09a0584a02c230221141108805c5a025af016d680b6ac04b5201da6d94905e0472ec23101ca08161680b0ac0884d0341e81a0d40746962350 15 32767 6 63 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41b40b40aa59e69e088b7e57c17a17a07a05345204854804613e43c13c03a13a03813803801521400c40c00a1081004 0x62c9233c8c19d36cce1b0016923144716535c761a600ed131249003938c889a013178098a405b5a02dab01695b3248d6523e01c948161680b0ac06825c41a400e921d848003928c009200e9115c08804c5e02629016d780b6a58f34ac21a365896b2a4ac03a4a01d234784f61a26b9412a01c94e4c49807242e305a5682b01a0b40d04b0e35c761a66389232226808834c111a63cd431c6992634001d280128d3166a124124c61ad628d5b1269d883420252f61c96b0c4ac04a5201d2700e909d847d2623d8e89ec304d5c40b4ac0560341681a094078a0f035cc21206048c30449924238931a4604d12384b980124 12 4095 5 31 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc701c602c483c284c280c280c084b98e98c287a27c966ba260964ca829c6201320001f811f801f801c07170a1485148014800e8c0e800c050c000b8103900007 0x2cc1500d0b8b204401d2a0124900d04803c5002d1a0164d00f249ba350dc92801254162089c0460df9b0016d137c4d929268de9326f0980094b9bb25402ca201e4d007251b81245802a00f17c078bc03c5d02daff20d6f4a6b205b57e39a9f14d440969e05b4b02da3812d0c0f4bfc425ba112c81e95f864a7c12510252781e92c0f48e04a4303d1f8168ec0b46fb7233024af812578092ba0494f024a700e52c0729203943024a100e506f827e0393b02c9d0164dc0b26c039338f89780e4ac0f2540792703c9300e48c110be0685d0442b81a1540909e0884d7202502211d7008c08845578220220fc0b06e0882f03c1380e07c1102e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f01ca580e51c072860393f01c9d80e4dc072660392f01c9580e49c072460484f0242501211c0908c0583f02c1b81e0bc0f04e0381f01c0b81293c0949604a470252180e53c072960394a01ca3812518072860392f01c9580e49c072460484f0242501211c0908c0782f03c1380e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f01ca580e51c072860393f01c9d80e4dc072660392f01c9580e49c072460484f0242501211c0908c0583f02c1b81e0bc0f04e0381f01c0b812d3c0969604b47025a180e53c072960394a01ca3812518072860393f01c9d80e4dc072660484f0242501211c0908c0583f02c1b80e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f01ca680e52c0728e0394501ca180e4fc072760393701c9980e4bc072560392701c9181213c0908e0484302c1f8160ec0b06e058330341781a0ac0d04e0682301c0f80e05c0702604c5f0262d81315c098a604b5f025ad812d5c096a605b4f02da5816d1c0b68603a5f01d2e80e96c074b403a570252b00e9540749e03a4b01d2380e90c0747e03a3b01d1b80e8cc072be0495e01cae80e53c0b29c0394dda8a600e52c0728e03945da0a200e50c072840393f03c9f00e4f7662780393b01c9b80e4d7642680393301c9900e4bc0725c0392d0242f812168090ae0485602c2781611c0f07e0783701c1780e09c0703e0381d01c0d00e05c0702c06815d880a0131780b8bba445502629012d340769403b46025a280ed100b4739623102c9d00e4e40b26c0393102c2d0161580d07a0583503d22012d380968407a35d60956ac4980b0940584602e2eeb8d740969c04b42d6928ea8940072a20685d02c250161180b8d9a2464bf1ae012d300b26805b56d11aa816d3b4e69ba6239949188164d80b26a0585a02c2b01a0f40d06a03c68d222c012db3446b005b5001c946891780b8ba03b5901da8816d240b68387259d092880e564072a20594dbe8a281a1740d0aa0584a02c23016d63186919625003d2661c9200f48929240 16 65535 7 127 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb83b709b700b681b484b480b3829b31882667c167806701618b5617560056004b164b004b004a813f96203f1d851b051b0011140e850c050c00021401020002 0x784d100392877c491e945400e8e1e62340165b1e21643c45715f14c3b04f1de014770931db4542089709724c01a0d1d945401a0b007c5e01716c05c5301f14805b5e01ed6c05b53016d4a0534401697c04a5e81096e0225a80495dfe25601694c04a5201657dd215b6dc55c0595365c53d9214d5d05156914352c4fd4613d43c4d4fb1337ec4bd2212d7d84ac039297c049deb12577448c0392101617ce605a33015cba05627013c8b03f7680bc0682d76009c0682516c07c2101700ed3c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0494f01252c0494701250c0693f01a4ec0693701a4cc0592f0164ac0592701648c0484f00e12c0484700e10c0683f00e0ec068370160bc0382b01609c0382301e07c0381b01e05c0381300f17c03c5e00f17404b5f012d6c04b57012d4c04b4f012d2c05b49012d1c04b43012d0404a5f01296c04a5701294c04a4f01292c07a4901291c04a4301290405a3f0168ec05a370168cc0395b0125680395901255c0495600e54c0395101251c049467445140593f00e4ec0593700e4cc0792f00e4ac0792700e48c0485f0121740485a01215c04856022154b905401213c0484d01212804847012118068457581100583f0160dc0782f01e09c0381f02205c0682c01715005a5401e91003a387508d1d015c734531cb13c00e4e1d313400e4c003c5e00f17405b59016d4407a5901e9440495e00e5740494e00e5240394200e5040393a0164d80392a01e4980685d01a1540484d012128048460221140884401716805c56016d6805b5600ed3803b4d016925d024173c8e5cb23100e5240394100e4e80393900e4e003931016168058560221340584501a0f40683500e4a007b5a01ed5807b4e734d0807a5a01e959cc24e72c90803a3e00e8f40393900e4c40392a00e4a40392800e4840785a01e1580883d01e0d40682d01a09404c5f01716c05c5701314c04b5f01ed6c07b57012d4c07b4f016d2c05b47748d0c03a5f01297803a5d00e95c03a5500e94c03a5200e93c03a4b00e92803a4701691803a4300e8fc03a3b00e8e803a3701e8d803a3300e55dd115600e5540394f7385380394b00e51c0394300e5080393f7284f80393b00e4dc0393300e4c80392f00e4b80392d01217ce505a02215c0885602213c058470220fc0783700e0bc0382700e07c0381d00e05c068150171b1a74605f4d50059342dc151a7468017190059440124d0b605401716805c5600ed6803b56016d39a734d016925c02417188e5bc2315f8534059450124f4059360124d4049340161680585601a0f40683501edb143360480950079242d41514336801ed9007934012490b405401ed6807b5601ed39bf34200e96803a56708939bc24201e8f94323d4844f4079350124b4079260124940492401e1680785601a0b406825012511ba1240124d1b9124 16 65535 7 127 11 2047 22 4194303
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d04602282fc67e03f01e84f016c33601b00c84640310550ea4152029013844952400d145842c00e206043001410418104080001 0x80117805c5d012d7807b52012d3805b49012d0805b4101297805a5201293807a4901290805a410168d1ff15d00e565bd15500e5440594d6ec5159513d0164d54912d01e4940685d01a1540584d01612805846334114bd0447f4931fc4544d09718824c00e8f1f713848c4d1fa24c7e4531e71247e11519425c520931f723c00e8c10a1347d4d31f414c7a0481f203c7c8d11f345400e8f19315c51c5312312c798481f103c01a0b1ed05401a0b004a5e7bc969bd256012949d415a6e05598014e5a85092b13e3f04c92312e3b04b4e705a2ec159ee02e01a0b40682c01a095ec022174074220157a08d00595c794551ea14c784051e4144780051e834478c551e712c77c051e41247908d1e534400e4a1e3124780491e0234 13 8191 6 63 11 2047 22 4194303
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf601d55faa0724cd5bd916b008d99aa5394a02940524195bd0d799ff2fd0533296410c81b5931165048a00128620142764423080104ae021c0208001 0x12d3c07b4b01ed1c04b4301290805a3a01253c0794b01e51c049438a44fe2813b8984de201335444b40484f01e1280784701e11a1f03f8780dc6d01f0cc05c07c5d00f16407c5500f1461c359670d440794a01e5180685d01a1540784a01e11807c5d8b0d722a351874d4004b4f016d2c05b47012d0c04a420168ea1b15d00e5440494f01e52c0794701250d9b13f0164ec059375b44cd4f12d01a1740484f01e1280784701e1189e03f0160dc6b01f0c405c04b4f012d2c04b4701292c04a430168ec05a3301253c0494b01251c049430164fc0593b0164dc0593301e4bc0792301213c0484a01211c048460160fc0583701e0bc6a01f0c005c04a4b01292804a4601290c0494f01252c0494701250c0792f01e48c0484f012128048470121180782f1a407c2f017012d3c04b4b012d1c04b4301292c04a430168ec05a3300e53c0394b00e51c0393f00e4ec0393700e4cc0392f00e48c0484f012128048470121180583f0160dc0782f00e07c03817012d6804b56016d3805b4200e96803a5601693805a4201e8f807a320125780495a012558049520165380594a0165180594201e4f8079320124b80492d0121680485601a0b4068251a00742d0158508c004b4f012d2c04b47012d0c04a4b01292804a4601290c05a3e0168ec05a330168c80494b01251c049430164fc0593b0164dc0593301e4bc0792301213c0484a01211c048460160fc0583701e0be1501f84c05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0593f0164ec059370164cc0692f01a48c0484f01212c0484701210c0583f0160ec058370160cc0782f01e08c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d3805b4b016d0c05b4201293c05a4e0129361924c01292c04a470129161824401290c04a420128fc07a3e0128f40495f01256c0495701254c0594f01652c0594701650c0793f01e4cc0492f0124b40492b0124a80392985c4a00492701249a161258484900492300e4840485f012168048570121580584f01611c0783f0120bc0482d0120a804827012098068258440906601f0b005c07c5a01f15804b5e01ed6807b56012d48ec34e3b4d080795a01e5599114e5b05080785a01e1580683d01a0d405c5b01f16807c5601714c04b5e01ed5a0d34e0169480595f01e56c0795701654d9a14f5ac50c0393983c4d54d12d01617c0785a01e15c0785627413c0683519007c2a01701714805b5201297805a5a01695804a52594534ee13d3b04b403929428494039210161680585601a0b406825016d6805b5601297805a5a01695804a523b08f8f0232016568059564c44f8fe1320161680585601a0b40682501714805b5b016d6805b56016d4c04a5e01695a0d23e01657c0595b01655c059536605354c13f3f44cc039298304940585f016168058570161588c03f01a0946201f0a005c04c5e01716805c5601314805b5a01696a062300161680585601a1340684501716804c52016d6805a5a8148c00595f01656c0595701654e0a14d00e5040585f016168058570161580684d18007c26017012d3804b427d44f60813501612805846012d3804b4201692805a467d48f5f92357e84a9f412601612805846012d0805a4f01692c05a4a01691c05a4601690e0723d01653c0594b01651c059438184f5fc12f7e04adf31277a448c0584f01612805847016119db02f76409c5e01f09405c05c54016db20036401e97005a4c0128f00682c01317804c52012d7804b52016d1005a5680095405a4e01e93405a3e0168f59614d0165154a13d01e4d52912d00e4a60312500e4840585a0161580682d01a09407c50016d4005b440129b200258016940c1054016d10be044 15 32767 6 63 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8afb1034a661deb6b55c4684d499c930126024a0c1de74bcabf93682117343833d452509c2082e0f041a103400506080810001c1038006040228001 0x12d0804a4f01692c05a4701290c07a3d01253c0594b01651c049436a84f64a12f9244ae4712790448c0484f0161280584701611a4002f8fc09c7901f0fc05c05c5d00f16405c5500f1463d25955c9440594a0165180685d01a1540584a01611805c5d012d0a4d25c92c9463e25001293c05a4b01691c04a4301e8f63c15d00e5440494f01652c0594701250da913d5584bc0792b01e49cff12301a1740484f016128058470161188d02f01e09c7701f0f405c04b4b012d0c04a4f01292c04a470168fc05a3301253c0494b01251c049430164fc0593301e4bc0792b01e49c0792301213c0484a01211c048460160fc0782f01e09c7601f0f005c04b4b012d2804b46012d0c0494f01252c0494701250c0593f0164cc0484f012128048470121180583f1d407c3b017012d2c04b4301293c04a4b01291c04a430168fc05a3300e53c0394b00e51c0393f00e4cc0392f00e4ac0392700e48c0484f012128048470121180583f01e0bc0782700e07c0381701316804c5600ed6803b56016d3805b4201692407a4101e8e407a310125780495a01255804952016538059420124f80493d01e4b80792a01e498079220121680485601a0f4068351d0074390158d4d0004b4b012d2804b46012d0c04a4b01291c04a430168fc05a3301253c0494b01251c049430164fc059390164cc0793101e4bc0792b01e49c0792301213c0484a01211c048460160fe3602f8d009c0781f01e05c04b4b012d0c04a4701290c05a3f0168cc0494f01252c0494701250c0593f0164cc0692f01a4ac0692701a48c0484f01212c0484701210c0583f0160cc0682f01a0ac0682701a08c0781f01e06c0781701e04c04c5b01316804c56012d3c05b4e012d3404a5f01296c04a5701294c05a4f01692405a4301e90404a3f0128ec04a3a01e8e63a2380128dc04a368e48d004a330128c40495f01256c0495701254c0594f01650c0493f0124f40493b0124e8039398e04e0049370124da371358cc4d00493300e4c40792f01e4ac0792701e48c0485f012168048570121580584f0120fc0483d0120e8048370120d8068358c80d00782f01e09c7201f0e005c04c5e00f16803c5601314805b49016d0404a5a0168c80495e0125480593a0164d80485a0121580684d01a11404b4f012d1c04b4301293c04a4b01291c04a430168fc05a3b0168dc05a3301213c0484b01211c0484301a0fc0683b01a0dc068330160bc0582b01609c0582301317804b5f012d6c04b57012d4c05b4901296805a3201257c0495b01255c0495300e526301450164fc0593b0164dc0593301217c0485a01215c0485601a1162f0440160fc058371c007c3601701317c05c5b01715c04c53012d7804b53012d4805b4b016d2805b4601ed0c07a4f01e93805a4b01691c07a4380890804a3f0128f804a3d01257c0795b01e55c0495367c53c0594b01651d7114301e4fd5513d01e4d40793301e4bd4212d01e4ac0392901e49c0792501e48c0392101217c0785a01e15c0785628413c0584701e0fc0782f01a0b40782701a0946f01f0d405c0494f01652c0594701250c0484f016128058470161186e01f0d005d7014001a0f004c5e01716805c5601314805b5a016d5804a520169219e14d016524059455bc5059c13d00e4e62b13500e4c55412d016168058562801340584501a0f40683562c8e15323c0164f2251305484b22704c890512220148904d2221348949100495c88c5516213c8840509a238 15 32767 6 63 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x26d0845da1c33d4a4a27084170f043420d00283080820007041c006040450004000 0x4c5e00f16803c5601314804b5a01e92407a4101e8c40495e0125480792a01e4980485a0121580684d01a11404b4f012d1c04b4301253c0494b01251c0494301a4fc0693b01a4dc0693301213c0484b01211c0484301a0fc0683b01a0dc0683301e07c0781b01e05c0781301317804b5a01297c04a5b01295c04a5301e92407a3101257c0495b01255c0495300e5265114501e4bc0792b01e49c0792301217c0485a01215c0485601a1165004401e0bc078271f007c4201701317804c5301314804b4f012d3804b4d01297c05a5b01695c04a5301693c07a4d01691405a430168fc05a3b0168e405a370168ce0223101257c0595b01655c0495301653daf14d016514059430164fda513d0164ec039390164dc059350164cc039315684bc0792b01e49d0312301217c0585a01615c0585601613c0583f01a0f4058370160d49002f01e09c7b01f10405c0493f0164ec059370124cc0483f0160e8058370160d87a01f10005d0213001a0b004c52012d7805b5a016d5804b5201ed3005a5a016959ad14d5644f40793901e4d50113155c4b403929930494039210161680585623c0f40783501a0b4068254e4931ac24c01e531ab14c9184824803c91451243014914492431249188d00495c910550f614c9080508724c 14 16383 6 63 11 2047 22 4194303
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_18 (Nat.sub p 576)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x25028b28044005a7802d2e3c4b9261258f128c7e4be3f2572403c8fc93c848d2452492115490c924840523f2471f82f8fc13c789423d4b31e15d005a3c648e232469191388c89ac680be356811a0278c89a4640d001687179458bc2200293c014970db5c8ac9ac36d461e27f0f13b89c2643c4de2148912134884aa4444d2210290f1338781fc3c0de1b6a10e35986cae80291e1149908a44844944224961303f0a23084c0bc224921104800a4383c9a8028fe0c47d061250051dc145340146f041358191ec0c4f5d8688ec25b80c92bb0969d84aeffc5e7fcaebb0959fd498fe45476097bf2931f9298fbc547dd1e3b04adf4698fa14c7c62a3e4d11f1078ec1277b12d3d80b9ed0a8f602276092bd4531de8a8f3b4479c963bc8d1e3688f223478c923bc591df688f023477c923bc051d8246ee24c76e2a3b00bdd98a8ec02700519bac1100129ee9a3474c9a394d0dca2ace7a4173d1cb94539cb684e5a4e72d213944f801296dbb5b6dda9b8c8e5b76a2dba5b6dd29b84939b74a2dc4606e1b03709b1b84c8dc2606e12a372d41b94a0dc1246dd1980251db1298d89446c49e3624d1b1028009435f22d354d75aa4a2d592a6ac933549417c8acbe35b699a6b4c8e57c6b4d24585f1abb43179a14a2be3565f12db391819c6d8ce3605f12baf893d9948cbe2495f121b26969934acc992a64c932f890591268be23f639a831cd317c476c335a62da830cd598669cc33426192d30c9597c472c22405f11bb0493180688c01245f119afb1817d6a8be1570049faf04f978278bc1340049dae69057549ab9a315cc260024dd5c6b6b82445ba302dc5b15c6aeb6244571a7ad48d15c686b3a5159d22ab855965482ae14e575ad2c4d415d6acaeb4e575a12ba9695d4acae13e00499a2f16d576c0aba6c55d3022f15d176b4a83515489d2a44d9506a0a825d45dab29c8d51769c8bb4b45da1a8e969474aca392a51c9322ed09174b6a1a4e50d1ea2e969416b08ba574fa2f27cd45174ac9e35045d27a69169394a09a4564d1ad268d59344929a24145d27262d71312488ba4b4bda022e91d2d49895b544ac9222e90d234b491a5648d26a468f5242989213c48c9322e909206c09025445caba38d411c6908e25c45ca7a30d41186808c24c45ca38024bd1329c8994c44ca20024ad056848823d41521218d410c4a086248414a7a0ed410768083a5041d2020a51d05078009273ae2da048d1006c08016c3ae2b9fc8d0eb6967e2343ada19f2d44f968a759563c22d1ec940f08ac7835a3c1ab1e0924f0482782393aca71d8d08ec49c762423ac9f00248c0109e7402c39c929b08ccd82966c147389209c48e4d827e7013e360999b8d08dc49c6e242360979b4538d82466c046004251ac8e4cc6a26a24e3312899b180cd6c066a6c33c9219a980cd4a866233004239944a4a54866413e294a1976d48bb4a45d95e30c0a176548bb28a5f2322f89917c134bb2885e1502ec0a94a48ca507a528372c12596090cb0296581432c4ae162550b1028581232941a95c510ac2625612929417954510a64645313e29ca214c4c8a503e0084628d28928d58944b64fc6027db612895c9449e4a243255ad134d40956ac4ab4e255a112a968954ac4a2390041f9249040106e40c5b239b011c9b0818ae40b4b205a1914d44814ac4145a21d28105158826b441356209249049048149c0082f1fda100209c7d2a822c5f1162d8f0db0786c03c16c1162b8e6d207368839a441cca208b14c712a822b5f115ad8d91b06c8c03616c115ab8ced70676a833a3419c9a08ad4c6528822b4f18c9a08ad2c612b822b4717ca60b91505c4682e134115a18b2d44594a2229561422d0ac940508ac2835a141ab0a09245048228239114a708cd684d6a023356119a708cd08464b4232561192708c9084527c0081f10d2c00517c028b61f36c0f9b007c980028ae1cb480e5a207292039288014530dd2c004d7c026b61946c0ca30064980026ae16b5c0b5aa05a8e02d268013530ad24004d3c294700134b09d28004d1c228a8123440891c0444d00268610238074a703c9301d27c0125a04a2f032d101948809452049a6824d14122b40a250048ab0244f80248401b5e039a201c8d0036a401b4a00da3006568096a00195600ca7008d10054680215400ca10048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 594 bds_30 (dagTraceF m_30 s_30 8 f_30) (cur_30 0) s_30 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 594 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 594 (dagTraceF m_30 s_30 8 f_30) cur_30) i = true := nj_30_18
theorem lb_30 : LowerBin m_30 s_30 g_30 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff00000000
def s_31 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_31 : Nat := 0x1517175700000000
def ep_31 : Nat := 0x240000000000002004000000000040606020000000010121202000000001514145400000000
theorem epk_31 : ep_31 = edgePack 0xffffffff00000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_20
  · exact lb_21
  · exact lb_4
  · exact lb_5
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007c27c07827807617607417407217207206666606606416406406406215a45a05a05435215014e14e04c1273032001 0x1634c1e2441c3440d2341a24c1824c0c2341634e153421024a0b2461423e1323d103440c2400e3500d2500b234038500924c0823c03828038380334403828033442145e1f4521d35e1b3520534d0234a1934617345123441125e0f25a0a256072520624e0524d0423e0223d0382903821df34fd834bc0347a03439d24f9624b7d2475c2434b23f3623b23237012330384b038430383b038330382b038230001f 12 4095 5 31 11 2047 20 1048575
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9419218e28a28a08628608035375015005005004a34244203e23e03e03a23a03623603603223012e1093080042040002 0xc8c019a23a0280904816061c00a3a1280b2480e4b0240c38014948bd2114a39ad453568869d0cd3521a282342844bd0496a012b3f2527c48c90915e91f0223d78254ec499c8150382907050dc0981c1096230666b8c89701c282d3442a480a08d01c1c2f34c20460b4d4161282a24c20460a0d4139280323c06478d5179a22d31456608a4b8d6959ab2434e0869aa4969312b2524e0c49a948f9211c992322e462488c01c24838412c6988891101a20e244 12 4095 5 31 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00a657597217206e26c16826616226016005c25825425405025004a31d71a11a01621411401020e10c10a1062041002 0xc02997c5101c9604818bc029d8d7759ad7a356f06ab48d38d9a17725eec4bbd493ba126f324c7e495c891b8922ee2440e485b48fb591ee812aca24d840a81c1483828ba04c0e08449a22235cb44a024d2071a603838644b8a08d01c1c32244a6488a88d2781c048340b05134092789c0593407478120a268125b45ab28ad60d7ab9ad56356aa6a4f4d3829a6d425ea44a51092a1924a52460a482948d9f11ad113aa026d380e81c1c838389806c0e0c59922493445e488208d231a81e25c344686091041240d23c07050ccd71692203828 12 4095 5 31 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf892e640c8084708200c00801001b2b6060691910a20348680d0181300600821002002104008010001000000 0x8135c803500595c7f1508c45e6d45d9535e9435d9335c573593135592352913518f3508d25e7725d8d24e8c2497a242782414523a262368915e861528205e038597e05203851038500c2347c3507b25c702347925c2d2446a1286712464028600240d2405323c1c2300924c6c23c6912866124630285f0240c2406c24a702465323e6f2326c2446a24c6924462028048246714c66144058185e0146424c632446212805924 11 2047 5 31 11 2047 20 1048575
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9427507217016a36626606034103653603602a62432401c41c01a11a01a01a01241201200a40a00a00a0005000000000 0x3225c038509745e7645d3534d9f3499e345553419c25a9b2598d256762518d2469a2455423e1d23203849038417b244792543335c0e3500385008238038380924c2d244038289c35e9b35d8c3556b3524734a293469a2568c2559924e4124a982460f2429723e6b23d03829038210e35c8b15c881508505c810503335c8e25c8a15c871508405c800504624827244282348e24e7c2424623a902368e2508b25c8a2508305c058508835c873500485c7f05003c5c8525c842508305c04850 12 4095 5 31 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8417e37e07c17c07c07c07a17057007006465e35e05c15445405404c44c04c04444404404403c43c03c03c0325019000 0xc234bf35cbe250b0234bc35cb123428234ae138ab134a8038a4034b124c0823cad128aa124a7028a30240e34049248202400c240b134ab03464923990231ae238ad234a603804834ab128aa12405828a2024a8238a7234a61380593403a3ca4128a312404828a2024b945db745abd456bb455ba35eb935db834eb734d482491f2415523db623ab5239b4238b3236b2235af23407231ac13aa9136a503a0383903838a103603831 12 4095 5 31 11 2047 20 1048575
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xac1aa1a439e39a29a07b07817806e56e06e06265c35c05445405404c44c04c04444404404403a53a03a03a0324019000 0xbf344bc3543225c0d250038500823828234038380924c03828de45edd45dd6455b7452dc356d6355db34eb734d5b24d2e2455723dda239d92350f2310383903831d02500d45cce15ccb150c805cc4050d035c3225ccd15cca150c705cc30505a34c2c3442d244d034ebe3425a23d6f235ce15ccd150c605c05850cb25cca2500485cc205003c5cc815cc7150c605c04850c425cc32500595cc2150d645eb845dd735eba35dd734ed6349bd342bb341d525ed425dd325c4125931255d2252d1251cf2505923d2b235cc15ec9152c505e03859c10520385103850 12 4095 5 31 11 2047 20 1048575
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x24080810 0x3334c03840db45eb945dde35add359d7356b9351d7346dc3453524de1249e02453f2414a239212310384903841 10 1023 5 31 11 2047 20 1048575
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_7 (Nat.sub p 224)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x38124f02450169fb317b662eecb56d969db28e7651a80b4bc169d82d27052f60a5dc14b98294b0528e834ec14a19a57334a86095eca4b99494304a96315cc62a18c173042f6125cc24a184543042900b47be6b97c942862b5e35ca18ab42d7a85aed0b4ea169b428ea851cd0a38a146d428d6c1a558346a14695a8e2b51a5093aaa25154492849b53238a64694c4e2841d51128a224944092841b00b439e6933cd140527cbb5e976bb2e95a5d274ba469747c0292df9af3f35d7e6b8fcd49f9a8c82367e6a11c941f9273f2498a4b914941f8af43b5c876a0fc54a0d2e41a50830b8fc179fdae3fb507f2a0fc1480523bdb507b4b8bad59e52e2eb555d4bcba97575272ea4d5d498ba9197522b7a466f464ba911751f362445d47ad2931a5222e92a66298cc51174933124c62488c44a174152f14c5e288bc051741300a434c8b4b4941322b2635e4c6b498d5931a92625e5348898949309d261364f270980e93412260360147e6f17925a21bc52376b48cd40ddab1bb4e3769a6e978dd2d1ba56374a46e918dd1f1b92a3724c744a0dc151c0143704c028ec922f1245a326b864970922b124522f69848d68b1a816250246ac54930912d13b50274a048958911f122390146e449100a2f10344028a43c91009af0e344026a43493009a30c24c0268a26d384da109a3e1347a04d10092f08344024b416d402d28062400b4680495821260423c024a40493809268123e03688048f405198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 226 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 226 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 226 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 226 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 226 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_7
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def g_32 : Nat := 0x15171757155717ff
def ep_32 : Nat := 0x4000a800000240000002a800020040004200e8040606020402060010121202100212001514145415541400
theorem epk_32 : ep_32 = edgePack fullMask g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 9, g_30), (m_27, s_27, 8, g_27), (m_28, s_28, 7, g_28), (m_26, s_26, 7, g_26), (m_29, s_29, 7, g_29), (m_24, s_24, 7, g_24), (m_23, s_23, 6, g_23), (m_31, s_31, 8, g_31), (m_22, s_22, 6, g_22), (m_6, s_6, 5, g_6), (m_25, s_25, 6, g_25), (m_7, s_7, 5, g_7), (m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_19, s_19, 6, g_19), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_14, s_14, 5, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_30
  · exact lb_27
  · exact lb_28
  · exact lb_26
  · exact lb_29
  · exact lb_24
  · exact lb_23
  · exact lb_31
  · exact lb_22
  · exact lb_6
  · exact lb_25
  · exact lb_7
  · exact lb_17
  · exact lb_0
  · exact lb_3
  · exact lb_8
  · exact lb_11
  · exact lb_9
  · exact lb_10
  · exact lb_20
  · exact lb_21
  · exact lb_19
  · exact lb_13
  · exact lb_4
  · exact lb_14
theorem sub_32 : ∀ b ∈ bds_32, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac699cfe994e94938e9885a48541838780cb7a1b75146e9a5f3e5e825d06591058c153d44f134f004e0444e5438540cb37e432562c58222912be08a800610001 0x2e2f805c5b00b8ae01714c06daf80db5b01b6ae036d4c02da7805b4b00b68e016d0c0652f80ca5b0194ae03294c0651f80ca3b01946e0328cc024ad8049530092960124ec0249980492300f0be01e16c03c2b80785300b09e01612c02c2380584300f07e01e0ec03c1b80783300905601207c02409805d6f00bad601759c02eb180dc6f01b8d603719c06e31805c5f00b8b601715c02e29804a6b0094c601296c0252d005a5600949601290c024b782016e0092d60125a8024b381f1660092c6012588024a780394e009296012528024a380d94600928600e5080249e81e13c00925e0124b80249680786f00f0d601e19c03c3180585f00b0b601615c02c2980784f00f09601e11c03c2180482f00904601207c0240e80481b00f03201205c03c0a80481300902201b17402e2c806c5500b8a200eda401db0803b5d0076b200ed5401da880785d00f0b201e15403c28806c6d00b8d201b19402e30803b6d0076d200ed9401db0803b590076a203a9880653000393a00f0da01e1a403c3280786100707a01e0d406e2f80dc5b01b8ae03714c01daf803b5b0076ae00ed4c01da7803b4b00768e00ed0c0752f80ea5b01d4ae03a94c06d2780da4b01b48e03690c01d1f803a3b00746e00e8cc06eb780dd6b01bace03758c01e37803c6b0078ce00f18c01e2f803c5b0078ae00f14c0e1b701b36600b6bc036d5801da700394a00f0de01e1ac03c3380786300f0be01e16c03c2b80785300709e00e13401c2580384700f08a00e10c03c1c80783800f06a0680d001db000ac7c0078e003adc00c0be00497800d2e80125c0026b6803b610092da022578024a900494a01328c01e17403c2a80481d00f02a0135b8026b6806c5d00b8b201b15402e28808b6d0156ca00ed6401da8808a5a0194b00125a8024b48089660092c201256801cac8039580112ac00e54403c3680786500f0ba01e16403c2a807851009adc0135b403636805c6900d8ca01718401db4803b610156ba02ad5401cb48039610092b201254403c3680786900f0ca01e18403c2e80785500dadc0275a8036b3008d6200d8dc0271880262f004c5d0076b200ed44055a6806b4500d4a4032940024b50099660072b200e544024a480494100f0ba01a1640342a80785100f09a01a11405eb780dd6b02eace02f58c05637803c6b0158ce00f18c0562f803c5b0158ae00f14c02535804a6a02c4cc01298c0252d804a5300749c00e90c01d2100496f02a2dc0125ac024b50049670282cc01258c024b100495f00b2bc01256c024ad0049570262ac01254c024a900392f00725c00e4b403c3780786b00f0ce01e18c03c2f80785b00f0ae01e14c01c2780784b00f08e00e10c0241780482300903e0120740240d80781900902e01e054024098048110076800328c00363c0114700156f800edc00753800a2400158da02b19402daf006b5a00d6ac016d4801da7004b4a00968c00ed0803c2680784500f07a01e0e403c1a8078310110b40231b405632805b5e00d6b401ad5802da9003b4e009694012d1801da100896a01127401e0f403c1d00783900f0700220d803c1a80e03400f06201b5b804eb100ac5d00d8aa022db8035b5009b6600d6c400ed38025a5004b460076840265a803c2e80685500d07a01e0e403c1a8068310156d800ed800593600ca600178be03716c0522b80bc530156be00ed6c055ab803b5301569e00ed2c055a3803b430174be03296c0652b80ba5301949e03292c0652380ca4300947602056801c9900785f00f0b601e15c03c2980784f00f09601e11c03c2180383f00f07a01e0ec03c1b80783500706600e4f801c9900492d00f07a01e0d404631009c5a00969a020900024a680393e0072640124b403c2680783d00f06a02f5bc06eb5810567017ac603d1a806a3100c45a00b8a402adbc01db580ab670076c602ad7c01dad80ab570076a6012d340492000716a00726401e1bc03c3580786700f0c601e17c03c2d80785700f0a601e13403c2080383f00f07a01e0ec03c1b80783500706600f5b801eb6808c6d0138ca01b17402e2c806c5500b8a200eda401db0803b5d0076aa0125a4024b08049590092a201e1b403c3280785d00f0b201e15403c28803d6e007ada01b1b402e34806c6500b8c203717406e2a803b6d0076ca00ed6401da88049690092c2012564024a880393a00726c01e1b403c3480786500f0c201e17403c2a80dc5f01b8b603715c06e29803b5f0076b600ed5c01da9803b4f00769600ed1c01da180ca5f0194b603295c0652980ca4f01949603291c0652180495b0092a601252c024a180393b00924601e17c03c2d80785700f0a601e13c03c2580784700f08600e0fc01c1d80383700706600e0ac0240f80481301bade0375ac06eb380dd630078de00f1ac01e33803c630078be00f16c01e2b803c530094d601298c0252d804a5300749600e92801d2300396f00a2dc00e5ac01cb50039670082cc00e58c01cb100395f00b2bc00e56c01cad00395701b2ac00e54c01ca900393d00627800e4bc0249700392d00f0de01e1ac03c3380786300f0be01e16c03c2b80785300709e00e12c01c2380384300905e01208c01c0f80381d00703601e06401c0b80781500702600e044b922f96f45b2ac8ae51114c9f1af93b35b23e6ae434d4c821a78fb34b1e868e344d0c638af88a15b08c2ae0e054c1a0a782d14b04228e07450c0c89f81213b00c26e0084cc03c2f80785b00f0ae01e14c03c2780784b00f08e01e10c03c1f80783b00f06e01e0cc03c0f80781b00f02e01e04efd22fdf545bb708af6a914ed09afd9b35bab46af530d4e9c9a7d2534ba2a68f374d0e5612dca625393a49722490e3f91dc6b2338c22bf06056de90abbbd15375a29ee4c52dc18a3b681436b027ecf84ed9709bb131334f025e5e048c0081100003f 16 65535 6 63 11 2047 23 8388607
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x900d44c6a260111838880c0481c280da0e6849b12616548b2015743aa42d37369194424d196f8bb205d01298a148089e0c459322c010e10624a2e85148585c90182c0018 0x2eb505d660d8dc23188262f04c5d156ba0ed6435aa83b511769a1ad1435290ca50092d42659824ac8495109292125043c2e868590d0aa1e1443c2686845078d40f1982e2f06c5a0d8ac1714845b708b62136b426d5825a704b4d154843290024b50b9660929212504249c849310f09a1e1243c22878410f07a1e0d44e2a148387806813174462f89c5b138ae2314c45af8bb5b176ae22d4c5da789b4b1368eecd0c24ad8495a742ac1252c24a18493b092661e16c3c2b878532909e2612c4c23948432907e2e0ec5c1b948330903e1204c46b789d6b13ace2358c46378bc6b178ce2318c5e2f89c5b138af0914c253584a6a7e4cc1296c252984a4b094861257c2caf0495b092b41255df0ab04953092a41253c1ca70494b092941251de8a30494307284124bc24970492d0f0de1e1ac3c33878630f0be1e16c3c2b878530f09e1e12c3c23878430905e1208c240f8481d09036120683c0c878180902e120583c0ab901409026120442e3485c610b8ba131642e2a84c51116ba0ed6455aa83b510f0ba1e1643c2a878510b8da131a42e3284c610b8b21714455b683b69156ca0ed8475310ca600b2941e1b43c34878650f0c2161343c2285c5f0b8b61715c2e298eb5f1d6b63ad5c75a984b4f0b69616d1c2da18da5f1b4b63695c6d2985a4f0b4961691c2d218da3f1b476368dc6d1985d6f0bad61759c2eb1b746e6c8cc131786db78db6b1b6ce36d8c2daf85b5b0b6ae16d4c1da48db450b2b41e1bc3c35878670f0c61617c2c2e8585b0b0ae1e1542c29878490f0901e115a8220783f0f0761e0dc3c1985c600daf8175c075b83317c092f02a5d024b804d6d0b8c2125b444af04952092742e4d83c2e878550903a1e05426b704d6d0d8da1b1942e2c85c51116ba0ed6455aa83b51114b43296024b504969112cc1258424ad04959092b02255824a88786d0f0ca1e1743c2c878550f0a2135b826b685c690b8c21b174362a89b6d076d22ad941db084969092c21256424a88786d0f0d21e1943c308785d0f0aa231b85e350ac66118c40f1781e2909b6e136c41ad6835ab04b4e0969a2a90865200496a172cc1252424a084939092621e1343c24878450f0821e0f43c1a86d6f0bad61b59c2eb189c6f1b8d6c919c4e3185c5f0d8b61b15c2e2984a6b094d4c4998253185a5e094a612948252584a43092dec05b824b58496a092cebc59824b1849620929e0e53824a58494a0928eb851824a1839420925e124b824968786f0f0d61e19c3c318585f0d0b61a15c2c298784f0f0961e11c3c218482f090461207c240e8481b0f0321205c3c0a84813090221b5b436b285c5e098b4131582e290ab4d0769226d141da08785d0f0aa1e1343c24878450f0822216836b686d650b8bc13168262b05c521169a0ed2455a283b41112d4225283c268784a0f0921e120442307845560881e1042e280ca4015af0a55c0363e05c701d4e09494046370ac6a178cc231881e2f04c5a098ac0f1484db709b620d6b41ad585cb50784d0f0921e1143c208783d0f06a1b1b02e302626c194c01b17c2e2d86c570b8a626d7c6dada5357136a616d3c35a586b470b6862697c652d8ca57134a61292c651f8ca3b1946e328cd18ad059420f0be1e16c3c2b878530b09e1e1343425868470f08a1610c3c1f8783b0f06e1e0cc2ca7049420925a1e1343c2288d62098ba2ed7519280495d0b29c1250824968785d0f09a1e11562b52a5620d8de171ac363385c63098ba26dbc6db5a8367136c69cd741da885b4f0d6961ad1c2da1a4250442d4165083c378786b0f0ce1e18c3c2e878510b09e1e1343425868470f08a1610c3c1f8783b0f06e1e0cc26b704d6d0b8d2171842e2e85c55116da2ed9445ae83b59156aa0ed4424b484961092b2125443c36878650f0ba1e1643c2a8785109adc135b42e3685c650b8b21714455b683b69156ca0ed846dae8db55092d21258424ac8495109294165183c36878690f0ca1e1843c2e87855 17 131071 7 127 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21f903c81e40e637303981cc0e60700f801c00e006a1b483a01ce0e607301980cc06506f8d1d84139c10e00682224910070600e 0x6026c5f2600e9605d36c07b645c2385b2340e938048385736c563600e9605426c07a645324c522440e928048280e9380e9284d2304a2444a2344d3444c26c0ea644b25c492540482804c5f07c5b07c5707c530eb5f0eb5b0eb570eb536234f6134b5e3475a3430ea5f0ea5b0ea570ea535924f5824b55247512435023f4f23b4e2374823304d6d8946d05c618745f8645b834577e4537d36d03b617b35f7a35b77357723537034f6e34b6d347633433f1523114a1613a0786d4706c07861078600785f0785d0785b0785707855078530784f0784b07847078430783f0783b07837078330781d09c540ca30078383c0344403c3c03409d640394c0494845144039400784843044078183b0140e95a4105e0785204d6d0496d4016c0494a099460493a0b9360785d078550481d0481a04816078153a014 13 8191 6 63 11 2047 20 1048575
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe49c50c21ba4ac7a82a048ca8638227e27a26896805885804883c63a13812e52a22812612032001c200e000000000000 0x8247c81348803440ea48049485a07c07870078487f04403d6e04d6a04d6603d6206c5d05c5906c5505c510bb6a0ab660ab4e6b3420785d0785907855078510ca387c57c049505907c078700bc7c03c7004b7c03b70049385807c078705706c078600ab6c03b605606c0786004e7803e707947c784700ab6c03b600ea70049705506c07860039505405c078505306c078605206c078605426c07a607637c7535c743540ea38049385107c0787007838730347147c05c700ab7c03b700ea48049485007c0787006d7c05d706f37c03b700ea38049384f07c0787006d7c0dd706a340049584e07c0787006c5c06c5c06c6c0dc60673544d06c078604c05c078504b06c4a04c03d60673444905c4c26c652606c57c05d706b47c03c706a4546937c03b706836c66364049384807c078700783864034 12 4095 5 31 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf017e02fc05c86b9017202e405c80b40b6802d005a00ae0d560ea01d381a7014e02901bcab35884a409009004190e2e084c2048a060608080810002 0x9e3489d3440ca4804948078489c0449846c974600da6c0ca60049609535c943540ca380493807838930340ca4810a44049480ca3810a34049388e3408e454078388d034a345fa245b9f4579b4539a35f9935b96357923539134f9034b8f3478c3430ca4f0ca4b0ca470ca430ca3f0ca3b0ca370ca33049530494b049430493b04933049230785f0785b07857078530784f0784b07847078430783f0783b07837078330482b0481f0481d0781504813c656fc556bc2567be563bd46fbc46bb9467b5463b345fb145bb0457ac453aa26e04a6304a6204a5b04a5a2225604a5304a4b04a4a0724604a430495f0595e0495b0495a04957a715604953049520494f0394e0494b0494a04947a414604943039420493d8b13c0492f0492e0492d0786f0786b07867078630785f0785b07857078530784f0784b07847078430482f0482d07825048230481f0481d0481b078190481707815048130481105d6e04d6a04d6605d6209c6a06c6606b5d03b590ab5503b5106b496c3410685d0785907855068510ca488857c049506207c0787009d7c05d7004c7c04c70049486107c078706005c0785006c6c05c605f06c0786004e7804e7006c6c05c608537c843700ea70049705e06c07860049505d05c078505c06c078605b06c078605d36c07b60 15 32767 7 127 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f4460e18d0a1821bca5e02ee1760b721b42c89630ad254cea035002594f9a7a13541a80cc43b61d00d8816c0a00500280140005 0xc1458c04540eb5804a58881549b13c07858bf05404a60761649a13c04a480395c0b95404948039409913c9813c0394c0a9449713cbb57cba5700eb7004a7004978039700394c0a9449613c9513c9413c9302cb846cb74640eb4804a487c1449213c07848b60440ca480eb5804a580595c04958b4154049500394c0a9449113c0ca380eb4804a480596c069640394c04948b2144039409013caf45004a680d96c0496806964049608f13c0d95c069548e13c0585ca90540384ca60448d02caf56404a480596ca81640395ca51540394c04948ae144039408c13c07848ad0440492d04d6e09c550bb55ab25804955401540492d0785506c54a903405d6e05d6209c6a06c6604c5e04c5d0ab5d03b5906b5503b5106b49a8341049590495104949049410785d0685906855078510784d0684506c54a603403c6e03c6205c5e06c5a06c5605c520bb6a0ab660ab5ea535204b4e04b4d049490494104939049310784d0784907845078410783d07835a136ca03600da6c0ca6004960 13 8191 5 31 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x908090808d078d008d008c818c018c008c008b818b80878874274a54409337133681360135813188318030031e240ca30b030806078106030189010100810001 0x5a5c07a5403a4c07a44df128de028dd024d8020d6054d6024d8134d706cd50640585c078540384c07844d402c05c5f05c5b05c5705c5303b5f03b5b03b5703b5303b4f03b4b03b47e625fe525be0257dc25305a4f05a4b05a4705a4303a3f03a3b03a3703a33cc05fad05b64057430530584f0584b05847058430383f0383b0383703833db02fda02bd9027d302305d6ff156e05d6b05d6705d6305d6203c6fee46e03c6b03c6703c6303c6203c5f03c5d03c5b03c5a03c5705c5603c55ec45403b6feb36e03b6b03b6a03b67e736603b6303b6203b5f05b5e03b5d03b4f03b4e03b4dcb16fac16b63167421630595f0595b05957059530394f0394b03947039430393f0393b049390393703933039310786f0786b07867078630585f0585d0585b0585707855058530384f0384d0384b0384707845038430383f0383d0383b0383a0783907838038370383607835d203403833038310781f0781b078170781305d6d04d6905d6504d6106c5e08c520ab6d03b6906b6503b610bb4d06b450995a0786d0686906865078610784d0684503d6d04d6903d6504d6106c6d05c6906c6505c6108b5e08b5209b4a09b460b95a0786d0786907865078610783d0783509b4409b44ca15809c5408b7cce37403b68cd364c926807838cc03409c5407838ca03408c5f09c5b09c5708c5308b5f0bb5b0bb5708b530bb4f09b4b09b47c934304a530ca4f09a4b09a470ca430ca3f0ba3b0ba370ca33ab15a0785f0785d0785b0785707855078530784f0784b07847078430783f0783b078370783304d6e08c6f09c6b09c6708c6305c59d045508b6f0bb6b0bb6708b6303b59cf3550bb4f09b4b09b47cb343c8258aa16a0786f0786d0786b07867078650786307859078550784f0784b07847078430783f0783b078370783304a6082164a313c04a580596c099640495804950a213ca113c0595c06954a013cc447cc34700eb7004a7004978049700595c069549f13c9e13c9d13c9c02c 16 65535 7 127 11 2047 20 1048575
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x84cdbec75c268b9cf578aabc015e00a7104dcba405cd4986a00334396e58b7005807268b12028615e24980dc906c043306032d018000c0006000300018000c00000c0000 0x7adc03d6d0363681b1940d8ba05c590362a817144076d403b69045b300ed84076ba03b5a01dac80ed60116ac03b5501da8816d380768404959024a881e1740f0b20785503c2880f5b807ada09c6e03636be51b00b8d206c6504e31017184138bc06c5d0362a827148076da03b6901db280ed84076b203b5101da680ed14092d20496103c3681e1a40f0ca0786103c2681e1140d8be05c5b0362b81714c076be03b5b01dab80ed4c0769e03b4701da182697c194b60ca5704d2981a92c074660995f074ad83a55c132a60594f034a581a51c0b2860393f01c9d80e4dc072660c92f0649583249c192460785f03c2d81e15c0f0a60584f03c2681a12c0d08e0784502c2180e0fc070760383701c1980e0ac0f03e0781b03c0b81e04c0dadf0356e02eb581b59c0bac60dd6201e3780f1ac078d403c677fa3300f18c078be05c5e01e2e80f15c078aa03c5301e2900edbdfc6dc03b6b01db500ed9dfa6cc03b6301db100ed5c1b6ac03b5501da780ed380769a03a3a7e11c0265bd622d66e16704cb181657c0d2b60695702ca980e53c072960394701ca180e4fc072760493901c9b80e4cc072620786f03c3581e19c0f0c60585f03c2e81a16c0d0ae0785502c2980e13c070960384701c2180e0fc0707a0383b03c1c80e0dc0f06a0383301c1881e07c0f0360781703c098235b80dada08c6a0363301b1580d8aa08b6a045b301ad58156aa05b4e01da4816d0807682ed340024ac8125440d0ba0785903c2a81a1440dadc09d6d0363701b1b5f28d806b6e055b6be0db00d4c40ca60024b48125840f0da068690343281e1840badc05d6d0363700f1a40d8c403c6101e3001b1780d8b208c520362881adb8076d206b6201db080ed80136b409b5602da7016d340d4c40784d0342280f5b807ada08c6e02e3482b1880b8c205c600462f027164118a409c5104db7016da4156c405b6102db0026d68136ac03b4e01da682a9880f09a07845036b7be95b813ad60dd6a036b3bdd59813ac60dd62036378171ac1b8d406c677b23301718c078be03c5e01e2e826dbc076d60db6a055b3bd4d98076c605b5f02daf016d740b69e05b4e01da580ed240768605b4201da0bb0d00132deb016b368b382658c1b2be0695b024ac81a55c1b2a60495102ca781a52c0d28e0594301c9f82a4ec1526e0393303c3781e1ac0f0ce0786303c2f81e1740d0b6078590342b81e1540f0a60785102c2781a12c0d08e0584301c1f81e0ec0f06e0383303c0f81e06c0f02e07813045af00ed480d69c03b427992100e0f40f06a05d6e02eb68231b8078c406c5e01e2ebb5170078aa03c5201db502ed98176ac03b55791aa00ed380769a0785d03c2a80e1340f08a0383a01c1b022d780b6a408b4e02da13c09080b07a0783501eb700f5b4118dc05c620462f017175da8b805c5502e2900eda8136cc09b5601daabbcd500b69c03b4d03c2e81e1540b09a0784501c1d00e0d8118bc06c5d01dad022d580d68c03b450342681e11407074038360362fbb5178138b606c5704e29837148076be03b5b01dad00ed5dd46ac03b5301da7836d380769a0995f578ad9a855c132a60d94f034a581a51c1b2860393f01c9d80e4dc072660785f03c2d81e15c0f0a60784f03c2681a12c0d08e0784503c2180e0fc070760383a01c1b80e0d8070660781f03c0d81e05c0f02603d6e01eb68171a40b8c205c5d02e2c8171540b8a203b6901db080ed74076b203b5501da88225b4d02ca04959024a881e1b40f0ca0785d03c2c81e1540f0a203c5e01e2e822d78136b20db5204da8836d401169c09b49045a1026d05d24a40994d338a281e1340f08a0783d03c1a836d400b8c003b60749a200f5b807ada0bc6e02e368171a40b8ca05c6202e30817180178bc05c5902e29017144136dc03b6d01db480ed94076c403b6101db0026d78076b203b5201da880ed340769405b4601da2ba8d11d04c40ca60024b48125859c2ba6615503c3681e1a40f0ca0786103c2e81e1540b09a0784501c1e81e0d5c88d805c60719b600ed81c40d8e1060 17 131071 7 127 11 2047 21 2097151
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9c1d1a6a7c232aa79344444adf064e4a76c8bb5421a902d4806a00b4e05a700cf885d15a3b5d1a068d00460120458e736651d2d0b100d0319e0d9606018300016040016 0x136bc0bb5205d2900f5b807ada09c6e02e3482f1880b8c20dc6005db700edb63c6d808b5e01dae80ed340769409b4601da2c68d10174c403a3a01c9d00e4d80707a0383a01c1b01e0d62a06806c5d02e2c81b1540b8a203b6a01db4822d98116ac03b5504da700ed08092b20495103c2e81e1640f0aa0785102e2f81716c0b8ae05c5301daf80ed6c076ae03b4f01da580ed1c076860895f5c0ad9d455c112a60594f02ca581651c0b2860393f01c9d80e4dc072660785f03c2d81e15c0f0a60584f02c2581611c0b0860383f01c1d80e0dc070660781f03c0d81e05c0f02603c5e01e2e826d780b6b20bb5204da8836d40174a406c5f04e2d81b15c118a603b5f01dad80ed68076af1a35601da7836d380769603b4701da180ed08112beb715b3a0ab82254c1b29e0694b034a383650c0727e0393b01c9b80e4cc0f0be0785b03c2b81e14c0f09e0684b0342381e10c0707e0383b01c1b80e0cc0f03e0781b03c0b81e04c118be09c5b04e2b82314c076be03b5b01dab80ed3c0769603b4701da182294c1949e09a4b04d2383290c074660895f074ad83a55c112a60d94f04ca582651c1b2860393f01c9d80e4dc072660c92f0649583249c192460785f03c2d81e15c0f0a60784f03c2581e11c0f0860383f01c1d80e0dc070660382b03c0f81e06c0f02e078130462f82716c138ae08c5301daf80ed6c076ae03b4f01da580ed1c076860495f024ad81255c092a60494f024a581251c092860393f01c9d80e4dc072660785f03c2d81e15c0f0a60784f03c2581e11c0f0860383f01c1d80e0dc070660481f0240d81205c0902608c5f04e2d82715c118a603b5f01dad80ed5c0769e03b4b01da380ed0c0f0be0785b03c2b81e14c0f09e0784b03c2381e10c0707e0383b01c1b80e0cc078bc03c5d04daf016d64176a405b5106da802e5482b2511102003c2a4444d0110d80786406c2e02615007098078448801602317c138b609c570462980ed7c076b603b5a01dabc54d580769e0db4e01da580ed1c0768603b420452f81e96c0f4ae07a5306d2782692c1348e0da4301d1f80e8ec0746e03a330442fad816ce60ae0885306c2782612c1308e0d84301c1f80e0ec0706e038338a017c4c0ae2404f0f023046b78275ac13ace08d6301e3780f1b4078d603c6a01e33c75198078ca03c5f06e2f00f16c078ae03c5301e2900edbe386dc03b6d01daf816d78076bb1b35c01dad80ed68076ae0db5601daac64d50076a603b5201da780ed380769a03a3a8c11c0225bd6a2d672167044b183657c132b60995706ca980e53c072960394701ca180e4fc072760393a0249cc5c4e00726e039368b09a00e4cc072620786f03c3581e19c0f0c60785f03c2d81e15c0f0a60384f01c2580e11c070860383f01c1e80e0ec070740783903c1c00e0dc0706c078358701a00e0cc070620781f03c0d81e05c0f0260bb6c06db042c982168d80db6002eb70175b6188dc05c6d792360231780b8a40bb6e01db4836d88076c203b6004daf026d480b68c06b45851310169280b09a0784503c1e81e0d40badc05d6d02e350171a4118cc05c6102e2e817168078b203c580462b017154078a208b6d055b281ad74076b20ab5501da880ed240768204959024a881e1740f0b20785503c288175b80bada05c6d01e34817194078c205c5902e2882edb8156daf836c01db481ad94136c403b6104daf02ad74156aa09b5202da5016d18092d20496103c3681e1a40f0ca0786103c1e81e0d407adc03d6d02e350271980b8ba05c5a04e2b0171540b6da05b6a04db3016d940b6ba05b5a04dab016d55f06a803b4e01da68168e80f0ba0785502e2f81716c0b8ae05c53055af80ed6c156ae03b5301da5816d1c076860ba5f0652d83295c174a603a430551d82e57c1d2b60e95705ca981653c0b2960594702ca180e4fc152760a93701c998324bc192560c9270649181e17c0f0b60785703c2981613c0b0960584702c2180e0fc0f07a0783b03c1b81e0d4070660582b03c0f81e06c0f02e0781302eb78175ac0bad405d6784ab301758c0b8df0846e02e358171a80b8cf0746602e31817188078be03c5e01e2e82adbe0c6dc03b6b055b380ed8c1b6c403b5b02dad00ed640b6ae05b5601da980ed440b68e05b4606da281692a0a4900b96f598b59c059c172c60595f02cad81655c0b2a60594f02ca58125240b28e05943024a080e4fc152760a93701c9981e1bc0f0d60786703c3181617c0b0b60585702c2981613c0b09a0584b03c2481611c0f08a0584302c2080e0fc0f07a0783b03c1b81e0d4070660781f03c0d81e05c0f02605d6e02eb680f1a8138cc03c5d01e2d01b158078aa03b6d01db5026d98076ca03b5d01dad01ad58076aaf935401da700ed34074740685d03c2a826db01b6c10126006e30404db007adc03d6d04e370171a41b8c405c6102e30027178138a50236e01db6bbcdb0116bc03b5204da300ed16004c403a3a03c2681e1140707a07835 17 131071 7 127 11 2047 21 2097151
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x81e4bf435e132cb4b6344ae8655440aa0054c0aa60151049527438e1bebcdb08680b320417438ba005c022b851266c8f082db416c00b600560a2b0015800ac00510a0051 0x1eb780f5b807ada08c6f04e3582719c118c608c5f7d22e82716c0b8b209c57a1a2a82314c0b8a203b6b9e9b500eda4156cf2d36601db180ed84156af2d3569e1aa82ad3e0c69c03b4b04da380ed0ddc6840896f5e8b59ec59c112c60895fa08ad8125667e2ae08953024a883653c132960994706ca180e4fc152760a93701c9981e1bc0f0d60786703c3181e17c0f0ba0785b03c2c81e15c0f0aa0785303c2881e13c0f0960784703c2180e0fc0f0760783701c1981e07c0f0360781703c0980f5b807ada08c5d04e2a822d98076ca08b5601daac78d500b69c03b4203c2e81e154158dc06c6d7ca360171a40d8ca0ac6202e30817180116dc03b6d045af00ed48076a203b4a04da302a988194c004969024b081e1b40f0d20786503c3080e0f40f06a0bd6f06eb583759c17ac603c6f9ea3700f1b4078ce03c6501e3180f188078be03c5b01e2d00f15c1b8ac03c5301db3cf0d98076ca03b5f02daf00ed6c076b403b5706dab00ed4c076a403b4f01da700ed34172debc16b3d0b382e58c1b2be0d95b06cab83654c0729e0394b01ca380e50c0727e0393b0249c80e4dc072660393103c3781e1ac0f0ce0786303c2f81e16c0f0ae0785301c2780e134070960384703c2280e10c0707e0383d01c1d81e0e40706e0783501c1980e0c40f03e0781b03c0b81e04c0baf80ac780363a0371c0116b803b5004da4026d12584e003d6e01eb682b1b81b8da05c6c04db7026db4136bc03b5904da900ed441369c09b42055314ac9824c2da0a969054b2c8c5840f0da0786903c3281e1840f07a0783502eb700f5a807acc05d62036370271a80d8cc09c620362b01b1540d6ba03b59055aa80ed441569a03b49035a280ed04092b20495106ca681a5240d28a0d9410342e81e1640f0aa0685103c2681a1240d08a078419b89e4d41700f0a009c5f01e2d82715c0d8a609b5f01dad80ed4c0d69e03b4b055a380ed0c132bebb15b3c8ab82654c0d29f3614b9a0a381a50c0727e0a93b0549b80e4cc0f0be0785b03c2b81e14c0d09e0784b03c2381a10c0707e0783b03c1b80e0cc0f03e0781b03c0b81e04c07adc03d6d056370371b5f28d80ab6e055b6cb8db0156bc03b5905da900ed441b6940ab46055314a89824a2da0a969054b2c885840f0da0786903c3281e1840f0940d84603c1e81e0d40b8be03c5b02e2b81714c156bf2e35e01dad80ed4c1b6a405b4f01da5816d280b68e05b4601da182e57d742b67815705ca981653c0b2960594702ca180e4fc152760a93701c9981e17c0f0b60785703c2981613c0b0960584a02c238161180b0860383f03c1e81e0ec0f06e0783501c1981e07c0f0360781703c0981b1b00b8c00da6c065300179f007cf006e7401f3801b1b00b8c00ab7c01db8026d12604e12826001e2f00f1740b69a05b4503c2681e1140b0740583601eb700f5b4078bc03c5d04db7016da4156c405b61971b0022d341368a0aa6203c2681e1140f07a07835055af00ed64176a403b5106da502ad180f0940d84603c1e81e0d407adc03d6d056374b11b6568d80ac690563282b1881b8c32a460055b702adb4156bc03b5905da900ed46006940ab46074b682a5a4152cb2116103c3681e1a40f0ca0783d03c1a82adb0076c00da6c0653002f17c1b8b72845705e2982ad7c076b603b53055a780ed2c1568e03b4301d2d83293c194960ca470652182a8ec172be0e95b074ab82e54c1b29e0e94b074a383650c0727e0a93b0549b80e4cc1925e0c92b0649383248c0f0be0785b03c2b81e14c0f09e0784b03c2381e10c0707e0783d03c1d81e0dc0f06a0383303c1581e07c0f0360781703c098139f24c8f9254700753802a5e246af922570909b80129e0154e803d6f01eb700f5b6748df3946e9c236ccd1b0158d605c6905633bdd1941b8c73246202e30cc5180178be0dc5b97a2b82f14c156df2d36e8e1b682ad7e5a6bc03b5b01dac80ed4e3a6a403b51055a780ed2dfe6940ab477a9a300ed0e524c527260920b782a5ac092d20a967900b1812584172beb915b3b8ab82e54c1b29e3214b140a383650c0727e0a93b0549b80e4cc0f0de0786d03c3581e1a40f0ce0786503c3181e1840f0be0785b03c2b81e14c0f09e0784b03c2381e10c0707e0783d03c1d81e0dc0f06a0383303c0f81e06c0f02e07813 17 131071 7 127 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x839a41c020e010485824041202090102056ce8b600d9634c2915793aac212b567cb234939765cb31059012c8016204b00258002a040faac26ae039f01c00080c04000004 0xd8be05c5b02e29826d7c1b6b73035704da9816d3c0d69606b4702da181696c0d4960ca3f0651d8328dc194660995f074ad83a55c132a60594f034a581a51c0b2860d93f0749d83a4dc1b2660c92f0649583249c192460785f03c2d81e15c0f0a60584f03c2681a12c0d08e0784502c2181e0fc0f0760783703c1981a0ac0f03e0781b03c0b81e04c09cf95d37cae1b803a9c00d2f15a47caca38560dc0094f006a7402eb78175b80bada06c6fb723754d1b40d8bf6e45e02e2d8171640b8a75445202e28db4dbed86dd6b36db31b601adac076d206b677b9b2836d8eca6c403b61b19b0026d7c1b6b72f35704da9816d3e1269a06b4b035a3bd8d140b6875f262af13056c5bc0d2d604969034b3d5c58c092c20995f610ada0c55c132a60594f034a581a51c0b2860d93f0b89d8404dc1b2660786f03c3681a1ac0f0d20686703c3281e18c0f0c20785f03c2d81e15c0f0a60584f03c2681a12c0d08e0784502c2181e0fc0f0760783703c1981e07c0f0360781703c09826d78136a409a5202eb70175b4138dc05c6daaa3601b1780b8ba09b6e01db4826d88076c20db6002da6816d280b68c0bb45a89a20269880b4940594a02ca30161340b0940584603c22d301100b8d405c690363301b1580b8aa06b5d01dac82ad54076a206b4902da0812564092a20685d03c2c81e1540d0a205c5f02e2d81715c076be03b5b01dab80ed4c0769e03b4b01da380ed0c112bec115b408ab82254c0b29e0594b02ca381650c0727e0393b01c9b80e4cc0f0be0785b03c2b81e14c0b09e0584b02c2381610c0707e0383b01c1b80e0cc0f03e0781b03c0b81e04c0b8bc05c5d04daf00ed64136a40bb5106da80269480b8be05c5b02e2d01715ea28ac08b5f05dad82ad5c116a605b4f02da5836d240b68e05b4302da082257d802b680157044a981653c0b2960594702ca18364fc152760a93706c9981e17c0f0b60785703c2981613c0b0960584702c2181e0fc0f0760783703c1981e07c0f0360781703c0981717c0b8b605c57045af82ed6c176ae08b5302da7816d2c0b68e05b430452981690c1947e0ba3b05d1b8328cc112be0e95b074ab82254c0b29e0594b02ca381650c1b27e0b93b05c9b8364cc1925e0c92b0649383248c0f0be0785b03c2b81e14c0b09e0584b02c2381610c0f07e0783b03c1b81e0cc0b0560781f03c0d81e05c0f02605c5f02e2d81715c116be0bb5b05dab822d4c0b69e05b4b02da3816d0c092be0495b024ab81254c0929e0494b024a381250c0927e0493b0249b8124cc0f0be0785b03c2b81e14c0b09e0584b02c2381610c0f07e0783b03c1b81e0cc0903e0481b0240b81204c0b8be05c5b02e2b82297c174b60ba570452981693c0b49605a4702d2181e17c0f0b60785703c2981613c0b0960584702c2181e0bc0f0560782703c118171780b8ba09a5e01d2c826948074a20da5004ca90564e29006007854a40a20221b00f0c80585c03c2a0360f0170694702c02e2f81716c0b8b405c57a622b022d7c0f6b607b5703da9816d3c0b69605b4702da182297c174b60ba570452981693c0b4960da4902d2381690c0b4820ba3f06d1d82e8dc1b4660885f5f82d9fc15c110a60584f02c2581611c0b0874b03fa501dd240de8c0660d82f05c1582e09c1b04605d6f02eb68175ac0bad405d67aa2b30175940b8df5346e02e3681717c0b8bc05c5d045b782edac176ce08b6302daf816d6c1b6b205b5702da9816d440b69e05b4d02da5816d28076935234802da3816d181b68b5034402da180ed040b4954f248044b7af85acfc2ce0896302caf81656c0b2ae0595302ca781652c0b29404949a70a401651c0b28d4d14402ca18125041b27e0b93b05c9b8364cc0f0de0786b03c3381e18c0b0be0585b02c2b81614c0b09e0584d02c258161280f0920784802c238161180f08b4504402c218161040f07e0783b03c1b81e0cc0f03e0781b03c0b81e04c0bada03d6902eb280f5840d8dc06c6d0362f0231480d6dc0ab6d7c1b600eda40d6ca05b6201db0826d68136ac05b4e055a681ad140b68406a62065300125a4092c20786d0343481a1940f0c20784d034228229b0094c14213c026b6022542800d807860 17 131071 7 127 11 2047 21 2097151
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xadc751ca6792b24b08d0ac08c1d460da9f6d403640db200d7045964ab0353f327a4b39871ba24c4325220290014604a30050821e938bc70561013af09c004a081b14001b 0x4d6e0135b58c46d62d1a5874656191858536d610da5803655fcd84049590125440481d01e05404d6f0135b804d6d7111bc06c6d7051ac05c696f519c06c656e918c05c616e117db745b6d115db04536bcdbc0ab6d6b0dac03b696a0d9c0ab65694d8c03b6168cd7da235b67cd5d9b353660d3d9534b650d1d8d34301256c0495901254c0495101252c049430124ec049335f81880786001b5b808d620271b803c6200f17403c5a01b15803c5501b15003b6a026d9806b5e00ed7403b4e00ed340496a0265980595e0124e40393100e0e806d6f01b5b806d6b0275a806d6701b59806d6302358806c6f0171ac09c6a01b19c06c6601718c04c5f01317804c5d026dbc09b6b026d9c09b6301ad7c0ab5d01ad6c03b5901ad5c06b5501ad4c03b51016d3c06b4b01ad2406b47016d0d7c3410125ac0496a026598049630165780594e01252c0494901250c049420125040493b0124cc0bd6e01758808c6e02318805c5d01716805c5602b15406c5400eda80bb66016d7803b5d02ad3803b4d0125a80b96600e5380493900e4c40383a02f5bc0bd6b02f59c0bd6302b1bc08c6e02b1ac0bc6a02b19c0ac6602b18c08c6202b17c05c5e02b16c06c5a02b15c06c5602b14c05c5202adbc03b6b02eda80ab6702ad9803b6302ad7c0ab5e00ed6c0ab5700ed4d7a352012d3c04b4e012d340496b0125a80b96601258c0495b01254c0394e00e4f80493b0124e40393300e4c8049319c55be6c56b95559e4b5639111be3f46b8a119e1e46385117e0a45b80515df04530129ac04a6a72899804a6372097804a5b01294c04a5271893804a4b01290c04a420125bdc516e0125ac0496a01259d7d16601258c0496201257c0595e01256c0495a01255d7b15601254c0495201253c0394e01252c0494a01251d7914601250c039420175b803d6a00f59805d6202f1a80bc6602b17806c5d3e517003c5901b15403c5200f14408b6e022d8806b5e01ad7406b4a00ed2406b4600ed040aa52032940049590125440785d01e1640785501e1440783d01e0d406a6c0129817613c0135b0069505d01b0078600175bc05d6e0175b405c6b5c51a805c6901b19d6e46601718c05c6101b15d6e4565c115408b6f02edac0bb67022d8c06b5f3e8d740bb5b00ed640bb575dcd5406b5300ed4405b4f01ad2d0334901ad1c05b433c4d040896f3185ac8716702258c0695f5d456c049595cc55c069530125440594f01a52c0694701650c0d93f02e4ec0b9370364cc0786f01e1ac0786701e18c0685f01e1740785b01e1640785701e1540685301e1440584f01a12c0684701610c0783f01e0ec0783701e0cc0781f01e06c0781701e04c05d6e0175b406c6601719408c5601715555454022d740bb5500ed2403b4101e1740785501b1b805c6d01b17805c5201714406b6e02adb4f836c00eda406b6501ad8803b6100ed8005b4d01ad1406a62032980049690125840786d01a1a40686501e1840584d01a11405d6f5c55b805d6d01759c05d6501758c05d6201719d7046601719405c5f01717805c5d026dbc0db6b036d9c09b63016d7c05b5d016d6c05b57036d5405b53016d3c05b4d016d2c03b49016d1c0db45016d0c03b410265bcc516b21859c0996301657c0595b01655c0595301653c0594b0125240594701650c049410364fc0d93b0364dc0d93301e1bc0786b01e19c0786301617c0585d01616c0585701e1540585301613c0584d01612c0784901611c0784501610c0584101e0fc0783b01e0dc0783301e07c0781b01e05c078130175b805d6d01717805c5d01adb803b6901ad8803b61590d8006b4d02ed1406a6201a1340784500f9f006c6c01718006b7801add00db7002ed3006b445889c006d6e0375b403d6c0171b805c6d01adb806b6d01ad780bb5201ad3805b49026d0805b4101a989612605745b40696901a5955a16101e1b40686901a1940786101e0f4068350175b403d6901759403d6101b1b403c6901b19403c6101ad9806b65026d780bb5a02ad5809b52016d3806b4a01ad1805b420125a4049610364f40a93902a4d40d93101e1b40786901e1940786101e0f40783901e0d4078315a84f16806c01e18005c5f02716c0bc5702714c06b5f016d6c06b57016d4c06b4f016d2c05b4302a57d6915b59c55c0a95302653cc414b21451c099430164fc0693b01a4dc0593301e17c0785b01e15c0785301e13c0784b01e11c078430160fc0683b01a0dc0583301e07c0781b01e05c078130175b805d6d01b1b806c6d5911b006c5e01716409c5201714406b6e036db4f836c036d3406b4501a989602605705b40696901a5955916101e1b40686901a1940786101e1340684501e0e80d83601717805c5d00ed3403b4501a1340784500e0e80383601b17d6445e01716c05c5303714803b5f00ed6c03b5700ed4c03b4f00ed3403b4b00ed1c03b4500ed0c0995f30c56c8415702654c0594f01a52c0694701650c0393f00e4ec0393700e4cc0785f01e16c0785701e14c0584f01e1340684b01a11c0784501610c0383f00e0ec0383a00e0dc0383600e0cc0781f01e06c0781701e04c0783d01a0d406c5e01716409c520171440db4d01ad140784d01a1140783a0360d805d6e0175b406c6e01b1b406c5e01716409c5201714406b6e588db56136c01ada406b6501ad880db61580d810a34d01ad140e96d01a5a4069655605840786d01a1a40686501e13406845 17 131071 7 127 11 2047 22 4194303
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9031c630bf77e0f49a4b40644a651b1f43c26ccd81b0324334600b11602c0580830c4180288500a014011802 0x785003c3001e1833c6f99d35cce1aa0328e0092700787003c1c01adb00f0c19a47c02e3c6651d00b8e00ab7c01db803292009290078700363601e1800daf805d70cb9be00ede32c6e803b700651c0124e00f0e006d7c06ebc01b5d01bae19334003c3801b1b01b8c18f35403c3001e1400b8c003b6003c3000f5831e68806d7c02eb802b1f0078e193454c91be00ede3226e803b70c81b6638d900f0e0078380b422628db3126c18806c06524012520310698346cc12306041b01947004938 11 2047 4 15 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd27863085f2b2d642b95079e330e0dc017e2f85bbb34642c81632c0562a0d042003c4618c01621ee3845980b 0x3636037183120c005e7ce02be01b1b3768c1bf37cdf1b801e1c30e0c1bc46c06db00175e376ae806c7c065240125230c0e1b957c03c3801b5f00bae004c7c0263c01b1d0098e00787003c2801b1b00b8c00786002f3e0139e009ce804e70036360171836c6f9b5370065380125c00f0c00785003c3001e183668f9b2348d89a2032920092900787003c2400f5f35c6f00ab74c283869cd535c8f803c70055ba6b4d93080e007838c183002adb01b6c18206001f3e6ad5f3548f9a9470055b6698d800f0e18006006e3069cdb0078f1a6474055be0328e0092717f070d22be01e1c0158f803c70025be00ede0156e803b7003c3801e180156d803b6003c3000f9f009cf004e7401f386851f3408e00ab6c01db00329c0092e007860 11 2047 4 15 11 2047 21 2097151
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xde03588d603580d603580cf1f3c0cf03246c903240c31afc4bc0ef00bb06dc4b606acb8a85f4d60754cd367432a08101c107000460100001 0x7ce1e047cefa3800ed80194e1de17c024b802a4d3b86f9db35ced1aa0328e009271d913403c1c75d1f0076e00ca48024a47585101526805d70ea1be0328e00d2a804938e989a0375c3a068004958034aa0371839c6a8069440349a00f5839c6880994405c9a00e9800bae003c70e822a00edc39e6d9cd36404caa02e51009271cc13403c1c0135b40b8c3ee45ff6a2dfa515fc88a603b61f11aff84d6fba6afd8353ea9a7f48d2fa268fcb343024b681257c112bc0495b024a98125480929e0494b024a501251c1328c049430249f8124ec092740493705c9b0124cc098d204c6102e2c817144076d203b61075310125b4092ca0495d024aa8125280b28c05d6f02eb581759c0bac7c94660262f036dbc1b6d60db6706db1816d7c0b6b605b5702da980ed24092de0496b024b381258c092b60495a024ab816558092a6049450249f8124ec0926e0493302e34817184076d203b6101dac80ed441d4c40496d024b2812574092aa0393a01c9b0375bc1bad60dd6706eb180f1bc078d603c6701e3180f17c078b603c5701e29f1cd980b6bc03b4e024b78125ac092ce04963024af81256c092ae0495301ca580e5280728e0394601ca18124d409ade04d6e026b68231bc118d608c670463182317c0d8ba08c5b02e2c82315c0d8aa08c5302e28822dbc116d608b67045b1822d7c116ba08b5b01dac822d5c156aa08b5301da8826d3c1369609b4704da18125ac092d404969044b301258c092c208956024a581250c092760493302ebe70d1e00d8e98c070de22a70d5f00bae006c74e123262c1c00f0918a050 14 16383 6 63 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd1aec2ba06d06b402c8295765018c221868601d9076018d325f8901210c7051c006821a00488120048012004800b1c281070c0850200002 0x1f956c8011900696c7fc5900395c02e5500594c02651006c5c7e55b1fd4640225b1fc1640165700995401a571fa1547e55b80dd6200f1a9f546603717803c5d0129a9d026603697804a5200e93803a420265b80496a64c598049620365780495d0365700495a01a5580495501a5500495200e5380394a00e5180394200e1280785073c9d004a680225f1901740225b0049687dc59004960037181ce2540265718f154036530069440175c003c707d51500cb700129c1cd2647d05f0049786445d0049700265b18e1640165700995400e5300b944022db9f236a644d9808b62016d7804b5a012d5804b5200ed3803b4a00ed1803b420125a9cc1660165780495200e5380394200e4f9fe67e0179c9fb57e00f5c803d6d00f5a805d6600f595f85647d91f803c7a7cd1d803c720171b803c6d00f17803c5d0129e9cb2760169b804a6200e97803a5200e93804a4900e90803a4100e9000997e0125e98d1760125c80596e0125b40596c0125a8059660125957c1640125880395e00e5740395c00e568039560125557a15400e5480394e00e5340394c00e5280494901252003946012515f114400e5080394100e5000384a01e120089447bd5f00695c01254005d700131c00995401252009944017180069440139c005c607b0df1eb3700329c1ea17c0125c0069447a11f1e7348798d100ca48012521e514401e1200893478d5f00895c01254003c7000edc00b9440124e00b93400ed800a934 14 16383 6 63 11 2047 22 4194303
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8df3151a280c38683110602061c0818100ee516bcad405906ac19560a9464e909c05380221427f24d088e311c0238047007e40ec41b8803d00210001 0xf5f403d7a8995d803d750375b803d628911f803c7d0171b803c6d88d1b003c6a03719803c6588519003c6200f17803c5d00ed280cb480129e9d82760369b804a6200e97803a5200e92804a4901292003a4600e9040897e0125e99b1760125c80596e0125a8099660125880395e00e5680395600e5480394e00e5340394c00e52804949012520039460125161f14400e5080394100e5000384a01e1220057c00f1c00595c85c5500394c02a5100785000f5a004a680225b004968870590049608191f004a7802e5f0049786645d00497000e5300a9448191900896c86459003b600175aa175660231ba1646a66519808c6200f17804c5a01315803c5200ed6403b51012d3403b4901ad1403b410125a9d6166016578049520179ea1d67686d5f805d7a8695d805d7200f5b803d6d8611f80dc720171a803c6901719803c610171580dc55016d680cb580129e9d52760169b804a6201296804a5901296005a5601294403a4e00e9080997e0125e9981760125c80596e0125a8059660125880595e0125740595c012568049590125600595601255615154012548049510125400394e0125340394c0125280a9460125140a94400e50a0746401a5b2131640175c1fd47c0165700695400e5320d14401e14003c680129a00896c0125a2101640125820757c0129e00997c0125e1961740125c00595c01a55005c6000f1aa0d46601717803c52022dba0c36a658d9808b62012d7804b5a01ad5804b5200ed3803b4a00ed1803b420125a9d316600e538039428499f80de7200f5ea115760175b803d6d00f59403d6283d1f803c7a8391d803c7203719803c6500f17803c5d00ed280cb480129e9d22760169b804a6200e97803a5200e92804a4901292003a4600e9040997e0125e9951760125c80596e0125b40596c0125a806966012594069640125880395e00e5680395600e5480394e00e5340394c00e52804949012520039460125160b14400e5080394100e501fa34001e141f94500129a00696c0125a2091640125820757c8191f00cb700129c20517c0125e0069740125c003d7000f1c00d95c01a55005d700171c00d95c01a5520867e0379ea046760379c80dd7a80d5d803d6e00f5b40dc7a8091d805c6e0171b405c5e00f16405c5200f145f84500129e9d12760369b804a6901298804a6101298005a5e01294803a4e00e9080997e0125e9941760125c80d96e0125b40d96c0125a8049690125a00696601259406964012588049610125800595e012568069560125480394e0125280a94600e5080394c02e5100ac5c 15 32767 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf62bd02e92fa40e807592cb2ec1bae0ab80ad06a83aa02a80a31e8c0a2066c79b02642941618e4bed2c046151414014b922d045d61604016 0x175f2323708bc9f004a708b05f00497802a5d00497000e5300a944013170078500129a00da5c0129400696c0125a23d1640125800595c01256006954012540078500129a9e026601296a3b25600e93803a420225b80496a6845980496201a5780495a8e85580495200e5380494a02a5180394281d5f23647c8c4dc22e27c0129c22b17c0125e00a9740125c00394c02a5123646e03718805c5a01715804a6a77c99805a5e01294803a4e00e9080896e0125a9a01660125880595e012568059560125480394e0125340394c0125280a9460125140a94400e5080585a022572351548d4d8236470022572341548c95f23157003a9f004a700125e00a97402a5100a9340139f22f47c8b91c00ea700125e00a97402a4d008b6c00ed8004e7c8b11f22b470022db003b6000f5b404d6900f59404d6101b1b405c6901b19405c61022db403b69012d9403b61012569de15600f9f803e7d8f95fa3c57d8e55f005d798115d6385720175c6375708cd1fa2447d8cd1b803c6989918803c6184516a024568c0dc80cb708b49f804a790129c804a710129c004a6a7749980da5e01294803a4e00e90a2a17e0125f62917c0125e8049790125e00a9760125d40a9740125c8049710125c00896e0125a99f1660125880595e012568099560125480394e0125340394c0125280a9460125140a94400e5080dd7089d1f22245400e5322014401e14004a680225b004968894590049600129a9db26601697804a5200e93803a420225b80496a674598049620165780495a0165580495200e5380394a00e5180394203718003c6a8891980dc5e00f14804a6a7689980da5e01294803a4e00e9080896e0125a99c1660125880d95e012568069560125480394e00e5280394600e5080dc6000f1aa2046603717803c52022db804b6a012d9804b62016d7806b5a01ad5805b5200ed3803b4a00ed1803b420125a9d91660365780495200e53803942 14 16383 6 63 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb81701ee005bc1b40f6802cc15845a99d18ee30044c589030d15f693e81722ce3059ab25394a008b25101a1434280734885890801f863f006a50035 0x25f47c9791c00ea7c0129c00497801a5d00695401a51004e7c970df25b37003a9c00497801a5d00694401b1b004c600139f006c6c0131825937c960dc005d6d0135a404d6501358406c6d0131a404c650131840ab6d00eda40ab6500ed840495a7a855805e7e0179f66a57e9455f66a56e0175a6535620175866947e99d1f66447c00f1e60447598d1c803c719811c21d45d80d1565d372032dc25a27e0129e404a720129c404a700129a9e926601697804a5203693804a4295c5f80497d9585f00497a0125e40497801a5d80497501a5d0049720125c4049700225b80496a6d0598049620165780495d0165700495a01a5580495501a5500495200e5380494a02e518039429515f00dc7093d1500595c934550078500129a00696c0125a25216401258004a6a79c99805a5e01294803a4e00e9080896e0125a9b21660125880595e012568059560125480394e00e5280394600e5080dc600175aa4f56603716405c510129a9e626601697804a5203693804a420225b80496a6c4598049620165780495a016558049520365380494a02a51804942036d8005d6a93559806c6e0131a804c6601318805c5e01316804c560131480db59016d440ab4d00ed240ab4500ed040496a7945980595e0125480d93e0124c805e7d0179ea536760179d65157e0175f405d6e0175b40dc6901718405c5d01716803c5994116005c560371564e45400f14405b5a032d6004a7a7909d805a6e01298804a5a01296404a5801695804a5103693804a420225f80497a6c05d8049720165b80496a016598049620165780495d0165700495a0125640495801655804955930550049520125440495000e5380494a02e51803942016168078588191f00cb700129c24a17c0125e0069740125c00595c01a55004d6c022570049500135b23435401e18003d6e0135a804d6600f58806c5d01716406c550171464336a8d0d9804b5d00ed640ab5500ed461934e7f0d0a4605201e14003e7e00f9f60856d0175a6495650175864247a00f1e63347600f1c6334669011961845e7ed14804a7a7889d804a6a0129a404a6892099804a6103697804a5200e93803a420225f80497a68c5d8049720225b80496d0225b00496a0125a40496891c5980496591459004962012584049600165780495a0265580495200e5380494a02a5180394289d1900896c90c5920757c0175c00cb700129c24117c0125e00a9740125c00394c02a5124257e00f5f403d7500f5c803d6a03759a4047600f1d405c6e00f1a80dc6600f18803c5e00f17404a7a7849d80da6e01298803a5e00e94803a4e01292403a4200e90403a400225f80497a6885d8049720165b80496a0265980496200e5780395d00e5700395a00e5580495502e5500395200e5380394d00e5300394a0125240494800e5180494502e5100394200e50403940 15 32767 6 63 11 2047 22 4194303
def cc_32_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0914572784c89a8c92ff69d4aba807092de0db61b6c064a498c530025434a808b28ada9541290648288c10ecb1d803a04509074b0e801b0800d8000 0x27f564032d2010a440165b00395c00e5300394001e1229756fa595ae93567a3d58e8d46fa311ae89467a1518e8345fa0516e804579f914c08a6e0269580ba4601257c0595e01256c0495701254c0495201253c0394e01252c0494701250c0394201249404d6e0135b405c5901714403b6900ed840db5d036d54059460175bc05d6b01759c05d630371bc0dc6b03719c0dc6301717c05c5b01715c05c530169580496f0125ac0496a01259e7c16601258c0494f00e5380494b01251c0494300e5080492500f5b803d6d0171a405c610371740dc5500ed6403b5100e4d80dd6f0375ac0dd6703758c03c6f00f1ac03c6700f18c03c5f00f16c03c5700f14c03a4600e5bc0396b00e5a8039679e85980396300e57c0595e00e56c0395700e54c0395200e4970f56fc315aefc567bd558ef146fbb91aede467b5d18ed245fb3516ec6457af114ebb26ea6c99805a5ea6895803a4ea6491a7d16a9ec54a7914281d5b00cb600129827716c0125a00a9640125800394c02a51004d6c01a570049500135b26b45401e18005d6e0135a804d6601358a7046a9ad19804c5d01316406c550131440ab5d00ed640ab5500ed46133497fcd067305201e14005e7e0179f66f57a0175e66a5760175c66a5669b55960846d00f1a67646500f186124597f914404a7a7b89d804a6a0129a404a689d499804a6101697804a5203693804a420225f80497a6e05d80497201a5b80496d01a5b00496a0125a4049689d0598049659c859004962012584049600165780495a01a5580495200e5380494a02e518039429515900696c9c05920647c00f1c00cb700129c26e17c0125e0069740125c00595c01a5526f67e0179f405e750179ca6d5760175d405d6e0175b405c6d03719405c5d00f1640dc5500f14404a7a7b49d805a6e01298805a5e01296404a5201294404a5003693804a420225f80497a6dc5d8049720165b80496d0165b00496a01659804965026590049620165780495d0165700495a0125640495801655804955026550049520125440495000e5380494a02e51803942988d826147001a5726b15400f9f25f3709709f004a709645f00497801a5d00497001653006944012db0078600129e00da4c0129000a97c0125e2681740125c00394c0125200a94400e500078600129aa66266012969ec25601693804a4202a5b80496a994598049620225780495a6d8558049520165380494a01a518049429855f20647c978dc25b27c0129c25817c0125e0069740125c00595c01a5500695c9885526156e03758803c5d00f15404a6a7ac99805a5e01294803a4e00e9080896e0125a9b51660125880595e0125740595c01256806956012554069540125480394e00e5280394600e5080384a 15 32767 6 63 11 2047 22 4194303
def cc_32_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9704b0625adbc4ef97fcb825822a11500a4248524012009003c61d08d8864432018089944c026013006983401240900290048001 0x29e34401b5f005d7002b1f003c70a85152a037c00ede010b7400edc29f36ca74d900ca3801e0e010c6f01b1b410c6b0171a410c6701b19410c63017186b945fae116eb5457ac514c10b6f02adb410b6b00eda410b6702ad9410b6300ed86af35fab8d6eab357a9cd4ea534fa8cd2ea2347a70d0c06d6f01b5b806d6b0275a806d6701b59806d6302358806c6f0171ac06c6701718c09b6f026dac09b67026d8c06b5f02ad7406b5b00ed6406b5701ad5406b5300ed4405b4f01ad2c06b47016d0c0996a0165480594202f5bc0bd6b02f59c0bd6302b1bc08c6e02b1ac0bc6a02b19c0ac6602b18c08c6202b17c05c5e02b16c06c5a02b15c06c5602b14c05c5202adbc03b6b02ad9c03b6302ad7c03b5b02ad5c03b5302e5a80394200e4c80895c01a9b2981640269500596c0165729547ca511c010a7c0125c00595ca4916291454032d6010a54a405500785802257008a6ca385900ba4400e5700394ca2d5f28a5700429f00397000e5328846ca1d1900cb480429128614401e12010a540125628415400e53010a440165b004948a085127f45001a9900d96c0125800d95c 13 8191 5 31 11 2047 22 4194303
def cc_32_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0e0885e90fa03c08ec1380ce003608c063000c003000a8628089c1240c90022087061c007001c0058616003c70f0020703140030000000 0xdc600269729e2540175c003c70af915010a7c0429d009a6ca7499004970b119f805e72b095f803d7200f5b403d6a01759803d65b01592bf47e00f1eabd47600f1c805c6e00f1b403c5e00f17403b4a032d2009a7ea709d805a6e01699803a5e00e95803a4e00e93003a460429127e17a0165880395200e5080394000e128078480231bc08c6b02319c08c6302317c06c5d02316c05c5902315c06c5502314c05c51022dbc08b6b022d9c08b63022d7c08b5d022d6c03b59022d5c0ab55022d4c03b51026d3c09b4b026d1c09b430225a80895a0221680785801252007848ae95f006d7c0175c006c7401b1b005c600179f006c6c017182b737cad8dc004970ad11f2b3348ac8d100ca480125200784800e4e007838ac15f00ac7c00f1c00ab7402adb003b6000f9f2ad47cab11c00ab6c00ed8004970aa8df2a935caa0d500ca380124e007838a991f005c780431d005c7002adf003b7001252006d7c0175c2a437c00ede010b7400edc00493801b5f00dd7801b5d00dd70a84d0006c6c0371829e354 14 16383 6 63 11 2047 22 4194303
def cc_32_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd87740da0f5c3ce27341c0366e5990a5449112401717dc016e09a8466111df43110c04300f853c08e821a80680180860016085800544005 0xf9f803e7dbb55faec57dba55f005d79b255d6e85720175c6e7570b951fadb47db951b803c69b7118803c61b4116ac7456b889f810a7c02a9d80aa740229baab26601697809a5600e9380aa46b7c5c804970a245a80d95200e5080dd70b751f2d94540229b010a640125a008a6eaa499805a5e01695803a4e00e91a8816a0165480394203718003c6ab651980dc5e00f14808a6eaa09980da5e01a95803a4e00e91a8716a0365480394200f5f403d7ab715d803d750375b803d62b6d1f803c7d0171b803c6db691b003c6a03719803c65b6119003c6200f17803c5d00ed280cb480229faa72760169b809a6600e97803a5600e93803a4c00e91810a44a145e80d96200e5480394a0125200384a01e122c557c00f1c003d680229b010a640125a2ca47c02e9f010a740125e2ca4640179ead6676b555f805d7ab515d805d7200f5b803d6db4d1f80dc720171a803c6901719803c610171580dc550269faa52760169b805a6601697805a5c01695810a5400e9380aa46a0c5e8059620165680495800e50acb4640175c2c347c00f1a008a6c04299004968b2d5f009a7c0429d004978b459f80de7200f5ead05760175b803d6d00f59403d62b3d1f803c7ab391d803c7203719803c6500f17803c5d0269faa32760169b806a6600e97803a5600e93803a4c00e91810a44a045e80596200e5480394a012522c145001a9b010a640125a2cb57cb291f010a7c01a9d00497000f5c003c700175c005c70b319f80de7ab259d80de720375eac857600f5b803d6d0371eac74760171b805c6d01717803c5901714803c51b0114009a7ea889d80da6e0369b006a6601a99005a5e01a95803a4e02a91a8017a0365880496001654803942b055b2c5464b055b2c3464b055b80dd6200f1aabe46603717803c5d00ed2809a6ea849980da5e01a95803a4e00e91a7f16a0365480394200e12808a7ca7c9d008a6c04299004968 14 16383 6 63 11 2047 22 4194303
def cc_32_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd803543b486d00b10eb83a5269019735ca56e11b806d0541d4f052852d74a4423188c02300689151418f0600141050014003080c00300003 0xbfd1f2fe47001a9d005e7e0179f70b57ebe55f70b56e0175a6fa5620175870a47ec251f70647c00f1e6c9475c151c803c71c0d1c2d645db211570027e0429f006a7601a9d008a6ead499805a5e01a95803a4e02e91afd1720125c29316a0165480d942bed5f00dc70bdd15006a6c042990049680229bab326601697805a5600e93803a46a485a80595200e5080dc600175aaf756603716405c510229bab226601697805a560369380aa46a445a80595203650805e7d0179eafa6760179d6f957e0175f405d6e0175b40dc6901718405c5d01716803c59be116005c56037156f645400f14405b5a032d6008a7eac49d805a6e01699805a5e01697005a5604295003a4e02e91a8f17a0165880595a0125600d94201616807858b291f010a7c01a9d0049700229b003e7e00f9f6cc56d0175a6f4565017586f047a00f1e6e547600f1c6e5466bbd196d345eb0914808a7eabc9d808a6e0229b2f326604299005a5e02695803a4e02a91a8d17abc85a80496803654803942b75192cb57c0175c010a7c02a9d004970bc15f803d7d00f5d403d7200f5a80dd66bbd1d803c750171b803c6a03719803c6200f17803c5d0229faae2760169b809a6600e97803a5600e93803a4c00e9180ba44a305e80d96200e5480394200e50005d7cb909f00aa74b845c006a6c04299005a5c01a9500496803654008a6eab499806a5ebac95803a4e02a91a8b16aba856803942b2d5f2e647cb8c9f00aa74b805c2e646e03718805c5a01715805b5a0229baac26601697805a5600e9380aa46a285a80595200e5080585ab991c2e447cb8d1c2e157cb815c00aa74 14 16383 6 63 11 2047 22 4194303
def cc_32_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3235c2ab8056c1a1b1410a800cf8281f6ccdd4749bf435886b00d40935d2602471454e8a4112881f183e007c00b121114220008f010002000010000 0xdd6e02f5b405c690171840bc5603715403b5900ed4403b4900ed04049590125440393a00e4d80d92e0124880d8220179f003e7800f9d003e7001b1b005c6002f1700bc5002edf003b7000f18005d6e00f5a403d6200f58403d6002f1b80bc6dc7117805c5903714805c51c6cdb803b6900ed8803b6100ed3403b450125a40496100e4e8039360364b8049220360880cb700369900cb78032dc003a7000f5bc03d6e00f5b72046f01b1b40dc6b0171a71f46701b1940dc630171840bc5fc791740dc5bc7515f1a45502f14c03b6f00edb403b6700ed9403b6300ed7c03b5b00ed6403b5700ed4c03b5100ed3c03b4b00ed1c03b43c649ac0ca69c6098c0ca61c5c96c0ba5303692c0da4300e8ec03a330125ac0496901258c0496101256c0495901254c0495101252c0494300e4ec0393a00e4da7a12e01248c0492201008806d6f01b5b806d6b0275a806d6701b59806d6302358806c6f0171ac09c6a01b19c06c6601718c03c5f00f17803c5d00edbc03b6b00ed9c03b6300ed7c03b5d00ed5c03b5500ed4c03b4f00ed2c03b4900ed1c03b4300ed0409a6b02698c06a5b01a96406a5303294406a4b01690c03a3b00e8cc0496b01258c0495b012564049530125440494b012524049430125040393b01248c0d8220375bc0dd6b03759c0dd6300f1bc03c6b00f19c03c6300f17c03c5b00f15c03c53032da80cb5a00ed080ca6f0229b80ca6b0329a80ca670369980ca630229880ca5f0169780ca5b01a9680ca5701a9580ca5301694803a3d0125ac0496301256c0495300e52c0493101248c0492100c0c32c56f0375af2656703758c03c6f00f1ac03c6700f18c03c5f00f16c03c5700f14f2436bc88d8c0db5b036d4c03b4b00ed0c04a6b01298c04a5b01294c03a4b00e92803a469e48f804a330128c80396fc845b80396b00e5a803967c585980396300e5880395f0165780395b00e56803957c545580395300e5480393fc504f80393300e4c80392f0124b80392d0080cacb56c0429b00aa6401258006a6c0179f805e7dc395e805d79c2d5d805d71c2d59b0d565b311b403c69c4919403c61b45166c44510229fab927601a9b806a6cc4499810a6401697806a5600e9380ba46a5c5eb1016a0125a00595203650afb564b291f003c700429f006a740125c30e67e0179f405e750179cb0d5760175d405d6e0175b405c6d03719405c5d00f1640dc5500f14408a7eae09d805a6e01699805a5e01697005a5602695003a4e02e91a9617a016588059520125400d942c111c003e7cc089f006a74bfc5c00aa7c0429d003a4c02a910049780365000aa6ec2099808a5eadc95805a4e01a91b0716aa5456805942c115f2ca47cc049f006a74bf85c30456e03758803c5d00f15403b4a0229bab626601697806a5600e93803a46a505a80595200e5080384ac08df301370 15 32767 6 63 11 2047 22 4194303
def cc_32_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xafb4a85da744a311a300a20499e18fa9846d796c7901768a738c6aa4674d5e64579b51d7453342c93e913c883c8037d3293b268a1ca8198c10a402f701460005 0x2f5bf5756bd4959c0bd6302b1bc03c6b02b19c03c6302b17c03c5b02b15c03c53d38dac0bb63d34d6f4835302ad2c03b430129ac04a6ad1c99804a6301296c04a5300e93803a4300e90804a330125bf4616e0125ac0496a01259f4216601258c0496201257c0595e01256c0495a01255f4115601254c049520124ff3f13e0124cc0493200e4bc0392e00e4b41203202f9f805e7d0179d405e7202f5d805d750175b805d6d02f1e808c720171a805c6201716809c5801714805c50016db40ab65016d7403b5902ad5403b51012d340da590169440da4102e5e8039320360880bd7c02f1f33a47000ed000bd6e02f5880ac5d02b15405b6a01ad6803b4e012d2804b49012d1803b42ce8d0403b400328e40ca3102e5a81102202f5f006c78ce91c00ab7c0179f805e7d02f5f80bd7d02f5b805d6902f58805d6101b1e806c78cf11cb3b47002f1a808c6201b16805c5202edf80ab7d02adf003b7902add73937200edc403b7002ad740ab55012d340ea7903a9c73324102e5a8039320400880bd6f02f5ac0bd6702f58c0ac6f02b1b403c6b02b19c0ac6500f18c0ac5f00f16c0ac5700f14c0bb5f016d780bb5b01ad680bb5701ad580bb53016d4803b4f00ed3804b4b012d280ab47012d1803b4300ed080ba6b02e98c0ea5b03a94c0aa4b00e90c0ba3b02e8e40ba330328c40f0220235bc08d6b02359c08d630231bc08c6d00f1ac08c6702b19403c6302717c03c5b02715c03c53022d7c05b5e022d6c06b5a022d5c06b56022d4c05b5200ed3c03b4e012d2c04b4a022d1c04b4600ed0c03b420229ac08a6302696c09a5302a92c03a430228ec0ca390228cc08a310225a80893a0220e80783803408806d6f01b5b805d6b01b59c05d6302758809c6f00f1ac09c6700f18c05c5f02b17403c5b01b15c06c5500f14c06b6f022db806b6b01ada806b67026d9806b6301ad8803b4f00ed3804b4b012d2806b47012d1803b4300ed0809a6b02698c06a5b01694c0aa4b00e90c06a3b0328e406a3301a8c40996a0300880b02002b1f003c70032dc33427c01a9e006a740329c005a5c01a9500a0300335b80bd6d01b1b405c6901b19405c6102adb40ba520329280aa3a0321880786002f5bc0dd6bccd59c0bd6302b1bc03c6b02b19c03c6302b17c03c5b02b15c03c5302ed880cb5a02ad280ba6f0229b80ca6b0329a80ca67cc89980ba630229880ca5f0169780ca5b01a9680ca5701a9580ca5301694804a4b01292b3016a00e5080903002ed880cb5a02ad2808a6e02298806a5a01a95804a4a00e538039420124f40492d0200c00bd6f02f5ac0bd6702f58c08c620271680ab6f00edac0ab6700ed8c0ab5f00ed6c0ab5700ed4c04b4d02e9ac0ba6303a96c0ea53cc09040aa3b00e8cc0495f01256c0495701254c0494d00e4fc0393e0124ec0493700e4cc039320124bc0492301c0880bd6fcf55af3856702f58f3746acd918b3545a0171480ab6f00edac0ab6700ed8c0ab5f00ed6c0ab5700ed4c04b4d03a9ac0ba6303a96c0ea53cc49040aa3b00e8cf2f16a00e4c8060220175b803d6a00f59803d6202f1a80bc6600f17403c5901b15403c5100ed7403b5500ed2403b410329640ca510125640495100e4e8039360364b80492203608805e7e0179f40bd7a0175e40bd760175c40bd6603759403c6d00f1a403c6500f18403c5900f1440db6902ed8404a6901298403a4a00e9180da3e0128c80897e00e5f40897c00e5e80b97600e5d71e17400e5c80696e00e5b40696c00e5a80396900e5a00b96600e5972d16400e5880396100e5800595e00e5680695600e5480d93e00e4c80492e00e4b40d83200f9f32817c00e5e00697400e5c00995cc6c5500594c01a5100da3e0128c80a96600e5940895e00e5680b95600e5480594e00e5280694600e5080d93e00e4c80492e00e4b40d83200f9f005d6c00f58006c6c00f1832837c00edc006b6c0175b403d6900f59403d6101b1b403c6900f19403c61ca0db803b6d01adb003b650329a40ca610125a4049610364b80492203608805e7e0179f40bd7e02f5f40bd6e0175a40bd620175872b47e00f1f72a47c00f1e403c7500f1c803c7100f1c003c5d00f1540db79036dc404a790129c403a4a00e9180da3e0128cb2917e00e5f72717c00e5e80397900e5e00697600e5d40697400e5c80397100e5c00896e00e5b40996c00e5ab1d16600e5971a16400e5880595e00e5740595c00e5680695600e5540695400e5480d93e00e4c80492e00e4b40d832036d6803a6201697806a5a01a95805a5200e92803a460124a40492102f1c80dc6a00f16805b6e036da80db66016d8803b5e00ed6803b5600ed480bb4d00e96803a560128e404a310225f80397ac5c5d8039720165b80396a0265980396200e5340c94c0324f80393d0324f00393a00e4e40393803a4d803935c944d00393200e4c4039300124b80392d02eda803a6a01697806a5a01a95805a5200e92803a4600e528039460124a40492102f1e805b6e02eda80db66016d8803b5e00ed6803b5600ed480bb4d00e96803a560128e404a310225f80397a02e5d8039720165b80396a026598039620224f80393d0224f00393a00e4e40393802e4d803935c8c4d00393200e4c4039300124b80392d00f5bc03d6e00f5b408c6f0231b408c6b02319c09c6502318c08c5f01b17408c5b01716408c5701b15408c5301714403b6f00edac03b6900ed9c03b6300ed8403b5f00ed7403b5b00ed5c03b5500ed3c03b4b00ed1c03b430229ac08a6302296c0ca5902294c08a5102692c09a4300e8ec03a330125ac0496901258c0496101256c0495901254c0495101252c0494300e4ec0492301408805d7c00f5a003d600371e006c74c7119005e7c0375f006c6c0371800bb7c 16 65535 6 63 11 2047 22 4194303
def cc_32_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb303b186b045a5ab9a6d91a38a9c7eef7d467c057c00765769b3698067c764cc5ae8512750c14f074ec14c0b41e9386629fa28c428c027851a750c390a86002a 0x5d7c0371e006c740179f00dd7c01b1b00dc6002edf003b700179f006c6c0171800bb7c00edc35e46f01b1b40dc6b0171a75d46701b1940dc630171840bc5f03716f5c45702f14c03b6f00edb403b6b00eda403b6700ed9403b6300ed8403b5f00ed6c03b5900ed5c03b5300ed4403b4f00ed2c03b4700ed0c0ea6b0329a40ea630329840ea5b02e94c0da4b03690c03a3b00e8cc0393a71c4881b02201b5bc06d6e01b5ac09d6a01b59c06d6601b58c08d6201b1bc05c6b0271a806c6701b19805c6300edbc03b6b00ed9c03b6300ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed3c03b4b00ed2403b4700ed0c03b410269ac09a6301a96c06a5901a94c0ca5101a92c06a4901690c0da4100e8ec03a330360880dd6f0375ac0dd6703758c03c6f00f1ac03c6700f18c03c5f00f16c03c5700f14c0cb6a032d4803b420329bc08a6e0329ac0ca6a03299c0da6603298c08a6203297c05a5e03296c06a5a03295c06a5603294c05a5200e90c03a4203208807820d995bc0dd6bd8159c0dd6300f1bc03c6b00f19c03c6300f17c03c5b00f15c03c53d7cdbb5b366016d7b5a35600ed380ea6b03a98c0da5b03694c03a4b00e90f5923900e529c612201e0e01902202f9f805e7d0179d405e7202f5d805d750175b805d6d0171b40ac6501717403c5902b15403c51036d6405b510129e80ba7601296404a5100e93803a420225f80497a02e5d8049720165b80496a016598049620165780495d0165700495a012564049580165580495502655004952012544049500364f80493200e4b80392d0360c80bd7c02b1f35417c0125e0069740125c004e7c02f1f00bb7cd50dc003b600175b404d6901359404d6101b1b404c6901319404c6102f1780bc5200eda75436200ed8403b6002ad340ab450329a40ca6100e5a4039610125680b95606008805e7e0179f40bd7e02f5f40bd6e0175a40bd620175840bc7e02b1f40ac7c00f1e40ac75d591c803c7100f1c00ac5d02b1540eb7903adc404a790129c404a6a02e99803a4e00e90b5517e0125f75317c0125e8049790125e0069760125d4069740125c8049710125c00896e0125a80b9660125880595e0125680695601254b4013e0124c80392e00e4b4170320129835116c0125a0069640125800595c01a5500ab4a01298805a5e01a96806a5601694803a4e00e9080496a02e5980392900e4840bc7203b1a80ac5a016db80eb6ad40d9805b6200ed780ab5a02ad5803b5202ed3404a7a02e9d803a5e00e94804a390128c40897e0125e80b9760125c80596e0125a8099660125880c93e0124f40c93c0124e8049390124e00e9360124d74f1340124c8049310124c00392e00e4b40ec7a0171880bb7e03ade80db7602edc803b5e02ad680ab5600ed4805b4d0129e80ea7600e97803a520128e404a310265f80497ad145d8049720165b80496a01a5980496201a4f80493d01a4f00493a0124e4049380364d8049350364d0049320124c40493000e4b80392d00e5a00ac7c00f1c004a78d305f004978d105d00497001295008a6ed289ab4426602298804a5a00e93803a420125a80e96600e4a4039210171a80bb7e016deb4b376016dc803b5e016d680ab5600ed4805b4d0129e80ea7600e97803a520128e804a390128e005a360128c40997e0125eb431760125c80596e0125a8059660125880593e0124f40593c0124e8049390124e0059360124d7491340124c8049310124c00392e00e4b404d6d02f17c0bc5b02f15c0bc5300ed840ab5f00ed6c0ab5700ed4c0ab4f00ed2c0ab4700ed0c0ba5b02e94c0ea4b03a90c0aa3b00e8cc0496d01257c0895e01256c0495701254c0495201253c0494b01252804947026518049430124bc0e92e01248c0492205808804d6f0135b804d6d0231bc08c6b02319c08c6302317c06c5d02316c05c5902315c06c5502314c05c51022dbc08b6d00edac08b6702ad9403b6300ed6c03b59022d5c03b5300ed4409b4f00ed2c09b4700ed0c08a6b02298c08a5b03296408a5302294409a4b02690c0aa3b00e8cc0496b0125a804969022598049630125840495b0125680395900e5600895600e54c0395101252c0494300e4cc049230540880ba7c01a9e00da7401a9c00ba7c0169e3442740169c0049280135bc04d6e0135b40bc6f01b1b40bc6b0171a40bc6701b1940bc630171840bc5f02f16c0bc5702f14c0ab6f00edac03b6900ed8c03b6102ad7c0ab5d00ed6c0ab5702ad5403b5302ad3c03b4b02ad1c03b4302e9ac0ca6902e98c0ba6102e96c0ba53d1492f4324302a8ec03a3300e5ac0396901258c0396101256c0495901254c0495101252c0494300e4cc0492305008806d6f01b5b806d6b0275a806d6701b59806d6302358806c6f01b1b805c6b01b19c05c6302718804c5f01317804c5d026dbc03b6b026d9c03b6301ad7c03b5b00ed6403b5300ed4405b4f02ad3403b4b01ad1c06b4500ed0c09a6b02698c06a5b01a96406a5303294406a4b01690c0aa3b00e8cc0496b0125a80996601258c0395b00e5640495300e5440494b012524049430125040393301248c1302202b1f003c700429f006a7801a9d00ca7002f5bc0dd6bd0159c0bd6302b1bc03c6b02b19c03c6302b17c03c5b02b15c03c5302ad280ba6f0229b80ca6b0329a80ca670429980ba630229880ca5f0169780ca5b01a9680ca5701a9580ca5301694804a3d0125ac0496a03a5980496301256c0495300e5380394300e5080493100e48c03921 16 65535 6 63 11 2047 22 4194303
def cc_32_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa508a500a05391bb8f0a8528820c79246b7769c66885645161ca618161805b985b025ac15a424bbb3df733a926b422cf1b5e19c6178916841680134d0a640029 0x139f003d6c0135837d47c0171c009c6c022db003b6000f5b404d6900f59404d61df51b805c6d01b1b005c65022db403b69012d9403b610329a40ca610125a4049610364b80492203608803e7e00f9f78057e0175f77f57c0175e405d750175c805d710175c009c7e0271f409c6e00f1a409c6200f18405c5a0171580db79036dc404a790129c404a5a0169580da3e0128cb7e17e0125f77c17c0125e8049790125e00a9760125d40a9740125c8049710125c00896e0125b40b96c0125ab721660125976f1640125880394e0125340394c0125280a9460125140a94400e5080d93e0124c80492e0124b40d832036d2804a6201696805a5600e9380aa4a02a91803a420124a4049210271c805c6a03716805b6e016da805b66016d8803b5e036d680db5600ed4809b4d0129a805a660128e404a310225f80497adb05d80497200e5780495a02e558039520125340c94c0324f80493d0324f00493a0124e40493803a4d804935de84d0049320124c4049300124b80492d026da804a6a01696805a5600e9380aa4a02a91803a42012568059560124a4049210271e805b6e016da805b66016d8803b5e026d680db5600ed4809b4d0129a805a660128e404a310225f80497a0265d80497200e5780495a02e558039520224f80493d0224f00493a0124e4049380264d804935de04d0049320124c4049300124b80492d0135bc04d6e0135b405c6f0171ac05c6901719c05c6301718405c5f01717405c5b01715c05c55022dbc08b6d022dac08b6702ed9408b63022d7c08b5d022d6c03b59022d5c0ab55022d4c03b51016d3c05b4b016d1c05b430229ac08a6302296c0ca5902294c08a5101692c05a4302e8ec0ba330125ac0496901258c0496101256c0495901254c0495101252c0493b0124cc0492308008803d7c0135a004d60036de00ab74dc0d9003e7c0375f009c7c02adb00db600375b809d6d01716405c5100eda403b61026d580db55016d3805b4201256404951012528059460364b80492203608803e7c0139e004e7400f9c009c7c0171c00ab6c00ed8009b5c026d4003d6000f5b804d6900f58804d6100f5837146e0171a405c6201718409b6e026db77035e00ed640db5200ed4405b4a016d18049690125840494a0165180d92e0124880d822032dc00da64032de00cb700129c004d6f0135b804d6d0171bc05c6d01719c05c6501718c05c5f01716c05c5901715c05c530171477536f02adb40db6b00eda77436702ad940db6300ed8409b5fdccd740db5bdc8d5f6f355026d4c05b4f016d2c05b47016d0f6e26b0329a76d2630329876c25b02694c05a4b01690c0da3b0368cc0496b0125a4049630125840495b012564049530125440494b012528059460124ec049339f04b8049230124881f0220175bc05d6b01759c05d6302b1bc08c6e02b1ac0bc6a02b19c0ac6602b18c08c6200f16c03c5a01715c03c5601714c0ab6f00edac0bb6a02ad9c0ab6600ed8c05b5f016d7803b5b016d5c03b53016d4804b4f012d3804b4d02e9ac0ba6301696c05a5302a92c0aa4902a90c0ca4102a8ec03a330125ac0496301256c0494b012524049430125040493b0124e4039330124c40492303608805d6f0175ac05d6701758c0dc6f0371ac0dc6703718c05c5f01716c05c5701714c0cb6a016d480cb4a0329bc08a6e0329ac0ca6a03299c0da6603298c08a6203293c03a4e03292c0aa4a03291c0aa4603290c03a420128f40496b01258c0495b01252c049430124c4049230124841e0300175bc05d6b01759c05d63e051bc0dc6bded19c0dc6301717c05c5b01715c05c53de4daf77363016d6c05b53036d2c0db430129ac04a6301296c04a5a01695804a4b01290e7b23e0128cc04a320125bf7616e0125ac0496a01259f6b16601258c0496201253c0394e01252c0494a01251f6a14601250c039420124ff6913e0124cc049320124bc0492e0124b41d0320175b80bc6a02f19806c5500ed7403b5900ed5403b5100ed2403b410329640ca5100e4e80d92203608805e7e0179f40bd7a0175e40bd760175c40bd6603759403c6d00f1a403c6500f18403c5900f14408b7e02edd806b6e01adb00bb66d9cd9005b5e01ad5803b4e0369a40ba610368e40394a0364880783803608803e7cd88df006b74016d3006b4401e0e00ab66022d780bb56016d3806b460368e40d92201e0e00d82201b1b36237c00edc006b6c0175b406c6dd88db803b6d01adb003b6900ed9403b6200ed840ca690329840d92203608805e7e0179f40bd7e02f5f40bd6e0175a40bd620175876547e00f1f76447c00f1e403c7500f1c803c7100f1c003c5d00f1576337ed84df006b7601add008b6ed70d9805b5e016d7006b5601ad5003b4e0369e40da710368e40394a0364880783803608808c6f0231ac08c6702318c08c5f01b17408c5b01716408c5701b15408c5301714403b6f00edac03b6900ed9c03b6300ed8403b5f00ed7403b5b00ed6403b5700ed5403b5300ed4403b4f00ed2c03b4700ed0c08a6b02298c08a5b03296408a5302294409a4b02690c03a3b00e8cc1c022 16 65535 6 63 11 2047 22 4194303
def cc_32_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0bbfe9b666a7faa6c4a6c0a58598758a3988867e2a713466e95bad545d53444f114f004e0445e13aec3a81380a350c2c2428cd1fe4191b135706b304490011 0x8a6ee7c9ab9926602298803a5e00e94803a4a0125a80e9660124a40392100f16809b7e00edeba037600edc805b6e00eda806b6600ed8803b4d0129e80ea760169b804a6200e8e804a390128e003a3600e8c40b97e0125eb981760125c80395e00e5680395600e5480393e00e4f40393c00e4e8049390124e0039360124d79e13400e4c80393100e4c00492e0124b404d6d01718406c5f01716c06c5701714c09b5f026d6c09b57026d4c05b4f01ad2c06b47016d0c09a5b02694c06a4b01690c0ea3b03a8cc0496d01257c0895e01256c0495701254c049520124fc0493b0124e80493702e4d8049330124bc0e92e01248c049220c408804d6f0135b804d6d01b1bc06c6d0171ac06c6701b19405c6301716c05c5901b15c05c5301714408b6f022dac08b67022d8c08b5f022d7408b5b00ed6408b5702ad5408b5300ed4405b4f01ad2c06b47016d0c08a6b02298c08a5b03296408a5302294406a4b01690c0ba3b02e8cc0496b0125a804969022598049630125840495b012568049590125600895601254c0495101250c0493b0124cc049230c008809a7c02a9e00da740269c009a7c00e9e39927400e9c0049280135bc04d6e0135b406c6f0171ac05c6901718c05c6101b17c06c5d01716c06c5701b15405c53026dbc09b6d026dac03b69026d9c0ab65026d8c03b61026d7c09b5b026d5c09b53016d3c06b4b01ad1c05b430269ac0ca6902698c09a6102696c09a5301a92c05a43e688ef982330125ac0496901258c0496101256c0495901254c0495101250c0493b0124cc049230bc08806d6f0175ac06d6701758c09c6f0231b80ac6b02f1a80ac6702b19809c6302318805c5f00f17806c5b00f14c03c52026dbc09b6e00edac0ab6700ed8c09b62016d7c03b5b01ad6806b5701ad5803b53012d3c04b4e012d340ba6b02698c06a5b01694c0aa4b02a9240aa430329040aa3b00e8cc0496b0125a80b96601258c0495301252c0494901250c049410124ec0493900e4cc0493101248c2e02201b5f005d700429f00aa7802a9d00ca7001b5bc05d6b01b59c05d630271bc0dc6be5519c09c6301717c06c5b01b15c05c5301ad6809a6f0229b80ca6b0329a80ca6704299809a630229880ca4f00e9380ca4b02a9280ca4702a9180ca4300e90804a3d0125ac0496a03a59804963016578049530125480494b01250c0493101248c0492101b5bc05d6b01b59c05d630271bfac46be9d19c09c6301717c06c5b01b15c05c53e8cdac09b6301ad6c05b53e88d2f9d3430129ac04a6ae7099804a6301697804a5301294804a4b01290c04a330125bf9b16e0125ac0496a01259f9716601258c0496201253c0394e01252c0494a01251f9614601250c039420124ff9413e0124cc049320124bc0492e0124b42d03201b5bc06d6d0175ac06d6701b59405d6301717c05c5e01316c04c5a01b15c04c5601714c05c52026dbc09b6b026d9c09b63016d7c06b5b01ad5c05b53026d3c0ab4d026d2c03b49026d1c09b45026d0c03b410269ac09a6301a96c05a5302692c09a4902690c0ca4103a8ec0ea330b008806d6f01b5b405d6b01b59c06d6501758c05c5f01717804c5b01316806c5701315805c5301714808b6f022dac08b67022d8c05b5f01ad6c06b57016d4c08b4f022d3408b4b00ed2408b4702ad1408b4300ed0408a6b02298c06a5b01694c08a4b03292408a430229040ba3b02e8cc0896a0225280884a01e1202a0220279e808e720135b409c7e00f1f403c7500f1c803c6d00f18403c5a01b15809b7600edd403b6d02edb003b6100ed8005b5e00ed6806b5600ed4803b4e00ed340da610368e403a310265e80595203608809d7ce355c005c50026df003c6a01717804c5a01316404c5601714b8d45101714009b6e026d8806b5a01ad5808b4d0329240ca410265a82902202b5e38d57001b1f009b7c00f9f803e7d02b5e80ad78e3d5cb8e5700275a808d620271f806c7d01b1f005c7901b1d78c4720171c405c7001317409b7e026df409b6e00eda409b6200ed840ab5d00ed4406b4a01ad180ea7903a9c7882510265a8059420a008806d6f0175ac06d6701758c09c6f0231b80ac6b02b1a80ac6702f19809c6302318803c5f00f17804c5b01316806c5701315805c5300f14809b6f026db803b6b02ad9c03b63026d8805b5f00ed6c06b5a01ad5c06b5600ed4c0ba6b02698c06a5b01694c0aa4b0329240aa4302a9040aa3b00e8cc0b96a09c0882602001b5f005d70032dc38927c02a9e00aa740329c003a4c02a910250300335b809d6d01b1b40ab6d00eda40ab6500ed8409a5201a9280ca3a0321880786001b5bc05d6b01b59c05d630271bc0dc6be2119c09c6301717c06c5b01b15c05c53026d8806b5a032d2809a6f0229b80ca6b0329a80ca67e1c99809a6302298804a5b0129680ca4f00e9380ca4b02a9280ca4702a9180ca4300e90b8516a01654824030026d8806b5a032d2808a6e02298804a5a02a9280aa46016578049520124f40492d08c0c008d6201b1bc05c6b01b19c05c6301317409b6f026dac09b67026d8c0bb5d016d3c06b4b01ad1c05b430269ac09a63e1494406a4b01690c0ea3b03a8cc0495d01253c0594e01252c0494701250c049420124fc0493b0124dc049330124bc0492308808b9256ae4558806c6f0171ac06c6701718c04c5d026dbf9036be2cd9c09b63e28d7403b51016d3c06b4b01ad1c05b4303a9ac09a63e1894406a4b01690c0ea3b03a8cf8416a0165082102200f5b804d6a01359803d6201717405c55026da809b66012d7403b5902ad5403b51016d3805b420329640ca5101256404951012528059460364b80492203608803e7e00f9f405d6d0175a405d6501758409c7a00f1e409c7600f1c409c6603719405c5e0171480db69026d8404a6901298404a5a0169580da3e0128c80897e0125f40897c0125e8099760125d7731740125c80896e0125b40896c0125a8049690125a00996601259782164012588049610125800394e0125280a94600e5080d93e0124c80492e0124b40d8320175f37d17c0125e00a9740125c00996cdc45900394c02a5100da3e0128c80896e0125a809966012588069560125540394e0125280a94600e5080d93e0124c80492e0124b40d832 16 65535 6 63 11 2047 22 4194303
def cc_32_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x98ac8bb4816980837f06746b708f691e6786654964446440610d5fc556e44bad42e33bdc302f2e862d452d4027971af31ac01907160c0c280267020100470001 0x235bc09d6b02759c08d630231bc0bc6b02f19c08c6302f17c09c5b02715fbf453022d8809b5a02ed280ca5f01697809a5b01a96809a5701a9580ca530169480ca4f00e9380ba4b02a9280ba4702a9180ca4300e90804a3d0125ac0496a03a5980495b01254c0494b01250c0493101248c04921032088078200235bc09d6b02759c08d630231bc0bc6b02f19c08c6302f17c09c5b02715fcf453f34dac08b63026d6fcb35302ed2fc93430129ac04a6af1899804a5b01294c04a4b01290c04a3301257c0595e01256c0495a01255fc315601254c0495201253c0394e01252c0494a01251fc014601250c039420124ffbe13e0124cc049320124bc0492e0124b438032012068078180171bc05c6b0171a405c6701718c05c6101717c05c5d01716c04c5901715c05c5501314c04c51022dbc08b6b022d9c08b63022d7c08b5d022d6c03b59022d5c0ab55022d4c03b51016d3c05b4b016d1c05b430229ac08a6302296c0ca5902294c08a5101692c05a4302e8ec0ba330dc08803e7c036de00ab7400f9f00dd7c0271f004c7002adb00db600171bc05c6d0131ac04c6901719c05c6501718c04c6101717c05c5b01716405c5701714c05c51eecdbc0ab6d036dac03b69ee8d9c0ab65036d8c03b61026d7c0db5bec4d5c09b53016d3c05b4b016d1c05b4303a9ac0ca6903a98c0ca6103a96c09a5301692c05a430368ec0da33016529c91220d808803d690171b404c6901719404c6102ad9409b5a026d5805b4e016d080ca690329840594a0364880d82200f9f803e7d0175b405d6901759405d610231f809c760231b808c6c02719bb846401317809b7a00ede409b7600edc409b66036d9405b5e016d4803b4902ad140da690269840da490165680d92201e1200d8220175f3b347c02b1d003b4802ad10078480231b809c6601b15803b4902ad140da490364880784803608bb347c0171c009c5c022d7003d6aecd17805c5d01b17004c5901715404c5201314408b5d0329640ca510364880d82200f9e009c6c0171800ab7c00edc003e7e00f9f7b657e0175f7b557c0175e405d750175c805d710175c3b447eec91f00ac7602b1d008c6eec519804c5e026df809b7d026db803b69026d8803b61016d6805b5600ed2403b4802ad140ab440369e40da710369240595a036488078480360880ad6f0235b80ad6b02f5a80ad6702b5980ad6302358805c6f0171ac05c6701718c03c5f00f17404c5b01316405c5700f15405c530131440ab6f00edac0bb6a02ad9c0ab6600ed8c05b4f016d3803b4b016d1c03b43016d080ba6b02e98c0aa5b02a9640aa5303294405a4b01690c0aa3b02a8e403a330368c40d8220175bc05d6b01759c05d630371bc0dc6b03719c0dc6301717c05c5b01715c05c53032da805b52032d080ca6f0229b80ca6b0329a80ca670369980ca6302298804a530129480ca4f00e9380ca4b02a9280ca4702a9180ca4300e9080c82201e08005d6f0175ac05d6701758fbc46eee519804c5eedcdbc0db6bec0d9c0db63016d7c05b5b016d5c05b5300ed27af34503a9ac0ea6301696c05a53eb89240da3b0368cc0595a720488078480d008809d7e00f5f403d7500f5c803d6a01b59809c7600f1d405c6e00f1a806c6600f18803c5e00f1740db4900ed0404a7a0269d805a6e01298804a4900e9040897e0125e8099760125c80395e00e5680395600e5480394e00e5340394c00e52804949012520039460125140b94400e5080394100e5000d93e0124c80492e0124b40d83201b5f009c7cea45f00497802a5d0049700139f009c7cea51c005c60026df003d6d0135a403d6501358405c69ea518805c6101718008b6d00eda404b6500ed8409b5e026d4806b4a01ad180ca69032984049690125840495a0265583302200f9f803e7d0275f806d7d01b5f005d7901b5d7ab5720175c405d700271f809c7d0271b803c6902718803c6101b16806c5603ade40eb710129e404a710129a809a6601697804a52ea85f80497dea05f00497a0125e40497802a5d80497502a5d0049720125c4049700225b80496a0265980496200e5380494a02a51803942e544f8049320124b80492d0c80c804a50e985700495802a5500495000e5300a94401ad6804a6201697805a5200e9380aa4a02a91803a420125a8099660124a4049210271c806c6a03b16805b6e01ada806b66016d8803b5e03ad6ba535600ed4809b4d0129e809a760169b804a620128e404a310225f80497a0265d80497200e5780495a02e558039520324f80493d0324f00493a0124e40493803a4d804935e904d0049320124c4049300124b80492d03b1e803c52026df80eb7a036dd809b72016db806b6a01ad9805b6200ed3404a7a03a9d805a6e01298804a390128c40b97e0125eb9a1760125c80395e0125680a95600e5480a93e0124f40a93c0124e8049390124e00d9360124d40d9340124c8049310124c00492e0124b40496801b5f005d700129e3a117c0125e3991740125c004a44 16 65535 6 63 11 2047 22 4194303
def cc_32_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x85c1858183c7838181c781817fc77e077dc17d817b8872e36b5e6b01641c573453cd4c5e494c3fe63ccc336632c22b5e21a72180200611f911c0104602390008 0xf04001e081ef2363dd464019690032920024a400784800f04001e100065ac005a5c0194b0f6c95002d2800495800f04001e0c0065a4003a4c019490f6491001d2000494800f040f59140065b000da6c00d4d001a9900653000782000f04001e0c1eb2b2003b40007498032921ea922003a4000f09001e081f5ab7bea56b7ceacef9158df1a37be246b7be8cef7118ded22fbd845b7ae8aef5114c065b500cb520196840129ac0253500ca5f00b4bc03296c0352d00ca5700d4ac03294c02d2900ca4f00749c03292c0552500ca4701548c03290c01d2100c82200f0400135b60ba36805c6182a8bf05116e08a2bc0c4538166da00ed86049afc0835b8086aeffcd4dfe9a7bfb34b7f468efb0d0de993080ea5b01d4a603a92c0752180ea3b01d466f18549ce0a534713a39424401e18023011009c54011adc01758804637003c620078ba00f16802e2b003c550138a800eda801db3005b5e0096b4012d58025a9003b4e00769400ed1801da100ca390194620125a804cb3004939007262f440e803c1c045022011cfc0179c8046bf003d72007ada00f5a802eb3003d65013ac80231f801e3d009c760078e40171b801e36803c5e0078ba03ad2401da0804a7a0134ec01292401d2080596e0092d4016598024b100395e0072b400e55801ca900394e00729a00e53001ca500494900929000e518024a2bd014400728400e50401ca03bf13e0092640124b80249680384a00f0901080c80240d0078180116c4026d6805da5005a5e00d4b401a95802d29003a4e01549402a91801d2100496a0112cc0231c804e3500bc5a00b6dc026da804db3005b620076bc02ed6805dab003b5201169a0129e80453b004a3100b2dc0125a804cb30049620072bc01256805cab00395201d26c0124d5e709a00492e00925a01206803c0c005b5a00b4d40169980252d003a4e01549402a91801d2100496a0132cc0124a402490805c6a0116fc016de804dbb005b720076bc016d6805dab003b5200b69a0129e804d3b004a390094620165b8024b50059660092c400e578024ad3c11560072a40164f80249e80593c0092740124e40249c00593600926af304d0024990049310092600124b80249680481a00f03000ed2801d35003a6600b4bc01a9680352b005a520074940125a805cb300492900724200f168045bf003b7a0176ec00edc802db7003b6a0136cc00ed8801da6804a7a0174ec0128e401d1880596e0092d4f10598024b100395e0072b400e55801ca900393e00727a00e4f001c9d00493900927000e4d80249abca13400726400e4c401c9800492e00925a01206803c0c00e81e00f024026d7c04dad809b570136a6022d3c045a5808b4701168602e97c05d2d80ba570174a602293c04525808a470114860268fc04d1d809a3701346603a56c074a980894b0112860264ec04c9980b92b017246f2014820009004d6d0118be02316c0462b808c530116be022d6c045ab808b5301369e026d2c04da3809b430114b602294c04d25809a4301747602e8cc024b6bc716c00929e01252c024a500494701328c01250c0249f80493b0092740124dc05c9b00493300925e03a4b80249180492207e044012069e2936003a6800d4c800e98002d2e006a5400bad60175a8036b3805d6600dac601b1bc03637005c6b00d8ce01718c04631004c5f0098bc013174045b7809b6b0136ce022d8c035af80ab5d00d6b600ed64035ab806b5500d6a600ed4402da780bb4d00d69601ad1c035a2805b430134d602298c0352d806a5900d4a603294403525805a43017476f108cc024b580496a0132cc01256c024ac8049530092a201252c024a48049430092820124ec0249980492307c044f0897002d2c00aa5400b4a000e93005522008d6f013ad602759c046b1803c6b0078d402b19c01e33008c630158be01717804e2d806c5a0138ae01b15805629805c520116de022db801db580ab670076c6022d88055af803b5b0136b4026d5c04dab003b5300969e012d38025a680ba6b0114c602696de092980aa4b01549202a90c0652080aa3b0074660125ac024b500b9660092b601254c024a58049490092860125040249d8049390072660124c40249183d022013ac8032d2001d2600ca4802148800e90003c24007820 16 65535 6 63 11 2047 23 8388607
def cc_32_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf9f399a547c1266fcacc4d729a8585080962d1c41f903e047420e801cc1390260486378b83140c27044c087490e021b042838443058c0a041208009 0x175b804d6a01359805d620171a80bc6600f14406b5d00ed2403b410329640ca5102a4e9d71221c408804e7d0175f405d710175a80bd660171f7fe47c0171c405c700231b805c6a02f19805c6200f17803c5d02adf40ab7c00edc403b70026db809b62016d6803b59016d5803b51016d1809b45f689c40ea49016904099620165680594a0125200a93a754488078701c008803d6e0135a803d6600f58806c5d00eda809b6600ed4405b4e00ed080ca590329440694a7504886f0220139f406d7d01b5f005d710175c009d6e02758803c7d00f1c403c6a02719805c5e00f17403c5500f14803b7dff0df003b7100edc008b6e00eda809b6600ed8809b5600ed5403b4e00ed37d827103a8e403a310265880695a00e5280393a0124e1d212201e1c06e0220139f406d7d01b5f009d710375c008d6e0275a809d6602358806c7d0171c409c6a02719803c5e00f1740ab7d00edc409b6a026d9805b5e016d7405b4e00ed2405b4200ed07f7340f5c9c409a5903a9440996201a5680495801a5280a93a744488078701b408805d6e01758809c6e00f18806c5e00f17406c5c00f15403c5200eda809b6601ad5803b5500ed3803b4d03a8e403a3100e0e86c02200f5b803d6202f1b805c6202b17805c5d01b17005c5501714803b6a02ed980ab5600ed5405b4e00ed340ea3900e8c40383a1ac08804d6d01b1b406c6c0271840dc6002317808c5200edb403b6100ed7403b5a026d5803b55fc4d5009b4e00ed37d62610265480694a00e4e9d012201e1800383a1a808803d6e0135a803d6600f58805c5100ed440ca59032947f605201e140690220235b405c6100ed84089520165280393a73c488680220139e003e700171c009c6c0171800bc5c01714003b7002edb003b60026d7003b50026d10049700265400786000f143f015000f14808b5efc8d4809b41fbc5480693a73848867022fc0d43ef34400f58803d6002f1b805c6201714409b6e00ed8803b5100ed3403b4a016d1803b45fc4d13ee1620165280393a734488660220139f405d7dfe55f005d710175c00bd6e01758803c7dfe11f003c7100f1c009c6e00f18803c5d00f16805c5600f157f745400edf7f537c00edc403b70022db803b6dfd0db003b6afccd9803b65fb4d9003b62016d7803b5d00ed3803b4df509c40ea3900e8c4099620165680394a00e4e80493872c4880787000e0e80783818c0880cb680329a007820016d4005a5c02696009a540129400782001e08007820fa51f3e8470032dc00da7c0129e006a740329c00497001e0800782001e083e6458f951500cb580329600495801e16007820032da00ca6801e08003b4000e9300ba4802e91003a4001e0800782001e083e157cf815c00cb700369f004a7802a9d00ca700125c007820 15 32767 6 63 11 2047 22 4194303
def cc_32_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xb486b306b186b141af48a5a797b88c6d87d27f627664734c6e1563aa63415e155b0c56924c69412d3c9234222b24280c22d521c4176a170111d50ecc0a520029 0xb4b80329600852a005a500092b02440c001d2600ca4802148800e900024a40900308368a00369b003534006a640194c023c0c04701841b56401969000e93006524010a4400748001e1204601842e56f85aad70a959e13ab1c2646f84a8d708919e0fa31c1e45f83a8b707115e0d22980cb6a0194be0169780652d806a5a0194ae01a95806529805a5201949e00e9380652580aa4a01948e02a91806521803a4200947a01258c024ad80495300929601250c0249880492300924222c0c2302b7c5f56b8b8acf16158e2ba37c5646b8a68cf13d18e26a2fc4b45b8948af11914e229b5c433638846b70fcd4e1f1a5c3b3438724dc01298c02531004a5b0094b4e1095802529804a4b009494cbc91802521a7d23e0094660128c8024af80595e0092b6012568024abc341560092a6012548024a780394e009296012528024a3c2f14600928600e5080249fc1913e0092660124c80249780492e00925a2280c802eb7805d6e009ad60135a8036b3804d6600dac601758803637805c6b0138d401b19c03633005c630136de026dac04db3809b6300d6be01ad74035ad803b5900d6ae02ad54035a9803b5100b69e01ad2c035a4806b4700b686fe4d0404d35809a6300d4b603296403529806a5100d49601a92402d2180ea4101d47603a8cc44811008d6a011acc0171880262d009b590176a202ad3401da480ab450076820329240652080896200d2b401a52805c9d1ef1221100440139f4046bec1657c00badc0175b40363e805c710118d40171a404633005c610118ac02715405dbe803b710116da02ed94045ae803b590176aa00ed4404da480bb417d64e203a9640452880896200d2a4012540034a500b93a3dc24401e1c043811004e7d00bafa0275f002eb8805d70011adc0175b402eb2805d6200b8fa0131f002638804c700138cc01719402e2f005c5d0176fa00edc402dae809b5500b69a00ed2404da2803b417d44e202692402d2080896200b2b4016528024a400b93a3da24401e1c04301100bd6a015ac4013174035ae805b517d24a202a588044a100693a3d824401e14042811004d6d00d8da01b1b002e30805c600118bc02314801db6803b610076ba00ed5401da6803b457d04c2022548034a500393a3d624401e18001c1d084022009cf40139e002f39004e7000bafc0175f4026b6808c7e0118fa01b1b403636005c6100b8c002317802e2c808c5200b8a2026df805dbec1337c0076f2026dd404db9003b718246e002edb401db0809b5d80a6aa02ed3404da2809a7901d4e2f9c98404cb90049700112a401a52805c9d1e912200f0c020c08802ca8005d6200b8d40231980262880ab5d0076b202ad5401da8809b4900b6820329640652880896200b2a401254002ca500b93a3d024504014803c28082022009ada0171b402e30803b6d0076c2f98984044a900594a00727479c48803c30081022009ada0171b402e30805c5d00b8b402315802e2a80ab6d0176c2026d2402da0be52610112a40165280549d1e612200f0c02000880273e805d7d00bae20175b402eb5008d6600baca0171f607a3e008c6e00b8da01717802e2e80bb7d0076e2026d6402da8805b4d00b69400ed26071a4005b4601768b034d1001da0be427100b49403a92407524005a4600b48202258802cad00594a00929002e4e8f209100787000b09401e1203f011003d6f007adc0135ac026b500ad67009acc02b58c01eb100bc6f0178d602f19c05e3180ac5f00d8ba02b16c02e2c80ac5700d8aa02b14c02e2880ab6f0076d602eda8055b380ab660076c602ad3c055a7003b4b01568e00ed0dfc1a100ba6b0174c602a96c0652c80aa530154a203a92c0752180aa3b01547200e8cc0751887d0220118d402319804e2f009c520076c4016d78035ad006b5600b6a4012d280651c80ca310112c4026568054a500893a3c62441f00880273e808d7d814af800f5b801eb6809c7d00b8e20231b404e32808c5d00b8b202715402e2880ab7d0076e2022da801db4808b660076c2022d5805daa809b4e013684f8c9c40752c808a510112c4022548024a800994a01527478848803c3807b022009cfa0275f402eb8803c7d0178f800f1c401e38008c6e0078da00f19401e31003c5a0138ac00edf4025be003b710076e002ed9801db2805b5e0076b4026d5801da9003b4e00769af889c405d1c803a310112c402656801ca500393a00927078448803c3807a022009ada0271b40363080ab6d0076c2f84984044a900694201527478048803c30079022009ada0171b402e30805c5d00b8aa02adb4055b6003b610076c0022d78045a9005b4a00b68cf80984044a900594a01527477c48803c3000584a0f004400f9c0026b8003d600136880139e80273c003e72007ce000f5f801ebe804d6d0178fc0271f603a3e005c790138ea02f1c802e38c064700138da01718405e2ec054550116fc022df4055b680ab6c0076c200ed80045af003b590116a400ed4404da5009b460174f203a9c5ef93080b9720092e002254804ca500a93a3ba24401e1803b811003950007ac401b17402e2c806c5500b8a200eda8045b3003b5101369c00ed080652c80ca510112c400e54801ca800994a00727477048a018290078500ec0440135b402e36805c610076da00ed85ef13080895200b29400e4e8ed8910078600ea0440135b403636809c610076da00ed8401dae803b5a0116ac00ed5404da7003b427ba4c2022548034a500393a3b424401e1803a011004e7d013afa0175c401e3e803c710078da00f1a804633003c650138bc00f14801dbec0237c0116dc00edb402daf003b5d8026b800ed6804dab003b558006a800ed4801da7003b4d7b84e200e8e80751c80ea3800746c00e8c4044b100995a00729400e4e80249c1d812200f0e000e0e803c1c072022 16 65535 6 63 11 2047 23 8388607
def cc_32_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2d9420e6e5c32b8096de8d969b1076200bf1511b9d53370e6e00d228cb717862b105408a41110e210440086470b0612102208401048e08040e08007 0xbc7a0078a4022df805dbd00bb760116e4016db804db5009b6600b6c400ed3405d3f004a720094d403a9980252d00aa5601547c0128e402519004a310094600165b8024b54371660092c400e578024ad00a9560072a402a4f80249e80a93c0092740124e40249c00b93600926a0364d0024990049310092600124b802496804a700072f000e5c001d37003a6200b4bc01a9680352b005a52007494012568074ab00492900724200f168045bf003b7a87a6ec00edc802db7003b6a0136cc00ed8801da680ba7e0094e40129a807533003a5a0074ac00e8e80251c804a3800746c00e8c402cb700496a86a2cc01258801caf00395a0072ac00e54801c9f00393d00727800e4e80249c80493800726c0124d61e09a00393200726200e4c00249700492d0116c4026d6805da5004a6200d4b401a9580552500aa4600927a0124b455818004d6e0118de0231ac04633808c630138aa022dbc045b5808b670116c602ed5404da7809b4b01368e026d0c04535808a638744b202692c04d2180ba3b017466012555e38aa00494f00929601251c024a180493f0092760124dc0249980492f0092462a808802eb7005d620138dc00f18801e2e803c5a00d8ac00f1540362a003b6a0136cc01ad7801dae803b4e00769a0124e401c9880383a150044032d8006d36006a6800d4c802a98002d2e006a5486c4d800e9a003532003a6000925001b5bc02eb7006d6b00bac601758803637805c6b0138d401b19c03633005c630098be0131780262e809b6f0136d6026d9c04db1806b5f0156ba01ad6c01dac806b5700d6aa01ad4c01da8805b4f00d69601ad24035a3805b438706820269ac04d31806a5b00d4b201a94c06528806a4b00b4870dc8ee1a9198049630092b6012564024a9804951009296012524024a18049410092760124cc024918a7022017adc01758801e37003c6200b8ba01716802e2b00ac5500d8a800eda805db3005b5e0076ba02ad3801da680493900726200e0e85281100cb5001b4b801a9600552a006a5000749802a9121892e005a580154a80169400249400bd6f017ad602f59c05eb180ac6f0078dc02b1ac01e31803c620158be0171780562d806c5a0158ae01b15805629805c520156de00edac05db500ab670156cc00ed8c055af80ab5e0076b602ad5c01da9c3335200969e012d38025a680ba6b0174c70c896e1812980aa4b01549202a90c0652080aa3b00746601258c024ad804953009296012524024a18049410092760124e401c99804931009246290088065b400ca6814606001697004d2c009a541440602840c05001842c47c8568e00369f00353a00ca700092e027c0c04f01809d0308528b10a1150065ac00ca580092b001e1604d81800cb680194d02680c001d2600ba480174882640c04c018097030848af908d5c006d3e00aa740194e00125c04b0180950301280610851b21023200cb4801949001252003c24092030 15 32767 6 63 11 2047 23 8388607
def cc_32_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x85c56081e7aee5e11575265c9966bad9982d5f6d573155907947b94f4553099496590ab63fc5ce13c3565cb7bc26ce48b20218287e8f1750c4c2210c4832a1072b01b030562c002b 0x2a9b802531008a5e0094a40129280352329523e00946402a5b8024b500b9660092c4016538024a50069460092850b04f80249900492e00925a3100c8046b7008d620078ba00f15404537004a620094b401a95801d25003a4652847c0128c802caf00495d00b2b8012568034ab00495500d2a801254801ca700394a00728c00e50a1589f00493200925c0124b401c250c303200bcfc0179f4046bf008d7d011adc0175a4046b1005d610138fc02f1f62f23e003c790138ea0271c801e38c5d4700178ba02715404dbc80eb710134fc0129e402539004a710094e00229b802531004a5a00d4ac01292805d2329323e0094640165f8024bd0049790092f00125c8024b880497000b2bc01257402cae00495a00d2ac012554034aa00495200729c01252805ca300394285427c0124c80249700492d1840640229b802531004a5a00b4ac00e92801d2329223e009464016578024ad0059560092a400e53801ca50039460072850a44f80249900492e00925a3040c802eb5008d660138b201714404537004a620094b40169580252500aa4652247c0128c802caf00495a00b2ac01254805ca700494a01528c00e50a1409f00493200925c0124b460019008a6e0094c401296802d2b004a4a01748c0328f80251900595e0092b4016558024a900394e00929402e51801ca100c93e01b26c0124c80249700492d01d0640179f402f3d008e7600bcea0235f802ebe805d6e00bada0271a402e30805c5d00b8b400f1662da2c005c560178ab16915001e28805b5a01d6b3164d6002dab005b510114fc0129c802535005a660094b40129640252c005a560094a201292805d2328f23e0094640165b8024b50059660092c4016558024aac1615400729c01252805ca300394284e27c0124c80249700492d00b0b401e1605f019003e7e007cfa0235b402eb4809d6500bac20231e801e3c808c760078e202319805e32809c5e0138a403ada4045b0808a7e0094e40229b802534804a620094c20129800252d009a5600949402a9194691f004a320112cc012596010b200595e0092b4026558024a900394e00929402a51801ca142613e0092640124b8024968bd032011afc00f5f401eba803d72007ad402759805e3b003c7500b8dc00f1a804e33003c620078bc00f17405da4803b410114fc0129c802535009a660074b400e95801d25004a4900949000e91801d20a8c23e0094640165b8024b50099660092c400e57801cae80395c0072b400e558024aa80b9540072a400e528024a480494800728c00e50801ca080394084a27c0124c80249700492d1780640229b802531006a5e0094a40129280552328b23e00946401a578024ad0099560072a400e538024a500a9460072850904f80249900492e00925a2ec0c804637008c6200b8b401715804537004a620094b40169580252500aa4651447c0128c802caf00495a00b2ac00e54801ca700494d007298012528054a300494501528800e50a1189f00493200925c0124b402c2d0ba032007cfc00f9f405ebf009d7d8aaaf80175e404eba80bd7200bae31515c00463f008c7d0118dc00f1a404631003c610138b402715805dbc80eb710174fc0129e402539004a710094e00229b802531004a5a0134ac0129280552328923e00946400e5f8024bd0049790092f000e5c801cb880397000b2bc01256804cab00495200729c01253401ca600494a01528c012514054a200394284427c0124c80249700492d1720640229b802531004a5a00b4ac00e92801d2328823e009464016578024ad0059560092a400e53801ca50039460072850844f80249900492e00925a2e00c801e35008c660138bc00f14804537004a620094b401a95801d25003a4650e47c0128c804caf00495a00d2ac01254801ca700394a00728c00e50a1009f00493200925c0124b45b819008a6e0094c401296804d2b003a4a00748c0328f80251900595e0092b4026558024a900394e00729400e51801ca100c93e01b26c0124c80249700492d01d06400f5f401ebd008d76007aea0275b801eb1008c7e0078fa0171b801e36c5246c0078d402719801e32c514640078c400f17801e2e803b4a01d693140d2001da3003b410114fc0129c802535009a660074b400e95801d25004a4900949000e91801d20a8523e0094640165b8024b50099660092c400e57801cad0039560072a400e518024a2c0a14483e27c0124c80249700492d00709401e1205a819005d6a017acc0171b802e31003c5e0098b401315801e29003b590076a2012d3401da4806b45007682032924065208049490092820124e80549b28412e0092442d008802f3d00be76011afc0175e805ebb005d72007adc00f5b404e3f009c7200b8d400f1a402e33003c6100b8ac027154075ac805b510134fc0129c802535005a660094b40129640252c005a560094a20129280552328323e0094640165b8024b50059660092c4016578024ae80595c0092b4012564024ac0059560092ab138550024a90049510092a000e538024a680394c00929402a518024a280a9440072850784f80249900492e00925a2cc0c801e35009c6600b8bc00f14801db7003b620096bc012d68035ab004b5200769c00ed2801da3003b420194720328c4024ad00695600927200e4c5410970049221640440279f804f39003d7a013aec0175b801eb6803d65007ac40231f801e3d009c760078e402719801e32803c5e0078ba03ad2401da0809a7e0094e40129a803533003a5a0074ac00e92802524804a4800748c00e9054091f004a3200b2dc0125b402cb600496a00d2cc012594034b20049620072bc00e56801cab00395200729c00e53401ca600394a00929201252001ca300494589828800e50801ca080394083a27c0124c80249700492d1620640239f804f3d009e76011ce40275e804ebb003d6e007ada0271e804e3b005c6e00b8da01717801e2c805c520078a312514004db480eb610134fc0129c802535004a690094d001a99802530804a5a00d4ac0129280552328023e0094640265b8024b680d96c0092d40125a4024b40069660092ca01a590024b10049610092c0016578024ad0069560092a400e538024a500a9460072850704f80249900492e00925a2c00c8046b7008d620078d402719804e2f003c5d0134dc0129880252d006a5600749400e9193f91f004a320132bc01257406cae00495a00d2ac012554034aa00495200729c00e52801ca300394283627c0124c80249700492d0070942bc0c802eb8003c700138a80129c001cbc00397000b2b802655001ca600b9440076dc00ed8802daf004b5a0096ac012d4801da7003b4a00768c00ed080651c80ca3100927200e4c45701100be7e00bce40275f801eb9003d6d007ad401759801eb2c495640118fc00f1ea2423b003c7200b8dc00f1b401e2f003c5d01d69200ed0404d3f004a720094d401699801d2d003a5600749401292402524003a460074829f88f80251900596e0092da0165b0024b50059660092cb0e0590024b100395e0072ba00e57001cad0039560092ab0cc55001ca900394e00729a00e53001ca500494900929000e518024a2c4714400728400e50401ca041a13e0092640124b80249680384a00f0902b00c804639009c6a0178b4016db804db5009b6600b6c400ed7805dad00bb560076a4022d340453f004a720094d40269980252d00ba560094740128e40251c00ea3600b2dc0125a804cb30049620072bc01256805cab00395200929a0325300249700492d0116d40169780352d006a5600b4a400e9380552500aa460074840225b8024b100495a0132ac01252805ca300892e02f04401e0800463d005b6e0116d4026d9802db1003b5e0116b402ed5801da9008b4d0114fc0129c802535009a660094b402e9580451f004a320094620128c002cb700496a0132cc01258801caf00495a0172ac00e5480449b0049358882680124b802496809c7a00b8c4022df804dbd009b760116e400ed7804dad00bb560076a4016d3404d3f004a720094d401a9980252d00ea5600d47c0128e402519004a310094600165b8024b50069660092c400e578024ad4321560072a401a4f80249e80693c0092740124e40249c00993600926a0364d0024990049310092600124b802496804a700092f00125c002d37005a620094b400e9380552500aa46007484012528074a30049290092420171a8045bf005b7a8826ec016dc801daf005b5a0176ac00ed4802da6809a7e0094e40129a802d33004a5a01d4ac0128e80251c804a3800b46c0128c402cb700496a00b2cc01258801caf00495a8602ac00e54802c9f00493d00b2780124e80249c80493800b26c0124d62009a0049320092620124c00249700492d 18 262143 7 127 11 2047 23 8388607
def cc_32_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xb090a5aca388a04d9ec69c0b8f3483ae820680c57e0b7b8a7b807b4176d27603758269ef5e6e5270476c3c6c3c0138cd34132ae52ac027cc1f23189a0d6d0035 0x2eb7003d6a007acc00f58805e3500bc660078ba00f1640362a803c510076ba00ed2401da0803a3a0092b201254402f3f005e7d017af40175e405ebb005d71017acc03759401e36803c690078ca00f18401e2c803c510076940229f801d3e808a7c0074f402e9d801d3ac742740074e401a9b801d36806a6c0074d400e9a401d3400ba660074cb1f899001d31003a610074c001697801d2d006a560074a400e8f4024b480496100925200e48401f3e003a7800d4e800e9c004d2e47125400b49801a91005533003a650114bc00e96805d2b003a5200b49c00e92803523003a4200747a0124a401c90803e7c00bad800f58003636003c600076e00175b401eb4803d65007ac201b1b401e34803c650078c200ed94024b480496100bcfc0179f405ebf00bd7d017adc0175a405eb1005d618f88fc00f1f63da3e003c790078ea00f1c801e38803c700078ba00f15401da547a27e0074fb1e49f001d3d003a790074f001a9d801d3a806a740074e400e9c401d38008a6e0074da0269b001d354732660074cb1c099001d31005a5e0074ba01697001d2d006a560074aa01a95001d29003a3d0092f20125c402494803921007ade00f5b801eb6808c6f0118da0231ac04633809c650118c602317c0362e808c5b00b8b202315c0362a808c5300b8a200edac01db4803b670076c600ed8401dab803b5500769e00ed2c01da3803b430112de0225ac044b38089630112be02256c024ac8089570112a601254404ca780994b01328e02650c01c9f80393b00726e00e4cc02ebe003d68007ac00371e00363a47246400bcf80375f00363600dc600176f80375b805eb6805c6900b8c202f15806e2a803b590076a200ed2401da0803a3a00bcf800f9e001f3a003e7000d8d801718005e2e00bc500176f800edc001e30005d6e007ad200f58801eb0803d600178dc02f1b63922f005c5901b8a4017146389b7003b690076c400ed8401da6803b4500747403a9f00253800e9640094f003a9d001eb7803d6e007adb1d91bc0363680dc6b00b8d31d519c0363280dc6300b8c202f17e3a22e80dc5b8e68af1c115405e29803b6f0076da00ed7c01dad803b590076a600ed4401da7803b4b00768e00ed0c01d1d00e96f8de2d60125a4074b3c6e1630092c202e57e1e8ad80e9570172a603653dd00a580e94701b28600e4fc01c9d80393700726601b5bc036b7006d6b013ad401b59c036b3006d63011ac401b1bc02e35809c6a00d8ce01b19802e31803c5f0078bc00f17401db7803b6b0076ce00ed8c01daf803b5d00769e00ed2c01da4803b430076820265bc04cb58099670132c601a57c034ad80495900d2ae01a54c024a880594f00d29601a51c02ca180393f00727600e4dc01c99c7d56f01bad71e159c06eb1803c6f0078d600f19c01e31803c5f0078b600f15c01e29803b4a0074df1dc9b801d35803a6a0074cf1b499801d31803a620074be01697801d2d803a5a0074af1b095801d29803a5200747a03a5be1d8b580e9677922c603657dce8ad80e95701b2a600e53c01ca580394700728600e4bc01c9580492900724e00e48c01c90805d6f00bada0135ac026b4806d6700baca01b58c026b0806c5f00d8bc01716c0362b805c530118a401adbc055b6806b6b0076d201ad9c035b2806b630076c2022d7c04dad809b570116a6016d3c05da6806b4b00d68e01ad1402da1806a6b00d4d201a98c06530809a5b0114a601a92c02d2180ba3b01d46602656868011003d6f007ada0135ac026b480ad67007aca02358c026b0809c6f00d8da02b1ac02e34809c6700d8ca02b18c02e30808c5f0138b602715c04629808b5f0116bc00ed6c055ab803b530116a402ad3c01da5809b4a01368e026d1801da180aa6b0154d202a98c0653080ba5b0114a602692c0752180aa3b00746602e56867811009c548d0adc0231b802e31005c590116dc00ed8801dac803b4d007694016d1801da2809b4419c04400f5b4026b4803d65007ac20171a40462f005c520076d2022d7801da9003b4d007694016d1801da2809b440194d203298404cad0cd022009cfc0235f802eb9005d6900baca0231f801e39003c690078ca00f17401e2d005c560078aa027150045bf003b7d0116f800ede804dbb003b758ce6e800edc801db4803b680076cb198d9002daf003b5d00769c00ed363193480ea390074620265e801c1d007838196044027590065a4005a6c00d4c800e9700552a003a4c01949119091001d200078481920600235bc04eb5809d67011ac60231bc05e3580bc670118c602f17c04e2d809c578c68a6022d8804dad00bb4a0094c60129880652f805a5e0134b601a96804d2b806a560194a601694806527803a4e01749602a92805d2380aa4601948600e90a1d0b50c8030009adc0231bc04e35809c670118c60171663522a808b6f0176d602ed9c045b1803b598d26aa02ed3c04da5809b478ca68603a9ac04531c6225901349603a90c05d1d80ea338722d431c08802f3f005e7d011af40175e4046bb005d71011acc02759404636803c690178ca00f18404e2c80bc5101d6d2022d840453f004a7200d4dc0129a402531004a610094c00129680352b004a4a01748ca5c8f8025190089660092cb03c59002caf00495a00d2ac01254801ca700494a01728c00e50a1709f00493200925c0124b463019008e7e00bcfa0179d402f39009d7600baea0175b802eb6805c6d0138ca01717401e2c809c550078a2026d6402da8808a7e0094e40129a802d33004a5a0094b201296002d2b004a5100949402e9194b11f004a3200b2dc0125b402cb600496a00b2cc01259404cb20049620092b4012564024ac0059560092a4012544024a800394e00929402e51801ca142d13e0092640124b8024968c5032 16 65535 6 63 11 2047 23 8388607
def cc_32_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe358eb8c74c21902cc60461637050d7d0bb19a530ba920d4685a085cf02a77033b8099494c40e600518af80d73a6c1a65ab1c34bda2305ce8605e2c23d68c4b431620031 0x36b7805d6b00dace01758c04e37808c6e0158d602f1a80563380ac660138c602318801e29803c520136de026db801db580ab670076c6026d8801dad806b5a00d6ae01ad5801da9806b4f00d69c01ad3405d3500996f0172d602e59c04cb180595f00d2b601a55c02ca980a94f015296012524054a380a94300928200e4fc06c9e80a93b01526e02a4d401c99806d6f00bad601b59c02eb1809c6f01b8d729519c04e31805c5f00d8b601b15c02e29ca436a00b6a40269be51937006a6b9424d402699e50133006a6393e4c403693c01d27006a4b90249403691e4f123006a430074840168f404cb7c4216b01d2ce02658c02caf80695b00d2ae01654c06ca7b4d14b01d28e03650c0349780d92b00925203649c03491804921007adc0175a802eb3003d6200b8ba026da804db3005b5d0076b202ad5401da8805b4e00b684016928024ac804951007cfc00f9f402eb6805d6900baca01758404e3d003c790138ec00f1c404e3300dc6500b8bc01714802dad008a7e00b4fa0229f002d3d009a7600b4eb2489d002d39008a6e00b4da0229b002d35005a6900b4d002699802d32c9c26400b4c401698402d30003a4e00b49402a91801d21005a3d0092d20125840249480492100baf80169e00553a005a700134d924099001d2600aa440114dc0169a804d33005a6200d4ac01695401d27005a4a01548c00e90802d1e8049290092420179f001eb6005d6000b8e0022db001db0003d6d00bad200f59402eb0805c650116da00eda402db2803b610092d201258401f3f003e7d934afc0175f64cabe005d7900baea0175c802eb8805d700138fc0271f404e37003c690138c400f18402e2d005c5600b6b52609f802d3ec9727c00b4f40169e402d3c00aa7600b4ea02a9d002d39005a7100b4e00229b802d3680ba6c00b4d524499802d32c8e26400b4c400e93802d26803a4c00b49402a91802d2280aa440074840168f4024bc80497100925201248402eb7805d6e00bada0171ac02e34805c6700b8c601718402e2b805c550116de022db4045b5808b670176ca022d8c045af808b5d0116b600ed64045ab80ab550116a600ed4402da7805b4b00b68e016d0c044b780896b0112ce02258c044af80895b0092b202255c044a980495100b29e01652c02ca380594301727e02e4ec05c9b80b933007af80175a002eb000db780156e923cd9001f3e00dd7c0138f802adb006db000dd6e013ada01716402e28803b690076c2026d5806daa805b4e00b68401692801f3e005e7800bce800f9c004e3e005c700156d800ed8004dae009b50007ac000f5b802eb4803d6200bac200f58248237005c6900b8c401718404db7009b6d91e6bc00ed6406da9003b5100b694016d1802d2500ea7c0094e003a5900253c00ea7400bade0175b802eb6805c6f00b8da01717c02e2d805c5900b8a60171464a1b780ab6d01b6d600eda6499b380ab6501b6c600ed8404dafc9235d01b6b7244d5e471aa809b5300b69e016d2c02da3805b4300b49403a5be468b580496901d2cf23058c024b080995f8822b603a55c04ca980594f00b29601651c02ca180d93f69627603a4dc06c99805d6f00bad601759c02eb180ac6f0118dc02b1ac05e3500ac670158cc02b18c04631003c5b0078b402adbc01db580bb6a0156ce02ad9801db1805b5f00b6bc00ed6c01da9805b5200b69e016d3802da680b96f0172d602e59c05cb180595f00b2b601655c02ca980a94f015296012524054a380a94300928200e4fc0549d80a9370072660175bc02eb5805d6700bac726d1bc06e35c9646701b8c601717c02e2d805c5700b8a6016d6802d37c9526e00b4d60169a802d33c8b26600b4c601698802d27803a4e00b49601692802d23c8a24600b48600e90802d1e80e96f87e2d603a59de58b180595f00b2b601655c02ca980d94f69029603a51c06ca180592f00b2560124a402c938059230092420179f802f3e80bd7e017afa02f5b802eb480bd6200bac202f1f80563e80ac7c0078f202b1d406e39003c710078e002b1740562a80bb6a0076840369f805d3e80da7c00d4f402a9e40353c006a760174ea01a9d005d3900aa710154e00229b805d3500ba660114c40169780352d006a5600b4a400e8f4024bc80497100925201248405eb780bd6b017ace02f58c05637803c6b0158ce00f18c0562f803c5b0158ae00f14c05db7808b6e0176da02adac05db380bb650156c6022d8805daf80ab5b0136b402ed5c04dab00ab530194be03296c0652b80ca5300749e00e9380652680aa4b01548e02e91401d21803a4201547e0228f401d1d803a3a01746e00e8d80651a803a3401546602e5bc05cb580b9670172c603657c074ad80e95701b2a600e53c054a580a94700728602a4fc05c9d80b9370152660324bc0649580c9270192460235bc046b7008d6d0118de0231ac04633808c630118be01b1740462d805c590118ae01b15404629805c510116de022db401db5808b670156ca00ed6c01dac809b4f007696026d1c01da1808a6a0114b400e960044b780896b0112ce02258c044af80895b0112b4012564024ac0089570112ac02254c024a880994f01329602651c04ca180393f01527602a4dc01c9980885a00f0b001b17c0362d806c5700d8a6026d7c01dad803b5300d69e00ed2c035a3803b430132be02656c04cab80995300d29e01a52c034a380694300727e02a4ec0549b803933017ade02f5ac05eb380bd630158de00f1ac01e3180ac5f0078b602b15c01e2980aa670174cc02a9940552f805a5e0154ba0169700552d806a5a0154ae01a9580552ac852540154a60169480552380aa4601548a02a8f405cb780b96b0172ce02e58c06caf80e95b01d2ae03654c01ca780a94b01528e00e50c0549780a92b00925202a49c05491804921015ade02b5b8056b680bc6f00d8da02f1ac02e3480bc6700d8ca02f18c02e3080bc5f0178b602f15c05e29803b630076c202ad7c055ae80ab570156aa00ed4c055a7803b4b01568e00ed0c05cb780b96b0092d202e59c05cb18049610172be02e56c05cab80b95301b29e03652c06ca380d94300727e02a4ec0549b803933011ade0235ac046b3808d630078d602319c01e31809c5f0078b602715c01e29808b6a0114de0229b804536808a5f00b4bc02296c0352d008a5700d4ac02294c02d29008a4701548c0229140451e80896f0112d602259c044b180995f0132b602655c04ca980394f01529602a51c01ca180892f0112560124a40449380892300924201b5bc02eb5806d6700bac60271bc01e35809c670078c601717c01e2d803c530136d401a9bc04537006a6b00d4d401a99c04d33006a6300d4c401a95c0352b006a5500d48e02a91803522806a3d0132de0265ac04cb380996300b2be01a56c034ab80595300729e02a52c054a380394300d25e01a4ac0249480692700d246012484036b7806d6e00dad60275a8036b3806d6600dac602358803637806c6e00b8d601b19c02e31809c6200d8be01b1780362e809b6f0076d6026d9c01db1803b530076a2016d3c055a6806b4700d68a00ed0c04d3500996f0132d602659c04cb180695f00d2b6012564034ab8069530092a201653c06ca680694b00d28e01a51402ca180393f01527602a4dc01c9980bd6f01bad722159c05eb180ac6f0078d602b19c01e3180ac5f0078b602b15c01e29c8736a00768402e9be4313700aa6b9084d402e99e4193300aa639044c403697c02d2f00aa5b9024b403695e4012b00aa5300b4a400e8f405cb7c3e16b01d2ce02e58c06cafba215b01d2ae03654c01ca780a94b01528e00e50c0549780d92b00925203649c05491804921 17 131071 7 127 11 2047 23 8388607
def cc_32_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe84ff00bed17da39ec02710a3810fada6d307e3cbb1a097928bac3dd406e1135da6ab07cfcba4c651b958296bb2c5a862ba34511822eb4d4865034224b8b2c02d58002d 0x175c001e38009c540196e000e9c002d2e009a5400749802e910045a4003a4c0076c4016d7802dad005b5600b6a400ed3801da5003b460076840124e40249880be7e00bce40275f801eb9003d6d007ad401759801eb2cbf5640118fc00f1ea5f23b003c7200b8dc00f1b401e2f003c5d0136e4016da801dad003b4a0196900169b802d36805a6c00b4d401699a5c132cb626400b4c400e97801d2e803a5c0074b400e95a5912acae2540074a400e93801d26803a4c00749403292406524003a4697a48b2f091001d21003a410074800268f4024a480394100925201248401c2500784801b8e0032dc002d38006a5400bcf52e99d8046bf005d6e00bada0371a402e30805c5d0078b202f15401e28809b7200b6d4032da002dad00cb580196940169a80653480ca6800b4cc01698802d30805a6000b4ac0269540352a00da4e01949403691806521009a3d0092b20125440649680e92901d24a03248402c2d007858013ac8032d2002d36003a5c9624a803292001d20005e72013af40275d804eb7009d6d0178da00f1a404e32803c610138b32e114404db9006b6a0116d001ad6804dac00cb4a00b4dc0169b402d36005a5e00d4b40269640352c005a520194a203294006d2700ca4a96048c03290804d1e8049690092c20324b40749480e92501924201758804e37003c620078ba00f1680362b003c5500d8a800eda804db3006b5e0076ba00ed3801da680383a00bac601758802e35809c6a00d8ce01b19802e31806c5f00d8bc01b17404db7809b6b0136ce026d8c035af80ab5d00d6b600ed64035ab806b5500d6a600ed4402da7806b4b00d69201ad1c02da1cb63410132de0265ac04cb380996300d2be01a56c024ac80695700d2a601254402ca780694b00d28e01650c06c9fb5013b01d26e0364cc06eb800cb700074e002a91001ebd4b457601badc00f5880463f005c6e0078d402719801e31003c5e0078ba02edc8065b5003b5a0196b000ed28065a400da6e0194d403699806531003a5a0194b203296001d2b003a520074a200e94001d2300ba4501548802e8f4024a480394101925a03a4a40749280c92100709401e12004eb200cb4800b4d92c499001d2e00ca4800748000f15002e36003c6800d8c80371800362c005c500156d800ed82589a8003d7200badc0275a804eb3005d620178f402f1d805e374b24620178bc02f17405db900cb6a0156b4022d60055a500bb4801b4dc0329aa5813300ca620074bc00e97401d2e003a4e01549402e92405524003a4201948203290005d1e8049590092a20324b40749480e92501924202f5b802eb1003c6200b8ba01716802e2b00ac5500d8a800eda805db3005b5e0076ba02ad3801da680383a017ade02f5ac05eb380bd630078c600f1880562f805c5e0158b601b1680562b806c560158a601714801db580bb6a0156ce02ad9801db180ab5f0156bc00ed6c055ab803b5395c6a402ad3c055a700ab4d0172de02e5ac05cb380b96301b2bee9456c074ab80d95301529e02a52c024a480a94701528601250401c9f80a93b01526e00e4ce6e2b7cdb56b9b0acf34958e68a37cd046b99a8cf31d18e6222fcc145b9808af2ed14e539b14a435a90e6952e497c02d2f00ca5b9424b52dc95e5a92b00ca5300b4a52cc93c01d2700ca4b9084952bc91e5692300ca4300748529c8f4074b7c4516b01d2cef3458c074afba315b01d2aede454c074a7b4e14b01d28ec9050c0649780e92b00925203a49c06491804921011adc01758804637003c620078ba00f16802e2b003c550138a800eda802daf005b5a00b6ac016d4801da7003b4a00768c00ed0804d350049390092620239f802f39008d7e007ae400f5b401eb5005d66007aca0275900463f003c7a0138ec00f1c802e37003c6d0078bc00f17404dbd005a6e00b4d401699802d31003a5e0074b400e95801d29003a4e00749a00e93001d25008a4901149000e91804d22cab24400748400e90401d20009a3d00929200e5040249480492100709401e12002eb5805d6a00d8de01b1b802e35805c630118c401b17c0362f006c5d0116de026dac04db3808b6300d6be02ad74035ad803b5900d6ae01ad54035a9803b5100b69e02ed34035a5806b4700d68a016d0c04d3500896f0132d602659c044b180695f00d2b6012564034ab8069530092a201653c074a680694b00d28e01a51402ca180d93f01727602e4dc06c99808d6f013ad602759c046b1803c6b0078d402b17c02e2f009c5b00d8b402715c0362b00ac5300b8a4022dbc045b7003b6b0076c6022d88055af803b5b0136b4026d5c04dab003b5301169e022d38045a680ba6a0112de02e5ac05cb380896301b2be02656c04cab80d95301529e02a52c024a480a94701528601250401c9f80e93d01527602a4dc0549a803933011ade0235ac046b3808d630118de0231ac04633808c630138be02716c04e2b809c530136be026d6c04dab809b5301769e02ed2c05da380bb430114be02296c0452d008a570134ac02294c04527808a4b01149402291c05d23008a430112de0225ac044b38089630132be02656c04cab80995301729e02e52c05ca380b94301927e0324ec0649b80c93301125e0224ac04493808923011ade0275ac04eb3808d630118de02f1ac05e33808c630178be02716c04e2bcaa45394e6d402697c02d2f008a5b93e4b402695e5492b008a5300b4a402e93c01d27008a4b90449402e91e54123008a4300748529c8f4044b7c4316b01d2ce02258c074af80995b0132aeddc54c074a780b94b01728ec8850c0449780e92b00925203a49c04491804921007cfc00f9f404ebf006d7d00daf80175e4036ba80dd7200bae20175c004e3f009c7d0138dc00f1a404e31003c6100d8b401b15804db5005b5201b4fc0269f406d3e009a7a00d4f201a9e00553b009a750154e80269c803538806a700114dc0269a804d33008a6200749c02692805523003a4200b47a0125e4024b880492900924201b5bc02eb5806d6700bac60271bc04e35809c670138c601717c0362d806c5700b8a6026dbc045b7009b6d00d6d6026d9c04db2806b630116c4026d3c035a5809b4a01368e02ed18035a1805a5f00b4bc0329740352d806a570134aa01694c02d2900ca4f01949603291c06521806a3f01147a0168ec02d1d009a3700b46c0328d402d1a006a330132de0265ac04cb380996300b2be01a56c034ab80595301b29e03a52c074a380d94300d27e0264ec04c9b80693301925e0324ac0649380c92300dade01b5b8036b6806c6f00d8da0171ac03633806c6500b8b6017164045b7808b6b0116ce022d8c045af808b5d0116b600ed64045ab80ab550116a600ed4402da7806b4b00d68e016d0c04535008a5a00b4b00225bc044b58089670112c602257c044ad80895a0092b2012560044ab8089560112a601254402ca780694b00d28e01650c05c9f80b93b01726e02e4cc0442d00785800d8be01716c02e29809b5f0136b6026d5c04da9805b4f00d69601ad1c02da180995f0132b602655c04ca980594f00d29601a51c02ca180a93f01527602a4dc05499806d6f00bad601758c04e37809c6b0138ce02718c02e2f806c5b00d8ae01714c03533809a6600d4ca01a95c0352b006a5500d49e00e93803526803a4c00d49601a9280352380aa4600d48b28891003521803a4200d47a0265bc04cb58099670132c601657c034ad80695700b2a603653c074a580e94701b28601a4bc0349580492900d24e01a48c02490806d6f00dadc01b5b402e31805c6100d8be01b1740362b806c5500b8a6026dbc04db6809b6b0076d2026d9c055b2809b630076c2026d7c04dad809b570136a6016d3c035a5806b4700b6860265bc04cb58049690132ce02658c024b080995f0132b602655c04ca980594f00d29601a51c02ca180d93f01b2760364dc06c99805d6b00dace01758c04637808c6b0118ce02318c02e2f806c5b00d8ae01714c045b5006a6f0114dc01a9b40352b806a5600d4aa01a93c01d27006a4b00d49401a91c05523006a4300748401a8f4044b780896b0112ce02258c02caf80695b00d2ae01654c05ca780b94b01728e02e50c0349780692b00925201a49c03491804921 17 131071 7 127 11 2047 23 8388607
def cc_32_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9985c70ec1454ca8a306ce8624a551e8d8a89c500a191f058e7757376899350c30d5b8c288a9371a921348812263d051c6bae354118a4093644882204809ec81c66001c 0x2eb7805d6b00bace01758c01e37803c6b0078ce00f18c01e2f803c5b0078ae032da802da9003b420194de0229b80653580ca6a0194ce03699806531808a6200b4a601694801d21803a4200747a03a5bc074b580e96701d2c601657c02cad80595700b2a600e53c01ca58039470072860324f40649780c92b00925203249c0649180492101904401e08002eb7d0c56e00bad601759c02eb1805d620078df40d1b801e35803c670078c600f18801e2f803c5d0078b600f16801e2b805c560078ab3fd15001db7cfe36e0076d600eda801db3cdf3660076c600ed8801daf805b5e0076ba00ed3c01da7003b4d9764d72a898c02d2d805a5300749600e90c01d1dcde23900746600e8c6328b7c4616b7d82cef3c58c02caf80595b00b2ae01654c01ca780394b00728e00e50c01c9f80393b00927200e4dc01c9980393157825e7c048c01c1d0078381a20440179f802f3e808d7a00baf20235d802eb8808d66013aca0231b401e3480bc650078c202716405e28808b7200d6c4022d80035ad00bb4a0114cc03699406d32005a5e00d4b401694801d2700ba4a01748c00e9080451e8049690092c20124a402490808e7e00bcfa0179d402f39009d7600baea0175b802eb680dc790138e20171b404e32805c5d0078b202715401e28808b7200b6d4016d6804dac00bb4a00b4dc0169b402d36005a6a00b4cc02699404d32005a5a0134b201a96001d2700ba4a01748c00e9080451e8049590092a20124a40249080ab620116a401ad280553700ba6a0174cc01698802d27006a4600b4840228f402494804921011adc0175a4046b1005d610078ba00f154045b1006b5a00769401697806d2e805a5c00d4ac0269540352a005a5200749c00e92801d23003a4201147a0124a40249080384a00bcfc0179f4046bf008d7d011adc0175a4046b1005d610138fc02f1f66d23e003c790138ea0271c801e38cd94700178ba02715404db900cb700116c401ad6805da5005a7200b4e20169c002d2f4ba25d00b4b801a95804d2a806a5400b4a400e93805d2500ba460074840228f4024bc804971009252012484045b1005b5a00769401696802d2b005a5200749c00e92801d23003a4201147a0124a402490805d6a011acc02f1a404630809c5900b8a2022d8802dad00ab4a00b4b401695802d2900ba4e01549402a91801d21008a3d009252012484035ac008a3c00bad402359802e2d009b5900b6a202ad3401da480ab4500768202298802d2d008a4a017474012524024a0808b6200b6b402ed2802d2d005a5600b4a400e93805d2500ba460074840228f4024948049250092420179f402f3d008e7600bcea0235f802ebe805d6e00bada02f1e404638809c6900b8c201717402e2d003c599ae8b001715805e2acd64540078a2022dc802db5005b5a0196b002ed2802d35005a6600b4c401695a6a92acd425400749c02e92805d23003a4201147a016568024accd315800b2ac03a550024a880492900924201616803c2c003e7e007cfa0235b402eb4809d6500bac20231e801e3c808c760078e202319805e32809c5e0138a4022dc8045b1008b600136b402ad280453300da6501b4c801697804d2d009a5600b4a400e93805525003a4201147a0125a4024b08049290092420379e405f38808d7e007afa00f5d401eb9003d6a013acc02f1d801e3a805c6e0078d402719801e31003c5e0078ba022dc804db5003b5a00769402ed2002d37009a6a0134cc01698801d2f003a5d0074b800e96801d2b00ba550174a800e92805d2480aa4801147a01252401ca0804929009242022d88035a900ab4a00d4bc02696804d2b003a5200749c02a91801d21008a3d00925201248404637003c690118c400f18402e2d005c560116c4016d68055a5005a5e00b4b401695801d29003a4e01b49a00e9300552300ba4501548800e9080451e80492900924201616801f3f003e7d017afc0275f667abe005d79013aea02f5c802eb8cce5700118fc0231f404637003c690118c400f18404e2d009c560176e4032dc0045b1009b5a01569400e9c801d38803a7000b4bc02696804d2b005a5200749d2d093401d2600aa4601748a02a91001d21008a3d0092f20125c4024948049210116c4016d6801da5005a5e00b4b401695802d29003a4a00748c00e9080451e8049290092420275a4046b0803c6a0118cc02717801e29008b6200d6b400ed2804d2f006a5a00d4ac01694801d25003a460074840228f4024948049210116900228f001e35008c660138bc00f14802daf006b5a00d6ac016d4801da5008a620134b400e9280451d004939009262022d8804dad003b4a00b4bc02696804d2b005a5200749400e91801d21008a3d00925201249402490809e79011ce200f5f401ebd008d76007aea0275b801eb1008c7e0078fa0171b801e36ccc46c0078d402719801e32ccb4640078c400f17801e2e808b720136d400ed6801da500cb4800b4dc0269a804d33005a620074b400e95801d29003a4699448b3249100451e80394a00929332052001ca300e9440072820124a40249080384a00f090022d6002d2e005d6a017acc01718801e2f005c5a00b8ac00f14801dac803b5100d69a00ed24035a2803b41015474012524024a0805e7a017cec0235f802ebd00bd7600bae400f5b801eb6809c7e0138e40171a801e34805c660078c201715804e2a809b7200b6d4016d68065ac00ab4a00b4dc0169a802d33005a6200b4bc01697402d2e005a5a0194b203296002d2b4c625598a4a801694802d28805a5000749c03693401d2600aa4a01548c02e91405522003a4201347a012564024a8804929009242022d2001d26003c6a0138cc01717801e29003b6200b6bc01ad68035ab005b5200769c00ed2801da3003b4200d4b40124e402498809e7e013ce400f5e804ebb005d6e007ada00f59401eb1008c7e0078f40271d801e39009c660078ca00f17801e2e809b7200d6d400ed6801da500cb4800b4dc0369b402d36006a6a00d4cc02699403532005a620074bc00e96801d2b003a5200749c00e93401d26003a4a01949203292001d234c324598448800e90801d20803a4001347a01252401ca08049290092420239f804f3d009e7901bcf00279d804739009e7101bce00275e804ebb003d6e007ada0271e804e3b005c6e00b8da01717801e2c805c520078a32fd14004db9006b6a0136d001ad68055a5009a6e01b4da0369b003535009a6900d4d001a99804d32806a640134c403298406530005a5e00d4b401a95802d29003a4e01549402a91801d21009a3d0092d201258402494804921011adc0275a4046b1009d6101bac000f1a804e33009c5e0078ba026d88035ad003b4a0134bc03697406d2e006a5a00d4ac0269540352a009a5200749c00e92801d23003a4201347a0124a40249080384a 17 131071 7 127 11 2047 23 8388607
def cc_32_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xf887cc4b4c9d42ba40936266414a0594012606382c7008a09120624044017e14fa05f403d82750cea01d00b8046418c20d7422e805d00b40d4840052 0xf5bc01eb7003d6d00b8de0171ac02e34805c6700b8c601718402e2f805c5d00b8b601716402e2b805c5500b8a601714401db7803b6b0076d200ed9c01db1803b610076be00ed7401dad803b590076ae00ed5401da9803b5100769e00ed2c01da3808a6b0114c602296c0652c808a530114a201692c02d21803a3b0074660225bc044b680896b0112cefd0594044b180895f0112b6012564044ab8089530092a201653c02ca580594700b28600e4fc01c9d803937007266afc4bcfb0918eb0220078bc00f174035af006b5d00d69c00ed2401da1003b4101b4b20369467b0aecf31599d62ab39454404ca6bf214501b074036088035a7803b4b00768602692c0452180da3b01b46602253c04ca58099470112860364fc06c9d80d93701b2660364bc06c9180d83a01b04400f17c01e2f003c5d00d6be022d7804dad809b5900d6ae026d4e7e9a9009b519f86a001ad3c045a7009b4b01369201ad1c04da1808b420136833e896e7c129809a4b01348601a8ec04d19cf515f9e42b73a855e720a980994f01329a02652c04ca3bf11450132860264fc0349d806937013266af84bcfa8918ea02201b8c003695006d26006a4400bae000f1c27d22a00cb7001b4c801697004d2a003a4c01748803718074818005d700078e13e1150065bc0e80309ec6c00139f002e38003b709ea6893c45e279a304f015401b29801a512710b24f034400bae000f1c27922a4f127c0094e13bc59002cae00995400729802e5127622a4e925000f0a13b11b0035b600db609d66a13a098003c304e935000b8c000ed82741a24e3160009cf93b55f004e3e005c7000b8c002edf001db8003b609d468939c9c2708b00078707e04a800e55003c0c4e54607de4a800e55003c0c4e32609c42d801e18002eb8003c709c88a80129e27093a3ee2640072c801e06001eb7803d6e007ada0171bc05e37005c6d00b8d60171a402e33805c6500b8c601718802e30805c6000b8be02f17802e2d805c5900b8ae01714c02e29005c510076de026db801db6803b6b0076d200ed9c01db2803b630076c400ed8401db0003b5f0136bc00ed6c01dac803b570076a600ed4801da8803b4f00769a00ed2c01da5003b4700b68c00ed167d9a24f926b0194d33dc98c06530cbe25b0134a601692c02d21803a3b0074673d05be770b58049699cc2cf38058c024b080995f8ce2bb12056df98abbed1550132a601653c02ca580594700b28600e4fc01c9d803937007266af44bcf98918e7022 15 32767 7 127 11 2047 23 8388607
def cc_32_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xca2d60696c975444198d2c52e9e882f0086d162e7057104b7035b802d8096c00b4045941a8095057681824001a0000fe047f003e821ee0cd24a4bbb1d51088c4253e0025 0x36b7806d6d00bad60235a8036b3808d6600daca01758c03637806c6e00d8da01717c02e2f008c5d0078b600f1680362b803c560118aa00f15002e29805c520116de022db401db5808b6a0116ce022d98055b2803b6300b6be016d7801dad803b590076a6016d4801da8d0135000b69e016d3401da5808b4a007692022d1c045a3005b4500b68800ed0c01da0808a6b01b4d202298c04530806a5b00b4a602292c0452500ca49a3e49002291804521808a4101547600e8cc044b780896b0112ce02258c02caf80695b00d2ae01654c044a780894b011294012524024a400894701128c02250c024a080393f01527602a4dc01c9980d92f01b24602212803c2400d82200d8be00f16c04e2b809c530136be00ed6c04dad009b570136ac00ed4c02da7803b4b00b694016d1c02da3003b430134b602694c04d25809a4301547600e8cc04caf80995b0132ae02654c04ca780994b01328e02650c01c9f80a93b01526e00e4cc06c9780d92301b04401b5bc046b7009d6b00dace02758c046b1005c6700d8cc01719402e2f809c5e00b8bb47517004db7803b6b0136d4026d9c04db3003b6300b6be016d7802dae805b4f00b69c00ed2c01da4805b47007686016d0801da0803b400134d602698c0352d809a5300b49601690c0551d803a330132de0265ac04cb38099630132be01a56c034ab80995300b29e01652c02ca380594300727e02a4ec0549b80393301b25e03648c06c11005d6f00badc0175b403637806c6e0078d600f1a403633806c6300d8c400f18401e30006c5f00d8bc01b16c0362c806c5700d8a602314803628806b6f00d6dc00edac01db4806b670076c601ad8801db0803b600136be00ed6c04dad009b570136ac00ed4c02da7805b4e00b69a01a9ac03531809a5b0134a601a92c0352180aa3b00746601a5bc034b580696700d2c602657c04cad8099570132a601a53c034a580694700d28600e4fc0549d80a937007266b204bd018918f602200d8be01716c04e2b809c5300d6be016d6c04dad006b570136ac016d4c01da7803b4b00769400ed1c01da3003b430134b602694c05d2580ba4300d4760168cc04caf80995b0132ae02654c05ca780b94b01728e02e50c02c9f80693b00d26e0164cc06c9780d92301b04401b5bc046b7009d6b00dace02758c046b1006c6f00b8d60271a803633809c6600b8c600f17c01e2f003c5d0076ce026d9801db2803b5f0136bc00ed768d1ae003b4f00b69c00ed2c01da4803b4700768600ed0801da0803b400134d602698c0352d809a5300d49601690c01d1d803a330132de0265ac04cb38099630132be01a56c034ab80995300b29e01a52c034a380594300727e00e4ec01c9b80393301b25e03648c06c11003d6f007adc00f5b403637808c6e00b8d60171a403633809c630158c401718402e30006c5f0118bc02716c04e2c806c570138a602314804e28806b6f0136dc016dac02db4806b6700b6c602ad8802db0805b6000d6be016d6c04dad006b570136ac016d4c01da7803b4e00769a02a9ac05531809a5b0134a601a92c04d21806a3b00b46602a5bc054b580a9670152c602657c04cad8099570132a602653c034a58069470132860164fc0349d80693700b266b1c4bd010918f5022019adc0275b40363680ab6d00d49402a8e8024b480496100dade0175ac036b3805d630138de00f1ac05633803c6300b8be00f16c01e29806b5a0156940269bc0453700ca6b0194d403299e8b933009a630114c400e96c01d2d005a4b00b49401a8f404cb780e96b01d2ce02658c02caf80695b00d2ae01654c01ca780a94b01528e00e50c0649780c92b00925203249c0649180492100dadf4915b804eb5d2356a00dacf48159804eb1d1e56200d8de0171ae8e235006c67a368cc01718c01e2f803c5e0078ba026dbc01db5d1936a0156cf460d9801db1805b5f00b6bc016d7402da7805b4e00769600ed2401da1805b420076833fcd0260135809a6300d4b720496406d29d1625100d49601690c0551d803a330132df1285adfd0b380996301b2be01a56c024ac80695701b2a601254402ca780694b00d28e01650c01c9f80a93b01526e00e4cd63097a011231e804400e93005d22008a6c0074c83cc0c001ca600b9440176b800ed42881280078500112d800e59003c0c005c5f0078b600f15c01e29803b5f0116bc00ed6c01dab803b530076a400ed3c035a7003b4b00768e00ed0c01da100ba5b0114a745092e89921803a3b00746602257c05cad80b9570112a744853e888a5d0f147a1c28600e4fc01c9d803937007266b144bd000918f202200bade0175b802eb6803c6f0118dc00f1ac01e33803c630078c400f17c0362f003c5da048b800f16c01e2b803c550078a600f14801db7803b6b0076d400ed9c05db3003b630076ae02ed5801daad0d35400769e00ed3801da680ba6b0114c602e96c03529803a4b00748600e8ec01d1980896f0172d602e59c044b180695f0172b602e55c034a980394f00729600e51c01ca180393f00727600e4dc01c99ac412f3fc24600e0e878811005a4c0134880229b001d320f003000b29802651004dae005b50a0e4a001e140044b600396400f03000f17c01e2d803c570078a6016d7c045af005b5b00b6ae016d4c02da9005b4f01169c016d2c02da3805b4300b68402696c04529d0b24ba144860168ec02d1980895f0132b602655c044a9d0914fa1029741851e828a180593f00b2760164dc02c99ac312f3fa2463bc08801eb7803d6e007ada0171bc04637005c6b00b8ce01718c02e31005c5f0118bc0171768122e005c5b00b8ae01715402e29805c520076de00edac01db5003b670136cc00ed8c01dab809b560076ab410d5001da7805b4e00769a0269ac04531809a5b0114a601692c02d21803a3b0074660225bc04cb58099670112c602257c04cad8099570112a601653c02ca580594700b28600e4fc01c9d803937007266b084bcfd89180383a1dc04401b17c0462f006c5d0076be00ed6c01dad003b570116ac00ed4c01da3806b4600768a02296c04529806a4b00d48600e8ec01d1980895f0112b602255c044a980694f00d29601a51c034a180393f00727600e4dc01c99ac112f3f224600e0e876811006c5f00d8bc01b17401daf803b5d0076b600ed6801dab808b560076aa00ed4c01da7803b4d00769600ed2801da3808b4600768b3f0d1001da1808a5b01b4b202294c04528808a4b01149402291804521803a3b00746602257c044ad8089570112a602253c044a580894a01128e022518044a180393f00727600e4dc01c9980d92f01b24602212801c1d00d82200d8be01b16c0362b806c530136be026d6c04dad009b570136ac026d4c04d2d809a5300d49601a90c06d1d80da330132be02656c04cab80995300d29e01a52c034a380694301b27e0364ec06c9b80d93301b25e03648c06c11006c5fa048bc02716c0362b809c53a028a400ed7c01dad803b5a0076af3ecd5801da9803b4fa0069c00ed365f92d809a5300d49603690c01d1d803a330132bf12456dfb8ab80995301b29e01a52c034a380d94300727e00e4ec01c9b80393358025e7e048c01c1d0ec022 17 131071 7 127 11 2047 23 8388607
def cc_32_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x9032220c083e89f03f762bdb8c06630187a25a0fd5d95566214d19532054b0352c014b00528094a005280149024b0e9084839120c63c2babc8ec01c2f04f430fa842e2104ed40027 0x5d6f00badc0175b402e37805c6d0078d600f1a402e33805c6500b8c600f18402e2f805c5b00b8b201715c02e29805c510156de02edb8055b6d2136c0076d600eda404db3806b650076c6026d8801db0809b5f0136bc02ad7401dad80ab570156aa00ed4c04da9003b4b00b694016d1c02da3003b430174d60329a405d3180ba610174b602694c02d25805a4301547600e8cc05cb780b96b0092d202e59c05cb18049610132be02e56c05cab80995300b29e01652c02ca380594300727e02a4ec0549b8039335a825e86848c83811003d6f007adc00f5b402e37805c6b00b8d401719c04e33005c6300b8be01717402e2d805c5a00b8ae02715802e2a805c5300b6de016db402db5805b6a00b6ce026d9802db2805b6300b6be016d7402dad805b5a00b6ae026d5802daad2135400b6a600ed3c01da7003b4d0134d602298c04d2d808a5300b49601690c02d1d805a330112de0265ac04cb38089630112be02656c04cab80895300b29e01652c02ca380594300b27e0164ec02c9b8059335a625e86048c83011006c5f00b8b601715c02e29805b5f00b6b6016d6802dab809b5600b6a600ed3c01da7003b4d0134b602294c03525806a4300b4760168cc044af80995b0132ae02254c034a780694b00d28e01a50c02c9f80593b00b26e0164cc06c9780d92301b0440175bc02eb5805d6a00bace02759802eb1805c6f00b8d60171a802e33809c6600b8c600f17c01e2f003c5d0076de026db801db6803b5f0076ba00ed6c01dad003b5700b6ac00ed569e1aa003b5300768e016d1801da2d1a3440134d602298c02d2d805a5300b49601690c01d1d803a3a00746c00e8cc044b780996b0132ce02258c02caf80595b00b2ae01654c02ca780594b00b28e01650c01c9f80393b00727400e4dc01c9b00393301b25e03648c01c1d00d82200bade0175ac02eb3805d630158de00f1ac05633803c630078b601715c01e2980cb6a00b6a402ad2805d37808a6e0194d60329a80653380da660174c602298801d29803a5201549601a92802d1e80b96f01d2d603a59c05cb180595f00b2b601655c02ca980394f01529602a51c01ca180c93101925e0324ac0249480c92701924601248482818005d6f00bad60175a802eb3d4056600bac60171be9fa37005c6b00b8d401719e9f233005c6300b8c400f17c01e2f003c5d0156df4f4db801db580ab670076c74ecd8801dad805b5a0076b2016d5c02dab003b530076a2016d1c02da35273459884d602e98c02d2d805a5300b4974e892402d21805a4101547600e8cc05cb7c4d16b7fa2ce02e58c02caf80595b00b2ae01654c02ca780594b00929201651c02ca180494100727e02a4ec0549b8039335a425e85048c82011005d6f00badc0175b401e37803c6b0078d400f19c04e33003c630078be00f17401e2d803c5a0078ae01b15801e2a803c530076de00edb401db5803b6a0076ce026d9801db2803b630076be00ed7401dad803b5a0076ae01ad5801daad223540076a600ed3c01da7003b4d0134d602298c0352d806a5300749600e90c01d1d803a330112de0265ac04cb380896300d2be01a56c034ab80695300729e00e52c01ca380394300727e00e4ec01c9b8039335a225e84848c81811006c5f0078b600f15c01e29803b5f0076b600ed6801dab809b560076a600ed3c02da7003b4d0134b602294c0552580aa4300747600e8cc044af80995b0132ae02254c054a780a94b01528e02a50c01c9f80393b00726e00e4cc06c9780d92301b0440175bc036b7005d6d0078de00f1ac01e35003c670138cc00f18c01e2f803c5d0078b600f16801e2b805c560078ab4dd15001e29803b6f0076d600eda801db3809b660076c600ed5c02dab003b55a3a6a800ed3c01da7003b4d0134d602298c02d2d805a5a00b4ac01694c01d25803a4300747600e8cc044b780996b0132ce02258c02caf80595b00b2b401655c02cab00595300729e00e52c01ca380394300727e00e4ec01c9b80393301b25e03648c02c2d00d822007adc00f5b403637005c6d00d8bc00f148055b7003b6da686d8022d7801da9005b4600768a02a9a406d30d3016d0152d202a596968b080584a01b04400f17801e29006b5e0076a401ad3802da680583a01b04400f5b801eb6803c5e0078a4026db8035b6809b6c00b6d201ad94055b1005b61a686c0026d7804da9009b4e00d69a01ad14055a100aa69a644c34bc5b4054b480a965a582c24080888081800dd70a648f84000c29823852f37ca5aae14b11f001eb7803d6e007ada01b1bc04e37005c6b00b8d201b19c02e31d3546200b8c20171800362f809c5e00b8b601b15c02e29809c520076df4ccdb801db6d0436c0076be022d7801dad803b570076a600ed4801da3809b4600768a02a9ae98931809a5b0134a601a92c02d21803a3b0074674b85bc054b580a967a562c602657c04cad8099570132a601653c034a580694700b28600e4fc01c9d803937007266b404bd088918ff022007ade00f5b801eb6806c6f00d8da0171ac03633806c6500b8c601b17c0362e805c5b00b8b201b15c0362a805c5300b8a200edbc01db5803b6a0076d200ed9c045b3003b630076c200ed7c01dae803b5b0076b400ed6401dac003b570116ac00ed5401da9803b5100769e016d3801da3803b430076840229ac04531808a5b0194b202294c04528806a4b00b48600e8ec01d1980896f0112d602259c044b180895f0112b6012564044ab8089530092a201653c034a580694700b28600e4fc01c9d803937007266b3c4bd078918fe022007ade00f5b801eb6806c6f0138dc01b1b691236005c6b00b8d201b19c03632805c630138c40171840362f809c5e00d8ba01716c0362b806c5500b8a602714801db7803b6d0076d600eda401db3803b650076c600ed8401daf803b5b0076b200ed5c01da9803b5100769e00ed3401da3803b450076860269ac06534809a630134c202696c04d29806a4b00b48600e8ec01d1980996f0132d60125a404cb38099630092c202657c04cad8099570132a601653c034a580694700b28600e4fc01c9d803937007266b384bd070918fd02200dade01b5b8036b5809d6a00dace01b598036b1808d6200b8de0171ac02e35005c6700d8cc01718c01db7803b6b0076d400ed9c04db3003b630076be016d7801dae803b4f00b69c00ed0c01da1003b410076800269ac04d31806a5b00d4b201a94c06528805a4b00b48600e8ec01d1980996f0132d602659c04cb180695f00d2b6012564034ab8069530092a201653c02ca580594700b28600e4fc01c9d8039370072660364bc06c9180d82200dade0175ac036b3805d630078de00f1ac01e33803c630078be00f15c01e2980cb6a00d6b400ed0804d37808a6e0194d60329a80653380da660134c60229880352d806a5a00748600e90801d1e80996f01d2d603a59c04cb180595f00d2b601a55c02ca980394f00729600e51c01ca180c93101925e0324ac0249480c9270192460124847e018006d6fa70adc0175ac036b3805d63a6cac400f1bc01e35803c6a0078cf4a919801e31803c5f00b8bc00f17401e2b803c550078a600f14801db7d2936e0076d600eda801db3d283660076c600ed8801dabd273560076aa00ed3c01da7003b4d9824d602698c0352d805a5300749600e90c01d1dd2623900746600e8c404cb7c4b16b7f62ce02658c02caf80695b00d2ae01654c01ca780394b00728e00e50c01c9f80393b00927200e4dc01c9980393159a25e82848c7d811006d6f011adc01b5b403637805c6b0118d401b19c03633005c6300d8ae01b1580362a808b6f0076d6022da8045b3808b660076c601ad5c035ab00ab5500b69e016d3801da5803b49007686016d0801da0d023400114d602298c0352d80ca5900d4a601a94403525805a4301547600e8cc044b780896b0112ce02258c034af80695b0092b201a55c034a980495100b29e01a52c034a380594300727e02a4ec0549b80393359825e82048c7d011006d6f00dada0175ac036b3806d6500bac601b19c03633006c6500b8be01717801e2d803c5a00d8ae00f15802e29805c520136de026db401db5809b670156ca00ed8c02daf803b5b0076a6016d3c02da6803b4b007692026d1c02da2803b430076820269ac06d34809a630134c201a96c02d29809a4b01349202690c0652080aa3b0074660265bc04cb58099670132c601657c034ad80695700b2a602653c04ca580494901328e02650c024a080393f01527602a4dc01c9980d92f01b24603608802e2f803c5b00d8ae01b14c04daf803b5b0136ae00ed4c035a7803b4b00d68e00ed0c04d2d809a5300d49601a90c0551d803a330132be02656c04cab80995300d29e01a52c034a380694300727e02a4ec0549b80393359625e81c48c7c811005c5f0078b602715c04e29806b5f0076b601ad5c02da9806b4f00b69601ad1c02da180aa5b0154a602692c04d21806a3b00b46602a57c054ad80a9570152a602653c04ca58099470132860164fc0349d80693700b266b284bd030918f802200dade01b5b804eb6806c6f00d8dc01b1b691236006c5f00b8b601b15c02e29806b6f00d6dc02adb6909b6009b5f0076b6026d5c01da9805b4f00769600ed0c03535806a6900d4c603298404d2d809a5300d49601690c0551d803a3300d2de01a5ac024b480696700d2c601258404caf80995b0132ae02654c02ca780694b00d28e01650c01c9f80a93b01526e00e4cd64897a041231ee04401b17c02e2d806c5700b8a6022d7c01dad808b570076a6016d3c01da5803b430114be02296c03529805a4f00d49601a91c02d21803a3f01547602a8dc01d1980895f0112b602255c044a980594f00d29601a51c02ca180393f01527602a4dc01c9980c92f01925603249c0649180c822 18 262143 7 127 11 2047 23 8388607
def cc_32_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xf08078403bf07c8aed3e1648af034361c0a29ccd48216a8f8a57352330d5636a9ea6475021648c096539927c41145489024303218010c008404420021001040848740048 0x2af2be55d5700196e000f9f801f3e80ad7eaccafb5915f0056bc80ad75015ae558d5c6b02b800ac7e0158fa02b1b801e3480bc620078c34ad1680562b00ab79abe6e20129e80253c804a780154ec02a9d00253500ba6600949402a9196f91f004a320072d400e598024b100595e0092b4026558024a900494a01528c00e50aae09f00493200925c0124b490019003d6f007adc00f5b6cca37d9246eb228db62d1b005635805c690158cf481196c5231d7f46200b8c35f918005e2fd7d45baf68ae02f14c055b7d7936eaac6da02ad7ebc9af003b5b0076b200ed4eab9a9003b5101569e00ed2e951a500ab47a3068c00ed0c05535c84269ae84c75c89866692d80ba5394a49725890c0551d803a33ace2de02a5ac024b480a967ab62c601258405cafc5315b8082ae02e54dd80a7ba714b71628edec50c01c9f80a93b01526e00e4cd6f097a2812323e04401717c01e2d803c570078a600ed7c045af003b5d00769e00ed3401da5803b4a00768e016d1801da2cfc34400768602296c04529805a4b00b48600e8ec01d1d003a3600746602257c044ad8089570112a601653c02ca580594700b28600e4fc01c9d80393a00726e00e4d801c9980d92f01b24601612801c1d00d8220078be00f14c04daf809b5e0136b6026d5c04da980bb5201169e022d2c045a3808b430174b602e94c04525808a430134760268cc05caf80b95b0172ae02e54c044a780894b01128e02250c04c9f80993b01326e0264cd6e897a2712323c04400f5bc01eb7003d6d0138de0271b804e35805c690138ce02718c05e31005c61ab28c002317c0462d808c570118a600edbc05db7003b6dab06d800ed7c045af003b5d00769e00ed3401da5803b4a00768e026d1801da2d5334400768602a9ac05d31808a5b0114a602692c04d21803a3b00747400e8d801d1980b96f0152d602a59c05cb180895f0112b602255c044a980994f01329602651c04ca180393f00727600e4e801c9b803936007266b704bd1309180383a23a0440231bc04635808c670118c602317c0362e808c5b00b8b202315c0362a808c5300b8a200edac01db5003b690076ce022d9801dab808b560076aa00ed3c04da7003b4b00768e00ed0c01da1008a6b0114c602296c0652c808a530114a202692c04d21803a3b0074660225bc044b58089670112c602257c044ad8049590112ae02254c024a880994f01329602651c04ca180393f00727600e4dc01c99adb12f44824647008802e2f805c5b00b8ae01714c01daf803b5b0076ae00ed3c01da5803b4700768733096c04529805a4b00b48600e8ec01d1980895f8a42b700455c044a980594f00b29601651c02ca180393f00727600e4dc01c99ada12f44624646c088036b7806d6e00bad60175a8036b3805d6600dac602358803637806c6e00b8d60271a803633806c6600b8c602318801e2f803c5e0078ba00edbc01db5803b6a0076ce026d9801daf805b5e0076ba00ed6c01dac803b570076aa00ed4c01da9003b510076a000ed3c02da7003b4da7869800ed2c01da4803b4700768a00ed0c01da1003b410076800269ac04531806a5b00d4b201a94c06528806a4b00d49201690c06d20803a3b0074660225bc04cb58099670112c601a57c034ad80495900d2ae01a54c024a880594f01b29a01a52c034a480694700d28a01650c06ca080393f00727600e4dc01c9980d92f01b24603608801e2f803c5e0078ba01ad7c04daf009b5b00b6b201ad5c04da980bb520136a33f0d40035a7808b4b00d68e022d0c0552d80ba5301149602290c0351d809a330172be02a56c054ab80b95301129e02252c044a380894301327e01a4ec0349b8099335b225e88848c8d011006c5f0138b601b15c04629803b5f0076b600ed6801dabd5335600769f4f0d3801da5803b4700768600ed0a6592d808a5300d49603690c01d1d803a330112bf14456e000ab80895301b29e01a52c034a380d94300727e00e4ec01c9b8039335b025e88448c8c811008d6f013ad602759c046b1803c6f0078d600f19c01e2f803c5b0078ae00f14c065b5008b620136b4032d4801da5003b420114c60229880652f805a5e0134b601a96804d2b806a560194a601694801d21803a4200747a0225bc074b580e9670112c603657c04cad80995701b2a600e53c01ca58039470072860324f40649880c92f0192560124a40649380c9230092424600c0064110078200118be02716c04e2b808c530076be00ed6c01dab803b4f00769600ed1c01da1808a5f0194b602294c06527809a4b01348e03290c01d1f803a3b00746602257c074ad80e9570112a603653c04ca580994701b28600e4fc01c9d8039370072660324bc0649580c92701924601e17c03c2d80785700f0a601e13c03c2580784700f08600e0fc01c1d80383700706601e07c03c0d80781700f02602317c04e2d809c570118a600ed7c01dad803b5700769e00ed2c01da3803b430114be03296c0452980da4f01349602691c06521803a3f00747600e8cc044afc5015b01d2ae02254c06ca780994b01328e03650c01c9f80393b00726e00e4cc0649780d92b01b24e03248ea8011008c5f0138b602715c04629803b5f0076b600ed5c01da7803b4b00768e00ed0e6412d808a5301349603690c01d1d803a330092be01256c024ab80495300929e01252c024a380494300727e00e4ec01c9b80393300925e01248c8b811008c5f0138b602715c04629803b5f0076b600ed5c01da7803b4b00768e00ed0c074ad80895301329603650c01c9d80393322c0240235bc04eb5809d67011ac600f1bc01e36803c6b0078d400f19eaba33003c650078bf4ed17801e2d803c570078a600f14801db7d5636e0076da00ed7c02daf003b5daaa6b800ed6c01dad003b57aa86ac00ed56a91aa003b530076a400ed3c01da7003b4d98e4d602298c04d2d80da5300749600e90c01d1d803a3aaa247353c8e001d1b003a330074620225be278b5bff1670112c603657c04cad80995701b2a600e53c01ca580394700728600e4fc01c9d80393a0092735384e001c9b803936a9a26800e4cc01c98ad712f43c24600e0e803c1c10d02200badc0175b402e2f005c5200d6dc02adb405db6003b6900d6ca01ad8801db0d4a3600136bc026d48035a7006b4d00d68a01ad0803534d48261a8c2da01a5a4034b2d4316121804401717801e29008b5e0076a401ad3801da680383a01b0440175b802eb6806c6e00b8db5291b00462f005c5200d6dc00edb4045af003b5200b68c00ed140353480da61a8a2da01a5a4034b2d421610070740360888581854857c01b8e04280c2a323e545370a86af95091c002eb7805d6e00bada0171bea5a37005c6da1a8d801717c0462f005c5b00b8ae01714c02e2900ab6f0176dc00edac01db4806b670076c7524d8801db0803b600136be026d7801dad80ab570076a6026d4802da3805b4600d68a01a9aea393180ba5b0134a601692c02d2180aa3b0074675105bc034b5806967a822c602657c05cad80b9570132a601653c02ca580594700b28600e4fc0549d80a937007266b584bd0e89190902200bade0175b802eb6805c6f00b8d60171a802e34805c670118cc01718c02e30805c5f00b8ba01716c02e2d003c590078b001715c0462b005c550078a600f144045b7808b6d0076d6022d9c055b2803b630116be01ad7401dad803b590116ae02ad5401da9803b5100769600ed2402da3803b430076820229ac04531808a5b0194b202294c04528805a4b00b48602a8ec01d1980896f0112d602259c044b180895f0112b6012564044ab8089530092a201653c02ca580594700b28600e4fc0549d80a937007266b544bd0d891908022 17 131071 7 127 11 2047 23 8388607
def cc_32_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8cbb7eb603dd3ca8c71dd22e345c08616fa49ab2b387505c9b1536023cc431286010c01d513a807308da312a32110410456b07cc0f801f0008d8004 0x2e2f803c5b00b8ae01714c055afd7a35e0076b600ed4eac9a9005b4f007696016d2802da3805b4600768733896c05d29805a4b00b48602a8ec01d1980b95f8a82b701855c05ca980594f00b29601651c02ca180393f01527602a4dc01c99ae712f46e24601612898811003e7e007cfa0275f802ebe809d7c00baf20175d402eb9005d7100bae00235b802eb6805d6500bac400f1f802e3e803c7c00b8f40171e402e3c009c7600b8ea01b1d001e39003c710078e002719802e32805c5e00b8ba022df8045be808b6e0076d2022d8801db0805b5d00b6b4016d5804daa809b5400b69a016d2801da4803b4800b68c026d1404da2003b410174f20369c404d24805a410092f20125c4024a480494101b04401b5f002eb800da7c00b4f002a9d00653813003000bcfc0179f402f3e003e7a007cf200f9e00373b009e7500dce80179c801f38803e7000bafc0175f401eb7003d6d0118fc0231f404e37006c6d00d8d80171a40363280bc6200b8c20171800462f005c590118a401714404dbf00ab7d0156f800ede404dba809b720076e200edc0045b7008b6d0116bc00ed64045a9003b5101569a01ad28035a3009b450136880269e6be13880ba69ae64c20125e4024b88049690092c2026576028aa92f0220078be00f17801e2e805b5f0076b6016d5c02da9805b4f00b69a00ed2c02da3805b4500b68602296c04529808a4b0114860168ec02d1980895f0112b602255c044a980894f01129602251c044a180593f00b2760164dc02c99ae612f46c2460160e897011003d6f007adc00f5b401e2f803c5e0078ba026dbc04db7009b6b00b6d2026d9c04db180ab6200b6c35e8d80045af808b5b0116ae022d4c045a7808b4d011696022d1c04da2808b430154d602a98c0452d808a5301149602290c04d1d809a330152de02a5ac054b380a9630112be02256c044ab80895301129e02252c044a380894301327e0264ec04c9b8099335ca25e8cc48c9681100cb6800b4d00169700352a005a5025806002edaabb9ad00ab4a0074d40169680452500aa3d4642620124a40249092b0300158dc00f1a405e31003c6101b8b402b15805db500db5a01569400e9a804d2d008a4a01547a8c44c40249480492101b0b44a80c001f3f003e7d015afd5e15f6bb2be00ad79015aea02b5c806eb8d755700158fc02b1f405637003c690178c400f18698a2d00ac560156f402ade005db500ab4a0074d401697804d2d009a5600b4a40229280551e80e97d0152f202a5d6af8b8a301310092520124849481800ac7c0078e00369f001d3c006a740194e04a00c005eb780dd6bae6ace02f58c05637803c6b0078c602b17c01e2d80ac570078a6032da8055a5003a6b0074d403297c02d2f00ca5b00d4b403295c0352b00ca5300b4a402a92c0452500aa3d0172de03a5ac074b380b96301b2be03a56c074ab80d95300729e02a52c054a38039430192620324bc0649580492901924e03248c02490927030009af00375d002e3c006c740092b00135a401eb2804c696fa8ca00eda404db2d6a2690172b55c05280549d22f12224c0440175e004eba004c780138e94c0d60055aa00ab4400929001e120026b4803d650098d2ea519401db480ab650156bc02ed4a981a500ab46ad24d202e56ab68a500a93a45c2455b012892811003a4c0154895a95f2b4ab800cb700094e000e93005522004e7e009cf800f5f801ebe804d69007aca02b1fab8a3ed6f47c0158f202b1d40563956e471ad68e00171a404e3280ab7e0156fa00eda4055b280ab5e0076b202ed4801da8d2e34a01568c02a9e407538d682690152f402a5e005cad00a93a45a2444900880253400496801b2c801258002cae00495800d2a801254003c28004a6a0174cc01296ab292b004a4a01548cb848f80251900396a0072cc012588024ad3b31560092a401252804ca3003942abc27c0124c80249700492d2460654b51a00563200ac540094b00165b0024b40099640092c001256004caa00495000f0b002b1b805e3152d45a0158ac0129a805d33004a5aac44ac012928055232e023e00946400e5a801cb30049620092b4e34558024a900494a01528c00e50aae89f00493200925c0124b6b082d1220320094800128e0064a6121040 15 32767 6 63 11 2047 23 8388607
def cc_32_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xaddeced064a59063e8143b8cfdbf0edd846e80b6029ac08d2875a5e23d2d1218888140089fe04f5146aa024e10d6a06a02350018c38c40462002e8516c10aa183e2e003e 0x138de02b1b803636d2246c0158d60171a404e33806c650158c602b18802e30805c600118be02716c04e2b808c530076de022db801db6803b5f0116bc00ed4c01da9003b5100769e00ed2c01da5003b4701368c00ed0c0553580aa690154c603298405d2d808a5301349603690c01d1d803a330152de02a5ac024b480a9670152c6012584044af80b95b0172ae02254c06ca780994b01328e03650c01c9f80393b00726e00e4cd77897a4012327804401b5bc02eb7006d6b013ad401b59c036b3005d6300bac401b1bc02e35809c6a00d8ce01b19802e31803c5f0078bc00f17401db7803b670076c600ed7c01dae803b5b0076b200ed5c01daa803b530076a200ed3c01da5803b4900768e00ed0c01da0809a6b0134c601a96c0352c806a530194a201a92c02d21803a3b0074660265bc04cb58099670132c601a57c034ad80495900d2ae01a54c024a880594f00d29601a51c02ca180393f00727600e4dc01c9980d92f01b24603608805eb780bd6b017ace02f58c01e37803c670078c600f17c01e2d803c570078a602eda801da100ba6b0154d402e97c02d2f00ba5b00d4b402e95c0352b00ba5300b4a400e90c01d21003a3d0172de02e5ac05cb380b96301b2be03656c06cab80d95300729e00e52c01ca380394301725e02e4ac0249480b92701724601248405eb780dd6bb40ace02f58c01e37d9f46e0078da00f19c01e32803c630078c400f17c01e2d803c5a0078af46515801e29803b67b3c6cc00ed9401daf805b5e0076b600ed6801dabd9d3560076a600ed4801da7803b4e00769b3409ac05d3180da5b01b4a600e92c01d21803a3bb3847200e8cc01d1880b96f8ac2d702059c05cb180d95f7582b6e4055c06ca980394f00729600e51c01ca180393f0072760124e401c9b803933007262bb84bd1f89193b02201bae0032dc002d38005a6c01b4c800e93005522003e7e007cfa0175f802ebe805d7c00badc00f5a801eb3008d620158f40171e40563c009c7600d8ea01b1d005639005c71b128e00271b804e35009c660138c402715804e2a809b7e0136fa026db801db4809b620076c201ad78045ae808b5c0076b202ad54035a9003b510076a002ad34035a5003b4901369001ad1804da2809b4400768202a9e6bc138d9a2590134a20269264d120d7117d0152f202a5d6b30b88049590092a2ed853404ca48099457002824e808806ebe57737000b4e00269b006d32003a4c0154880165b0054aa00394c01528800f582cbabe57027c0094e0df45f0024bc0049700132d965859001ca600a9440158b802ad7001da8007850009af0ecd5c2ca23e00ab5c0076a15945c003c28003d6f007adc00f5b40563780ac6eb128da0171b004e2f803c5b0138ae02714c04db7809b6e0136da026d7c04daf003b5b0076b200ed4c04da9003b5101369e026d3801da580ab47007686026d080553580aa690154c75d898405d2d809a53b3049602690c0551d803a330152df5bc5b4054b580a9690152ce02a594054b1d641610132be02e56c05cab80995301329f65452ec98a380994300727e02a4ec0549b8039335da25e8f848c9c811005d6f00badc00f5ac01eb5006d67007acc01b58c02eb1006c6f00d8dc0171ac04e35006c6700d8cc01718c04e31006c5700d8ac01b15404db7803b6b0076c601ad7c035ae803b5b0076b201ad5c055aa803b530076a2016d3c055a6803b4b00769201ad1c035a2803b430076820269ac04d31806a5b0194b201a94c03528806a4b00d49201690e4c92080aa3b0074660265bc04cb58099670132c601a57c034ad80495900d2ae01a54c024a880594f76a29a01a52c034a480694700d28a01650dbf8a080393f01527602a4dc01c99aec12f4782464e0088035a9008a6e0134d402699802d31003a4e01549402a91801d21006a3d0092520124849b818006a5e0094a4ba88f80251900896e0092d4026598024b100394e00929402a51801ca158f13e0092640124b80249693603200f0400275a8046b1004c5d0156ba00ed46c692880694247624401e1409a011009c5f0078b602715c03629809b5f0076b600ed4c035a7803b4b01568e00ed0e6792d809a53b2049601a90c0551d803a330132bf15456e038ab80995300d29f63852ec60a380694300727e02a4ec0549b8039335d225e8e448c99811003e7e007cfa02b5f802ebed8957c00baf40175e402ebc00ad7600baea02b5d005eb7005d6a017acc01758804e3f005c7d00d8f80231b801e35003c6600b8c401717802e2e809b7e0136fa026df004db7003b690136c400ed8402dae805b5a0076b34d4d6002dab00ab550156a800ed4402da6805b4a00769200ed2002da300ab4501568800ed040553c80da7101b4b201694406d24805a41adc2fa02a5e4054bad6317100b2baeac565c60aa80595100929201250402c2500784801b0440175b801eb5003d6600bac401b1b801e35009c6600b8c4026db801db4809b620076c201ad78045ae808b5c0076b2016d5402da9003b510076a0016d3402da5003b4900b68c026d1404da2003b4101b4b202694406d24805a410092b201254402ca6d88149b0a28a01650402c2558204801b04402a552c42be58747cada4f80129c1d48be0049780092e002b160026bc38d570b0a8f9610df2b10b800d82e00f04400f17801e2e805b4d00b68a0360b803c11003d6e007ada02b1b802e36d8246c0156dc02adb6c09b600ab5e0076b202ed4801da8805b4a00b68c02a9a406d30d6c16d0152d202a596b08b080786101b05c01e08801eb7803d6e007ada02b1bc0563758946da448d802f17c01e2d80bc5700b8a602adbc055b700ab6daf46d802ad7c055af003b5b0076b200ed4c05da9003b5100b69e00ed2e9a9a500ab4701568c00ed0c0553580aa690154c75d498405d2d80ba5301b49601690c0551d803a330152df5ac5b4054b580a9690152ce02a594054b1d601610172be02e56c05cab80b95300b29f61852ec18a380594300727e02a4ec0549b8039335d025e8e048ec0025132022 17 131071 7 127 11 2047 23 8388607
def cc_32_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x9386e4c04930024c0092a0e33ae84b0a02217b2adccc06c0e5a0205d95163a5546913735472d509a63e680f09232d2ca74825c8080ad1fe087e821a2b0670315a8437be06ae80035 0x1b5b804eb154245d00d8aa0129a804d33004a5a00d4ac01292ae01232fe23e0094640125a802cb30049620092b401a558024a900494a67428c00e50add89f00493200925c0124b6df8251590320094800128e0064a6158040b788f96ed1c0065b8005e7e00bcfa01b5f8036be806d6e00bad202758802eb0806c7eb888fb7091f00363c806c7500d8e57051c6df23854145d00d8aa01ade6de9b8804a7a0094f20129e00353b006a740094d40269980252d006a565fa47c0128c8024b50059660092c4012568034ab00495200729c01252805ca3003942b7427c0124c80249700492d2ae0640175bc02eb7005d6d00d8df7d11bada236806c5fbe88bc01716c02e2c805c53b6a8a4017146f91b7deb36ebd46db790db0035b5803b6900d6cf480d96f19b1dd83620076c3758d8004dafda035baf66ae026d4c02da7d4034d00d69601ad1e8d9a2805b4300d4d72849a6e8931dd02619b04b602694c03525805a439104771e08cee28b780696b0092d201a59edc8b18049610132bf17056e088ab80995300b29e01a52c034a38059436c027ed484ed9c09bb261335f825e95448cab011005c5f00b8a6026d7c04daf009b5b0136ae026d4c04da9008b4f011696022d1c045a1809a5b0134a602292c0452180ba3b01746602657c04cad8099570132a602253c044a580894701128602e4fc05c9d80b937017266bec4bd2a09195502200b8be01b17802e2e803b5f0076b600ed5c01da9803b4f00769a00ed2c01da5003b4700b68c00ed167e1a2003b430114b602294c02d25805a4a00b48c01690c01d1d803a330112be02256c044ab80895300b29e01652c02ca500594700b28c01650c01c9f80393b00726e00e4cc06c9780d92300b09400e0e806c11005d6f00badc0175b402e37809c6e00b8db6dd1b002e2f806c5e00b8ba026dbc04db7006b6b0076d201ad9c04db1809b620076c36d8d80045af808b5b0116ae022d4c02da7805b4d00b696016d2802da3805b4601768b6c4d1002da1806a6b0134c602296c04529805a4b00b49401691802d2180ba3b0174660265bc034b58069670132c602257c044ad8089570112a601653c02ca580594a00b28e01651802ca180b93f01727602e4dc05c99afa12f4a6246016128aa011005c6b00b8d40171a402e33806c6600b8ae01b15802e2a808b6f0116d6022d9c045b1806b5f00d6ba01ad6c01dac806b570156aa01ad4c01da8805b4f00b69601ad2402da3805b4300b6820229ac04531806a5b0194b201a94c03528805a4b00b48602e8ec05d1980896f0112d602259c044b180695f00d2b6012564034ab8069530092a201653c02ca580594700b28602e4fc05c9d80b937017266be44bd2889195302200b8be01716c02e2b803b5f0076b600ed5c01da9803b4f00769600ed1c01da1cd725b0114a601692c02d21803a3b00746602257e2d8adc0e1570112a601653c02ca580594700b28600e4fc01c9d803937007266be04bd2809195202200bade0175ac02eb5005d67017acc0231bc03637003c6b0078d402b19c01e33008c630118c401717c02e2f003c5b0078b400f16402e2b803c5600b8a601714802e28805c500116de022db801db580bb6a0156ce02ad9801db1808b6200b6be016d7801dad805b5a0076b34dcd6002dab805b560076a6016d4801da8805b5000b69e016d3802da680ba6b0114c601696c02d2980aa4b01549202a90c0652080aa3b01547200e8cc06d1880896f0172d602e59c044b180595f00b2b601655c02ca980a94f015296012524054a380a94300928200e4fc06c9e80a93b01527202a4dc0549a80393301b2620364bc06c9180d82200b8be01717802e2e809b5f0136bc01ad6c01dac806b570136a6026d4805da8cfc35000d69e022d2c045a3808b4300d4b602694c04525808a4301547602e8cc04caf80695b00d2ae02654c044a780894b01128e02250c05c9f80a93b01526e02e4cd7b897a4f1232a204401717c02e2d805c5a00b8af6c5158045af80bb5b0156ae022d4c02da7805b4ba6e692016d1c02da1805b419ac4b602294c02d25805a430154760368cc044afc5a15b81a2ae02254c02ca780594b00b28e01650c06c9f80a93b01526e0364cd7b097a4e1232a00440175bc02eb5805d670118de02f1ac05e33808c6300b8be01716c02e2b805c530196d4022d8802dad005b52017694032d0804531806a6200b4a601694806527803a4e01749602a92805d2380aa4601948600e90802d1e80896f01d2d603a59c044b180595f00b2b601655c02ca980d94f01729602e51c06ca180c93d0192620324bc0649580492901924e03248c0249094f03001904401e08002e2f805c5b00b8ae022d7c05dad80bb570116a6016d3c02da5805b4700b68602297c0652d808a5300b49e01692c02d2180ca3f01747602e8dc0651980895f01d2b603a55c044a980594f00b29601651c02ca180d93f01727602e4dc06c9980c92f01925603249c0649180785f00f0b601e15c03c2980584f00b09601611c02c2180783f00f07601e0dc03c1980781f00f03601e05c03c09805c5f00b8b601715c045af80bb5b0176ae022d4c02da7805b4b00b68e016d0c0452f80ca5b0114a601693c02d25805a4301b47e02e8ec05d1b80ca330112bf16456c074ab80895300b29e01652c02ca380594301b27e02e4ec05c9b80d93301925e0364ac06c9380c923b5c04401717c02e2d805c570116be02ed6c05dab808b5300b69e016d2c02da3805b439a64b602294c02d25805a430174760368cc024af80495b0092ae01254c024a780494b00928e01250c0249f80493b00926e0124cc0249780492329c04401717c02e2d805c570114be02e96c05d2b808a5300b49e01692c02d23805a4301d2b602254c02ca580594301725603648ca6809005d6f00bada0175ac02eb5005d67b6aacc01759402e37db446e00b8da01717c02e2f005c5d0116de02edac05db3808b6300b6be016d6e9b1ac805b5700b6a6016d4402da7805b4d00b696016d2801da4db334800b68e016d1ad91a2db034400b68600ed0669135808a6300b4b601694c02d25805a4ab5e4936b492002d23005a4300b48202e8ec06d1980896f8b02d703059c044b180595f00b2b601655c02ca980594f00b296016528024a4dac14800b28e01651ad58a20059430092820364fc05c9d80b93701b266bd44bd2589180584a00f09051008802eb7805d6d007ad600f5a4036b3805d6500dac600f58403637806c6e00d8da01b17c0362f005c5b00d8ae01714c04629006b6f00d6dc02adb6909b6003b6b0076d201ad9c035b2803b6300b6c400ed8401dad809b5a0136ae026d5801da9805b4f00b69c02ad3401da5806b4700d68a00ed0c02da1006a6b00d4d201a98c06530809a5b0114a601a92c02d2180aa3b00746601a5bc034b580496900d2ce01a58c024b080895f0132b602655c044a980594f00d29601a51c02ca180393f01527602a4dc01c99af412f49224650c08801f3f003e7d011ada0275a404eb2808d610118f400f1e40463b003c710118cc02b19404e2f009c520116e4022d88045b0009b5a01569400e9c802d2f009a5a0134ac01694805525008a3d0112db6985a4074b2808961009252012484046b7809d6b013ace02358c01e3580ac670078c602b17c01e2d809c570078a6022d8804dad00ab4a0074c600e9880652f805a5e0134b601a96804d2b806a560194a60169480552580aa4a01147a0225bc074b580e9670112c603657c04cad80995701b2a600e53c054a580a9470072860324bc0649580492901924e03248c02490804a38019298032da0a1018003e7e007cfa0235b404eb4809d65011ac20231e801e3c808c760078e202319805632809c5e0138a5698da4045b0808a7e0094e40229b804536004a620094c20129800252d009a5600949402a9197911f004a320072fc0125e801cb900595e0092b4026558024a900494a01528c00e50ad289f00493200925c0124b4a081900cb680094d001e0800273d003e72007afc00f5f4026b6804d6c0138da0171840462e809c590138aa023144045bd003b790116ec00edc4055b6803b610116ac02ad5404da7009b42b464c203a964045288089720112a402254004ca500a93a49024401e1809f811003d6f007adc00f5b404637809c6b0138ce02318c0462fd2445d0138b601716404e2bda94550118a601714401db5d9f36a0076d202ad9ebc9b3003b630076c202ad5ebc9ab59e35501569f4f4d3801da5809b4700768740cd0a68935808a63b504b769c96404529c8225101349726c90c0551d803a330112df15c5ae048b38089630112bf69056c024acda21570112a6012545db8a780994b01328ee0450c01c9f80a93b01526e00e4cd78897a4412327c0440179f802f3e808d7e011afa0235b802eb4808d6200bac20271f801e3e80bc7c0078f200f1d401e39003c710078e00231b801e36803c650078c400f17401e2d006c560078aa02715002dbf003b7d00b6f800ede801dbc803b7800d6ec00edd4035ba003b720076e200edc004db3003b6500b6bc00ed7402dae003b5a00d6ac00ed54035aa003b5200769c00ed3404d3c80da7101747200e8c4024bc80497100927200e4c406c11003d6f007adc00f5b404637808c6b0118ce02318c0462f808c5d0118b602315c04e2a808c530076ce022d9801db2803b570116ac00ed56ac1aa003b4f00b69c00ed2c01da3803b430076840229ac04531808a5b0114a602692c04d21803a3b0074660225bc044b58089670112c602257c044ad8089570112a602653c04ca580994701328600e4fc01c9d803937007266bc04bd2109193d022 18 262143 7 127 11 2047 23 8388607
def cc_32_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xd101a107382e586ca057d5e7ff47237bcaf119e20398b6a24af950371f053e007030ce499c033805644ac01502270c2b8c4640881062c00300000000 0x35b45de57c0098f0ce91c2ee9be5c017000b8bc01717401da6803b4501b05c01e08806c1700782200badc0175b403637006c6dbb68d801b17802e2c809c5200b8a201adb801db6dda36c00769a00ed140353480da61b942da01a5a4034b2dbf16100f0c20360b803c11005d6f00badc0175b403637806c6e00d8db75d1b00362f806c5e00b8b601716402e29809c5200b8a201adbc035b75e236da426d8026d7c01dad809b570076a6016d3ea49a6803b4b00d68e01ad1401da1806a6b00d4d201a98ee9130809a5b0134a601a92c02d2180da3b00746601a5bee48b680696b00d2d201a59c034b2806963b7c2c202657c04cad8099570132a601653c034a580694700b28600e4feef89dddc137007266c144bd31891dd903a2ca04401717c02e2f005c5d0076be00ed6c01dab803b5300769e00ed3401da5803b4700768a00ed0c0452d808a5300d49601a90c01d1d803a330112be02256c044ab80895300d29e01a52c034a380694300727e00e4ec01c9b80393360825e98448c01c1d16402200d8bf75d17802e2d805c53b6c8a400ed7c01dad803b570076a600ed3c01da6803b4b00768e00ed1401da1cd925b0134a601a92c02d21803a3b00746602657e2e8adc121570132a601653c034a580694700b28600e4fc01c9d803937007266c0c4bd3009180383a2c6044032de001d3c003a4c01548800e900b10185d436a0136b401ad2801d35005a5a00d49401a8f52f8988049290092425840c0036b7005d69013ac401758406e2e806c550136d401ad6806da5005a6a00d4b402e9280351ea5e13100925201248406c2516003000bcfc0179f4036bf006d7d00dadc0175a404eb1005d6100d8fd7551f6e9a3e006c7900d8ea01b1c806e38dd2470a8e8ba01b154035bd006b780136d401ad6802d35006a5a00749c02e92805d23003a4200d47a03a5f4034bc806975b7a2e29744c4024948049212be06001b5bc02eb5805d630138de0371aebe233809c6300b8be01b16c0362b805c530196d401ad6802d35805a6a00d4b601a96806527803a4e01949602a9280652380aa4601948600e9080351e80996f01d2d603a59c04cb180595f00d2b601a55c02ca980d94f01d29603a51c06ca180c93101925e0324ac0249480c927019246012484af018004e7801bce800ede0055ba004968009ad2ca159402634805c650096d201ad96e4134dce15a01329401a4e92e09115d0220078f002f1d2a2a2e006c540076f002edd0035aa00493800f0700135a402eb2804c6900d8ca01b17804e29003b696a86cb514d34035a2dc72690132b401a52ae589d25b122b940745700880252e006a54b908f971d1c0065b8004a700094b801a9500273f004e7c00bafc0175f4026b4805d6500d8fc01b1f402634806c6500d8bc01716404e29005c5100d6fd73cdf6e69be006b7900d6ea01adcae61b8dc93700076d202ed96a21a6806b4500d4f203a9c6e313480697a00d2f0026568034a525a1222b60440129e001cbc00d9740092e000e530024a400a94400728001e180025355c32660094b402695802525006a465fe47c0128c801cb53621660092c401256802cab00495200929401a518024a15bc13e0092640124b80249695a032a84ad801b59003632004a480072b801256005caa00395000929002e51001ca0007848 15 32767 6 63 11 2047 23 8388607
def cc_32_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2016b8b359079c21be9f58ad6887b23c186d63baf9a968d10758dfab81d5808ab81534529211420e833c2ee595e30ae024e912700924287240184202140100007020007 0x65b417603000bcfc0179f4046bd005d7900daec0175c4036b3006d6500d8da02f1a405e32806c6100d8b202f146ff9b4806b610114fc0129c803537006a6c0094c401298402530004a5a00d4ac01292805d2331023e0094640165f8024bd0049720092b401a558024a900394e00929402e51801ca15fe13e0092640124b8024969750320196d00129a003c10004e7a00bce40175f802ebe804d6d009ad80231e802e3c806c7600b8e201b1b402630806c5600d8aa02edb401db0806b5d0176b202ed54035a8806b490176837f09840752c806a510112e401a548034a800694a0172749d448803c3017302200bade0175b802eb6805c6bbf28d40171a403633df446600b8c60171840362bdf4456bf08aa022dbc05db580bb670116c601ad7e921ae80bb5b0076b202ed5f011aa806b530076a2016d3c035a5d3834900d68e016d0e861a0cdc26b0114c780496f0012c806a5393e4a201a92c02d2180ba3b8fa4660225be300b5c151670112c601a57efe8ad804959bf62ae01a54c024a880594f00d29601a51c02ca1b6613f01727602e4dd96099b0f12f4e22465c808802eb7805d6e00bada01719c03633005c6500b8ae02315802e2adb74540116de022dac045b3808b6300d6be022d74045ad808b570176aa01ad4c02da7805b4b007692016d1c02da1803b410114d602298c0452d806a5300b49601690c05d1d80ba330112de0225ac044b380896300d2be02256c044ab80695300b29e01652c02ca380594301727e02e4ec05c9b80b93361c25e9bc48cb8811005c6f00d8dc0171b402e2f806c5e00b8a601714802e28806b6f00d6dc02adb6909b6006b6b0076d201ad9c035b2806b6300d6c400ed8401db0008b5f0136b6026d5c045a9805b4f00b69a016d2c02da3806b4500b68601a9ac03534806a630194c202696c04529805a4b00b48602e8ec06d1980696f00d2d60125a4034b38069630092c202257c04cad8099570112a601653c02ca580594700b2860364fc05c9d80b93701b266c344bd3689197002200bade01759c02eb1809c6f0078dc0271ac04e35009c6700d8cc00f18c01e31005c5f00b8bc00f16c01e2d005c570078ac01714c02e29009b6f0076d6026da804db3809b660076c6016d7c02daf003b5b00b6ae00ed4c02da9005b4f00b69c016d3404d35809a6300b4b601694c04d25809a490134860329040551d803a330132de0265ac04cb380996300b2be01656c02cab80595301329e02652c024a480994701328601250401c9f80a93b01526e00e4cc06c9780d92301b0440175bc02eb3805d630138de0271ac04e33809c6300b8be01716c02e2b805c530136d4016d4804d35806a6a00b4a601694804d27803a4e01349602692804d2380aa4601348600e90802d1e80996f0132d602659c04cb180595f00b2b601655c02ca980d94f01b29603651c06ca180992f0132560124a404c938099230092420175befcab7005d6d00bace01759402eb1805d6200b8cf7e119802e32805c5f00b8bc01717404db780db6bafa6ce026d8c02daf805b5d00b6b6016d5e8e1aa805b5300b69e016d3402da5803b4900b68f7dcd1402da1803b419b64d602698c02d2d805a5300b4977d892402d21805a4101b4760368cc04cb7c5f16b8282ce02658c02caf80595b00b2ae01654c02ca780594b00929201651c02ca180494101b27ed5c4ed9e89b80d93361825e9b048cb7811005d6f00badc0175b402e2f805c5e00b8ba01adbc035b7006b6b0076d201ad9c035b1806b620076c375cd80045af808b5b0116ae022d4c035a7806b4d00d69601ad1c05da2806b4300d4d601a98c0452d808a5300d49601a90c05d1d80ba3300d2de01a5ac034b38069630112be02256c044ab80895300d29e01a52c034a380694301727e02e4ec05c9b80b93361625e9a848cb701100dc700196e000e9c001d3600da640074b801a95001f3f003e7d007cf80175f802ebe805d6d007ad2017594046b0806c7e00d8fa01b1b803636806c6c0078d201b19405631005c6100b8c001b17802e2c809c5200b8a201ade801dbc806b7800d6ec01add4035ba006b720076e3788dc0035b3006b650136bc026d6804dab009b5200b69c02ad3405da6006b4a00d68c01ad14035a2005b4200d4f37549c6f993480ba610174731f08c6e78be80697900d2eb7105c4024b48049616ca27a02e4e405c9ab2b1312da0440379f2ea1b8003a700134b803695002d26006a440072d800e570034aa0069440078c17c19f2e713e004a706502f80125e001cb800995cbde2a8016530034a2006c6c0078c001adb003c30004e786c4ce17b55f0035b6005b60b862e001e180036b7806d6ebc4ada00f5b002e37805c6e00b8da01717c04e2d809c570138a601adbc035b7006b6d00d6be01ad7802dad806b5700b6a602ed48035a7806b4e00b696016d2402da1809b4200b68201a9ac03534806a63ba64c37c496c05d29809a4b01348601a8ec02d1980696fb9a2da01a5ac034b480696700d2ca01a58ee10b080b95fbdc2b77b055c05ca980994f01329602651c04ca180593f00d27601a4dc02c99b0a12f4d22465b008802eb7805d6d007ad600f5a4056b3805d65013ac600f58403637806c6d0078d600f1a403633806c6500b8c600f1840362f805c5b00b8a601ad9c035b3006b650136be026d7801dad80bb5a0156ae02ad5801da9809b5200b69e016d3801da5806b4a00d68e01ad1801da1805b420154d60329a40553180aa610174b602694c03525805a4301547602a8e401d19c7b2310152de02a5ac024b480a9670152c601258404caf80b95b0172ae02654c02ca780694b00d28e01650c01c9fb6413d01527602a4e40549b80a935007266ca84c584897a671232d604402ad880452f00ba5a0174ac00e94802d27006a4a00d48c00e9080551e8049290092425a80c005537004a6260e47c0128c8044af00495a0172ac00e54802ca700494a00d28c00e50af409f00493200925c0124b4b4819007820009ada02f1b404630806b6d00b6c3798984054a926612200f0c059c08802e2f809c5b0178ae02714c035af805b5b00d6ae016d4c035a7805b4b00b6877a496c05529cda24b01348601a8ec02d1980a95fbce2b779455c054a980994f8bc29704c51c04ca180593f00d27601a4dc02c99b0612f4c824659808802f3f005e7d00dafc01b5f405ebe006d6e00bad202758802eb0806c7e0078fb7891f001e3d003c790078f001b1d801e3a806c740138dc00f1a804e33003c6200b8bc00f176a4a2e003c5a00d8ac00f1540362a003c5200d6fc00edf4055be008b6e0076d4016d9801db1005b5e0076ba016d7001dad006b560076aa01ad5001da9003b4e00769a01a9e406d3880da490074820368e401d18dcc17d00d2f201a5d6e08b880394d6ac292ce451401ca080493900726200e0e803c1c00d82200bada00f5a401eb2803d6100d8dc01b1b403636003c690078ca00f18801e30803c6000d8bc01716404e29005c510136bc00ed6804dab003b5200b69c00ed3401da5006b4600768a01ad1001da100da690174c20368e401d188049690092c200e4f6f009cddd13500726200e0eaed01c00d82200d2c97855f2f023e5cb27c0094e0d505f0024bc004970 17 131071 7 127 11 2047 23 8388607
def cc_32_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f217a004b4002 0x175bc02eb7003d6b007ad402b59c01eb3008d6300bac40171ac05e35006c670178cc01718c0362f80ac5e00d8bb48917002e2d803c5900d8ae01b15401e29803c520078a2022dbc045b7003b6b0156ce00ed8c045b1006b5f00d6bc01ad7402da7803b4b00d69400ed24035a3806b4600768600ed0405d35808a630154b602a9640552980ca5100d49601690c0551d803a330112de02e5ac05cb38089630152be02a56c024ac80a9570152a601254402ca780694b00d28e01650c01c9f80a93b01526e00e4cd89097a761232ee0440179f802f3e808d7a00baf201b5d802eb8806d6600daca01b1b405e3480bc6500d8c201b16405e28808b7200d6c401ad80035ad00bb4a00b4e401a96801d2700ba4a01748c00e9080351e80696dbfe2d203a594034b08049290092420175ac036b3805d630118de02f1ac05e33808c6300b8be01b16c0362b805c530116c401ad6805da5005a6300b4c401a96c0352d00ca4f00749c02e92c0552500ba4701548c03290c01d21006a3d0112de03a5ac074b380896300b2be01a56c034ab80595301b29e02e52c05ca380d94301925e0324ac0249480c9270192460124840251c00c94c 14 16383 7 127 11 2047 23 8388607
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_48 (Nat.sub p 1536)) (cc_32_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_32_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_32_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_32_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_32_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_32_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_32_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_32_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_32_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_32_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_32_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_32_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_32_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_32_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_32_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_32_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_32_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_32_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_32_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_32_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_32_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_32_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_32_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_32_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_32_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_32_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_32_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_32_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_32_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_32_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x2fdb55bf696efda59bfcda6ff13ebf656efe261bf655c00c5fbed5bafb466becd16fb24900316edcc5ebe69a6dcb6fbd896ef7e7cbde552f615bbdb5f2f6157b72dbadcb6dbca96ef413ebca56ef3261bca55edcb6cb72d8eecb6dbc15f2f047cbb24eeeed7cbbadf2ec937bb51b2ed36cbb20eadcb62baf17adcb60ba51f6ea36aba51f2e9470b7298edca61b8cdf6e715ab8cdf2e3371b944eae503ab8cdc2e3c7cb8f1c2e3269b725bedd47db8699add47cb751c6dfa46b7e12add470b74dc6ddc7cb771c2dd13eb7258c00c57b6d1b2db360b5759ad5c6eb56d22d5b45b6315ad5b44b56926d7022b56922d5948b5651000c53b45156d125bb44966d2b69b4a4fad115bb46986d1157002d7ece567b391bace366b38d5ace239002d6ecd259ab71bec9a4bb2d5f2cb164b2652eca47cb2651eadc6eab71b6c624bb1e4fac614bb1a946c6147ab71b2adc63b011b6c3d7cb0f1f2c014bb091f2c237cb0051ec0c6cb02db2c004aab718aadc60ab716ebe271ab715ebd360ab6d7abad7daeed6abad7caeb5c2ada63ae759eada61ad11f6b814aad11f2b4471ad852ab604aad11c2b4d7cad35c2b4269ab65beae57daca95aae57cab95c6b0a56ac216aae570ab8dc6aed7cabb5c2ae13eab658c00b57ab1182ac36ca9b19aa6b6ea9ad72a6b56aa6d5aa6b54a9a8e6a8022a9a8e2a6938a9a4d000b53a831baa546ca82d8aa457ca8298ea2c7ca8adc2a096fa855f2a1470a8258e9d566a751ba9d466a74dba9e354a74d8a9d249002d3e9356ea6f15293562a5718a9a360a56dba9947ca5698e97c70a5edf29596fa595c29647ca5658e93466a4cdba93366a4cd5a93239002d2e8b56ea2d5aa90c6ca42db28b566a3e9228b562a3b1728b46aa2d19a8d35ca2cdaa8b366a2e99a8b251002d1e8724ba1c90e8714fa1c52e88250a1c51e87143a1ad526f56ea0a92e82a43a0a53e8294ba0e94282947a0a50e823549bd1ba8045ea0114a8034e9bd1526f36e9f8d4a7e3509c0d127d4549c09ae7c4549c098e7b3609ead127016f9e718277c549de9f2783449de5927016b9cf5f275c6c9d6d4273b449d2d42743449ce9c2701679cb18270c549c49827116c9c29d2701639bcd9a6f239002d0e56d6f95b5ae6cc7c9b31c256d679a716269c549a695669a549a656256d6395b1be56c6b99d5f26757095b19e6446c991192642459909126414895b18e62a5598a95256c5f9849166124495b16e56c579795925e4769789165e24495b14e5d67695a97e5c45195a95e5b34195a95a5a57695a93e58462962d425826695a91e5735295a91800a5b95691253c5394e95a53a4694e8f400a5393d19e4f36a93c9ba5124493c9aa4f26693c98a4f24600292e4e2649151be4bd7e92f5f24ba7e92e9f2454679149ba4636f918d9e4635d918d5e47c6e91ed7a463559185ae4616391499a4524600290e40567900daa4026e90a9524026a90099a4026290096a402560028ee3f2648d95be3cc7e8f31f23ca7e8f29f2365678d89ba3746f8dd19e3745d8dd15e38c5e8e2dba374558dc5ae371638d899a362560028ce314558c4d563456e8ccdd2333648c4d0e322448c714e3125900257e0cd6f8335ae2ec7c8bb1c20cd678b31622cc548b2d620cd638331be0cc6b8a95f22a57083319e2846c8a11922834883318e2715483317e2614483316e0cc5788f59223c7688e5120cc53832dae22134832d8e0cb5b880dda20134832d4e0cb4b878dda1e134832d0e1d2598329ba1ab4186a8ee1b26c86a8ce0c956860d4a1825b8629721825383251a0d56f8355ae15c7c8571c20d5678511621445483558e0d46f8351ae11d7c8475c20d4678411b21046483518e0d45f83516e0d4578375920d4538324f80095b7a71b60b57c7a717de9c5b824df2093707a715e0805281b1f206b4881ad11e9c537a6db60557c7a6d7de9b5b80b1f202c7080b155e9b5780614a0037c800d72003547a6d4dff47c7a6d3dfe37c7a6d2de9b477db5f1f6c7c7db151fb0527dadf1f6b6c7dad99f93527dcd11f83507ded11f71627dad91e9b437a95bdea56b7d11f1f44707a959df2c587cb151ea5637a91bdea46b7c15f1f05707a919deec6c7bb191ea4637b6951ea45f7b2911ea45b7a915dead647aa911ea4537a6984009577a20e9e814477d14de713477cdade613477cd4de513477cd0de405278e5b1df26678a9b1e223377c559e125c78294ddf14677f14ddf13e00254dd746e774dbddd36775d199dc46475cdbdd8d7e7635f1d8c7e767179d8c7c763199d736775cd15d724900253dca46b7515c9d417e753189d417c72919dd315c748d59d2134728dadca34b7425f1cf37673e9a9cf134728d0dca2667285b9cc23b7329d1cc233728599ca14672b19dca13e00252dc256a709589c236b7195c9c657071b5c1c6472708d9dc235d7129f1c3c6770e999c225170a945c216a00251dc11646d31bdbe57e6f95f1be17e6fb1b9be17c6d319dbd1346d2dadbc1346d2d8db496e6d8dbdb63676d8d75b63576e11b9b835e6d8d55b626b6d898db625b6d2599b49466d24f8009436ced91acd6f6c31f9b0c7c6c2df9b136e6c2df1acd676b2db9ae46f6b919dae4576b2d99acb566b28e40093f67f5ada9c726a65f9aa3626a65f19fd676a25b1a7b6669e4d19fb6b67ed6da617c692dd9a526a6924d19fb5367e9999f96e68692da227468690d9f96667e559a056767e4f80093b65f5ad9cc726731c19d470672dc997d6765f1a997c6265f1699a27c66559d9926665e9059824165e5a80093765a5918a56f64f1f993c7c64e5f99436e64e5f18a56764a4d18a36b6464d18a3636285b98bc6f62f19d8bc5d62f15d8dc5e636db98bc5562e9ad8ba6362e96d8a1666285598a13e0024cd884656209998816a4f35bd86e7e61b5d93cd6b5fb5b97ec7e5fb1f583a6660e5a97ec7c5fb1c98256e5fb1c180b7c602dc17ea7e5fd1f17f4705fa5c93cd675f75f17b6765ed5f97b4585ef5997b4544f358d795655e49997916a4f31bd77d7e5df1d93cc6b5bf5f96fd7d5d49597515a5bf5f16fd725bf5c1734705bf1b971c7c5c71c16fa7e5c15f1705705be5c93cc675bb1f16c5765b11f96c46c5b31996c4644f318d69e765a75f969d765a71f93cc5f59d9f96757659d1f9674764f316d63e7e5955f16547c58f9d963d7658f1d93cc5758b1915ee7e5871915ed7e5835b95ed6457b1f95f45457b1d93cc534f29b95d57c53917d4e45b56cdf15b37053915d5947c564d215934453914d5857c538d7d4e35b5591f156470538d5d5437c550d7154354538d4d5347c538d3d5237c538d2d4e34753b1514eb7c53adb14f34453ad914e3434f29993ca564f29194c1644fd5bd3f56b5291f14a4704fd59d48458521151481544fd58d471644fd1bd3f46b5155f1455704fd19d4346c50d191431444fd18d421544fd17d411444fd16d3f4574ff5913f4534f25a93e1664f25493d1664f25080092f4ee5b1394654e4999391664e6149391642f35bd381644db9f93717c4db5d8bcd6b4d65512b56e4ad1f9341744ad1f532a664ca5992b47c4ad1c9311544c35b92b4704bd1f12f4704acdc92db7c4b6dc12b27e4b0df12c3704ac5f92b17c2f359d2a57c4999d9291644995f92645849f5992645449b599261542f358d2517c48b59522a6648a5992305248a590bcc6f4865912057e4825f1204762f31ad14d7e47a59114d7d4749591d1564535f114d724535c11a47046ad811a1544531b918d7c4635c114b7245d1f1174704529f915c7c4571c11497e4525f0bcc6744f1f10fd7644a5910fc7e43f1b11146643f1911046643e510bcc6342b9d90e16442b5f90ad764325910ac7e42d5990b46a42a550bcc5f42659105e7e4175d9081644171f905c764191990636a416510bcc5b4125910167e40b5f102c7c40a5f1016764055d9014762f315cffc643fe590f8e7e3f9190fe1643e35f8fd1543f35b8f8d643ee590f8c7e3e9150fa17c3e31d8f936a3e2510bcc533df5f0e5c5f39716cf537c3d4dc0f517c39715cf2c7c3cad20f2b443ca510e5c533c75f0e5b5f396d6cef47c3bd1c0ef17c396d5cecb7c3b2d70ecb543b24d0e5b533ad1f0eb144396d3ce9b7c3a64d0e5b4b396d1ce6454398db0e7344398d90e6134396d0cbca66393198bca5e38ed98bca4e2f25b8bf46f3855f0e14642fd1acdf57c37cdf0df3702fd19cde46c3775d0bf4633735f0bf45f2fd16cdab7c36adc0bf4573631f0d8b48362d10bf4532fcdbcd6c7c35ad90bf36b3535f0d4c7c3531c0bf36734edb0d34742fcd8cd257c2fcd7cbf35b3411f0d04702fcd5cce37c338d70ce3542fcd4cccc7c3331d0bf34f32cdf0cb3742fcd2cbf34731d150c737c31cdd0c736c31ed10c73642fcd0cbfc6d2ff1a4c436c310d80c406c2ff194bfc612fedb4bfb693031b0c0c603021b0bfb652fed84bf0622f2598be3412f2558bd3522f2518009232e6d54bb13c2e656cba06c2e655c0145f2e15b8b846600516cabc5e2aedbcabb6e2aedb4b513c2ce56cb406c2ce55cabb6c2aed88b245e2aed80b036d2c0db0b03602ae988aba602b8df0ae3702ae5bcac47c2b11c0ac3702ae58c014572ab1b0a2d6628b1b8a2b482a3158a2b4428a920a294828a510a345628c0fca303b28c0dca394428e0b0a303328a1100145327f154a113c27e56ca006c27e55c0135f2791b89e366004d6c9046f2411b89046d26e4f09a14b26a1709a1472411b0904622411809827024115c97360240d789546d2551b0954602409889445724098092c7c24b1c09016f2435f090d70242dc090163004d5c8f36c21d1988736e21cd708d35621cd508723821c4e08713421ed588782f21e0ac878272204d08802c21e08c87034004d4c8546e2171b08526220b59882c6e20b19882b6e20a9200134f1f95b88036e202db0802621f91987e36e1f8d987e238004d2c7ad6e1f11b07c36c1eb5987ac661ead98013471e6908793541a55b8782421ded506946e1db178694541a4db8743441d2d10742621a4d9869a5f1a696c70c6c1c2db07086c1c218069a571ba4a06e8281ba09069a531a60bc6982b1a609c6a1341a81b06b0241a81906a02c1a608c69034004d0c64455190d5466374198d9066034190d0c65034192d0c6425800457c45d6f1175ac61c7c1871c045d6717f1605fc5417e15045d631171bc45c6b1755f05d57011719c5b46c16d1905b04411718c5a15411717c5914411716c45c5715b5905694415a11045c5315696045a6e1520d0543411165585303414ad484594611917c4645b140db05036011915c4e348138d104e04411914c4635f118d6c4bc6c12f18046357126d7049b541260d046353118d3c4634b118d1c46c5411a0d0463431164f00115b08f1b44457c08f17c23c5b108df04237008f15c3fc7c0fed203fb440fe11023c5308edb43e57c08ed7c23b5b0f11f03c47008ed5c39b7c0e6d7039b540e60d023b530e31f023b4f0dedf023b4b08ed1c3257c0c91f0324540c8df03236c0ced10323640ca9803203408ed0c2434f090d2c2fa6c0be980243470b6db02da380b68d02434309093c2424b0acdb02b36009091c2926c0a49302924409090c2423f0908ec24237092d1024a6c092970252340929502423308e1b0011570865102203c0861101cc530821782016c0729981c9560725181e034074d0c1d1560720500115306b1b81ac6606a1100114f0665f01746705c9981716e05c5981714600452c1156a056110115620535c011367044d741326c04ad5c112500469401116a00451c0f16e03c5980f13c00450c0d36e034d980d0340044fc0c17c02759c09a660265b8099660265580113b0231c003d6700f1a80703400f18803c5a0169b00545700e9000424000e5a8011370065b8019660064f0011330020880003f 11 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 fullMask g_32 ep_32 1539 bds_32 (dagTraceF fullMask rootStock 10 f_32) (cur_32 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_48 : treeBlockF 1536 1539 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nj_32_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_18 (fun _ h1 h2 => treeBlockF_at nb_32_19 h1 h2)
theorem nj_32_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_19 (fun _ h1 h2 => treeBlockF_at nb_32_20 h1 h2)
theorem nj_32_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_20 (fun _ h1 h2 => treeBlockF_at nb_32_21 h1 h2)
theorem nj_32_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_21 (fun _ h1 h2 => treeBlockF_at nb_32_22 h1 h2)
theorem nj_32_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_22 (fun _ h1 h2 => treeBlockF_at nb_32_23 h1 h2)
theorem nj_32_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_23 (fun _ h1 h2 => treeBlockF_at nb_32_24 h1 h2)
theorem nj_32_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_24 (fun _ h1 h2 => treeBlockF_at nb_32_25 h1 h2)
theorem nj_32_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_25 (fun _ h1 h2 => treeBlockF_at nb_32_26 h1 h2)
theorem nj_32_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_26 (fun _ h1 h2 => treeBlockF_at nb_32_27 h1 h2)
theorem nj_32_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_27 (fun _ h1 h2 => treeBlockF_at nb_32_28 h1 h2)
theorem nj_32_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_28 (fun _ h1 h2 => treeBlockF_at nb_32_29 h1 h2)
theorem nj_32_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_29 (fun _ h1 h2 => treeBlockF_at nb_32_30 h1 h2)
theorem nj_32_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_30 (fun _ h1 h2 => treeBlockF_at nb_32_31 h1 h2)
theorem nj_32_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_31 (fun _ h1 h2 => treeBlockF_at nb_32_32 h1 h2)
theorem nj_32_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_32 (fun _ h1 h2 => treeBlockF_at nb_32_33 h1 h2)
theorem nj_32_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_33 (fun _ h1 h2 => treeBlockF_at nb_32_34 h1 h2)
theorem nj_32_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_34 (fun _ h1 h2 => treeBlockF_at nb_32_35 h1 h2)
theorem nj_32_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_35 (fun _ h1 h2 => treeBlockF_at nb_32_36 h1 h2)
theorem nj_32_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_36 (fun _ h1 h2 => treeBlockF_at nb_32_37 h1 h2)
theorem nj_32_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_37 (fun _ h1 h2 => treeBlockF_at nb_32_38 h1 h2)
theorem nj_32_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_38 (fun _ h1 h2 => treeBlockF_at nb_32_39 h1 h2)
theorem nj_32_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_39 (fun _ h1 h2 => treeBlockF_at nb_32_40 h1 h2)
theorem nj_32_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_40 (fun _ h1 h2 => treeBlockF_at nb_32_41 h1 h2)
theorem nj_32_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_41 (fun _ h1 h2 => treeBlockF_at nb_32_42 h1 h2)
theorem nj_32_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_42 (fun _ h1 h2 => treeBlockF_at nb_32_43 h1 h2)
theorem nj_32_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_43 (fun _ h1 h2 => treeBlockF_at nb_32_44 h1 h2)
theorem nj_32_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_44 (fun _ h1 h2 => treeBlockF_at nb_32_45 h1 h2)
theorem nj_32_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_45 (fun _ h1 h2 => treeBlockF_at nb_32_46 h1 h2)
theorem nj_32_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_46 (fun _ h1 h2 => treeBlockF_at nb_32_47 h1 h2)
theorem nj_32_48 : ∀ i, 0 ≤ i → i < 1539 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_47 (fun _ h1 h2 => treeBlockF_at nb_32_48 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 1539 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1539 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := nj_32_48
theorem lb_32 : LowerBin fullMask rootStock g_32 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def wg : List Gate := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132456 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132456 * 2 ^ 32 + 3936937984)) (12 - 1) := by
  rw [show canon fullMask (3941132456 * 2 ^ 32 + 3936937984) = g_32 by decide]
  exact lb_32

end PEqualNP.Outside.L_meta_87537

theorem PEqualNP.Outside.L_meta_87537 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132456 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132456 * 2 ^ 32 + 3936937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87537.table2_from_lowerBin (3941132456 * 2 ^ 32 + 3936937984) 12 PEqualNP.Outside.L_meta_87537.root_lb PEqualNP.Outside.L_meta_87537.wg 17 rfl PEqualNP.Outside.L_meta_87537.wfits PEqualNP.Outside.L_meta_87537.weval
