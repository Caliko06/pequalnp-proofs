import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123288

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

def m_0 : Nat := 0xf000f0
def s_0 : List Nat := [0x500050, 0x300030, 0xf0]
def g_0 : Nat := 0x100070
def ep_0 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_0 : ep_0 = edgePack 0xf000f0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xf000f000f000f0
def s_2 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_2 : Nat := 0x10003000100070
def ep_2 : Nat := 0x4000000020000000600000000000000000000000000000000000100030001000200010000000100040
theorem epk_2 : ep_2 = edgePack 0xf000f000f000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xaaaa0000aaaa
def s_3 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_3 : Nat := 0x2a0000022a
def ep_3 : Nat := 0x20000000000000000000000002a00000028000000080000020800000020000002200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaaaa0000aaaa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_3 : ∀ b ∈ bds_3, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xff000000ff00
def s_4 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_4 : Nat := 0x150000005700
def ep_4 : Nat := 0x420000000000000000000000000000000000000004000000020000001000000002000000150000005400
theorem epk_4 : ep_4 = edgePack 0xff000000ff00 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_4_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_4_2 (Nat.sub p 64)) (cc_4_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 64 bds_4 (dagTraceF m_4 s_4 5 f_4) (cur_4 0) s_4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_0 : treeBlockF 0 32 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_1 : treeBlockF 32 64 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
theorem nj_4_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_4_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_4_1 h1 h2)
theorem nc_4 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := nj_4_1
theorem lb_4 : LowerBin m_4 s_4 g_4 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xaaaaaaaa
def s_5 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_5 : Nat := 0x20a022a
def ep_5 : Nat := 0x20000000000008002800000000020a020800000000020002200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaaaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xf0f0f0f0
def s_6 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_6 : Nat := 0x10105070
def ep_6 : Nat := 0x40600000000000000020000000000000000000000000101000200000000010105040
theorem epk_6 : ep_6 = edgePack 0xf0f0f0f0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xff00ff
def s_7 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_7 : Nat := 0x1f007f
def ep_7 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_7 : ep_7 = edgePack 0xff00ff g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xffff
def s_8 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_8 : Nat := 0x577f
def ep_8 : Nat := 0x28000000000000020800000000000002200000000000005440
theorem epk_8 : ep_8 = edgePack 0xffff g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaaaaaaaaaaaaaaaa
def s_9 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_9 : Nat := 0xa002a020a022a
def ep_9 : Nat := 0x20002000000002000000020000a002a00080028000a0008020a020800000020020002200000000000000000
theorem epk_9 : ep_9 = edgePack 0xaaaaaaaaaaaaaaaa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 5 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f0f0f0f0f0f0f0
def s_10 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_10 : Nat := 0x1010103010105070
def ep_10 : Nat := 0x404000000020000040600000002000000020000000000000000010101030101000201010100010105040
theorem epk_10 : ep_10 = edgePack 0xf0f0f0f0f0f0f0f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 5 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff00ff00ff00ff00
def s_11 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_11 : Nat := 0x1100150013005700
def ep_11 : Nat := 0x200420000000400000044000000000000000000000004000200020011001000130002001100150010005400
theorem epk_11 : ep_11 = edgePack 0xff00ff00ff00ff00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 6 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xffff0000ffff
def s_12 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_12 : Nat := 0x153f0000577f
def ep_12 : Nat := 0x424000000000000000000000002a000000280000040c0000020800001030000002200000150000005440
theorem epk_12 : ep_12 = edgePack 0xffff0000ffff g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 6 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xffffffff
def s_13 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_13 : Nat := 0x131f577f
def ep_13 : Nat := 0x446000000000000c002800000000020e020800000000131002200000000010105440
theorem epk_13 : ep_13 = edgePack 0xffffffff g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_7, s_7, 5, g_7), (m_6, s_6, 5, g_6), (m_8, s_8, 5, g_8), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_7
  · exact lb_6
  · exact lb_8
  · exact lb_0
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902dc2b606d80a05a800a00219a860210284020c16d59b016c01a4369019c267019c04d693014b05242490124049012404510a5c01a0001 0x1c5c3c140052403934e24a039180e45038f8163201578f95a3a5580552035380d4d054f8253a094d81532034b8e12d07074d8190705410110b5681d56075381d4d075149942224e81d36074b84122011782c5a0b1580452071181c45050f8683a320d81432300b80c2a03098302207078981d034f0b13001050055e015481d4d265281d4607514045e0b1682c56011481c4e07134143e160e8a836050c8a02e030a80c26040881c1e260741414204e00d34050e0702c03090055e01548894a07518153e054f41d35054c80d2a03498045e0b1682c5601148784e1a1286046161081436070d4242e030a80c2609088141e050741c24030501d38030e0045c08150143c060d04a4a039180e3e058c8055e01548414a075181d2d034a80d2603494045e0b1682c5601148384e0c128284604108143e090e82436050c80c2e070b40c1e03074074f92d2e134701d0c064f0592dda470190db23f058ed5237058cc054f4c52c0d470150c0d3f404ec0d37344cc0d2f094ac0d270548c044f0b12c1c470110c1c3f2e0ec1c37240cc142f140ac1c270508c1c1f0306c0c170204c001f 14 16383 6 63 10 1023 18 262143
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a880a00a02080020007e09f806661980660198062118025e097025c0170056195803a70e80370cdc01d687011c006821a006800068000 0x56a8028d2009c019347e0700e0d016283d050058bc0317609aeba359646aaf8d4405a6bc345014bc02974052702a490148402904151d31236032ba125640caa849510129a06514249482921070ba161641c2a858510b09202104141683825070b8e414005af3a35a706ac02d4815a702b4d054940a925812302a416046c0a8d40ca6819450327a124e40c9a84931092520a4841c1eb70390706a2c0c40cae34150070b8cc14005a82e13001498b450169260194c05494b8919691f02a320327a0a4d4062f3545a648ac0314815a702b4d054b4c4959812702a4d6047c0a8e4151902a310929c065340ca6049490328abc50824a0ac1400327a064d41c268d0490708aac104049c290380706802978052e81a55014a4949280d2301a3e05464025580caaa814e462949c518f8a10293e09274124d814990092e0125a0e0b40c128381d0b0320e0542c0880924480300e051292d01a560349c069340d229c24209474068d804af2315a442ac025480ca3019450527c124e8249b029320325c704b40c14890210703a840641c0a86011 14 16383 6 63 11 2047 19 524287
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007c27c04d848248048044244038601c000000000 0x3279304c0062f00c5d908aa0314805ab483550169c02d35d11e82a399646a0a8c40c9eca1390326a7c4c42c2c808510709a0e1141c1e858390706a160c405ae44050888b80e17221a480b410149af49141c1e80835908bc0317405af00b5d0169d20d2405a100b418e4ba0a965912a82a510149af09140caea3159032ab185442c2f0385d070b8161641c2ac50520b0a30c1401c1e83835 12 4095 5 31 11 2047 19 524287
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_13_2 (Nat.sub p 64)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x26130948d6513902d2e1b498697619518614a2349861400b4778d75f9387e0e1e3517a141e3450291dbb5a72141bb566e0e40a3f571699950661415c56569595a3e565096a465a8f95940561040a37520e1394e4e518094b42969201842569095642064093b36568f05036558d92d360640933300d8c02e020ecb130260d8982e26074083316528813816138702c16128584616108082b04928114a04138104a041181854060d010420204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 77 bds_13 (dagTraceF m_13 s_13 7 f_13) (cur_13 0) s_13 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_2 : treeBlockF 64 77 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nj_13_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_1 (fun _ h1 h2 => treeBlockF_at nb_13_2 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 77 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := nj_13_2
theorem lb_13 : LowerBin m_13 s_13 g_13 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xffffffff00000000
def s_14 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_14 : Nat := 0x111f153f00000000
def ep_14 : Nat := 0x42000000000000e002a00000000000e040c0000000011101030000000001110150000000000
theorem epk_14 : ep_14 = edgePack 0xffffffff00000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_14_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_14_3 (Nat.sub p 96)) (cc_14_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 105 bds_14 (dagTraceF m_14 s_14 6 f_14) (cur_14 0) s_14 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_2 : treeBlockF 64 96 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_3 : treeBlockF 96 105 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nj_14_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_1 (fun _ h1 h2 => treeBlockF_at nb_14_2 h1 h2)
theorem nj_14_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_2 (fun _ h1 h2 => treeBlockF_at nb_14_3 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 105 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := nj_14_3
theorem lb_14 : LowerBin m_14 s_14 g_14 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x6666666666666666
def s_15 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_15 : Nat := 0x6042602064666
def ep_15 : Nat := 0x200424000000420000044600006002200040020000604040206020000000000000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x6666666666666666 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05112881401a005002801400a004e0a7013809c04e02509280920c90248124092049024811448a04406201100860a9680d0001 0x1084c0802203e0f01e0680e05005c2002c0c0140b8098540481e0220d00f0500585c0282a012130080880182400c0a05a5782c2a41594e0a8a10524e82826c0292d0089504a4982324a1105e0742d0361581a0a40c84e0602502a118100840703e0341d0180d8070640302e014168080780203bcf34fe3da5efcd1f67687a924fd1d25e7291f244878723fbf51ddda8deb24675594fa34a5cfe51e682872d93f9049dc144ddf4266e392f6c895b2a49d70246b384f56825a9e11d3e0869883f4801da140dcee0666e82f3101595009c850463601f14c0d85c05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b48290520a4130e604c098130260444881102013e11f0380608c0104184300600c00881000100000000000 0x21a2c424508249900901f8263c25c764a8e8091b9ac363506a690d0d0189280302c060594897a892d4f2599c4b13095a592949251904a11493a21253e2467a484e48f9c11d3323664464bc4b82096b002e0c05ac0079780ca50124602270050b022170141e0289c94130162402c 11 2047 5 31 11 2047 19 524287
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cb182304608c118230460806f09e015424248090101200400610c0180208210400800080000000000000000 0xc40b984153001e5f0342e03960172b82a0f01c944b14094358976a12d5e24a0848b482f6805ace0ad9014b18275e04aba08d7010ad81f5a03ab206d580caa8132f025a803c08076822e5013c948b934172509e3103c6205c9c08a39ae46354 11 2047 5 31 11 2047 19 524287
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0130a604c0943282504a08871022044084308200c00800f845d0810c2180208400801000100000000000000 0x7f298fc510fc263c25c774a87409134221f8343a0790857a04ad401567d2a4f8539eca53d14679284ec4f9d49d3a13673264a84b81496b905e710a4e0139bc213703a6d06cd60a9a814980260504260059540a930142404838071981e32834 11 2047 5 31 10 1023 19 524287
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xac148a904e29c1382514a0941282314608c1182304608c0f15e03a1740e81d03a06c41e0300600c008800800 0x2685c870721c2a9c09a685c99072585c95152485c91152402c8f092381c030d21c54030522d3d864ea9936a44d68c5ea2176845c9f16a78569d1566c549814a5c4e9412a4c468d10a303e8b0f6282e560aa24260708a201e860760d3c824d1345c 11 2047 5 31 9 511 18 262143
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602b0d60ac1582b0560ac139251481901202404618c118230422802f845d0a00c41802084004208010001 0xb0024b9458b8450b714cb6140ac044ad0243a024b0250ad240ac2300313c0303cbf35ebe35abd356bc352bb34eba34ab5346b4342a923e8823db313d7513933135b2131b105aaf056ae04aab046aa03e8c03daa02ea9029a6022a40216d01e280129c054a703ca503ca0054a0054 11 2047 5 31 11 2047 20 1048575
def cc_15_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8205b45815805615605415215015005004c24c04c04c04824614604604604604604604604033c209a080080080080004 0x76a5eea4b5d295ba12973a4ee6495ca91b812162a3e8b47a724b77c94ef12573243b00eb5c1cd50368b0635409b2812cc8148e0294e092941a4c848d5099a81134416680248e071909631d28078209a0b94015370ad6d956da295b251b609f6b93da926b0c4c9b89714922d60bda616b482b67852ce09d9a12b302365842ca06d520d724172d02ac604c1a08b140f4301dc369184d1304a460144 12 4095 5 31 10 1023 19 524287
def cc_15_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4148290520a41292504819012024048090108e1040123040080100184300508a0140280500a014028002800 0x7e83c7e0347d82c7d0240184479a58792500b820018148495a839567b94d7794a82946819453792e151228085e7f85a7f0567c8527c04e7b84d7b03e6583a7a836468327a02e2e02a78826080227801e7781d7612875924580247225c71a54711287092456824 11 2047 5 31 10 1023 20 1048575
def cc_15_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8348690520a41482524a09412825044388110220421841005f0bc11b0284500811001843004108008410001 0x47c112200691c25c8d928468572322a11525c8a12a2b4092206910e04c0192600c1323c8bd1d45a8c22b45d14a1669cf034d8b126b989256a48b13241890a69ec5247c28b111418782f43414a1809cf804d8601f42c0e60a065030316c8152ac09a040290805c83026410132040910001c 11 2047 5 31 11 2047 21 2097151
def cc_15_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x81a7e17c17c07c07c07827807807807617417214384013e13c13a13a03a03a0362341321320301300300300300018000 0xa7259a6a51a395d9f95aa5956a49559794a869463892e16122a405ea385da304e9384aa28467c842a203e6783aa18364c032a102e3202aa08260d022a001e9f81d8f844880349d1389c9341f84c870348fa5c9eb5e9e35a9db569c35290b4e7bb4d5da3d9ba399b235702312293d9a9399a1353c9319985a990569704a96849860467b84186036930353801e15812840448001483034820449583c95034800508101c470289815e979529714e9694d85945779426d13a571369605e9485a940569385293046858459283e6683a920364a0329182e2f02a910260c0229081e7781d 12 4095 5 31 10 1023 20 1048575
def cc_15_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x86086084184051a4e14e04e04a24a048148048046144111a1000e10e00c10c00a10a0081061060060060060022020001 0x128962cc4b365251b20af58c576a02ab3f152998a7424509b8274b1136b102b540156c209d2904ab00233fc10abe07cd303aaf01b27c0caba05c6802aae01307408ab603d3f01d8f82228095160048a0450019ae00c172a08bd4045dac9aecf0d66306ab58351ab92eba89657a4ab56251aa926d50916a62ba81159260aad48546a20bd4805da882754012696085490419901f41c0c9b6054af02628012530172940b8030548001c1409403804003014 12 4095 5 31 11 2047 21 2097151
def cc_15_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08c08c08c08258208207a47817807617607604784414404214204014004003e10ba081080061041040040021001 0x2fc2b97d154be0965ec062f40297825cbb92a03c0a0740480313401892650d3b266859225ac892b5d48f6e64758f236c691ae2c57b122b588156c18a960853b022957f146bc8a15d84faea27b7412eb98969cc076e40337101503808c400d1348a89a25c2682e56d17a8e8bb1e34db79a4db8d16706836d25db612aafc936d64936a24574120948536d2293681453e8a0d9016ac60b351056a3828d4411ac408b3003a8781b1c80785a0244a024a60225281520408099028 12 4095 5 31 11 2047 21 2097151
def cc_15_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x983302604c094320630c608c05e0b014124248090101200384700c1180284500a01402805002404008010001 0xcfa48cda400193c0193cd835ed7b5ad5356d4b52d434ed3b4ad0b46d0342cf25ecea52cc23eba23dce14acd146cc93ebb13dcc92ecc129c7922c6921cb83d2d03919835cb031c0134c6124c813cc713cc6148c513cc394cc3144c2818c2014c0240 11 2047 5 31 10 1023 20 1048575
def cc_15_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01386704c194328240c8090120240480330600b0941280500a0140188300600c0180300600c018009400800 0xcf89a6304b2f8271a424ce31a7710d0b86495c1246e011f6fc8f73046b73232df0af6f456b782adbb152dd0a76e452b7028db7142db09b6604d76a25d7312d3a80eed00676602a0d011d88a267c8d35c6b9ad350d602e6ac1434c8b1a5450d212668c133440819b124 11 2047 5 31 11 2047 21 2097151
def cc_15_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40d05d00d00d00d00d00bc5bc0bc0b42b01b00b00a43a40a40a40a409839809801a01411401010c10c0081041001 0xf025cefa54c023cef028ee824ed25ceca54cd924ec028eb824eaa5cea134d895ce8a5ce82541d024e615ce59540792cf935ef8b52f825ef7a5df6a5cf525af4a56f4255f2a54f1252f0a4eee24aeda46eb242daa3ebaa3de995ae9156e013adf939cc936ba931cc926db1251c82de782ae7029e6828e5026e4825e40242b021d2134e2a34be124e1240c8124c7134 12 4095 6 63 10 1023 20 1048575
def cc_15_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686d0581b01602c0561ac15817a2e0544a05211e33c0688d01a0286408518a01401883006000600000000 0x1fe2580194400c923f6935f74950424681922c0a57a002b4ff9567f4a93f8539fb29afd13e6dc9d3f24d979264fc12e7dc968f2075f6032fa81504008bce951f3290c5234754ac362511774a8e8828730123aa529ee28cbba547b0143d60918a4a0f3a4c5e12e3a00a1cb048f3a4e799212f0971e4050f1824 11 2047 5 31 10 1023 21 2097151
def cc_15_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03e00e00d82d41d01d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a801a4180141140101100100100100100004000 0x2224508849021f124874d421c13000c9300314c8611621745005cd321614c854502114588411420f24c8389003f04c8f117a3b45a8e5166384588cd15a324528c11462e450864d39f834d8ac93a2a24d8a4931dc249684916262428949062324087856a1b156868539fc14d8684fa191398204ca061317044a99a12685013a1304d8481305e0490f81160d0428301060b0408245320714c8104f20313480806201014 12 4095 6 63 11 2047 22 4194303
def cc_15_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa85425b289441601008040200dd653214aa049241206d341a0d068228c86014080241001 0x8e9172402488fc9123e0488f41123a35c8b497228250860172110508c51723725c8d89423505c8d0142221588744d23135c8b09722725085c172100508884ea2f1368b51622c4506009321604c83c1022845889d141a424c8541320e0407084e19b12488452a1c1467084aa2412688049220130 9 511 3 7 11 2047 22 4194303
def cc_15_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408408405d45c05825805615415215205204e24e04e04a24a04a04623a63a03a03a03a0305300300300300018000000 0x99cd7a6435a984d5a60352910d39fb34d6a08f65f2399788d5d623195c52a56149868519fb1418684da4b1351140f65d0399700d45c0319684d1fe1248244d2071447f85225413c94c4d25105c9401424e018934052314588e9141a424c6009003f04c05c1024a25c9249517c1289200a24702496496a5825695c93a5624d864915f724270c8e99c23695457a5215a93c55a4c15292c51a191459184f9b913a9144d9811329104b9f712d1ec0764301990805418011 12 4095 5 31 11 2047 22 4194303
def cc_15_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686c0d61ac1582a0d40a8140a804e19c1382704838c318211401800f845d0a0140280310600c008800800 0x9f81223a1445e05527915c9dc5727605000c5523a4509c4932702405e09718a13c67c4d0031241405427d4599f11467b35d9e8d567325d9ac96a782569d49567415e9cc5767214e93052a6f1467f450a6e13e6ec4ea6d13660c4ca6c12e9ac4b5650595341447d01d9a806669015068046660389940d26325c9889421d134 11 2047 5 31 11 2047 22 4194303
def cc_15_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80590ec81640aa25406a01500a8050127053419a04912481240900a689300941480a401182842400a0010007823c01e00e0401c 0x8c51629f04ca781029835c5dc9529c028a6c0919f134a60935e6245a5c0aa960266304c1d412c6284f25a13a87c4d9d412ea484884a158aa5166a7451a94d76a4355a8c97aa225da1c9566b25296492a1e24674c8f992232a8455a87155a8053a5214aa7451a00142a684fa9913da544f1bd13aa504da93135a444d189132a404ba6b12d5981654e0512040768f019a380541d0118744d1b114400cd700315ca041401c45ca051704d05ca0452676141a1d17a6c45da30d76643598ccd568b351a28975ea2596a895689251a2057a7415da2053a871499e050a751419604ea1b1367484b991122a1817a8505da101706805913015683052a0814680050 13 8191 6 63 11 2047 22 4194303
def cc_15_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d0240b200900480240120090043161810c03f21f00f807c03e01f00f802d4160090848020110006082821010608108002000 0x2c025cafc952be128af4490ad024ae4572b81542384b2b7018ad8052eb35eba8d4acf34db34d2ae8346b98d16e525eb90976e325cb7496adb256b68956d7254b4494ad024eb3c936ce23eb348f5c413964c4c5d612db284aac9129b204a2c5126b10496c11245e4484e002daf00aabb029ae80a2b5026ad0096b30242340869045e9cd1763c34dac4d26b0345980d05b024dabc926ae245788906a315aa88566881569cc54688146a845145204dab4126ac04519010631144aa8122a8244a989529813c5dc572791449dc5504d05c070141fe138 13 8191 6 63 11 2047 22 4194303
def cc_15_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9843610fa6ab41a0c26030180c060275309148225108832980c060300f45421100100000 0x2e24a970928b80925be0a2de0496e250b65265ac972cb25163124afc14570092d949d6c242b592e5aa4a2d424969828b4812006910034696625cb2d2a336492be0515b824b1cae58c5517c2595e818ad80a3008c1c527110138b0d27584909c525312121 9 511 3 7 10 1023 21 2097151
def cc_15_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0145280500a014024248090118630441843082104208406d0c09231c4380608c01422800280000000000000 0xc34d3b0c34dbc8d16cd342c2497b0825ac1c95b04252c0c91af2245c088facd23d7704b701129c00495811213980b6ff029bf809494021bf0522fb144be8122f9044bd89700324c00c932f845ebdd16af5456bd114af234eb38d36f324eb40936f323ebc88e6e8232b988c6f114d6e4525a1145bc0506ef04d334124b5045bb810620124b64952ec148b0c492dc234b08492e924cb9c932e2254b304a2c7124b000a2b9024 11 2047 5 31 11 2047 22 4194303
def cc_15_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5706e05c0b05602a1540a81502a0540a81296504a0370604b09602c048880900200400610c000c00000000 0x190038c7c1a5ec9731c2718d934bd922632523156b18a3506911e6260f31206190b5ec79ad63ad5b1a6a58134eb3da6e3097b174a586a4ac3124de691acf48379a36c0d1ab504f716273889356dc98b8c4a5942425d83dc401ce1e0d4cb06374a34b9d226165230a2896e23cc181460a092d64b9712545f0943364908e05056824 11 2047 5 31 10 1023 21 2097151
def cc_15_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219019009008e15ba5a05815805425024c24c04a14a04814614604414404404024004004003c205c040040002000000 0xc971774542801533e45ecc11774635dc78d66f5355d0cd474134dd00d173f25ecd09773f24ecf892737242cd49073d15d6f4565aa155cf0546a41499e85073b05d34c164bd055ce81456c04d5501173825ccd897326024630521b114400c95327024b70900032346284f0b0024c9c5709912cc9c93726245cccd772f35acdcd5b35355c5cd3aea342cd097b3325dcc893b0424acc491ad1242cc08fb2f23d7c44f59d1357884b72e129cb4495831213a00b72c02acac0a72a028ca409b28025c9409098021c8c12322044 12 4095 5 31 11 2047 22 4194303
def cc_15_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00ce0a50924192049022891408a041120030003d11d04e027003801c00d046803401a00d001940c006003000c30600204082001 0x1b11447cc8f19f134c648faec2327cc4b692125630d3178450a985635a04cd64102a63497b8d075703ed580c89a05cd3117b3345dd94d7763355be0d3760349d7cd171a341d4496b50259cfc95b33251cfc91b4f245c608faeb232a945667b1516c05375e14ad745275c148d6c51b58145d54511bb1417c84b59e1255b4175550552fc13754049d4c114cf041ce0913362542640a0b0024d44d7b5035dcf8d572f352d3c95b3e255d3893b0824ad3491add242d308fb2f23d7a84b74b129d28495891213a80b749029d200949f021b88d5345138d104d342044b891400335c 13 8191 6 63 11 2047 22 4194303
def cc_15_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf598320e40c4378ae0d82ac3582b0541a8150290d20a41292504a0849082100fa1c02885008110020011801 0x38d45eddd1778e35ede4d778e34ee34d277c342de8d078c25ee2c9778a25cc20966f5255e2494b86251e0c9436324dd009178215d94856633155e045478005d4a416518055dfc1477d35cdecd710204847c110033544000e11003400cd121d1347f88f23a350aa05636f03cdb80c2a82498bc9076c02edac08b7845ddd916b7c456de91577935ede0d777734edd8d371a23ddd48e774235b448c6a71599f05466013ddcc4eb72139dc44e370136db44d76a1347f44c53803dda40e7680353e40c6d6454d9811364250b58d7362038d840d2f625c 11 2047 5 31 11 2047 22 4194303
def cc_15_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc75806f0da2ac5582b0560a83486904e29833026019a2c250490920240404801001082004000400000000000 0x39a45ede11779d35ae70d678e356de0d478e346e6cd176525dd04956f824dea0927a7245c109063c14de98527a51459305051e04de9012ba3049e88123a1046e801179f04449c1077d344decd52f625cb70941fe1388744d2313584400d2aa1499f85050023ce7517b9c45de3515776452e6cd5b8d355e68d3b7634dc788f799239e608d6dd231aa45667d1519904f797139e584d6001314f00f79503ae500e793038e480db91035e400d0ff03100cd700335cb71172f625cd90d72e2254e200a387024d90936d8245e140ab84026 11 2047 5 31 11 2047 22 4194303
def cc_15_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x230841ac62502 0x16b25c47c22204d336629ba1145 5 31 2 3 10 1023 21 2097151
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_29 (Nat.sub p 928)) (cc_15_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_15_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_15_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_15_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_15_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_15_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_15_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_15_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_15_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_15_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_15_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_15_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_15_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_15_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_15_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_15_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_15_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_15_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_15_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_15_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_15_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_15_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_15_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_15_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x1cfa49e7d22f3e5279f28bcf84ae7c24f3e1239f08dcf845e7c22002d3f908bdc845de41ab720d3b90473c8235e409cf204d790075c8039e401c7200db9006bc8034005a5efed3b7f693bfa5edfd2eefe9737f4a5c3828e1c126fe94784055c2026dfd286fe5777f2a3bf85ddfc28802d1f7d6b9b4456dedae6d1157686bdb435dda1a76d0d3768473b4235da09d6d04e768271b4136db81e6dc0c36826bb582edac116d04d368073b4035005a1ecc113536bbb2250d4daaec20e361069a9b49d4da2ea652b53293a9948d4ca36b213359081a9945d581f6ac0cb53289a9849d4c2280293f486bda435dd212b69093b4848da423ed2094e9049748053a402500525e74d7744271a2134ce9a8e841133a69b9d345ce9276749273a2bb9d151ce82ee741440148f9c25cc95ab66c973256ab92a5ec952ee4a93b2548d92a3ec951ee4a4a72524b9282ac9414e4a0a32504d92825c9926e4c9172504800a43c88246441130f6bd8f838c7c1a61ed6b0f6ad8d938c6c9a61ed4b1929187a5ec3d2961e4e7126b189350c481e6240c30f26b87839c3c1a8028fefe69d7f34dc28a4614512fe4bd7f25abf92b60a0a3050497f252bf9235fc8fafe2537f125bf814dfc094014777c948be4a25f2122f90897745ebba2d5ec972ee8ad77452bb91f5dc8e6ee29b77141bb826ddc1040146f76148acdaf566d4ae949959b46b9d26566d16b34bd59a5dacd2e5bc952de2516f124b78145bc092b34b56e250acd2b566956d849d6c242acd2a5a4972d225169124b48145a4092b34a559a4eacd26d668fab347b65a5cb2d2a5664aab325359928b18ae58c552b324d59925b092758490ab32495ea5caf52a57a4a2bd2495982aacc14d660a2b62b95b154ad80c56c052b304d59825acc120028ceac69356345ab124d58916ac09356045004a7d541228e8b354244a3a28d4c9528e6bb47355a392f51c9768e2ad4714ea782653c1028e28d4d828a6c1251c4fa8e27b4b24da581552c09a8e27947136a389ad2448a8e2694712ea380cd1c054012974035da01a8d00976804a34014ea00a4d0017a800bb4005ca00295001468129340050004a3cfc122698b334c519a5aecd2d56792b934a569d8ae4ec142694ab3495e9a4aecd253a70499382409a4a34d24fa6926d3492e9a496cd20666902a00943971af4ca0e2650692e35a9892e4c49425c6ad2e3529711ccb88d65c0732e0350049fcb44d2424b52125690927484936422bd2993c94c9a48456a500b928050908ab49a0624d02921152908a348e972474a92382891c124844fa4226d2112e9080cc84054012771ea488f52247a1223d08905c5e82e2d474d720b8b305c588d12e468942340b91a05082e2b41714a316b905c518bc9b4171422c8b11645082d274169360b49913c5889e2841690a0b4831212682d2043f1421f4811013087c9241656a1c6a10e13082cab4164fa0b2730ac588562842a532152810584e82c26c161320e8b1074508392641c9020b0850584182c200024de09298faa4681ca63ea915f52bd0093c8049a40206201028fa95a7d4ab3fc4b1f52a4fa94e7d4a6bea4f9f526cfa92e7d496bea065f502a009337cca4390d79c86a4e425e7212ebdc519c84b8f58287ac12390969c84ace4255799273cc909c84a8f182878c12390949c849ceea5c7752a3ba0a1dd048e424a721233ae971d74a8eb82875c12390909d44b8ea134720ad390559d04b8e8254720153900a5c8050e595c72caa390099c804ae402400497b66d39c5468d9b426cd25384901b348cd9a3e6cd1eb66579b32b4d99566cca9366539b3294d99466cca13664d9b325cd98196cc0a8024adb1288cb35e659ad356d71ab6a0d585c6ac2832cd59966a4cb34e659a5345161a28a0d124c688263441019668ccb34267d2432c979964a4cb14a66d2032c5199625ccb1296581eb2c0c40124eb8b4e5c5a12e2969714acc813c5c51b31c4f17146ac61485c4af3144f1712b4b8956610a630851184030c20145c4a92e253971294c02405c4a32f45717a2a8bd12c5e80c2f405171284bba5c5dd2a2e24f97127ab892e5c496ae20657102a009235a1a4ad0d15684bab42555a124ad091568292b414500427ab69655b4a2ad95e56caeab61595b09cad84656c1f2b60d95b05cad82656c0f00212d506baa83515412eaa09455049aa8245540aeaa05455009ca804900423a7e9653f4a2a605c4fcab2941713f2aa9f85e4fc2ea7e1393f08c9f83e4fc1b27e0b93f04c9f81e4fc0e80210d326bc9935a4c9ab2724e139268993524c91ca648d532272991354c82d2641580107e9095e484a92425392129a9085e4a81e2540d1210b490856484292421192107c90836484172420992103c0083b47c222171790b8b48ca5c46528232571192a085c5642e29216935144b88a25442d20a165350b2828834842c2f21c1310b0a48583e42c1c8020dcef2b48405c3bcab20c130ef28c8204c3bca2a04120ef0bc8001c3bc2d1de158fa0787d0343e8161f4090ef0a47784e3bc269de0f8ef06c7782e3c92c1e4940ef04c7781e3bc0e8020ccde4bc759283ac921bc968de4ac6f252379271bc928de48c70a5c3852a1c24a0e12486f242378949bc4940105e6295a314ab18a528c528c6293e3149e98a178d40986a0443142d18a158d0058680243142918a138c5094628463142118a0d8c505c63a5831d2818a098c503c0082b301a4180d10c0290601442a5af152d68a96ac54b522a5a7152d28b68b05b4502d8a616c500a968c54b422a49e9524c4a90b4582502a42b152128ac480562302a4231520b8a90520082729c1e10c4d8a5078431352182f10c174860b8500542182d10c158860aa4e0262182a13217099038430522182712a170950a84304a2182311c1708e0a84702c2381211c070860844303e2181e90c0b88604c4301e21c2a10c074010463695e2089e1044d06d2b4369561f8a60fc5106d2a43694e1b4a50da5186d2843ba5c1dd2a0da4f86d274369361b4990da1786d0a43684e1b4210da0e86d06c0081f150970a84b4540bc2a05a1502b0ca0f0650682a052150270be1705f0a82f83c17c1a0a81285408c2a0421501f0a80e85406c2b85c15c2a0a80c85404c2a01e0040d85e9782f4b42813c0bd2c85e9604d0b817a560bd290944f02f4a217a50119ae08cd502f49c17a4a0fe2c07f1403f4981fa400fc2605e9182f4841d25c0e92a0740902f47c17a3a0d1ac068d40346901a3400bd1b05e8c8314a01781e0bc0c80205c022bc01152008a700450802274011360992804c0b00224c1202c008928041781e0980f0440781e03c0d0020b40e0500082b0041480209c0104a0582002c0c00208c0885c0442a0220f0110680104203c140040f802074010360202e0101500809804044008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 937 bds_15 (dagTraceF m_15 s_15 7 f_15) (cur_15 0) s_15 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 192 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_6 : treeBlockF 192 224 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_7 : treeBlockF 224 256 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_8 : treeBlockF 256 288 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_9 : treeBlockF 288 320 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_10 : treeBlockF 320 352 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_11 : treeBlockF 352 384 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_12 : treeBlockF 384 416 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_13 : treeBlockF 416 448 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_14 : treeBlockF 448 480 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_15 : treeBlockF 480 512 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_16 : treeBlockF 512 544 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_17 : treeBlockF 544 576 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_18 : treeBlockF 576 608 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_19 : treeBlockF 608 640 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_20 : treeBlockF 640 672 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_21 : treeBlockF 672 704 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_22 : treeBlockF 704 736 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_23 : treeBlockF 736 768 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_24 : treeBlockF 768 800 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_25 : treeBlockF 800 832 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_26 : treeBlockF 832 864 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_27 : treeBlockF 864 896 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_28 : treeBlockF 896 928 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_29 : treeBlockF 928 937 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nj_15_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_5 (fun _ h1 h2 => treeBlockF_at nb_15_6 h1 h2)
theorem nj_15_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_6 (fun _ h1 h2 => treeBlockF_at nb_15_7 h1 h2)
theorem nj_15_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_7 (fun _ h1 h2 => treeBlockF_at nb_15_8 h1 h2)
theorem nj_15_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_8 (fun _ h1 h2 => treeBlockF_at nb_15_9 h1 h2)
theorem nj_15_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_9 (fun _ h1 h2 => treeBlockF_at nb_15_10 h1 h2)
theorem nj_15_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_10 (fun _ h1 h2 => treeBlockF_at nb_15_11 h1 h2)
theorem nj_15_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_11 (fun _ h1 h2 => treeBlockF_at nb_15_12 h1 h2)
theorem nj_15_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_12 (fun _ h1 h2 => treeBlockF_at nb_15_13 h1 h2)
theorem nj_15_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_13 (fun _ h1 h2 => treeBlockF_at nb_15_14 h1 h2)
theorem nj_15_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_14 (fun _ h1 h2 => treeBlockF_at nb_15_15 h1 h2)
theorem nj_15_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_15 (fun _ h1 h2 => treeBlockF_at nb_15_16 h1 h2)
theorem nj_15_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_16 (fun _ h1 h2 => treeBlockF_at nb_15_17 h1 h2)
theorem nj_15_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_17 (fun _ h1 h2 => treeBlockF_at nb_15_18 h1 h2)
theorem nj_15_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_18 (fun _ h1 h2 => treeBlockF_at nb_15_19 h1 h2)
theorem nj_15_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_19 (fun _ h1 h2 => treeBlockF_at nb_15_20 h1 h2)
theorem nj_15_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_20 (fun _ h1 h2 => treeBlockF_at nb_15_21 h1 h2)
theorem nj_15_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_21 (fun _ h1 h2 => treeBlockF_at nb_15_22 h1 h2)
theorem nj_15_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_22 (fun _ h1 h2 => treeBlockF_at nb_15_23 h1 h2)
theorem nj_15_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_23 (fun _ h1 h2 => treeBlockF_at nb_15_24 h1 h2)
theorem nj_15_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_24 (fun _ h1 h2 => treeBlockF_at nb_15_25 h1 h2)
theorem nj_15_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_25 (fun _ h1 h2 => treeBlockF_at nb_15_26 h1 h2)
theorem nj_15_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_26 (fun _ h1 h2 => treeBlockF_at nb_15_27 h1 h2)
theorem nj_15_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_27 (fun _ h1 h2 => treeBlockF_at nb_15_28 h1 h2)
theorem nj_15_29 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_28 (fun _ h1 h2 => treeBlockF_at nb_15_29 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 937 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 937 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := nj_15_29
theorem lb_15 : LowerBin m_15 s_15 g_15 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x5a5a5a5a5a5a5a5a
def s_16 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_16 : Nat := 0x101a101a121a525a
def ep_16 : Nat := 0x20042400000000000004040000a000a00080008000000000000000010101010121002000000000000000000
theorem epk_16 : ep_16 = edgePack 0x5a5a5a5a5a5a5a5a g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20d9028914019e0ce067013809a0cc064092008e0c6063011808c04602301180881420a1010418204101f84fc07e031380e0001 0x7c901223e234644412884231003a1e06c3a078080e8192c022500c0d0301a05834162782a490282206814134980a0503016058140d080140c020220312c05060328f861190b94e14284244f844990812a0f24c1c12824230383a0406c06078080ee6b4fc86978ad1f05a1dea4fbc4977691ed121d823faa47d508ee9d1bd0233954652853e4ca5c614a8928efa519eca1bd13f77276da4e9a09baa93653266a04bd3c95a71274d2469413d2425a30473f086740fcdc1d990372f066580bcac1594027270464c07c940d8e0191b02e3404c04088001f 13 8191 6 63 10 1023 19 524287
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1e0e0e0bdb8b89c989898987c78715b58584a4140402b282119181109080100 0x9810f9ae7ad53c271d9344808720f3806900281c106c9335481a14ccca00a0411241882cc0125c4a2d2488120a89e524c0f020e92c08903e0d0d038281c 8 255 3 7 10 1023 17 131071
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x98a51942508ca308c2308494d501314c13044910441104411038cc2300c02889124090204801c407 0xbe4f2b8300a8f2e13cb64c2c12eae48b3b4acad1b223ea88f7193ec44cb012ebc48ae83e400e6d032b20c6b030a84b29028a2092614896510b810440a070209057239502c040a8101a040a1208a1322044860f21034820b20024 10 1023 4 15 10 1023 18 262143
def cc_16_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa09db741c16c5b06c1835c561581605454150140500aa280a0280a01545014041100310842000800 0x200973f9228869cf8d361d26b2a458625d0848a0c27110498208502105f8203e12c71268c8911e49e3c1345f248c2491cc20028307647cea8c9d0a5391467126cc84d5c096b79256e0320e045b12635a4064270d4131a420330405c060b60c1849e2c030 10 1023 4 15 10 1023 19 524287
def cc_16_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x90a40902318c2308c2308854e4c5214812044510405002208020053140410c430048010000000000 0x2711e4b8249c4892e5127d26cf2459d47d368f644a54214675274bc4da68954c926980552c0988c0c8c01190289109503420478309247d228ca40a344145742751c4da340c870118829116172282842920800810a931fc2006b4c 10 1023 4 15 10 1023 19 524287
def cc_16_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c612842108421084210842106d9b06c1a15cd705c1705c1612b0a024481200711c0701c07001c00 0xbf06180522f8a25d24cb9489704a2dc925b028b5049640826d2059938b126958082bda557346a947d368f648a54314676274c04dab495559262403232046a51e4ea4c9c47936d32992e52a54a425146492881450824 10 1023 4 15 10 1023 19 524287
def cc_16_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9898989898986e686868684540401d181811020000 0x1a6923492268948d02899e123382257a4ccc271964d3281c64834c74b98c942b91e3a158652a986083109c61134 8 255 3 7 10 1023 19 524287
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_16_6 (Nat.sub p 192)) (cc_16_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_16_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_16_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_16_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xce9233a44ce5233944ce123384401d3f2538c94d32438c90d0074bc69731a5001d1f0938c3083093401d0ef948bf0c2f9440193c064b0191ed64cb5912d528b5492d428b50900643b14e2c820b14d0063fabd2aaf46ab4aab020ab498063ea98f0063b018de865ca19528528a14928428a10900633969365a45968fa7244968f6592a9649a582a975125826018c8054f0152e363e8d8ca35468f0c235368d064054a8a17228500151dfb4e7e935f92e85931f9227e139f8427e105fd2e7f489f84001519f12c0150c053f784f1e134014edba3e6e8c9b94a73101b9466e4d9b92d6e495b819014e9a64c69901a44c69100053756d29984056d195a3e564f95932614f1592e5f4f15922560f96d3c5b4c15832560c55d2e574895830014d9512c014cd442851090052f014ac05270148d2d484b510044f0112d1d5c475400447401310044400f10034400b100240110cef5c3bd50ed383b4d0043f380f0e034010ecce4c33900cd4c335000437300b0c024010ccb5282d490042f010aca53c294c004270108c041f0106c763e1d8c8744a1d118743a1f48074361d07804190105c0413028f80a3202538553c15490094213930093e024c8092a02498084a0a1002c2c0b0502830021182044020e8152c050c0083602078081d01044001f 8 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 212 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_2 : treeBlockF 64 96 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_3 : treeBlockF 96 128 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_4 : treeBlockF 128 160 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_5 : treeBlockF 160 192 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_6 : treeBlockF 192 212 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nj_16_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_1 (fun _ h1 h2 => treeBlockF_at nb_16_2 h1 h2)
theorem nj_16_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_2 (fun _ h1 h2 => treeBlockF_at nb_16_3 h1 h2)
theorem nj_16_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_3 (fun _ h1 h2 => treeBlockF_at nb_16_4 h1 h2)
theorem nj_16_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_4 (fun _ h1 h2 => treeBlockF_at nb_16_5 h1 h2)
theorem nj_16_6 : ∀ i, 0 ≤ i → i < 212 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_5 (fun _ h1 h2 => treeBlockF_at nb_16_6 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 212 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 212 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := nj_16_6
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaa55aa55aa55aa55
def s_17 : List Nat := [0x55005500550055, 0x2211221122112211, 0xa050a050a050a05, 0xaa550000aa55, 0xaa55aa55]
def g_17 : Nat := 0x15001502150255
def ep_17 : Nat := 0x200024000000000000000400000000000000000000400040204020000100010021002000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaa55aa55aa55aa55 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xaa55aa55aa55aa55 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40d1068814019c14e026832c2940ca0250120290047063811c08a14502203100880420a1010418204101f84fc07e031380e0001 0x64b008940e2380f088200506526050340b0281005055200a23012068201003c18068440b06014080200c03044050683653868a10c13e172642c4a84c930884a0e08c180e8241b0382e0404406078080ee634fc76978cd1f05a1dea4fbc4976a91eb921d523fa9477448de6d19cd14f992972452a3ca3c394685287084fe0c9dbd93a7826eda4d9ac99b412f5d25cb64ad6893ac9234f2449413d2425a3047430867c0fcf41d9d03737066680bcc41595027290465007c9c0d8f8191e02e3a04c04088001f 13 8191 6 63 10 1023 19 524287
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x996429024088a20845e3781e0709c06c583601715c161581603dcd2304b1284a0244902408120008 0x2135c82d5201387e4d0c010480a0602078531d94016040b920720b1c0246c4a1a92410040b120660b190242a040a01060d617b505cd216b40584f1593026041082808081012c04480801c16070401c4c1292846480e91836440b9082240078101d 10 1023 4 15 10 1023 18 262143
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa05db741c16c5a1681a064590641815c5705c0f8384e0380e0254721c07014850104130040000000 0x401ccc52b2946c64eb1136b84ba892dc206b0019be062f01642046e12ca44f28a3cae102a03010062c14aac51aa93aa64da912ea24b6801908044e0109cd226b4498522594436041302822082415c8e540801034482282c88090c810 10 1023 4 15 10 1023 18 262143
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x801f17c1785c17050d40501404892048111441104406b180511405008c2004410040010000000000 0x7e0310452a00a33f9367326afa4b954913e0190c022e64e1e8263c84076280ea1002d1e3bb4a7468ce68f9b11eb193972262e20f8901cb80326f062dc0c1b096289306a050d20919c0c32018 10 1023 4 15 10 1023 19 524287
def cc_17_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2709c216805f1785e0745d0705c052140501134411044101401004005b140410c4210802004401 0x142972812a4f9289e2493a0a270124c1448e4a8201025c184a8189828d1c516089d4b1369425cb048a4c0c888118e2912217240280834c8e69d0cd363526ba24566293185062c27130498a0851210620204312c7f268e6912042005830 10 1023 4 15 10 1023 19 524287
def cc_17_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9cabab8b8b8b8b8b88e8888888888885e585851423230303030303006000000 0xbf030c0148be1446612c58120bb35cba350b915cb8150b705cb6050b424cb3244b2128b1124b0028af024ac020ad138ab1346312c55120a8458a7450a614ca5140a404ca3040 8 255 3 7 11 2047 20 1048575
def cc_17_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c78f1e2e58b162c3c4681020320c000 0xd0148cf144ce048cd044cb138ca134c9038c8034c53408215874154c3020c5454c4138c2134 7 127 3 7 11 2047 20 1048575
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_17_6 (Nat.sub p 192)) (cc_17_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_17_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_17_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0x66948cd2899a123342200b4fc8271904d3201c640340169602d1f0a2a61138c3041844d005a1df148bf0617c510052780a4bb66b96cd42d8ae5b150b60b96c1400523d7a4caf4895e4a2bc9257828af0480290eac9c56020ab268028fc051dd1c58a38a1465328ca05184ca3080028de712e4e2549c2513849270144e024014660253c04a5c994697061264da540c4992e930320252a402e480500128f10d3a2126c41418809d1010a2020c40400128d0c4b004a18093f01276f852a04203e1467c26cfc061f0973e01901274f2131e420009376e694ea501d420373466e47cdc4c5b81f370326e062dc0c0049b3612c01266d20a1a4120092f67030bc52978a3320185e274bc4d9780d2f0195e030bc05804972e12c012560249c0491a814a57080a0519409d2a0305026ca04b94096a80190124496d212da2259484b2880213c0425a395c472a00211d101622024010867ed70fdaa1f9383f268020fc041d9d94c3b280020dce0161c024010666a4a0d4920082f3205864090041595b582b6a056d20ada01593c2b2600209c04118081f010364012880231003a2006c400b880111001e010320205c04098e2380229c0450865260113e02264044a851200a2300224c240d00825078400f0600411834220103a0a06014080081b040180205c0a110141a010220203c0407404088001f 8 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 209 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 128 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_4 : treeBlockF 128 160 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_5 : treeBlockF 160 192 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_6 : treeBlockF 192 209 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nj_17_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_3 (fun _ h1 h2 => treeBlockF_at nb_17_4 h1 h2)
theorem nj_17_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_4 (fun _ h1 h2 => treeBlockF_at nb_17_5 h1 h2)
theorem nj_17_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_5 (fun _ h1 h2 => treeBlockF_at nb_17_6 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_6
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x55aa55aa55aa55aa
def s_18 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_18 : Nat := 0x110a152a110a552a
def ep_18 : Nat := 0x400000000420000044200000000000000000000a0408000a000811001020110000200000000000000000
theorem epk_18 : ep_18 = edgePack 0x55aa55aa55aa55aa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028013c19e04e06683340980cc026013009413f2df80f817a0bc05e00f007803c01e00f007413a01d00e4172031200e0001 0xf8241c0480809010120ba38142522648478250e8461b074340d864168c02a1604c2a09448120801e0203a200700c160112c080880e0d010120604a0b08c140e8241b0302a0504c06078080ede34fb969770d1ec5a1d524fa54974891e8521cf23f9b477348de4d19c814f8f2971851e14a1c113f81276fc4dddc99b912f71256d849da491b404f67096c21298023ad04658086ae0fd581da783a4e06e880d90819a082f3e0565e0a8b81393026230464007c440f0781b0e02e1a04c04090001f 13 8191 6 63 10 1023 19 524287
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x94e4188a2084610805f17c1f07c1f0749d0704fd384e0380e0380d1340d016050104310c03000c00 0x504d2004c7e111a034660d0202c760d128344a0d1a01d6605420247a4b5e12574129c846700f5b83a6c0d9a835640d1882650095801e0c0494028540c16a4a589195a3a528d9412e484b4c0294e085283448071113c424d01020 10 1023 4 15 10 1023 18 262143
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9826094650761d0705b1685a0681a0681a0645184050040100388e0344c1300c00a8200440100000 0xba8d2fb4eb2d36f24d94916e14d58514f049b6106c81ca60d24944a2092a84aa811a9836920d5b82aa409a801e1404a48389853258404a8d1293c9ad2a5346928fa1a3d904f549358e4a63121360e62831860718824 10 1023 4 15 10 1023 18 262143
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84a108421084210841b66c1b06c1b059542501404c530394e0380c22c4a1280a0280a02441800400 0x100131fc203e95c7c2a8f64f1e89a3c81878028ec971d52a1e83874050e6090600e0301004248e0d21bda03703c6d060780a1ac0c3501466088be5518c12330465f08aaa0e9941b1d02a6404cc407830092f848 10 1023 4 15 10 1023 19 524287
def cc_18_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xeae1e0cbbab8b8b8b8b8b8878080726260605250505050505026202012020000 0x1400e27c1a12834470893a0a270121b8482908932972612a4b928962488c11254144a0249209122110780e060108e0b91a1422ca64514489279104d21c0c4301484071060d06c0e05010 8 255 3 7 10 1023 19 524287
def cc_18_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0c2c0c0b2a2a0a0a0a0a0a076707070707070464040404024121010020000 0x2f8245e844bb071740d1542c25054b74716c8d2d49c5a134b3071640d2c1a457b44ae2915a512b02455844a9251504929c14530243a0b0581528c1451024 8 255 3 7 10 1023 19 524287
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_18_5 (Nat.sub p 160)) (cc_18_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_18_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x2f448bd110074fba0e2e83401d2c0747b28e2ca34b24e2c934b20e2c83401d0eaf48abd12ad48ab512ac48ab110064fa64a29924a60a298240192c0647a20a288240190e7c389f0d0063f9c0a27024018ec0637949725254944a25124940a25024018ce444891110054f0152e345c8d1400547865321944864f219348606218140150e0c38830d0053f014edfc4c7f100053778571e154784f1e13478061e014014cdce5c73951cc2873090052f014adb7486dd01b43c6d0c005276a061a8140148c044f0112d8846620d9882663091881e0112804475bd396e4d5d8d16d4d5b1040446590700443010fc043b501294046500d9402651091401e010e8043745d292d4c4b1011746458f9153d454a51521450c40436430700433010bcfc4c3f110042b304b4c1253b0d0c04a30118c03d300e8c036300d4cc1d33054c03430098c01e010a80427279289e46278e8a830278d89d2e270840426250d0901c0108c853c214d0041f1f090484a121187024120e84836120b4482a178e04826120944d2913484482401078401c0106c04170104c084a02118083a020d81c44070d0082a02098102402078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 191 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 128 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_4 : treeBlockF 128 160 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_5 : treeBlockF 160 191 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nj_18_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_3 (fun _ h1 h2 => treeBlockF_at nb_18_4 h1 h2)
theorem nj_18_5 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_4 (fun _ h1 h2 => treeBlockF_at nb_18_5 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_5
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaaaa5555aaaa5555
def s_19 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_19 : Nat := 0xa1515020a5555
def ep_19 : Nat := 0x20040400000000000000000000a000000080000000a0404020a000000001010020000000000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaa5555aaaa5555 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2fc0fc0fc0fc0ec4ec0ec0e42e40e40e40e40e40e40dc2dc0dc0d42d40d40d40cc2cc0cc0cc0cc0cc0cc0b4606c001 0x1035c1f6a83a170702a0d83c1a068309305d200885c100a81c4f0349a05258094a00e170182a0284c04088060f0081a4634f896970cd1e15a1c224f834970491dfd21bf23f7c47cf48ede51bb923362464c253d78a5ad94754286a64fd409da4937422667a4bcd4969992b3224e56494a4919404f270964c11c84218f03f190762c0dc54198a02f130562409c3c118601f0b0361005c04098001f 12 4095 6 63 10 1023 19 524287
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x841c5701b16c1a1681a064518441013c4f0384e0380d1340761c0611806014441100400c40300000 0x20a5c8095161347e0a1f0246e09171246e511e24d76915d23e728c9612668495c02a6c099a134584b171245c4c18a3e608c9793a5a4d9612e544b5513c4a1011824461112954480f11034 10 1023 4 15 10 1023 18 262143
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xdad8d8cac8c8c8c8c8c89e8a8888737070706968683730303030303006000000 0x6013cbe26974172e0285a14cb2289604f2b89a56018aa028c48f1c9182f234a4279444d170924f4589c8a13493261202d124960992810240ae471548c279144d2200c43014 8 255 3 7 11 2047 19 524287
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x90640811f1785d1741d0741d0741d059d514c9304c12148120390e0380e0344d0340b202c0000000 0x37240f68fb723d624b7e9255c493da3cde933734cf0973ba54ec4a3a924e80a39824d84935924ca0917124d85335944ce0632014ce4932944c80538a4de09177a3edc8f5c92dda4ab5126d24974124cc0ab1826 10 1023 4 15 10 1023 18 262143
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x2850a141a30608902024408102040802 0x2412447a448e0911a1122c1c45034884b90e942041440024 7 127 3 7 10 1023 19 524287
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_4 (Nat.sub p 128)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x46a488d4891a122342200b4f8a071140d005a5c3a5c874a002d1c05a180a4f014960291e00144002401486028fdf49280a3e7b478028ec051bb9a5c734a8e64a1cc923982873048028cd8d26b1a456347cc68f58c953594c6b288c64998c92b192467248c60a990a2320146304c028c804a7af93c5f2680252d702e2e0500128eaa53154a22a93c55268aa061540a009430127ea24f1449a0093b4a8b0951412926252404a09894100049ba195c432a8864f10c9a2181843028024ccf92e1f2543e0507c09004979b24d3648a6c8f8d9191b02a372886c09804969a134012560249cb11f162322c2745c4c0b09b1612e0124a544f004918084f010960211c88aa1103c23088440d004218fb5c1f6a8020fc682e0d0541a078340d0041d8ba4c17480020dc04198082f010560209c402e08054010461a4f0349a0081f0103612960252800817020b80415008260104402078040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 145 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 145 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 145 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 145 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 145 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_4
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xc3c3c3c3c3c3c3c3
def s_20 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_20 : Nat := 0x103010303034343
def ep_20 : Nat := 0x200424000000000000040400002000200000000000000000000000000000000000000000100010000004040
theorem epk_20 : ep_20 = edgePack 0xc3c3c3c3c3c3c3c3 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8606e370b85c2a550a0d026330984c2251080bc5e0e1703443801 0xb02469309244882478386a44534048303a441010204c1124aa4aa2469a3e8232714e6142593a4136302d282518190811001f 9 511 4 15 10 1023 16 65535
def f_20 : Nat → Nat × Nat := unpackForestF 0x1609032506460c7d1912212063278701539b2205420a749d0121805363c8810b4212904c08322490208801f 5 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 23 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20 : treeBlockF 0 23 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 23 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 23 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 23 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := fun _ h1 h2 => treeBlockF_at nb_20 h1 h2
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc3333cccc3333
def s_21 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_21 : Nat := 0xc1133000c1333
def ep_21 : Nat := 0x2000000000000000000000c0022000c0020000c0000000c020000000000000000000000110000001000
theorem epk_21 : ep_21 = edgePack 0xcccc3333cccc3333 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x221108844203008040200f1783c1c2e068b403801 0x693440442a30183c824d7a4571496141584a5046483e3832302a2026101e0812001f 9 511 4 15 10 1023 16 65535
def f_21 : Nat → Nat × Nat := unpackForestF 0x64d1914549d4d0541112844610fa04410c842a58c042630f041e104801f 4 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 17 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21 : treeBlockF 0 17 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 17 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 17 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 17 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := fun _ h1 h2 => treeBlockF_at nb_21 h1 h2
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x3333cccc3333cccc
def s_22 : List Nat := [0x1111444411114444, 0xcccc0000cccc, 0x3030c0c03030c0c, 0x3300cc003300cc, 0x3333cccc]
def g_22 : Nat := 0x1113040c1313444c
def ep_22 : Nat := 0x2004040000000000000000000020008000000080002040c0202000800000000000000001110040010104440
theorem epk_22 : ep_22 = edgePack 0x3333cccc3333cccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0x3333cccc3333cccc &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8604302180f467a03d01d84ec07603b01d80dc46e03701a84d406a03501a80d406a03309902c416203101802b435a02d000d8001 0x4213080220f83c1e0683a0b070120d138192682e0f0581a0a82c140482493045200582c0a0480e0a014120281c072580c0f0101a4734f8d6970cd1dfda1bf24f79496e2929c123b5a4669486d08fd951f31a3b6246eb68cd25192114f3f2967c51ceca19d13f37276644dcbc999612f2b2565449ca4919304f250964411c6c218c03f13076200dc3c198702f0d0561809c24118401f030360405c04098001f 13 8191 6 63 10 1023 19 524287
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8080807270707062606060604440403230302220202020201210101002000000 0xf49e784d39279c134d9266a90340999840c40c60052e0516824a1244e91242b91950 8 255 3 7 10 1023 17 131071
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x98260981f7785e0745d06519064190641725c16158151541504c88b2008020080200800982008002 0xa6d330a5cc0952f928bc492e828b8092ca44b29129128a049270289809292449609281449c912614496062d24db092aba46ac916aa44a88fa9a3da24aa79269a0aa502690d223b448c9222a44881221844820620014 10 1023 4 15 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8461084210841c5701c06c5b06c1b06852844510405003c496240811c4701c034084110040000000 0xf09137b54fa4a3e124f60a3d024e60939818f091b7a45ee8fac232ec4aba926e80ab9026de922ca44b2d037b4ed4d373a49dc9076a3dd88d7523ca69033a4acc91b223ea68f6ca44c88f2a24c 10 1023 4 15 10 1023 18 262143
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x989883727069686868683730303030303006 0xda952412447a4467478b08c165224625c8b4a0d891228ae44950880b90e142151c4223483271044d2041c40034 8 255 3 7 10 1023 19 524287
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_4 (Nat.sub p 128)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x23e488f910074f01d2e1e5c879421d5c875421c5c871400747808e20234804e20134800e2003401d0c064f7a4a1e9247a0a1e8240192dca46728f9c92a72499c82a73061c8260192806476cd39b2416c8f5b23501919aa3c0190c063f669299a46018f9923c018ec06375c97172545c4a171245c0a17024018cd2a4d599112a4a4a9192a454a9112a3e4a8f54a444a4a941444a4993a444a0a92d444b0612826018c90f4843d110e48439110c4843110054f4006100140152c05473c4f0f1340150c053f384f0e134014ecce4c33900cc4c33100053730060c014014ccb4282d090052f014ac05270148c9e4827910044f0112c8d5c2354004471c13070441c0f070341c0b070240110c6538194d0043f140f05034140b05024010ec464c119000437010cc042f010ac04270a0b028240108c041f044b0103c0507010340106c04170104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 145 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 145 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 145 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 145 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 145 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := nj_22_4
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00ff00ff0
def s_23 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_23 : Nat := 0x110053003100770
def ep_23 : Nat := 0x200024000000420000004600000000000000000000000000000000001100030031002200110050000100440
theorem epk_23 : ep_23 = edgePack 0xff00ff00ff00ff0 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_0, s_0, 4, g_0)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_0
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xea075030a97c2ba15d02e03700b415a02d01680b405612b01580a8154029834c0a6053027893819c04e027012068e0a9780d0001 0xd2e00d2d00d25011221405e1385a13056120521184e0f84a0f0460e84200c3e0043a0043600c3200c2600c2500c1e0101d0303c0c8140283c068140c8480b83c004340a04c098440903c004340783c00434068400585c050540483c00434004340304a00c4600c3e028320202a00426004140d95a00d5600d4e0d1420053a0053600d2d0112a00d2600d250c05e0b05a0a856088520804e0704a060460404200c3e0383d0183c0043a0043600c350043400c3200c2e00c2d00c1e0101dd034fca34bbbb47aa3430064fa5a4b00647a22430063f9c23b0063792a338b94f8594b81947789437293f6993b53137479333b92f0052b005272d12300c4f2a04b00c472504300c3f1d03b00c371483300c2f0042b0042700c2300c1f0e01b00c17008130001f 13 8191 6 63 10 1023 20 1048575
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209669609605fc5e05a25a05a05a05815805805805804e54e04e048348044211a1001001001000a30a00a00a00a0005 0x1f84a031180c3e560c9f02a0109a495a035580d4e035340d4554508053a014da405e8816a1856821480c46031140c3e800f5e83c010e80436030d40434030c9e02e3e0a9d8261c0880c1e54075c93c6a051a850660f00434640b188246007006385a8c06820564f0041403579c15203535514a035180d45034f80d32034b8d1226e179b05a681597852031380c4d030f8043a010d80c325c0b8e82a58098402203079501d4a0f0043432071105c42151003c010d0681c 12 4095 5 31 10 1023 18 262143
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0e24e20de2a3ea01a00a00a009a367a66064160260054654054054050219c142121120120120085080080042002000 0x3015cbe552f018030500534b80e3ab5a01d58074ee6d0b925ee294b824adc91ada3d018e80636018d7595ed256b3956cc54b294ec852b0946ba508053eb64f4052e014b40439030c40c1d030640c15030458038018e2b230320800d5e035740d559654a494a035180d3e034c80d2e364880c5603156c84e8812ac0466c1080c3e010e80436030cab82e4e0aaa8262c0880c1e96075a840010d2601c981280c46030f9c832a00a80426980f0041403576595a035580d5503539c142014e80536031780c5da613a084aa41197842030fa883d9e0f0043a010d80c35010d00c329c0b9202a9a09888220307a581d7e4f1801460122383c010d2302c8a091a81c840f00434010d1581c 12 4095 5 31 10 1023 18 262143
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d83b0760e45b8b322be54098930222402708d09a02c4580b010320030860082100184300600c000c00000 0x9447b4500094c5c23c01824009295c1210402d008258e25e8a25a89256872528624e8224a812467f24200a3e5b23d7e15e7d1527c14a7a1460093a00939009365b13100926009250183d008350182d7902a0182978028018260182501824018216d13476038631347403800a446815400924009246f45000a4c6d2486c048018446a01801814009506814000938632400184c62040 11 2047 5 31 11 2047 20 1048575
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb83702e05c0b43682d05a0a0b40270ce09c13066021640080100200308584b01031c2380700e008a10020002 0x13e5326ca84c93c00a69304b25c0c00c1400a8801492912f51a529449b2292a81234f2459d2bd3856a68ab4b1529529d285364c9f0053a00a6cba4ca48974892d0183b20064060a840118d499189122c1400c2400ab8da8f2201400c2400a690a972112a31a3c8305003092001400c24 11 2047 5 31 10 1023 19 524287
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80e45e40e40e40e40dc2dc0dc0d42d40cc2c81c80c80c80b45b40b40b40b40a05a00a001241000c1081080080002000 0xbf458be45000a4caf04caa040ba450b914cb7350b6340b445000a4c0094cb1458b04500d34c0194caf140ad458ac450ab24caa2400184cd045ecf45acd459cc458c8456c7452c5451c3450b234e9234dc024e00a4d00a4c8224900a45bd242bc241bb240b815ab5156b314e9514db313eb2139a01329e1317a12e6e122ae04e0184d0184c1f04901845a9042a8041a7040a51449b124a2450a114c 12 4095 6 63 11 2047 20 1048575
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9259209208858808807c67c07827807804984804803e53e03e03453403403403402862232201661600a60a00a0005000 0xe024800a4498148df04801844dd13c009349b12cdc01801814c6458ce45000a4c632400184c0d040d702801824e425ae3256e224ee124db2245912427c23e70232de15edb15ada156d9152d8146b2145d613e0093a0093664132d512e9112d0181dd4019018150e011ce45cd224800a44d104801844ce35cc225cbf250b105cad050c645c00a5ccb250ca15c0185cc9050ba158b6154b7134c635cc125cbe250b415cb005cac050b414ea2142ba13ac41367b12e6f122c2458c14506324c0184cab040 12 4095 5 31 11 2047 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09819048e18e08e08e08268207e27e07c17c049a4804804614604603c53c03a1381380342096061041021001000000 0xfe15c369240029103209001844004aa33914001498f92404d8a0006131f0080f602800c12002492048b3014517d92ebcc969fe4acfd2557412728c908fa47c712327e0af3ec575f429cd914a7b8a3258509ea27c0093a0049b1984c9e825cf312d00c0ebc80640302a11011650ae3b48e001468b71347601c0060d194488b91347381e0020d1e06bcef35a771ab3acd49aa69c9434d0051eba88e40146a7f231748af3a0549c4294e1149598a32505056626cd813500c1eb980e40306a1d0314c092294571422689f144 12 4095 5 31 11 2047 21 2097151
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc206102f07780bc05e02d86ee0740ba01c82e016e0b701b02d416a03501a807583a01c04e006c13409a00c040960400104080001 0x11e2488e922006110326991913800c9a435179f68bad034d921a4c8cd15d668200a4d91125484926404911f246005228029110e4831315a890acc1c559f62a307146888a2ba44f9482647e12e39091006136380951b0498d0244601180308a0184412020b185122a489001447f0aa2604e18c8b1164598a228c4c97a244bb06255799293909297048d11156830aac40539b62950f1464e0a14384f80127400936348994344b9e625a0181d8600c8060542c022b7134005ae0025720a078008348322f3d1176146baef359641aac24d44014ba8a2590052ac209460e2bcfc15d838a7418525fe284fd1417189d2d44d8030ba2705900c2ac101459c2890015c 13 8191 6 63 11 2047 21 2097151
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa409a59a09a09a09a06f66c16c06c06826806806806236206206206205855615605415214a40fe0e00c1063060060003 0x99a3ca01289f9249f02800c24a1b5a007560074e0074d0074595342a0a5e9ea5a9e2569da5200646006450063e9523d4112d9d1299c9253212100c2d00c2900c2500c2199a349a82800c2499a509915c9895097a3c97128969249602800c240063431a3000c24005293a1211f02d004250075e9bb520074d9534a00746007459b25e9a25a9825695a520064e0064d0063e9523d00539399313f92d94929941252e92100c3d0043500c2d9382a00c299302800c2600c2500c2400c216515c006448f0488c84436b5c8e83800c34 12 4095 5 31 10 1023 20 1048575
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe207103881b05d806c03601b00d8067162c51408a0420e101080820c005e0879e3c01e00d866813401a0022c0c1060000c000000 0x15f238af11a5744e2b8268018341811e5604a00324957028ab0125c1176dc8b575456b922adc4d7ae06bb6f34eb71a68028f6da4756c239b591c5a88d80146a00a3495918c50566022a2eb13db389d5984e6ca27162136b089ad804d12c2620183dad81d5680e6b20715503600c1a8060d05e0632f238a989c5484d0da46001824004949d8484a005a00825005af002d74016ab47352a19a5002d18014ac00a55a89274f492aa048d342420051f51c8f4012727513145096d3c4a69c24a6912100c1e8020d40305b4d02a00c14d300a00304c0182500c12006086664800184ca48200028d0016bb4735a005ab002d540169d373420052f0029769449d3b24aa41234ac9080147d4723d43896d184a68a24a6612100c168060a40304a018219791a4bc9228409001844 13 8191 6 63 11 2047 21 2097151
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x84042021010807a2bd01e807603a01c04e007003411a00c8264030093149804c01c28e0070024512009004802400828208004000 0x2fc4b97d250be0ae5ec540030b99245eb7a2ee4cd7ae26bb9334ec91a4dd4d0ae46839125e0052e8029727a4b200a55c812963c9471c4a18b15ec50aee24571b62b2c8155c30a9614547062a17f05e00c2e806170880b201855bd0295e4146f00a17635cba1ae5cc540016a800b440051a5a44e2c82695f038ac01a4bc8f2d025163124af014006092d2471682345b89a5740e2ae0689823cb209458c492b805156024671a84545622a492c4241 13 8191 6 63 11 2047 21 2097151
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9018467867807807807806e56e06a23f63c13822e52452402402402401a51a01a01a01a00e60e00e00a20a00a00a0005 0x1743540052e4cc941942b89b15000c2e0d41425e47000a344c09c2dc4d06007001834631ac0028f3324600183ccc0186580f0010699f45ecf22ee49156dc8a59d356c91aae70d3adc69a00a3dcd91c8028d66846316159810a8bbc4f734273971354e0988060f72a072018351b018802d70016b98415099a2e634573102a00185cbf028002973182b987150c102e5f4141368b98d15cc60a8604172f80a18445cc412e61c941942b98005cbd828610d26e66823545c00cae608543020b980050 12 4095 5 31 11 2047 21 2097151
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x2e0a8aa0a82a00d001 0x6940a0030499c45eb822ee7cd6b3c6b393356b81a8e4cd1b3a68a00a4dd212480291676482d014dd18a4e88515b22820184dd08248061148208376344 10 1023 5 31 11 2047 21 2097151
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_13 (Nat.sub p 416)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xd2828d0a49d0949d0945d084900b4fcac5ecac5dcab56cab4ecaa39ca939cc230cc030ca935cb03cca83900b4bbc34ebc349bc25ebc252bc251bc250c615cc6150bc15ebc15dbc15cc3a5cc3a50bc152bc151c2349bc150c0150c005cc0050bc05ebda5cbda50bd95cbd950bc052bc051bc05000b47bb35caac56b9b5cb9950aac55aab5eaab5daab4eaab4daaa3aaaa39aaa38aaa36b4238b4234aa93aaa939aa938b1928b1924aa936aa935aa934ae238ae234ae138ae134aa83aaa839aa838ab128ab028ab024aa83600b43a9138a9134a624ea6246a6129a6125a602aa602800a4ba2a4ea4840a2a46a2a3da2929a292500a439cb5aa10489ca5e9f1289f1249f0289ca5a9ca569ca529c9299c92500a3b933529325e9a8289325a98a509895c98950932569623c961289612496028932529323d93129931259302a9302800a338c3498c3458c24a8c2498c2488c2468ea488ea448c04a8c0498c0488c9388c0460094f864598aa44864518625e8625d861568614e861468613e8612e860190094b8235d82351822518214e821498283c820510094779459794518015c792567f15c792557915e7915d7914e7c2407c040791467b0287913e7912e7912d79019009437335e7335a73356762387603873352732397315e731527383c730390093f6a25a6a2566a24e6a24d6fa486f8486a15e6e13c6e0186a15a6a1566a1526a1466b8286a13e6a12e6a0190093b68a486884853c5e53c5a6735c53c5953c5864a506495c6485053c5653c526335c53c516213653c5060c5860c5053a4e5f4585f45053a4253a4153a405cc505c94c5395a5b3505b340539565a4505393e5393957c5857c50579405384e55458554505524c5524053842538415384000937529444825e4825250c505094c482464f94c482454815e4815a4d950481564b93c4b92c4b818481524814e4814d4813e4812e4812d48019009333c25e45a4c45a44458283c25a3c256440283c2523c24e41a5c41a54418283c24a3c246400283c2423c15e3c1523c14a3dc503c1463c02a3c0280092f3b0382db5a3a0382db422da5e2da522da4a37c502da4636248360482d95e350182d95a341402d9562d9522d94e2d94a31240310402d9462f15c2f1542f0182d9422e0382d93d009232a84e2a8462a82e2b2302a8260084b2584e258462583d2802a2583c2582e258262603c2581d008431d95a1d85e2283c2282c228241d85a1d8562103c1d8521d83d1f04a1f02a1d83c1d82e1d8260083b1c93c151521505e1505a1a850150561803c1802c180241801c150521502e16a30150261593c1501d008330e85e0e85a0e8561283c0e8520e84e1005c100541003c0e84a0e8460e8420081b0115a011420c8480105e0b83c0105a010560904c090440903c010520104e0783c0104a06840010460485c048540483c010420103d0204a020320202a0103c0101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 422 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 422 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 422 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 422 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 422 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_13
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f00f0ff0f00f0f
def s_24 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_24 : Nat := 0x1010050f1010070f
def ep_24 : Nat := 0x20000000000000000000000000a00000008000000000000000010100000101002001010050010100400
theorem epk_24 : ep_24 = edgePack 0xf0f00f0ff0f00f0f g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x22110884420300803c5e0f070b81c0e068b403801 0x694452403824183c824a7a4671296121584a4846403e3032282a2026101e0812001f 9 511 4 15 10 1023 16 65535
def f_24 : Nat → Nat × Nat := unpackForestF 0x64a1918529d510521112aa40111843e709043210a842630f041e104801f 4 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 17 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 17 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 17 (dagTraceF m_24 s_24 5 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 17 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 17 (dagTraceF m_24 s_24 5 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0ff0f00f0ff0f0
def s_25 : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def g_25 : Nat := 0x10f1030030f5070
def ep_25 : Nat := 0x20040400000000000000000000e0020000c0020000000000000000001001030030000200100100000005040
theorem epk_25 : ep_25 = edgePack 0xf0ff0f00f0ff0f0 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_25 : KnownBin bds_25 := by intro b hb; simp [bds_25] at hb
theorem sub_25 : ∀ b ∈ bds_25, 0xf0ff0f00f0ff0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_25] at hb
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_25] at hb
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205806c01600ac15602b01580a61d302903480a4052027873c09e04d0a6813019804c025832c0960490a4812408e129780d0001 0x1e13803807806c0d00ca2c01845002e0800540700992e01225402205003c1300702200c13000604801c1700302a0041540060280f49281d92303823e06e4640d85681a0ab03114e0602840bc4e81689b00812d0042540ac4981489282705e04a0b40901580f82901d04e0340940581180a02101003e01a07402c0d80501900902e01005a0140780100ec3434f84a69705cd1df61a1be224f7a4496efc91dd8121b9b23f710476dd88dd9f119b3314f62e296c3051d758a1adc13f566276a304dd36099a2d12f42a2567c049ce80919c604f3660966a011cca02197803f2cc0765280dc9781991a02f20605635009c5a81189901f0c80360fc05c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa89a98919090827971706968685a514948414039383130292821202020202004 0x1f23c781278533a489c92430125005350b99934c81a2e0511029713cb016540b28091301c8c264411210790034 8 255 3 7 10 1023 17 131071
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa85502a0521a4148290520987286504a094128250405801001f0be07c0f05e03a1740e05c0380684c8580818 0xc06b97cd42e09a59458b08a15c132180a5425ca64a9489328922500249a2792852240164602c888a10c50018160302cc44bd8496af12b5d252b649d6892ab123552429e47d388ea611b4b2328025c144b6482f470528a0950811a08170902d8203d00065580929011 11 2047 5 31 11 2047 19 524287
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41f40d48cc2c42c40c40b83b80b80b80b80b80a84a80a80a80a029c19c09c09c09c08858808800a0080041001000000 0x1fda04213a8326d0413a04214003a7e06cfa07810090385c28038b84d0541c3c85c780a82e071d42e3a05473078e40d1bc2e370544d278d6171a82a3484c68088220725d254b2469447d268ca48af48952902951c51a34974612d4024a0448a2c2f4505d890b91016a182b428557c0a8f6149e8273b84a7608ce2109c01f3683a6c06cce0c99813200256503c040758c2225014 12 4095 6 63 10 1023 19 524287
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01b0b50ea0d02d69a0302584b0141280484808e11a1286408708e0182300508a00860080000000000000000 0x9e13457034460145003cb415eb315ab2156af152ae14ea914aa8146a7142a613ea513aa4136a11326512e0812da005a9f0569d04e9c0429b03a9a0368d02a8c029410260802141016660159823c84054830545c04c952444d0248205435044871542601480154150147f0348f4507e0543204c7d0542c0142a0240605406054260508204c870400705c0401c 11 2047 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b482904e2983302604c09428d1009e13c0780f01a2340680d01a0340490808c21422044008010010810801 0x30c2e61054c105980092fc0e5ea5cbc4a8060d00c0a5d13db6275a44db409ae785ecd0b59815b1c296304ec50958811af8215d83eba07b720b99c155c0260a0456e07ad80eb18444a029624f2c09a5695cac2a9564f2a89a2b84c1e2588605140120612ca32b944551200a3185c 11 2047 5 31 10 1023 19 524287
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686c0d80b0158681d009852847f0e0182300508a014020440080100200400040000000000000000000000 0x1bc278da02c6d1a0371141b6480d902c6b8ae00c4f0060790035e7f9ad3e8d59f26a4f634e7a9a53c0d19de684d523e5b91ebb84f9d627ae713c5289c9304d5cc264e513172098384179be0a4dd04a6c0233580f97607ad602e6a814b48089a00429a01e1680934c0f1a2078ce01c6582632811192058c8024 11 2047 5 31 11 2047 21 2097151
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe070381c0c26030180b1582c160b0582491180c0200c4603018048188c06030180482001 0xfe35cfd350fc15cfb150f8138f7134f4458f3450f214cf1140db0240c13ced25cec254500242e010ea14de9145e204ee0042de03ad90362e01ae80164d13ce3248e202ce013c 9 511 4 15 11 2047 20 1048575
def cc_25_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08458408405585405215015004e14e04a24814804804614604604604034004004003c23c03a13a007a060060022001 0x484972404a91f1288f09236c0925c4bd2d25d9612e4ac96a544ad292559412a49c94a4c49d2324a9112347490a0847cba23d27896c704a63624aa11218981d4480e5ac06cba0316b01341c0959c028bf0148b228450971a6048d1034670284344e218268bf0382689e0304c0220411915e8c0a945c52a2a28d1313e8909eb544d56c2649b12e1789144417a200b50f0568702942c13a14095090468402141c0d9aa06b0602e368154140981a0450401e5b00ec0852202288e3024 12 4095 5 31 11 2047 21 2097151
def cc_25_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03602c0580b0160272ca2903202404808c31822095828040861082100184300410801002000200000000000 0x9f8509e83c9e0349d82c9d0249c81c0f1382e134018440b82001814a415ea39529b14d9814aa2146a11454e12e18122a085ea005a9f0569c0529b84e9b04d9a83e8403a9a0365f0329982e3882a990260a0229881e9801d5e2546b8248a02a6b8265e254718245ea5c5ea5c92a5c92254 11 2047 5 31 10 1023 20 1048575
def cc_25_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe47c83716e0bd1782e0dc0b43682d0562ac158291501a0138641c6117c280408610c01801102000200000000 0xaa82c544152a40695d35ca782e53c13a8c0855503aad81b4580a9b804c8f01a2200b36c0908602955450aa026548d42a26814e034a712053d140064994d0240182659517ac88b562459b0a2c57d15abc8a55c451ad22852cd3a6269b5924d91924bc0916b04835714d548a4958516ac2835305aa802b53013a6e09b4c03ea581cd100ca840631502a6c0132380688402d490449f80a5191428a0994304c 11 2047 5 31 11 2047 21 2097151
def cc_25_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa609689609229208e257c5415215204e24c14a14814804804424404403e33e03c13c03c009a061060060041040040002 0x600d26fe6837c04ebd0215f80f8660657502aa6813580912f80497a134aa01a64cd7b206b58f356c51a959cd3a6c69af623dc491ce208d63a4625b13dc389d6184e70a27184136c089adf44d14e2637b05ebc8295d012ae60934c0469b020d300dadc06a9d01e188094e4052920b975134a281a50c112720913f01caea2c58d142da4b96c2545f814054062ee2b576156ba0a75cc5369628b301428b89d3744d92025445126b902f5c416ae00ad6f052b702352c116d607d0a03ab501b3140cad205c7702ab401306808ace03d3001db1a2e58cd72ba8b96005c 12 4095 5 31 11 2047 21 2097151
def cc_25_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0740642c05802f0de0bc17050f200400800e11a1340680d01a020a400800e11c0380510a014001400000 0x3054b1a284fc1017a4b8ce0281300c00c0534e8b3a5451d21aee8cd573a2bb9515ad08ab67c556f229d471428c09d37c4d92225447126cf02f6741773809d6f04acd8234e010b3407d0e03acc81b31c0cb3005c7b02acb81307c08b2c03d9501dc909c6444d2c00b98e238c691a6304e316269520342e09a0789329a04983458c122815c1313c03833010 11 2047 5 31 11 2047 21 2097151
def cc_25_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08e08e08838618418408408218204bc4a04814804804424404214204013e10ba0a00a0062041040040021020001 0xd002a6f04e37626939038aea2c2f095050041c5459e1228f04d77806abbf15edf0aeea45572a2a57714aa98a32804b86c245bd056d482aee813ae2095b9046a00216e00fa20075b7036668196d80b910055b5026128116d007b2a03b520340322a18c1100c2b80335c0182e6a517b2c8bbb235dc81acd7cd57626a3b025d9592cbe89575e4a3ae15d598ac9785575a2a3ac149d58a0ea817b3c0bbaa04ed4824e8410b3e0837603aa801b27c07868025a6344b18222f4153440b9a005c 12 4095 5 31 11 2047 21 2097151
def cc_25_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609609608c58c08c08c08c08067e17e07c17c07a14f64e04c14a14a04a04814614414210bc081080080042040021001 0x780573be2a9de12cee80c770053b44b9d9254ec12675c91022050500240189a00c49018241d523de991d7b88dbd846beb15ef40ad79c55bca2a5e414ef10a578451bb6285d613eea89ef504bba625a930291b810a84077a4033d101505008d80171c6049cb018038aa1280500e8a1b445ecea2ed94d379e693ce345c51a0c009379a493cc24593920f28567922a26214de40a4f1c5155e283bf05adf02cea815b3a0a3aa046de822dec0fa900651902a708132480689202d5d044e21a270c511780b9a2044 12 4095 5 31 11 2047 21 2097151
def cc_25_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa05402804c2981302414808c3182114018010006d0c014228040880100200210400800841002000200000000 0x1ff470fd1487f52a3f84a1fa498fc92c7dd203ea510032780193c849af41ed6a0e6ad06b52831a7416d2a0668d01b428092d400959fe49cfda427cd1f3a88f5f8294fb1467d09f3ac4f5f425cf99297b8913d8485f207a368391301abe20c5ef278f693c7a80c3d2051e6278f193c 11 2047 5 31 10 1023 21 2097151
def cc_25_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x983302604c090520240480900758e01c0304600c014228048490101200400801001082004002304008000800 0x1ff1348700621b0148b092a2b2468a48fa2823d7cc8d5d323289c57a2215a88455a2015287c53a1e14a87451a1a1428644d9f31358604b9d312d294076170198580540d011850122130448440a2100248048d1ff23482916209450820132070407dc4920502881009201250 11 2047 5 31 11 2047 22 4194303
def cc_25_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804401f0cf807c03e01f00e457203901c80e407203901a0ac826010a9848224012007083021800c006003001800420200082001 0x9012e47e951d8498fb9248f81447a0923b4b91d2548e526470910500491a15c8ccaa464532312880892c13496072040e803c1c8129adad4d4d5a6969d33b429992f4ca976624b92ea5a9712b4b69565a4a92aa52951274a29365049925a4a9292348e916414891e2428611f3aa8f629275141397d09b3aa4c5f424d0c92513c16c6e0aa360531a8288c01345e0962e048338212500c870045de249152447bc923da4d226299129448900c44605201268ef138 13 8191 6 63 10 1023 21 2097151
def cc_25_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8255942058020080200801b56c1b06c1655816058160581153c8f03c09624090240902040800000 0x1d94a930a4c981224be0a25e048ed25c949264909123a051198247692e4b2932584892b828958124a6972524a8eba448e4144640924f4b92725475d2249a0a24c048f1a409111e492972484a8ec24c7d4924700a23104921a449192548a91a4447d212328a8953ea498950321d011 10 1023 4 15 10 1023 21 2097151
def cc_25_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a06a5d41a0730e60c4578ad15a0b41682b1541a815010d1c2304584b01221c41142004000400000000 0x2802793f9349f8964fa0627c02801944761263c64f1ff268019249c80c4e44b0430293913a9c49b02a0728b69b453459e526cea92a8848d43245a14af50456a812ad3d9529e8a74f25367827d0d13a9dc9b3b64ca7625d3a92d29c0ece806a73033380189bc0b4dc0566d0280a011919a23cc8d26349922a34911224d0951e346931a54799243b29525349924a448ec144680926449531a46 11 2047 5 31 10 1023 21 2097151
def cc_25_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1dc0dc0d42d40d01cc1c81c80c80bc3b42ac2ac0ac0a03a00a001a21411401400c20c0081080080080002000000000 0x7dc4929d450a700629a35000c9300314ca591629545005cd305c1440f00403c03a5f80da91458a411405704cac117aaf45aab5166ac458aa515aa6452a91146a0450a5cd3a7634da7c9364b2498189169e241a6c56a99156a6053a7a14da604fa97139a204ca861318ac4a9f6126a5013a9304da48130770491581168f042a381068d0402580643b0117605128914c9c40628714ca1006283014 12 4095 6 63 11 2047 22 4194303
def cc_25_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x84042021010807053801b82dc06a13501a0252028014008864402200e0c7003801c00b0c5802c00e207002061000800400008000 0xb00936bf245af88f642235af44a9f9126af00aabb0262600643e01178c4f01501810c0501e120b6cd36da345b5c96ad6256b5493ad424da5c916752428b08e9f8236b4457acc15ab2c55ac8152b1c51a97145b084fac113dae84f21e13aae44dab8135adc4d1e2132ad84ba7512d25c0a43d0212a4076b5019ad00541a011ab9172b2048ac4112ae35ca5817291050a95172ab05caa8142a8238a9c8d29d158a684d2a535ca5417290050a8c8eaa2236a744eaa1136 13 8191 6 63 11 2047 22 4194303
def cc_25_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1981fa3a2702e01c0323640c0570ae05c0a0d40280500a0102200400800e1144280500a014009008410001 0x2ea35eba4d6ae6356b84d4ab634e9e4d360c23db808e6df2358f08c6d514ab50526981469e450698136b1c4d45b03db780e6dd0351c40c5fa234af84f1d714cb645327e124b6006289134a1c5127e148b4c122d2044b404f2cf134b38062cd014b284f2c9134a95162ae45015c13017040af8d32c625cb14951d72447e44d1de128b100a2c30247fc4d243234 11 2047 5 31 11 2047 22 4194303
def cc_25_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360663cc1982f25c1b81702e0544a81486904e2983286500fe1c0380700e0144280500a014001400000 0xab9142fd04cbf0102f6354768972fa028be409201134990936f6245bd40aaf40267984f0260181280500312401c1730b459c211470735dc18d56ff25dbb896b04256c089570115ebfc576fe14eb2052afb1469ec50af813ebdc4f6f313c8804eaf2136bc44d6f01347944caef12ebb84b5c905d6ac154af01dbb4066ec01507c046e805cb9c142e5238b908d29a134b8c0e2e2034 11 2047 5 31 11 2047 22 4194303
def cc_25_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e14f027811c88c0c6023009a04c026013008c3460230110284142021005ac2c01600b004061c10c086002821400808208100002 0x31f2341fc0d320349c78d071d24dc70916d813aa704d9cb04d2041142601ccc91672e451cb4d772c355cac97b2925dc3c956ee252b5c92a9b246ca055b0f155c9c53acc14ac9851a82142c944fa2213ac904d9e8132c8c4baee12d728175ac0552cc0772201ac840671b018c6805b19015c6005025011a684d315038c500d00335c00c5730f45ebbd1771635dba4d66a9355c4cd471225d9749660e255c449471015ec045771014ec3c52704142c08506d613aa644db0e05d2201645e055c341470a344ab851309044768552f613cc145730315c0a01206304400c55300054 13 8191 6 63 11 2047 22 4194303
def cc_25_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d00d00d00d00cc1cc0cc0c42c40bc25d85425015004c13c43813022c12c02422401c21811411400c2081002000000 0xd70d375934add0d1b72345dc497b7025ddbc9736925ada095b67255d949535e252d7493b5c24dd6c8fb5923d99c4f5fb1358f04b75612ad544a752128d3c49b4e125d34491db1214740b74802ad1c0a746028d0409b40025cfc090be02118c1130035c0a0d332a049c001072345ebfd176b034dcf4d273c345b84d061224dcec9273a2459549072b15aca456710156bfc54710146ca05146204dce412b38049cdc12336046cd4117340441ec106a5144c800631f0181fc0f331344cc09132f044c780631d0187645731c018c1451303154ca8152d91489f84e2a5458764951e613c8044d04a01472c57006054 12 4095 6 63 11 2047 22 4194303
def cc_25_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xfef8eae8e8dad8d8ae9a98987c7878555050505050502d282828282828050000 0x1b225cd8d1e6c44a361249b0028d7c1200691354251ad25400d1a6b0973574a9aa24c7dc926940a343048fe23478c9e6a88f75346b5e92d7f092ea2573502a8ef12cd240c6840534c4b9a5a54d2894692490db049a295cd10aa17e4b343031a1014 8 255 3 7 10 1023 21 2097151
def cc_25_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0198720e21c0380300600630c01612c0504a00f29e03c0780f01e03c0514a00861000100000000000000000 0xdf8d400324c00c931d7344e1d17b8645ae0515b80452decd3b5b34ddfc96b7d256df093b5d24ddf08fb7b239dd08cb72231de85361e14981851779141b684e68a131de01350a0493c011777041d989537524cdcc93353128db895358128d444934c028d140936e254db44a36c124dac0a36a024d909735a23cd5c4a350124d2c0a344024d688eb662369a04b5fd125 11 2047 5 31 11 2047 22 4194303
def cc_25_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608225385015004e14c14a14a04a04624604604603a63a03a03a03a03a03620b60a00a00a00a00a00a0024001000 0x73cd639d6a1d7b5eeb9ad756d5ba66a5c7b4ed71a6f3092b97493be246d7120ef88db9046b6d949a2ca0c184f7a5273d013586898cd24b5fe24a7b03de7c1cf380d508063b1a34dd51a6e691363491ca828e50126c89736e4a8ef1287dc9217e0a0db049c592ce2890734d6b996adcc34ee5da6ef6d1759685cb25ee4d2d72495b914a5c8246ded22f1e8fb5947b2592de3894f1a495e22429182de3014f12094c5043c295ce10a8706173820a1bf234 12 4095 5 31 10 1023 21 2097151
def cc_25_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1306604a19412064048088508610420841080da1a0340680d01622c0580b016018a284500a014028002800 0x77c973bc4b801a54338141c609003469dcb5ded5ad77ad5bbb6abdd25eee52ef7093b91495dba46d792176c8fbb547b2a92ded094f66495e52429382dec814f62094c7043d685ceb0286fc8d3aa271d4934ea01c74e0d1ff269d2358e8da83b0d03a2079d0830 11 2047 5 31 10 1023 21 2097151
def cc_25_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a00a009e19e09a29a09a09629419409405dc5c05c05c05c05c05065005004c24a14a04624604604033e13c13c001e 0x3632387984f3c725438c093d724df1c914ce12cf84d7be035df18d57b5352e68d2b7f346f7c95bc6255f7893b9324af7491b69242f708fbb523d9ac4f6021359744b7db129f68495e81214ac0b7d902af600a7d6028f5409bd4025f4c090cd021db8d537e234f404e3cf134f380e3cd034db9143ca05000cd700325cf1c0a1d9454f14163c40548044d0bc454f1917bb645df44d77ae359e04d57cc351f2cd37c9345f2097bba25df2093bc6249ef490bbb241e648eb7d236f0c57622159838557c2151cb0527061419a84b600125f04175100593e8157c0051700125a3041 12 4095 5 31 11 2047 22 4194303
def cc_25_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05a16c05582ac05602b01580a22d102881440a20510288130594146111488414202004f827c03e01e04f0074106d0204004000 0x9f88f1ff8943fe1247ee050fc0091571a8330158660492a84905fd11c3f92347f0270fdc4d0a901a13923c7e6250fc8491f88143f00242c66a070c160e192495b24165e092c241060822ec0e45a82a8ad049156089af41035d81e69d038d35d311ec0d23a81847302c8e20511b40923580a468d788c5970acb081515c227b0084ea0089cc001387fa26cff04d5fd89a27b1313840b2694144c501ebf603a7ea072fd00e1f781b3ee0357da0684e00c5b222a3ea0506c86b87691405ea283dc45e7728bafacd75f49aab8734d7d0692f9cd15d31a0be125a7c04b2f20959dc928bc82467be48acb4565838a8a1214d7cc292f94515100a09c10593480a2400135f2024be304521c082ef8911de12a3d7028 13 8191 6 63 11 2047 23 8388607
def cc_25_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f83f07a2f41e83923fa7c0f05e03a1686d01813005c29152024030c600c01802c2298500a000a00000000 0x27e8b9065170b002e419349826682fa8935e5122c2345e81e8bb090d7a089aec2434e846693054d0a091a0c2225d7264b2e0495610928be924d79248b080575660acaa915583e2a307817a0e82ec1c05c2e20b257c1560d82941a0518300a1058d720391a41435c80c46904c140019aa408234006688df88d20209c3ff1347f4070fcc0d20412e36323c806250ff8491fc8143f202480e081020d36031a2b31149614282710124d3020c04238806468a684d1fc01c3f1034 11 2047 5 31 11 2047 23 8388607
def cc_25_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08838808808808428408408405965615415024464404404404404024004003a33a0381098061022020001000000 0xd909721f01443d0248740310e40521822f41045d8666b50c8d66121ab41035184868d0c4d15f592ebcb25570e49b0f09261d922b9124156029b0e05261b8a2ac81412ca09b0d81261a82296f04182c689050d50b002e13f0506c6470df88d13f09c29a1342720705480d21689e42c13454a6b10a80f21481815d3588668bd0c917611a2ac0e4528626ad08cd56181a740e34d75c47b0bc8e61711ab692316642b2c2c5457489ec2b13985026aa084c4e282c9a705132007b09c0e61301a9400310066b800cd720c82836e254 12 4095 5 31 11 2047 23 8388607
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_33 (Nat.sub p 1056)) (cc_25_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_25_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_25_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_25_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_25_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_25_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_25_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_25_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_25_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_25_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_25_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_25_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_25_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_25_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_25_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_25_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_25_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_25_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_25_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_25_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_25_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_25_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_25_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_25_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_25_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_25_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x21e82887a0921aa4986a9161c8188720521a94986a5161a84986a11400b4f84d17a1345d84cd5a1334e84c8e6132358584f21613484c4e61483c8520c21313584c0e613035002d2e0c34e830d260c25d8309460c15d8305460c05e8301760c05c83014a0c051832d260c050002d1e0b35c7db15a09b5c826141f6c557dad79f6b5d7dad39f6b4d7da8e9f6a397da8e1f6a367da8d60334d80e102033457da8d201a388068d1f693a7da4e5f69387fc4a1ff1247da4d9f69357da4d1fba387ee8d1fb9387ee4d1f683a7da0e5f68387e04a1f81247e00a1f80247da0d9f68357da0d000b437c6d75f50507c6d55f1b497c6d15f19497c6515f18497c611400a4f7a6d79e9b5d7a6959e9a4e7a6919e9a3e7a64a5e99257a60a9e98297ae935e98287a6099e98257a609000a4b780d75e693879a4d1e683879a0d1e0351780d35e5050780d15e024e78e0a1e0249788161e2054780575e0151780175e005100291ddf25c762d59de25c762d55d8a5e762975d8a4e762919d8a3e7628f5d8929762495d882976209400a43738d79ce35a758171d6050738d59d393874e4d1d383874e0d1ce3527384e5d0b58742d41d083c7420c1ce1357380e5ceb5873ad41ce0350028fdc4b5a712d59c4b4e712d35c4a5e7280a1ca024712969c4a56712949c4a467128f9c4929712495c48297144b1c512071209400a3b6ef179bbc5a704571c1150704171c10506ef159bbc526ee969bf3506ee959bba3e6ee8e5bb94d6ee505bb84d6ee10400a376ea9319fb466e69319fb4567e9799fa5d67e971b52546d44a1b51246d40a1b502467e9699fa5667e955b323667e951afa5c6be8f1af9286be491af8286be0919fa5267e9399fa4d67e8f9ad25467e8f5aba5c6ae9519f92a67e4a5a9a3d6a68d59f9286a0571a815467e4999f92567e491a4a5c692951a49286924919f82a67e0a59f828684571a1154684061a101467e0999f82567e09000a33668d259a3456689259a2456681299a0496681219a0466681159a04400253d8c45965ed1197a4465e1118c451630d758c355630979950546309758c1566305398c1466304f98c1366304b98c01a6300658e34963e8d18e3416389358e2456300618c0166300558c01400252d86b5d6280e18a03461ad4586a5d61a9458694e61a5258685d61a144009475d916584b44612111764515d8d757635560a57176256606571762555d8579800545d85757614e5f81317e0405d85197c8285f20917613e5d84f57a2455e80a97a0265d84f1761365d84d5761345d84b97612d5d80657601500250d6eb5e5bad697385c5ce1416eb565c48e1712345c40e1710345bad496ea395ba8d56e8395ba0d40093f568d355a3455b05316c0185689695a2565689395a24d5a4121690445685796693c59a4d16681859a0515a15a5685596493c5924d15a15256851961a5c586951618285860915a13e5684f55da4d5769155da3d5764a95d82a5760995a13c5684d95a1355684d15a12e5680655a0150024ed5884856211146c5e51b1695735c51b16546c585541715505051b15953a3854e8d146c5254ad7146c515428e950a365424d946c5051a93546a415391414e01851a5694d35051a5594693e51a4e54ac5852b1414684e51a1354684c5211614845051a1094684151a100009374dad3536b4551253136a4650e53136a454da579418185060513695a4da5593e13c4f84d13e12c4f80613e0144da5493694e4da5353693e4da4d93692e4da4b53681a4da0653893a4e24d9368184da059368154da0500093345cd691735645cd393425445cd091725e45c97531a4a4c69191725c4bc9312f2444bc0a12f02445c9691725645c955172544ac9312b2444ac0a12b02445c9491724e4a49712925445c9351724c498971262544980a12602445c929172464909712425445c9152124a4849192123e4869112123245c9111ea5c47a9511e82847a091172424709711c2544709311c24445c0a91702945c0a11895c4625511894c4625111702645c095170240024bd0b24a42c9191524442c8f90b23d42c5791194c446511118184460510b15a42c5590b15242c5390b14a42c5190d8184360510b14242c4d90b12e42c0650b0150024ad09848426110f8b5e4200a1080243e2d68f8b563e2d48f8b4e3e2d2903c5840f1410384c40e100f8b464080a1020243e2d08f8a5a402940f8a563fe8e0f8a4e3f8950fe1283e2908fca4c3f24b0f894a3ee900f89463ea510f892e3e24a4f883d3e20c4009273de4f0e8a363da4f0e8a353a2578f48183d2050e895a3a2558f313c3a2548e894e3c64f0e894a3a2518ee15c3b8550ee12c3b8060ee0143a2508eba5c3ae950eba4c3ae910e893e3a24f4e892e3a24b4e88193a20540092338ed24e3b4538e924e3a45396060e395938e544e394938e5140084f369164e1b44386510da451368d74da355368578da15d368158dd9383764d0da04e368118da03e3680d8da02e368098da01e00212cd4b5d352d44d4a5d352944d495d352544d4949352504d484e3521240084732b164d334432b144cab5d32ad54d105c32a558d005c32a554ca85e32a174ca84e32a118ca83e32a0d8ca82e32a098ca81e32a074008432f2d78c89383224d0bcb5a2f2d58c5a383168d0c59383164d0bcb522f28e4bca352f24e8bc9392f24e0bc936305160c14502f24d4bf3492fcd04bf03e2f24d0be0242f2178bd1342f21480083f2ce568b39562ea4d0b394e2ce534b385e2ce168b38562ce148b38462d8970b62542ce0f8b38362ce0b8b38262ce0780083b297178a5c5a2c6d70a5c59297160b005c297158a5c522bad70a5c512b60d8a5c50296934a5a41296534a59412a9140aa04c296168a8b502a2d00a585629b140a724029a090a583e2960e4008372921109815e260548a2c5028a13098146286130981452601789805a27e140980562720f09c8342720b09c824272070980522601389804d2600f8980362600b8980262600789801d0020cc8da5e2369748da5c2369688da562369548da542369488da4e248970922542369288da4623c9708f25423c4a08f1242369088d9292364940082f208578821522085288b4502085188a25c2084f88213d2081788205a208158820522184e0861342081388204a208118820422080d88202e2080988201e0020ac809482025106ab5e1aad687db5c1f6d407d95c1f65406ab561aad487b9381ee4d06ab4e1aad2878c581e31407894c1e25006ab461aad086a93e1d8970762541aa4f47414d1d0514740161aa4f06a9321aa4c46a9301c49207102c1aa1787013c1aa1486f13c1aa1286cc501b29006d3401b20b06a8461ae5706a82e1aa0a4008271a60f05b1361a20f05b13516c1786701c16c1685b056190130640441900b06402416c1485b04e16c1285b04617e1705f85417e0b05f82417e0705b0421789705e25416c0f85b03d16c0b85b02616c0785b01d00208c4d15e1345684d1561604f0581341345484d14e154570551541544f0551341345284d1461345084d13e1344e84d136144570511541344c84d05a1341584f1341341384d0421340e84d03600207c4c23c0ca92832a4612a91032a3e0ca8c83295e0ca5483294a11f140329460ca4b83292d0ca1783285d0ca1703285a10e100328560ca1543e93a0fa4d83e84e0fa1083e83a0fed003e8360fa078328540ca1483284e0f01703c0540ca128328460e4170390540e40f0390340ca1083283e0dc170370540ca0e8328360d0170340540d0130340440ca0c8328260ca0780081b0c61102025e0809682fb5c0bed40202560809482e1340809382024a0af1602bc500ae130202460809082825c0a09502824c0a0910280240808f82023a09a4f0202360808c8251480801782402c0801482302c08012821c50086500200460800782001900205c1f23c0049281e14c0049181ca440724900123e0048c80115a06a170011560644d019034004538011420044e81713c0044d81602c0044981502c004494140480041781301c00416801056040130100440400f0100340041480f1380041380d83c0360d00104a02f1600bc5002e1000104602a0700104202297008a540220a00103e01c130070440040e8061300040d8010320040b80102d00c17003054004078019540060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 1087 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 256 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_8 : treeBlockF 256 288 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_9 : treeBlockF 288 320 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_10 : treeBlockF 320 352 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_11 : treeBlockF 352 384 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_12 : treeBlockF 384 416 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_13 : treeBlockF 416 448 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_14 : treeBlockF 448 480 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_15 : treeBlockF 480 512 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_16 : treeBlockF 512 544 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_17 : treeBlockF 544 576 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_18 : treeBlockF 576 608 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_19 : treeBlockF 608 640 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_20 : treeBlockF 640 672 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_21 : treeBlockF 672 704 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_22 : treeBlockF 704 736 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_23 : treeBlockF 736 768 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_24 : treeBlockF 768 800 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_25 : treeBlockF 800 832 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_26 : treeBlockF 832 864 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_27 : treeBlockF 864 896 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_28 : treeBlockF 896 928 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_29 : treeBlockF 928 960 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_30 : treeBlockF 960 992 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_33 : treeBlockF 1056 1087 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nj_25_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_7 (fun _ h1 h2 => treeBlockF_at nb_25_8 h1 h2)
theorem nj_25_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_8 (fun _ h1 h2 => treeBlockF_at nb_25_9 h1 h2)
theorem nj_25_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_9 (fun _ h1 h2 => treeBlockF_at nb_25_10 h1 h2)
theorem nj_25_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_10 (fun _ h1 h2 => treeBlockF_at nb_25_11 h1 h2)
theorem nj_25_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_11 (fun _ h1 h2 => treeBlockF_at nb_25_12 h1 h2)
theorem nj_25_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_12 (fun _ h1 h2 => treeBlockF_at nb_25_13 h1 h2)
theorem nj_25_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_13 (fun _ h1 h2 => treeBlockF_at nb_25_14 h1 h2)
theorem nj_25_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_14 (fun _ h1 h2 => treeBlockF_at nb_25_15 h1 h2)
theorem nj_25_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_15 (fun _ h1 h2 => treeBlockF_at nb_25_16 h1 h2)
theorem nj_25_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_16 (fun _ h1 h2 => treeBlockF_at nb_25_17 h1 h2)
theorem nj_25_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_17 (fun _ h1 h2 => treeBlockF_at nb_25_18 h1 h2)
theorem nj_25_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_18 (fun _ h1 h2 => treeBlockF_at nb_25_19 h1 h2)
theorem nj_25_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_19 (fun _ h1 h2 => treeBlockF_at nb_25_20 h1 h2)
theorem nj_25_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_20 (fun _ h1 h2 => treeBlockF_at nb_25_21 h1 h2)
theorem nj_25_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_21 (fun _ h1 h2 => treeBlockF_at nb_25_22 h1 h2)
theorem nj_25_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_22 (fun _ h1 h2 => treeBlockF_at nb_25_23 h1 h2)
theorem nj_25_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_23 (fun _ h1 h2 => treeBlockF_at nb_25_24 h1 h2)
theorem nj_25_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_24 (fun _ h1 h2 => treeBlockF_at nb_25_25 h1 h2)
theorem nj_25_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_25 (fun _ h1 h2 => treeBlockF_at nb_25_26 h1 h2)
theorem nj_25_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_26 (fun _ h1 h2 => treeBlockF_at nb_25_27 h1 h2)
theorem nj_25_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_27 (fun _ h1 h2 => treeBlockF_at nb_25_28 h1 h2)
theorem nj_25_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_28 (fun _ h1 h2 => treeBlockF_at nb_25_29 h1 h2)
theorem nj_25_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_29 (fun _ h1 h2 => treeBlockF_at nb_25_30 h1 h2)
theorem nj_25_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_30 (fun _ h1 h2 => treeBlockF_at nb_25_31 h1 h2)
theorem nj_25_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_31 (fun _ h1 h2 => treeBlockF_at nb_25_32 h1 h2)
theorem nj_25_33 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_32 (fun _ h1 h2 => treeBlockF_at nb_25_33 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1087 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_33
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f00f0f0f0f
def s_26 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_26 : Nat := 0x10101030030f070f
def ep_26 : Nat := 0x200000040000000020000c0008000000000000000010101030030002001010100000000400
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f00f0f0f0f g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811818c04602205100860a9680d0001 0x1c4580368a00685000c02e01705402c0780540d00a01601013001c0b80341500602600b04401405800c0900302e0050540060280e09681b12b03324e0644840c08f81711900712d0042540b04981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900802e00e05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919be114f79c296f0c51dd28a1b8613f6e4276d3c4dd98899b1812f5fa256b6449d4e891a7d04f4ce09693011d1a821a1e03f40a0767400dccc01998102f2ba0564dc09c6c0118b901f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0330e41bc68f900a003c2780f01a2302600b096024448080900200308600a11402044008010020040004 0x1e04c7a4d1e1207c8c1d85c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c2a95ea054a694a8e51a213a804d9d12e084b5f82e100b5f81e7406560125204540246e171aa38680d0d024620917a5420091682c568c1502c50521302c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0xf88f2f09e5a124b42895893aa1214f23a9046d70536d8a2c612db224af80a55810d7148ac2414c492989054230a4269444b279184e12c922412849249a04c450962812048231184512c842890c4c208900302c 10 1023 4 15 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f82895c493c9ae78350ee4b9d8943991c72234de8b1b914369266c240d62992c493311e6613cbc4798c4f2109246238824698457300aa43124 8 255 3 7 11 2047 19 524287
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f07e068ac8590310e20c0380300600b85686d05a0b4168282d00a01402614a1941282504a080af09e001e 0x13c512a12553a46a62954851a849f501329f25d3a48a700e9d815050a8ae090182e0305c940b926151aca64805c8f0a91c0f2341a258248a0b9121518c9e4305c850a9081320c22218245e470cc8c2e12d5ba56b549d6890acd1f58a32b025d5e4b4e89281122aa0bd521766c2e4d05a990ad301565c2a4b0529509d2412a4423460428b07d100ea1c1b410328104c74096000f0101d 11 2047 5 31 10 1023 19 524287
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03c0780e85069e13826c2c0d612824c280cf09a2340604c016118a208400610c01802084004200400000 0x812cbc2b9765535d2f6aa52d4495a491b451d68236cf2bd9c56b34ab65152c729d8452b04a360142bf27d7c4eaf49b5d1328025c0e4b6c015578293f04c0e084fc0b40815a60b8a2091f02e5584ca20996c8e2842e35834a00b89c0927c2e318249e09964952742e228242d02938170a81256134ac2695c922b52253158ab2a8f8510142a1d824a52694a4d28c9a51128 11 2047 5 31 10 1023 19 524287
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204006000f047803b04acc50128012088824401e10e046823401a00c0460030012189004801830c006003001800228100080001 0x531406f125374919b8252591210180a4d8d6a686ad3134e981a14bc8e65a462ec13d6c89d4ac4da5026b2605e9282ec88172380b51b0568d02ac64152260a51204e87826c38132100950504681022bd8111de084ee03e7601ebac0b9cc05ae502c41015390099be04adb02404811368079b203a371446b09a09849028248d34501a0a602849062278261506609e32c4d050258c92386411a0504e18c2b8c51546209e30c4d0342580a128 13 8191 6 63 11 2047 21 2097151
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8787c1e0f0747a1c1a45028140a050280e67038184c06030180c03a9c0a45028140a005 0x7f1287d1447c12080a4a7fa467ea3e7e2327d9297c9217682d7b8257a85c7a0547984c7903c7882c7802476844018347505c748547404c7384421824332306e1387185c710547084c700440502c 9 511 4 15 10 1023 20 1048575
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c461eaf066b2190c86432190a550281407d3c1e0f0783c1e0aa50280ec7038070201001 0x908549004c8f8448f02c8e8248c05c8804c818447482c710248c05c8b84c8b0448a82c8a0248885c88054858447402c708248685c86054858448502c8482483a407ea3c832308205c818547984c7683c7382c7002480140 9 511 3 7 10 1023 20 1048575
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808808808047e17e07a247a4033c23443213202c32822422211c31c01a11811801231200e2045040040002000000000 0x9ea3a9e2369c829950210193c9ca300183cacb5eac35aa9b56a9352a7b4ea734aa4346a3b42a2a4aa1a469c23e6d23da113ea093da013c5f139311359f9329f1319d9309d03e7703d9d02e9c029958229402180844938346f02480034298249aa509184c7f8346e8247f03499a387e8449903483044838347d8446e0347d034972547c844330249603c7c034952307b8449483c91a5493a48908548884c820447502c718249224a91a46 12 4095 5 31 10 1023 20 1048575
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0cb69602c058098d302604c0981301e43c0780f01a2340680d01a0340680828e11c02885006208210020002 0x2300b9210547982642c1101405843024c01ad5f8d5af869d7b342bd11cde08c6ee27d7613d9c09ab644cae60bd7005ab782b5b814ada09d6c04ab382358810ac206d38035b00172200aabe04c11022af00f364076b84895b148ad0a255cd72ac6a15515caa0a85444e2a02694d458a622852c9329429949140a211a5188f27a261442409e0900404f2724786313c 11 2047 5 31 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcac8bab1a9a8a1999190907b78786a686868686868686845404040401d0a0801 0x5fc942b80b97d238a581a5180d0bc04979254960124a40d2b848975148ba0a25c80b2e20496b458b522852c932d229968140b302e594152880696402cb181218c4f0202605e238 8 255 3 7 11 2047 21 2097151
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x98047163811c08e045092c0901460a3011808c046021090808403c19e00f006c33601b00d806c02c29600b005802c00058000000 0xd085cd0054cf83ccf0340a02ccd05401814db14dcc94ae7146e6145e585ee505de485ce185ae1056e0855df854dc052db84edb04dda83ed903dd883cb103ad8036d6835d503477832d482ed202dd182c4602ad1026ce825ce02409822cd81ecc81d792349924cc995cc915093a3cc8128c792479238c6938c6134c525cc4a5483a3cc4128c3924cbb4acb346caa5eca25ac8a56c7252c5a4ec324ac2a46c2242af23e7623d3412dc1929c11255d121bb83abb0399d036760319d026b0825 13 8191 6 63 10 1023 20 1048575
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0d0d0d0a6a0929090906d686868683e38382a2828282828050000000000 0x37cb9bd3cde1a6ecb37449b91c01a26b0d368b9b354a21a698b33e49af5cd72a6b131e479a52ccf126b0f7566ba85cd3aa698f34a684b24 8 255 3 7 7 127 17 131071
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x86043021810c08603e15f00f807c03d05e80f01760ba04b4858028114009044801a28d006803401a00d006802051000218100002 0x1dd458771141db24c7689006b14c759141d435000c9300304c801179ff45a7f5165fc4587dd159f64527d1145f2450744d399b34d7bc939ee24d7b493186249520915ea2427a4905e82407988f5e5235780539df14d778530c21491a8515d9142760505d7140754169d3056748139b704d7480f9d10397380c9cc031700151cf04c734131ab034720151b403c6bc0d1a802c684091c805471c0f1c60347140b1c40246f8171b303c6b80d1a702c6800919a01c6680e9c0036 13 8191 6 63 11 2047 22 4194303
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047631188c46230f5713817ab8552a150854020100802e9287438188a45028140a00a00 0xff1ae7c4973d84a1e415cee8a87d5173f64b9fa250fc8ae7e0543ac0b1d4034fa9ae7c0973d64a1e315cee0a87580ebe606df1458f822841c933c4299db140f622c7ad14296499e114ced0a079cd3216489e723d7e11af9c90216681e4458f1a28068933c4299e1140 9 511 3 7 11 2047 21 2097151
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6da0740661c8390320640c81696d05a0ac5582b04a6941282504628c1182304226cc2d8500a014028002800 0x23435e8ccd6a303568acd4a0634e6d8d362a24d8a49154f23d8908e6232356108c47113d8884e61f1353004c61b04a868125d20466d8105d203683c0d5b901473c0d1cd0448649221824485c522161446e41221402c84c091f54587f91414b24c41c9006b14c0685020d13c8304c2092388208c1be05c720150f203c5100d01402c12c0921d15a87055a1b14e868535d114566450a1505e84816a1105684014a0f0467441160e03e5b00ea0b0364200ca0a02e2480aa0702607408a0601e664075fe45c8109220324480852201144 11 2047 5 31 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa87502a0540a05402804c29427d8f01e03c0780d11a0340680d01051c2380700e01c03802284008010020002 0x1fe4509005323f1408f04f23b1300980b05702400c0524a4599211464215d8d856a461569105564305e9081764104e84012a3e0466e010a3d03e5b80ea3a03644c0ca3902e2580aa3802607c08a3701e8d80763215c8c45422f2388b88d22d1388b04d1d40343ccd122825c89c950f324c8984a22512488516220450 11 2047 5 31 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b20640c8178ef05e0bc160eb0d60a8350290d01a01308ae140242480710e01823005082400200000000 0x7211425e1504849525b1289684912145095c542560500151500515c9444d00335c00c1724e02c93517a3745d998d76333597dcd566135197cd365d3459709759425954c9565925196093655245950574ce1591d4556531519485265014193c17a4305d93c13a4d04991810a440418700e9d303692c112491447f81124705c91417127248570910281481f051003054 11 2047 5 31 11 2047 22 4194303
def cc_26_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb023689a04cc1601af05684b40580ab05580ac05602909480a40500a801208900460a3011801dc0e007003801c00e00118080001 0xa04d38a4342a004f67f1359a117a4245da70d769a355800d3699349a60d162b341a5c976952555649369424aa4c92691248a4091a8f245a389118e241a345668b1511ec5368814aa1c52686148a0c51a821459f8510ca1419e416a7805993c15a4205193c11a770457d41127002c9bc0727b1449801126e02c91c112450549b40b1b90387d51624e05415c0926f0349c0d266e3419b41364e0450980b27c4599e91467915e9e05764d1558d854a1d14a75451a770569341567604e84812a7504670c10a7403e5c00ea730364700ca7202e9c40b66c02c2680aa6b0269a80966902409408a6801e8d8075c83549948e26423498c4e2621347500d26045c 13 8191 6 63 11 2047 22 4194303
def cc_26_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8412088f827c03a11c04e00682320960c9864422200f086063001800b0458024212009003061800c006003000c30210100080001 0x1984c010120b60d2ad7346b5497ad3252b4892acf246a8c8f6a023ab348dacb235b2857ac915db20572c615ab0c55ac2155adc552b3152ac053aac14aaac51aa6142a944faa313da884baa012d5e00e52d0312c40a42e0212e80769f019a78054090116f91524b45ca6c541be35c4611528015427851292248a585427f1445709128a148a14512923544609712424da489152735ca244e284134a0495006154a304d28a248a249107c1440a0d7285138a104d006450a045209e340 13 8191 6 63 11 2047 22 4194303
def cc_26_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x801f17c1f0785e07810e40100400d3340d02c8b02c0b020c80200802008011040100220802000800 0xaf892576d02c147560236afca757a50abc2755d136a9096d424aab924d5c1255e414a5c084b203217811ad8ae56a4f2b425959238ac49c55e572ae2a95692caa8ae552552a803153814a90aa0064d2a12a801924 10 1023 4 15 10 1023 21 2097151
def cc_26_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d0790f20e02e71a1321640b8960a63444805001a3340588b0122240404801001c23806086300600000000 0xb7c4f00313c00c4f043024be8d7af935abdcd5af6352bccd3af234abb4d1aec342bac96ae9256b708faa223db9c56ae4156b8053ade142b744faa513db744badc129b3448acb121b6c0f4880391880d6da03134007440015b04552b2134b00552bf154b58512be144b508d2c4154b14492bc154ac4492bb134b45142ba154b40532b9154b384f2b8154b304f2c7154b1c552be124b14542bf14cb10502b615ca904f2a112c 11 2047 5 31 11 2047 22 4194303
def cc_26_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82a7940280484901202213c4780f01a2302600c018030041080100200308600a1140280310600c010401000 0x5e138c58d2b15346c5096b13256c4493b10242c3c8fb0e23db708d6a0232c3457b0c15ac2c55b0a152c2453b0814ac1451b04142c0c4dadc135c084baa012d5e80e52f0313440b4440252f8076ff019bf805411011bf0122fb044be0572ea234b98492f5234bd04d2e3124bc5162f0450bbc132ee040ba8942e5144ba04f2e6250b94512e2144b8c8e2e1138 11 2047 5 31 11 2047 22 4194303
def cc_26_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a8750662cc19056e2c0542a0530a41480808f09c1342604b09602824849012024030c508a00c418030003 0xc7c4d2e8124b7c4931c450bd05306312ccc0d6b2e356cb497b2a25aca495b28252c9c93b2424ac8c91b22242c088faa323dc8057b1e152c7452b1b146c3c4eb0e139b744daa3131b7449b031251a00b71a029c64094820212cc06430011c5c8d2f514cad0492d615cc488e2d0134ab4492ce124b304d2b4148b144b2ea134bd48d307458c19142ad140ac44b2b615cb1c5530105cc001500a02c 11 2047 5 31 11 2047 22 4194303
def cc_26_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0312de2b83686d05a0b03602c0580a467e8e09c0304584b0160244404708c11803003186008210001000 0x341279a0134cfc9667c0633d02959238bd51a006512ad25001924cd09c6664c01a241a6a5ed2d2967493736495a4246d1922e208eade46da295ed10ad68455b3c2a59d94ece8a6e724fb042759c136a989966e4bb3625a5a0290c810980077350339901504c08d6a8d32f2a19094cad5246589332b4897c15cb98925e84d3264b992a54b8c925648f3214a97c144 11 2047 5 31 10 1023 21 2097151
def cc_26_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190301600c01786d1581b01586a0ce3983302508fe1c030460082100200210400420801002000200000000 0xd791435d14cd684935b350d64d0355138d5849355340d5d1400324cd504a00314c12c0937145edc116b6e459db51636b456da114b66451d851435234ecdcd376024dc90926ed245d7c9075c15ad6055b5314ecec5375313ed484e748132d184c71b12eb3c48b5104d2481246a045d40104d201d11c0574e144d308d343124d291434914cd1c53343150 11 2047 5 31 11 2047 22 4194303
def cc_26_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0722dc5b8360ec0d81b0331e60674c05803005c2b81702a2540a04f29e0344680c09802c20a800800 0x37d13cdf04d367458dbd142b1130dd8173750540500b38525ae1095b8224ee0493752245cd890b1d23eb488cb8015edfc56b7e156dec54b7a146d485177913ec204eb78136ab04cb7712ecd84b4d402d134094c201ddd0067730150740476f45cdbcd736745cdb05735a144da88e369234d7856359154d6c4d36735cd5c57363124d8c4936523ad908db5714ed2850b5e13ad884db1c12eb44488d301d130056f4134 11 2047 5 31 11 2047 22 4194303
def cc_26_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08e08458028007e17457407217207015ca5a15a05a05a05625415405214c34c04a10fe0c10a10a0062041021001 0x73e8e39e469ad934e741c7380d2f5469aa134b8892732973984a989138b849a5c649394249ca144e5926f2a9178e29dc6142e0c9d6a84db12255c99262d80c86a046b2499b6244e38947164938b251c6238d749a7144906b279d235ee85ad740d5b9b6a5bbb4ece9a6de68f79a475cba39e491c7228db9046bc7a34c8918f1a57b892a5c114ae04a4ea651b3a283a9936de89ae224aae024c3883de201cf0e0d48c0625a8190cc08e7e4934e2b9c1a38d249a68e5133f291a192c 12 4095 5 31 10 1023 21 2097151
def cc_26_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510084142020050007e0bf01e06e437203901c02e007003801b82a4e52029013849424a003881800c00600108002000 0xefc573ae124ef4573ad13400c553af134dbd14343140ba84d2c5130c7c4b2d4120ebc572b513cea44b3b1034af8513b2349ec0d07af14dea452bae146eb45178a13ed304cb1f12eeb048a8c04d944114d601d148057a913400c4900605c0980b3c2459f01147ba25dea096bbe256ef09578924ed2c90b1e23eb4c8cbbb15eee8577b914edec52bb8146cf050bb713eed84f7b513cc284ebb4136ecc4d7ab134acc4cbaa12eea04b68b05d940154d502d140094ca01de9c067a601507c047a3238e888d36c15c 13 8191 6 63 11 2047 22 4194303
def cc_26_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a82a61a41a40a40a409e39c19a19a09629419409408e353e5205015004c24c04824614414214200bc081061003000 0xf7c913de044efc513bd154f648e3d8234cfc4e367458ad04a2b513cba84d005054f444e3d01300a0483e0459f75147dc25ef6c977c6255ea094b8524ad7091b1423ab9c8dbda156f18557d714edfc52bd6146d1050bd513ec304ebd4136b184cbd312eea04b68d05d948154b80290e0084ce01df48067cf0150940475b134b1c952e6124b1d142e512400cd700315c1f0553c645eea9177cd35de84d676b355f30d47cb25dca8966f7255f28947c924df20917c715eeec577c714ef18527be142ef05078413ad604db1312ab9049bc505d26816475055f10144b70190d8047b2134ec40936f144ec04d3c1044 12 4095 5 31 11 2047 22 4194303
def cc_26_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9429409409409409408a58628418408407c47a17a07a07a07a07a07434964804614414404023e13c13a13a003c001000 0x8002b8ffc541fe91e3fc1287f6248fe80a1fc8122b11385e826800c911fa92e3f425455a250b8c4900191a1072307dc258fb4481fb1a6bf234a80a68d00cd160112f40125a7fc4acfe0949fb9273f624d7e647cfc88f591096bf11297e024aa98484bd81c93003130805afbc0a5f60128ef0216d82b8ad9151f38a832112c56c4b8be05702b8123d345e7748badc4d35f51a4be9345736682fa0975f312aafa24d7ca492f9091594120bdc15a7b62b2f1c559dd0a8bc71467b428ae344f9a689932012e5aa2441ec135f1824be204512c08235c0742a80ab67144 12 4095 5 31 11 2047 23 8388607
def cc_26_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50c8190120240480901201e305c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a138832269058d420a9284141500064990484a0019262f52448180b902c1508582214403481405902409210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ac20525768a2c0e14162a252b5c4860682696c04929008b0201051481e9e503532c05a50c0960312640424c 11 2047 5 31 11 2047 23 8388607
def cc_26_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00c00c00b43b40b40b40b40a83a02a009c18c4881880022000000000 0x21f24a87a919fa2548764a21d1247ea97217928854491faa5c86a4a21a12486097217a545c64921595c8545515692c5648c18b93871650213a4a84c9198b9297264847903c88cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d62c4e56c1316484b61712a85a4a61612885249a1412584a4915612132e0f4a283530c0b61202984609484021 12 4095 6 63 10 1023 22 4194303
def cc_26_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a44a40a407587407407407027007007007007006656226205a45815805805615411dc1821611031000c20a1062003 0x8c29363024a8be91a2f2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d6504b63312a8ca4a6321288c649a311258ba4915992131c0b62e0298b6094898218b04e22b93482c8d22a1388a64d2290388a20d2092345e84d221a3a8248d8be82926608558a3c1e6130a5a3c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192355e64f62793a89c4e6269388984da259358944d182131454134f304529e0f6248398900d4b10312f80a4988217fa8d2139347164921ea4c88a5421312480c8d2219388089121ea547fa921fa2548604a215924 12 4095 5 31 10 1023 22 4194303
def cc_26_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c7063031808c045060890408203f09998c816010c9060028214008084001820c0060030010206083001800030000000000000 0x335c0064b8b151717c0ae3e725c65e478b1c5517509a2bb1348ec0691dcd263a9a0c4523a82846cf9c5355e8a2b2f12d75824aa581352b82297f02926a0425709512b0aa1210548fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bd1ec5763d0ae30c1595ee2ab1e454a3c0a8c741507cc29af2051597096ae91258e60ba5c0164a982ac7205152a09a954114bf0149340218e04b917c4923712e45e1240064a91844900191a4601245cc2491845723009e2b412c 13 8191 6 63 11 2047 23 8388607
def cc_26_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a039e19e09e09e098398065a6216015c25c05c05635605225015005005005004a317a1411020c20c00a1081004 0xfd51424f0ae49d15056c2b84601724c81649802491a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f40aebc91555f429b26c5264d0a2b0a14152e0ba960154ac826c9704992c08a5b81063812246e2545f02b8b14541fe91c491138920268ad04a1730922b513c24e4612244b24409049435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47acc04f57589ab2a12d91825322c4956309098003926c0626500b645014c87025238042fd11520a9224162347e86b91dc5415d9204760409044711d45424089a480034 12 4095 5 31 11 2047 23 8388607
def cc_26_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0230b10280240020010008003b15d80ec07603b01d80ec06a3320d900c80620a9201cc0c00600300006000 0x97e4712f88d1ad89a4b3038958068cfc8f25d0944b91249640512ac091b79a83df1587be492d88906510a6c8114596a4712d08d25989c4b21343a80692a0970dc91e4ae12895a2492b00a2558121fe3504f60b0924142538204a834d94c68a9ec924f9920ca114d90028af78125e0820cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f74565e00a8b9b13d97a2752f04e65d89c4b813696e26b2d84d19e098a7a0594900a28ac0f65881d4b003995e0712a80da5481aca5034370062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_26_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa577a7417027007006e16e06e06a26a06a06246206012da2c02a12a02812232201e21e01c11250e20a2005000000000 0xfa9ac4e223c9c24613804f26f8984ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f80565e10a8ba113d9ca2733904d5a2098a7c0594940a28cc0f67181ccde03538606200cd70019ae4d31506868b934d171b60ae4d3349996682a6c1352f0229c80549b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bd35c5766b0ae37f1596d62ab35454a6a0a8cd21509a20ba848164fb82acd005153409a974116671ae4a70349986b932c5425301a00335495006800cd120b11a4bf1389742692d40e25701a4823547ea4b90f893641122bfd23c97c2512e44925a0144ad024 12 4095 5 31 11 2047 23 8388607
def cc_26_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x290520a4138a704e09c138241c803ac684c094210c200400230400800080000000000000 0x4f714c9ec2806f8172790164f10249d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332416e229b3d0526798a2b7b1415380ba97c15500026cf00499de08a840106671a24cc3546d82b8d0c541fe91c41623467e270d6c4d0dc81c1d40347e84a93a44a274092367358 11 2047 5 31 11 2047 23 8388607
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_39 (Nat.sub p 1248)) (cc_26_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_26_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_26_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_26_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_26_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_26_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_26_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_26_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_26_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_26_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_26_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_26_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_26_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_26_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_26_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_26_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_26_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_26_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_26_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_26_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_26_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x277a499ec5327b1409de916779499de5167882c9e2092778499de11400b4f9bd17a6f45d9bcd5a6f34e9d04a2741249bc8e66f2359bc4e66f1359bc0e66fa3c9be8c26f93c9be4c26f035002d2e6834e9a0d266825d9a09466815e9a05766815c9a054a681519a6d26681509a017668051002d1e6735c94b15a65b5c99654252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d6529349648e2592349644e25913494a0ea5283994a0e255928956492558289560925283694a0d65334d94e1025334594a0d000b4392cd66509349420d24b35192cd264e95c93a5424b34592c5264b1459300b24c02492c1264b04500293e43b5e90ed7643a569204e24813490e93a43a4690e8fa4392990e496438299104b24412090e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915e8e45763915c8e454a391518ead263b0348ead06391508e41763905100291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d92a8b64a62d9288b649a2d9258bc9362f24a8bc91a2f2458b64922d8298b609400a43890d7a2b9388ae4d22435a890d5a289388a24d2288388a20d2243528904ea241398904e2241368904d6241348900e6240350028fe11b5a88a54211b568864e211b4e846d3611a5e8469761ea4a87a91a11a5c8744a21d12484696a11a5684695611a548684a21a12484694a11a468468fa17a5c85e9521192a8464a6119288545721515484649a1192584c92a132468464921182984609400a3b81117a0445a8385720e1508381720e05081115a0c9388324d20445281096a0a3508289420a15081095a091288108fa04239810536041418101360485c8121520482c812092040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff95c7fe541f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f61257d80a5f692c7da481f60250028cdf13497c4d15f125d7ce541f12557c4925f12457c4125f104500253de7c597bc911ef04479f145e7a5e79e975e79567b08e1ec23479e539e794679e4f9e793679e4b9e78197a04e1e813079e0540094b788d75e2351788975e2251788935e2245788539e2149788175e205100251dd3459782111d345177e571d325677a571d325574c579d315d74c539d314674c4f9d313d74c4f1d313674c4d5d63497620d1d6341758535d6146758515d612274c4d1d312e7524d1d312d74c065d301500250dc3b5e7448e1d123470ed69c3b567388e1ce2347380e1ce03470ed49c3a3a730971cc25470e8e5c9a4d726915ca144726499c3a3870e8d9c3a3570e8d1c712870e579c52387164a1c512470e549c383970e0d40093f6e6969b9a567068e1b9a4e6e6935b995e6e6569b99566f84f1be1346e6549b99466e64f9b99366e64b9ba85c6ea151b98196e60540093b6a1179a845a6ded71a84596a1161b615c6a1159b4a386d28d1a84526ced71a84516c48e9b12366c6491b11366a1141a824d6a0905aec506ba531a815a6b2d41ad1246b2d01a81566a9141ab1246aad01aa1286a04f9a81396a0135a80410024dda7144664979a6234664949a4c506925319924668e531992456645799915a6865419915667a4f19e93467a4b19e81867a051991526645399914d6644f9991366644b99912d664065999386664c1990150024cd8cb5a65e5418cb5663297995a4c6569118ca5a6329598ca5263293992a5c64a9518ca4a6329198ca426429518c95e63e4d18c9526325298e4506325198c8296320940092f62e8d17f34a5fcd197f25a5fc959892385fc9397f2425fc8f97f23d5fc5797f15a5fc5597f1525fc5397f14a60d161834505fc5197f1425fc4d97f12e600171800545fc0657f0150024ad7d8485f61116d35e5b4d697c15c5b4d596d3525e88d17a1345b4d396d34a5dd161774505dc131770405b4d196d3425b4969752505b49597413c5b456972a505ca5116d1565c28e1711445c24e16d14e5be4f16d1425b44b96d1295b40f56d03100249d4f34a53cd196b14453c9796a23453c9494f24a5a11416814c53c9196713c53c8d96613c53c8d54f15e53c5754f15c58e5514f15a5885416214053c5594f1555708e95c2365705395f1245705095c13a576d015c1365704995c12553c5515a15c5684f15a12c53c54958a385624e14f14e55a5715695455a4b14f14a53c5195395c54e5515381854e0514f14253c4f95215453c4f54f12e5425514f12d53c0654f01500248d3f35d5365413f3554fcd253f3454fc9754b1504fc9553f24a4fc925492454fc9213f2464fc9153f2444fc565461344fc54544a485129113f14a4fc5253f1485084e1421344fc5193f1454fed393f93d4fe4d53f14400213d344594f6511344514d05793415d4d01593404e4d01193403e4d00d93402e4d00b536b494de0d136b414da1353402c4d0099340254d00913401e00212d26b5d4c48e1312344c44e13113449ad453045c49ad352f15049ad1526a5d4b44a12d12449a94526a4d4ac5412b05049a9152695d49a545269494a24d12694149a1392702c49a124008474961111b4594925111b45148e1711b15648a1711b15546c1791b05d46c1391f94c47e5011b04646c0f91d93c4764c11b03646c0b91b02646c0791b01d00210d0fb5e43ed691895c4625410fb564588e1162344584e11613443ed490fa4d43e91512a5c44a9511292844a4910fa3943e8d50f9394411611045043e4d40083f40c5690315640c5390314d42c9210b24442c5210b14440c1790982c4260910305a40c1590305240c1190303e4184f10613040c0d90302e4108e10423040c0990301e0020ed00a4840291100948402510e8c5e3a3168ff35c3a3164e8c583f0970fc2503f0570fc1503a3158e8c523ead70e8c513e60d8e8c503e1160f84503a2938e8a4d3a2930f5c583d7140e8a423a2904e8a403ce900e8a3d3a28d4f0c583c3140f094c3c2500e894e3a2534e894c3b5160ed4503b4930ed2403a2508e89413a2500eb4503a2168ea3503a2158e883e3a20e40083739e130cc94639a130cc945332178cc85d332170e20543880f0e20343880b0e2024332168cc856332154e0036332150dc85c3720f0dc8343720b0dc824372070cc852332138cc84d3320f8d985c366150cc83d3320f0cc83635c170d70543320d4d583d3560d4cc8343320b8d285c34a150d283c34a0d0cc82d3320b0cc82633c170cf05433c0f0cf034332094cc824332078cd05433207400833304d28c1346304978c125a324570c9150304958c792831e490c12523184e0c6134304938c3a5c30e950c392830e490c124a304918c12423044a4c11250020bcaf35a2fe940af3562fa8e0af34e2bcd08af2392f2950af2312bc4f8af13d2e8520ba1442bc178b882c2e2090af05a2bc158af0522bc138af04a2d1160b44502d0530b41402bc118b185c2c6150b182c2c6090af0422bc0d8af02e2bc098af01e0020acad2442b4520ad144270d789c35a2a8d70aa3502a8570aa150270d589c3522a04e0a8134270d389c34a293160a4c50292930a494c2925009c346270d08a323c270928a22402709189c13e2704f49c13c2704c89c1312788e89e2362704c09c02e2728c09c02900209c6cb5a26a9406cb562648e0990341b2d386cb421b28e4972541b28c49603c1b24d894a302520f06c93524e9206c85e1b217491a4a2469186c85c23a1508e84c23a1108e82c23a0906c85a1b21586c8551b21508a05c2281308a0442280b08a0241b21486c84e220170880541b21346c84c212170848542121108482c2120906c84a20c900832301b21188185c2061506c8451ee928801401ee9187f1281ee8f87ba321ee4a47d1441ee4847c1201ee0946c8441e0170780541e01307803c1e00b0780241b21086c83e1da1106c83d1b20b87385c1ce1507384c1ce1106c82d1b20b06c8261c0170700541c0130700441b20946e24a1b89186e1291b20906c81e1b2074008231749786b1341749485d24a1a71405d2461748e85d2361745785d15a1745586593c1964d05d1521908e0642341745386195c1865506193c1864d05d14a1745185d1421744f85d13a1744d85d95c1765505d13200207c4025a1009585b238100938402421008f8592541008c84012e1004b455a48156910561341565504005e1001744e24a1389184e14a14a4d04e1461464d0511281384f84e1321384b84f1441384884e01d1001704005a10015840055100150400521001384985c1261504004a1001184685c11a1504683c11a0d0400421000f84485c1121504003a1000d84185c1061504184c106110400321000984001e00206c3e2480f89103e1440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d65301d2460749081d23e0748e83313c0748e41d2380c64f01d2360c0570301540748c82f13c0748c42c94d0b25142d1440b24941d2300ac5202b12007457828a300a6480289340a24b01d15209c8c02712c0745282445009050025124092d002412007451822a3008a4b01d13a0824c0211440824801d1360740781da3007a4d01e1200761701d01900205c0125a06e170012560688e01a034004938012420620900123e05e9500123205a0b0011260548c01502c004494141480041781302c00416801056040130100440400f0100340041480104e0041280d4580351400d1400041180a05c0281500a03c0280d00a02c0041080103e0040e8081300040d80505c0141500504c0141100502c0040c80102e0040b40285c00a1500101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1273 bds_26 (dagTraceF m_26 s_26 7 f_26) (cur_26 0) s_26 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 608 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_19 : treeBlockF 608 640 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_20 : treeBlockF 640 672 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_21 : treeBlockF 672 704 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_22 : treeBlockF 704 736 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_23 : treeBlockF 736 768 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_24 : treeBlockF 768 800 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_25 : treeBlockF 800 832 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_26 : treeBlockF 832 864 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_27 : treeBlockF 864 896 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_28 : treeBlockF 896 928 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_29 : treeBlockF 928 960 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_30 : treeBlockF 960 992 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nj_26_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_18 (fun _ h1 h2 => treeBlockF_at nb_26_19 h1 h2)
theorem nj_26_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_19 (fun _ h1 h2 => treeBlockF_at nb_26_20 h1 h2)
theorem nj_26_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_20 (fun _ h1 h2 => treeBlockF_at nb_26_21 h1 h2)
theorem nj_26_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_21 (fun _ h1 h2 => treeBlockF_at nb_26_22 h1 h2)
theorem nj_26_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_22 (fun _ h1 h2 => treeBlockF_at nb_26_23 h1 h2)
theorem nj_26_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_23 (fun _ h1 h2 => treeBlockF_at nb_26_24 h1 h2)
theorem nj_26_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_24 (fun _ h1 h2 => treeBlockF_at nb_26_25 h1 h2)
theorem nj_26_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_25 (fun _ h1 h2 => treeBlockF_at nb_26_26 h1 h2)
theorem nj_26_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_26 (fun _ h1 h2 => treeBlockF_at nb_26_27 h1 h2)
theorem nj_26_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_27 (fun _ h1 h2 => treeBlockF_at nb_26_28 h1 h2)
theorem nj_26_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_28 (fun _ h1 h2 => treeBlockF_at nb_26_29 h1 h2)
theorem nj_26_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_29 (fun _ h1 h2 => treeBlockF_at nb_26_30 h1 h2)
theorem nj_26_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_30 (fun _ h1 h2 => treeBlockF_at nb_26_31 h1 h2)
theorem nj_26_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_31 (fun _ h1 h2 => treeBlockF_at nb_26_32 h1 h2)
theorem nj_26_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_32 (fun _ h1 h2 => treeBlockF_at nb_26_33 h1 h2)
theorem nj_26_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_33 (fun _ h1 h2 => treeBlockF_at nb_26_34 h1 h2)
theorem nj_26_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_34 (fun _ h1 h2 => treeBlockF_at nb_26_35 h1 h2)
theorem nj_26_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_35 (fun _ h1 h2 => treeBlockF_at nb_26_36 h1 h2)
theorem nj_26_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_36 (fun _ h1 h2 => treeBlockF_at nb_26_37 h1 h2)
theorem nj_26_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_37 (fun _ h1 h2 => treeBlockF_at nb_26_38 h1 h2)
theorem nj_26_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_38 (fun _ h1 h2 => treeBlockF_at nb_26_39 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1273 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := nj_26_39
theorem lb_26 : LowerBin m_26 s_26 g_26 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff0000ffff0000ff
def s_27 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_27 : Nat := 0x1100003f1300007f
def ep_27 : Nat := 0x2000040000000000000000000000000000000000000000c0200000811000030130000201100000010000040
theorem epk_27 : ep_27 = edgePack 0xff0000ffff0000ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_27 : KnownBin bds_27 := by intro b hb; simp [bds_27] at hb
theorem sub_27 : ∀ b ∈ bds_27, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp [bds_27] at hb
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_27] at hb
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811c08a14406201100860a9680d0001 0x1c4580368a00681000c02e01705402c0780540d00a00e01003001c0b80341500602600b044014038020570038aa0030240060280e05681b0ab03314e0642840c04f81709900512d0042540ac4981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900602e00a05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919bcf14f772296e8451dc50a1b7313f6b4276c944dd76899ad612f56a256a3c49d1b891a2d04f42e09683011cf50219cb03f36e0766500dcbb01995d02f27c05646809c6c0118a301f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0730e03bc28f900a003c2780f01a2302600b0960244480900e21c0304600a11402044008010020040004 0x1f0347a481fa3078170182c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c1d12e084b6a85ea014a684a8e11a203a800d9d82e0c0b5d81e7406558125204540146e171aa38680d0d014620917954200516a30580b1502c50121301c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0x1784f1f81e5a014b408970536d8a2d604ea80853c0ea401b3f02e5a0451806ac80b57148ac2414c052989054230a4069440b279184e02c922412809249a04c450962812048231184502c840890c4c208903d14c 10 1023 4 15 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f80895c053c9ae78350ee4b9d8943991c72234de8b1b914369266c240d60992c053311e6613cbc4798c0f210126115cc02a9180e2081a43014 8 255 3 7 11 2047 19 524287
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc188b00de1bc168ac0d80b01586b0560a07402804a3941282504a080b002003e1782f01e03c0704d09a001a 0x9e4503404c0a0143103c9a15c2c0142a024260509403c930342801c9123890234140388e05c8d0548c03c8b0341a01c0a0281001c8405c830545e23866230a215ea01529f14a9d1469c13a9b1369912e9812d3a125021229705e9605a95056920528f04e8a04a89046880428703e8603a8503682032810263a0258001e0201d 11 2047 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03c1761ec1d83b0760d8bb0341680cc388b00e00bc3706b1d60a45482714c19812862189e0c218011001 0x2f8ae5e9546307974572e4aa5c14cb728886052d4ae28814b3268f8172c8265704caf2695c4a2c11c5685c6b06956571380a5485c630494c11298265395ca50a88a05354af6a15dcf2b99c56b34ab66155cb2a99454b24a76314ac528d8050afc9f5e13abb26d6c4ca00970292db40b56215ab02755042a807d480ca64154c0293b04c0a084ec0b4081537089420d0980a0a014 11 2047 5 31 10 1023 19 524287
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510088042090448003e09a14c046002e09700b0230a1410a0048224010088004002000c105042801400a0050000a000 0x6f8540183433230080206d054018148cb4a8c3468ba398aa318995e889528814a869466f13d6c93a85936849355212e171228405e8385d8305c8205a808568005579054770527584e7384a73046708427003e6f03d6e82e4102a6e026048226d81e6c81d598346ba486b2445a858590543e044039541e014688346893469a4a692465a84a680465683e558325482e538224d01a1e016039542b8140415c0415c6415c639543584c6215c619546113c6093425814 13 8191 6 63 10 1023 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8743a1c1e070363b0d868741a06730180c049a412072381c0e043201008040200100000 0x7e134f9049ecd03fd1d7f236fd253f6487e8277c042f7075ea0db7c16ed02af404de6096940f17812f10b9e00f3bc0e76a38ec071d4173a42a7401ce50b9c81538c1671024 9 511 4 15 10 1023 19 524287
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007e17c17a143c3e23c13a13813233202e22c12632222012001a31a01621601221201011001000e10e00c1063003000 0x8f01e00c4f0060793b35e9d1ad4e0d5a6e6a53434e999a54b8d1a5a6852c25a9512b46c8f9b647b2913d5e09c9884d6502632605a9182b47c13a3a0851c03e7001ec700ba360530b02284810a6c0688002cff0547681a3f8151fa0a8fc0448b1223ec150cc048fa0548a0223e411224269020548180a3dc151d8028f603487a283d41521c098f40548601e3cc15214079050548282a3e4092060a0fa04c810203c4171be078da01c 12 4095 5 31 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xafaa0a8262982609060280200709a1681a0681a04912048120388e0304c0284a0280621806010402 0x56cd2ab468d59239ab118d5456aa82ad5214ea88a15404fa9e27b1b1356c8992704a88824d4e05ea682d53015a960a54a04ea482551811a8a085440368d81ad040b90c05540026088114fc079b203b3d1489e0a24e417256469250249b11a4d40d2440493245898a284c05325e2812b2509202210c0524e07925250920a24845124447120138 10 1023 5 31 11 2047 21 2097151
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84d71a0321602b85702e0544a0530a60444804f09c1342604c0161282500a01401c6304600c018018c20802 0xafa284d4532ea6b573356b912f5bc96adc4ad6d252b61275a492ad048d672429f91f3788f4d025b66129b2892ad8486c60bd61052b002557811aa00754f0398e01b3780c63804d440255400f0c004ab82693604c2f012560912ae248ef0148a02e54c8e21c068e8014860124280d1de0910301c9581a4d88d2908b147450740203b0072862b9421540500c1788e1e20b905054 11 2047 5 31 11 2047 21 2097151
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4388310620c4170ee05a14f4905202023c2780f01a2302584a094028038c700c1180284500620c008800800 0x74028bda38bd2300d02001814c915ec8152bf94dbb94ac6946c5945a893a8e9365512e19122c505ec485ac3856c0852c004ebf84dbf03ea283abe83670832be02e4402abc82609822bc01ebb81d78234ba050b204c78248b8a4cb82449c85c928249a834b5a5cb52549102476a3c3183cb22549c944b1034938248f024 11 2047 5 31 10 1023 20 1048575
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8360e82cc398320e21b87684ff1e0382700c1180300508a0121240480901012004008010020019411001 0x6744933c6a19c340cc09c664493306819a4500192665c4a006099b645edaa2d6cd167648b1b0456d6a296ad1474c8a19534ebc1a6e94936d24932e245d2120e8c5358c2926a145d10a0e7c16b360ad9604ec0026e580fb2a0738d032c5818d780ba1a0449d01a2380b64c1132226988014c7a286381331809988050c301e6140d30805983024c100e3b48e26c46803044 11 2047 5 31 11 2047 21 2097151
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790720d87b036039a6c2d81b0341680d01813005c291520202400784f01c11141843006008210020002 0x1d8061bc15cdd8aa050063942b5c9156e38a77185372a28b77142b009f4404c93e2544d126e282f71016b860adc0052df8236541177c07d4903ade81b39c0cb7405c8a02adc81307408b7003d7701dda22e6d0d73588b9b105cce8226bc8e35c469a1058ce02a6780d3586b99a05cd40126a049354475a9236cd02763c10b42075a7036af81743c0893c0344c0169a81a12c053428a1a004c 11 2047 5 31 11 2047 21 2097151
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808617c57c07a17a078164a6216206206206016005c25a15a058152317e1411211200e20c10a1081080080080042002 0x90812778973ba4a9530389001a488093b2049d9144ed926f68917a209dcf042e401d65c0daa6055d80265800f0d4049da4986b04cd89227444a39c049ce128e791c6800d39a049e935ef31ad794d5bc06a5b834ebf9a6cd08f7be475dc239eb91c7588dbaa46bd4234b39189c44f7a6273d213560098f4017b980a5c704ae3024e5811afe08396036df81ad480aa3e04cac01e19809608053260b9c8238c701a630113040918801ce101e7040d3588b1b4450 12 4095 5 31 11 2047 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e046063010c3801c002000fc17e03f01f80fc07e03e0581cb825c02e01700b021510a0050028010107043801c00e0070010a002 0x12b03440c0c16202c448081f405c3c00f1ec01c7e04d0f90447e4d25f73417d8535f51457d0135ec04a7cc119f20457340f9910325880b9f102228406852016020570260187b00d00301482d1660945182097607255804575eb15a81455a03155730539901425844f9111322804a85012680817a0105d800139c004a7fc119810427f80f9fd03d7f00f14b03a7ec0d9fa0357c00d0ee0327bc0b89202a7b80981f0227b4079eb01d7a08e1e72346c4171e423878c8d1e21387844d19e0344d88d197034 13 8191 6 63 11 2047 22 4194303
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00ae1ae0ae0a83a4269e6806616606226205e25c15c05a158121c1e11c11631221011000c20c0082080042040002 0xef02801c5521b2388688c0280203c00f12b0348b11662945189c9762625589457a2415d834555eb1527285299f1465544e9261362d04b83812288c15a0d055880139c404a87c119890428780f94d03a8740d9040328700b89602a86409825022860079eb01d6780d105254494091054504900907c04400cd700305c835179ed45d858d75e63596c0d56153518509756f2594e09561325184893611245840574ce1591d45560f15183817a0205d83813a0d04981410a030417240e99b0365500a9230262c4078360127e40d1f8024828911b40447dc0d0080547d80d1f5034818171f3024810171f203400c151f40346d114188040 12 4095 5 31 11 2047 22 4194303
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002d8b642b205806a08ba65c02d05602b0054129054029c14e00b7050228014008084001c10c085042021000800400086001 0x9001723f0548f81323d0440280706613055c0e0530408e892a3924655c0a459021a38d6a8c356a24d3a883429288f64823aa188da83235a0457a8015d9f45727715a9d855a751559d05526e1529b453a6a14d9a45326314a98051a5d1459505124d1429304fa4a13d9244ba4812d5580e5150312d80764301a908066410188f005a3b0158e0050090116c4170f14548cc1416402c3c49713905c15c0521845e805175b634d8d8d2635345780d063425d8c89553b24d8c4926302455b49047b14d8bc5262e1453285062505a8901660e0568041460e04688c115d003e6480c96302e44c088a201a154059ac0448ac9122a1448a05500705c818112040548888e2212346080e1ac458 13 8191 6 63 11 2047 22 4194303
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf865b2190c0e02e370b8585d0e070381c0e070219008031180a25028140a005000000000 0x4be5725e2a92894c92c9e4880623d0292d840964144ac0825c4952d2469611f4ae8ca4b25b2a92556014a2c086532b929154944a64a04f24f0312701492ca20064d0032492395c918aa48a5324428821814 9 511 4 15 10 1023 21 2097151
def cc_27_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0e2e0e0e0e0e0bdb8959090909090906d686868454040404040401d18180300 0x27f4953f2469f0aa4f65327a2893c8189e00a4e65726b2992f1449180c47e052732b93914c9c4a24e00626f0293615c9acaa4cc512450311f0149a0ae4ce55266289328189900a4c49025847930a30 8 255 3 7 10 1023 21 2097151
def cc_27_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608228207e27c17827617607607227207207207206a437a3032c22442402211c31821801611601410e30e00a2005000 0x53c8f2930614e240a48100064f003279488300411e5228f06307949a3aa491b5224a68424358b5eac1ad556d5aaa6a553b4ea99a5540d1a9f6854ea4aa6d235328fa4947b4d13e9309ed344ba9925343122a0c90d300fa9707b4b03c2181c8c40d6950654a031a40184b8512822691d01496c9a0a60527e2992d134a3428472052592692c144a2c9a5140e26128931134a1c9e4ac4d2552894293ca10184fc952824913e1549b0a64be5124703120014 12 4095 5 31 10 1023 21 2097151
def cc_27_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0c8b80aa3540a427e8f01e03c060cc0180300600c0104200400800c2180300600c018030012801 0x2be15caf45529c134af0062bb01418c0f0100309cc5727c15494453266144028060430141784e2d535ab4cd5ad134eb40d0acf23eb388f6992359208cacb15eb2056ac7156b1854ac514eb1052abf146ae850ab9136a644d6b812e9204b55903945c0c4bc01dadc066b6015044046b4244acc122b2044abcd72ae350ab4172ac050aa40e2a8034a95162a4450a8c932a204ca841029c234 11 2047 5 31 11 2047 22 4194303
def cc_27_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602c04e59c1382704e046c881101e23c0688c0961282500a00e31c0380510a0140280500a014028050005 0xb7c972de2549888f2dd028b70092ec34abacd1aea25eba496ae6256b8c94ae024eb6c92ada246b6490ab823e9288f6cf13ab384e69a1369284c69a126ae44946802db600a6d7025208086b415cb50142a3134b480e29e134a1c49285134ad0912cd048b30112ca018b24052c3458b09142a324cb04132c0040 11 2047 5 31 11 2047 22 4194303
def cc_27_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d02d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a802a02412012002002002001821801800c30c00c0003000 0x2fd2a801924becae5f4552f92797c13412c0a5e8172f30a97903cbc41a0280730b49b7e24ac8d23642917202bd8f95dc78ae63056b172ad8b155c50aa61a54b0c29d8594dc289f60e4f7062795d13ac149b6044d6ff26926932bf8975f84b4c003b7b81abd80cdea062f002d77815bb80a0260465046945a4cba02e5ce1428247972828b90124a08e2e207170834 12 4095 6 63 10 1023 21 2097151
def cc_27_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x88442211088441dae85f2e154a8542a150a8541f8f06a341a0d0452010080400b0402002 0xc7554c713cc6d34c6818c6414c4d5cc213cc0d34bf52cbe818bcc14bf53ac5536c4d5cc493cc4534c412cc3c18c381400d44c0534c255cc2154a7134be418bc814c115cc0d54c054c9413cbe018bc414c053dc0135 9 511 3 7 9 511 20 1048575
def cc_27_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2f42f40f01ec1ec0e81e80e41e01dc1dc0dc0dc0dc0c85c80c80c80c80c80c80b45b40b402642401c21c0142140005 0x33c34c9989133c23d95c8d73c240998d0339450cdcd400324c00c53333458cc91401a34ccc453330140cb11632b450ca8933292401ac1335545ed5116b52459d451634c456d2d14b49451d1d1433434ebf8d374424ed0c9374224cb6c926a0245cfc90b3e241cf49033b23dce88d73815acd855b3514ec305373513ecd04e723132c844c72f04ecb81372d04c2281246a045ca010b27041c9810315154c905332214cc004d31d154c244f304134bec062f4014 12 4095 6 63 11 2047 22 4194303
def cc_27_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a07028ad10220440880e95d03a060ac0180300600c0132a22440614c0142280500528a014028050005 0xd744e35c130dc896b71256dc093b6f24dcd0916fc242da857b6715ad9855b65152d9051b34145d8c4fac413ad804da63132d7c4bafc12d3180775e019d6c0541d011d4d17359248d6091357048d581135335cd1897341250ccc1732c050d291735025cd3c9434e05cd3414339158cdc4d34a35cd1497340250cc81732b050ce44eb48136d19163454509889333104cca810341458d01142a324ccc013329040 11 2047 5 31 11 2047 22 4194303
def cc_27_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a83506a0d4181700600c01802e13165c2b8160aa1540a81502a040a801001c23807008310020040061006 0x37d25cdf09525124cdec0a37a024dd8d6375350e24d7b8835ae14d5b80352d7cd3b0b34ddfc9377e245a9c8f779239de08d6d9231dc052b6f149cd451b0b141cd44db641351c40f777039dd00d488031c4049324134c885136e248db491310148db01236b044da406368014d2916353450a8c932622401ac1301a040d880f361030c4c5731d1549404f29c1340500604b014 11 2047 5 31 11 2047 22 4194303
def cc_27_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc168ad0581b01586724c1981302604638c1182304227c4f05e03c022c40080100200308600c018030012801 0x39e244d4c5139c15ce6857282248ad0910280481f011003154d4d1439504ce501039103ce400c02601815c05003124e7d1679d451e5c9778d25ae6c95b99255e6057b9715de5853b6514ae4c51b0d142e484fac613ae3c4da6e132e384bb8d12d3280778c019e2c0541f011e1c17386050e108e383234cdc4d382038e040d251344 11 2047 5 31 11 2047 22 4194303
def cc_27_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209a498198098061c6006006006006005465405215204e24e04e04e04834804804804234014003c23a13a003c020001 0x3c1349efcd07be14de945142601cf39167cc451f2c97bca25de909578d252dc892b38246f2455ba4155f2053b6714af1c51b18142f184fac813af144da77132f104bb8d12d338077c301af08067bd018ef005bbb015ee805025011c74d53b7238ed88d337134ed40e3b4034ec91731d450ec01427c254eb40a3ac0249f1143a9150ea01400335c00c573a501801d153a445ee39177b835de20d674c355eccd47b134debcd17ae25dba4966ab255eac947aa24de9c917a615ee60577a614ee905279b142e645077113acd84dba305d25816475055e881462604981c107a0144 12 4095 5 31 11 2047 22 4194303
def cc_27_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43f40f40f40f40e83e80e80e80e80dc3d42d40d01c043a23022c12031c11421401010c10c00c00c0042040040040001 0xa08d73da038f540d3db248f689107c0440a0d33d6138f544d0084508a0160a63408a0d24d0341f48537d1145f1117b9745dfa8d77e8355d54d37e7349f98d1780341f94977e3255ac4937e224af84927df248f7891bdd245f70912e3241f2c56bca159e9855b97151e9851bc914589c166080511ec137d904af60127d7048f5011bd3045f4011092041d28513c1018f00063cd244ec8513bf018e705139a154ef806310138d29163a515415c053c0134 12 4095 6 63 11 2047 22 4194303
def cc_27_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc5b83706e0dc1b8322e02bc3782f0564a83502a05409c738270236402800e11a1340588a08e310610820002 0x40005c7fe0a0ff48f1fe0943fb1247f4050fe40907601c135034006488fd4971fa12a0e802824404800c8d1311183f002c7de040fd8d35f91a540534680668b00897a0092d3fe2567f04a4fdc939fb126bf323e7e447ab404e544098ad912d7e2252fb84952689096702d7da052fb009470810b134547408b8fa4141899ae2734547a40a8298111f01243e40507a2088ad0911ed8243d60447c06a89cc9713f926be0245 11 2047 5 31 11 2047 23 8388607
def cc_27_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50ca0941282504a07ccf05e005c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a038832069058d420a9284140500064990480a00192640e15c81a2a89985114e09a40c0188160284d891210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ab10525500a2c0a1416fc27ace84d575896a9b12581209a52412497022c080412b40524600860312640424c 11 2047 5 31 11 2047 23 8388607
def cc_27_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00bc1bc0bc0bc0b03b00b00b00b00a439c29c0981884022000000000 0x21f24a87a919fa2548760a21d0247ea97216828850091faa5c86a0a21a0244a04f21725c85a95091024852572141541d04b076a302b80e0e714084a92a122462b84a4ec12188cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d5d84f54e9355b64b61812985e495319212b60e48c8312d20b61602a8560a61502884e09a1302584609073821 12 4095 6 63 10 1023 22 4194303
def cc_27_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0ac0a447587407407407027007007007007006656416215e25e05645415405401dc1821611031000c20a1062003 0x8be9362f24a8ba91a2e2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d5c64b6331298ca495371212da0b63202a8c60a6310288c209a300258b6090770218b00e22b83482c8d22a1388a64d2290388a20d12894c5468f20923426a0d221a3a8248d9691295144847623c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192356fe5359d94554e4f62793989c4d55d1315a24a5449212680f62683a8980e6258388940da248358900d0a28317fa8d21283439c0921ea4c88a1421202480c8d2218388089121ea547fa921fa25485c0a214824 12 4095 5 31 10 1023 22 4194303
def cc_27_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c706303102860c3021810817c23e01f00f026060c9060028214008084001820c0060030010208004001820c0060000c000000 0x335c0064b8ad0951d492a27c1542068b84e4171198ae17413c20a0a84ac0d23a09a0f60348ea6931ccd062291d4142367c829aea05156a094a8d12146609a3e0114ba0169f10258fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bab20565558aac7b1517c629ae9c51569894a8c1218f40bd1e41763c02e14d0592700ab1dc14a3b028c7205046409a844114b981692a0258e04b91740923712e45c0240064a917c0900191a45e02424a04917c5722f09e0ef12c 13 8191 6 63 11 2047 23 8388607
def cc_27_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a03a00a009a39a098198065a6216015c25c05c05635605225205205204c34a14a017a1411020c20c00a1081004 0xfd51424f02e49d0504e62b926c0624d00a0f105c91a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f28aebaa15556229b2645264c0a2ac61414680ba8481549d826c9704992c08a52c1063812246e2542720b840c141fe91c4910389200683bc0a0928122822309160592280807801e49435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47ab544e547098ae912d9182532244953b89097503d25806a5bc0b644014c87025208042fd11520a9224162347e86b91d41423a0200f62409044712044d239828480034 12 4095 5 31 11 2047 23 8388607
def cc_27_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0228d0838404202082e487203901c80e40682b401a00d006803401a00bc55a129101cc0c00600300006000 0x97e4712f88d19b89a4b00389520692d89718811e4ba1289722492bc0a25401235335079a2b0e785425a8204b634d96868af34925a4120ca214d90228a8ac12505020cb22389624692c04e25789a19e0343044792ac4a2550924a90289500486d0d411502c22a24934e483284536400a2cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f30565ce8a8b8013d97a2752f04e65d89c4b813696e26b2cc4d186898a290594120a27800f65701d4ad03995807129c0da5301aca5034302062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_27_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa177a7417027007007006e16c16c06c06826806806042da2c02a12a02812232201e21e01c11250e20a2005000000000 0xd61ac4ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f38565cf8a8b8813d9ca2733804d58c098a2c0594160a27980f66f81ccde03531206200cd70019ae4d105063a2a862117268a2e1b105c9a269332cd05f48a6bb01459b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bad9c565a60aacd71517d029aebc5166b02f4d505d9a80b8710164d802acd30529a40a3340142671ae4b51349986b92d04d26582800335496c26800cd120b11a4bf1389742692c80e25581a4823547ea4b90f893641122bfd23c97c2512e4492588144aa024 12 4095 5 31 11 2047 23 8388607
def cc_27_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x2d05a0b4158ab0560a07402805004ac885009c220c400800a3140280500a014028002800 0x4f704c9ec080c4c5727a00c4f30149d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332417d42baec4555aa8a6cf21499e228ad94504db026cf00499de08a700106671a24cc3543620b8620141fe91c416234620270cdc4d0c101c19e0347e84a93a40a27401234a3589c847938c8c27101e4e1030 11 2047 5 31 11 2047 23 8388607
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_39 (Nat.sub p 1248)) (cc_27_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_27_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_27_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_27_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_27_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_27_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_27_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_27_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_27_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_27_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_27_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_27_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_27_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_27_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_27_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_27_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_27_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_27_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_27_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_27_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_27_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x277a499ec1327b0409de916798189e6052779499de516778499de11400b4f9bd17a6f45d9bcd5a6f34e9d00a2740249bc8e66f2359bc4e670a3c9c28c27083c9c20c26f1359bc0e66f035002d2e6834e9a0d266825d9a09466815d9a05466805e9a01766805c9a014a680519a2d2668050002d1e6735c94b15a65b5c99614252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34d96a1025a34594a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b4392cd66509349420d24b35192cd264e85c93a1424b3459340624d01492c5264b14592c1264b04500293e43b5e90ed7643a569200e24803490e93a43a4690e8fa439299140b24502090e4964382990e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915d8e45463905e8e41763905c8e414a390518e6d263a1348e6d063905000291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d9298b64962d82a8b60a62d8288b609a2d8258b89362e24a8b891a2e2458b609000a43890d7a2b8388ae0d22435a890d5a289388a24d2288388a20d2243528904e6241358900ea240398900e2240368900d6240340028fe11b5a88a14211b568860e211b4e846d3611a5e8469761ea4a87a91a11a5c8740a21d02484696a11a5684695611a548680a21a02484694a11a468468fa1192984649616a5c85a9521182a8460a6118288505721415484609a1182584892a1224684609000a3b81117a0445a8385720e1508381720e05081115a0c8388320d20445281096a0a3508289420a05081095a090288108fa042398105360595c8165520581881605204141810136040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff85c7fe141f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f782c7de081f61257d80a5f60250028cde835d7d2141e83557a0d25e83457a0975f20507a0955e824a7a0925f02457a0921e82467a0915e82447b4921ed2447a0129e80497a0121ea9387aa4d1e80467a0115e894d7a2515e804400253ddd45979a911dd451774979dd25d774559dd14e774519dd13e7744d9dd12e774069dd01977cd25e013477cd05df14d774061dd016774055dd01400252dd135d7688e1da2347680e1da034744d45d945c744d35d8050744d15d125d7580a1d6024744945d124d750541d4050744915d114e74a061d1149744175d105100251dd0144717165cf244717145ce15c716959cd15c716955c595e716575c594e728131ca040716519c593e7200f1c80307164d9c592e7164b5c5819716054009436e8d79ba35a70c171c30506e8d59c0a387028d1c08387020d1ba3526e8935ba2456f4971bd2546f40a1bd0246e88e5ba2356e80e5bab586ead41ba0350024fdada5a6b6959ada4e6b6935b5a486d6911b58486d6111ad95e6d0061b40146b6569ad9566b6549ad9466b64f9b083c6c20c1ad9366b64b9ad8196b84e1ae1306b60540093b6ac921ab2446ac121ab04464d1799345a6a6d719345964d161a6a5c69a941a685c69a1419345664d149a535c64d145a413664d141a2c5868b1419324e64c9359324c681161a045064c9099324164c9019e24064c8f5932356731419315a66ed419315664c4f993139661161984506605319814064c1399304d64c13194c5865314194a4c6529019304264c105930400024dd9214c5dc9199114c5dc9157715e5dc5757715c6325518c93c6324d18c8186320517715a5dc5597715562a4d97715461c5718713c61c4d18712c61c061870145dc5497714e5dc5357713e610571841545dc4f57713c5dc4d98195c606551771356004f5801355dc4d17712e5fa5517712d5f05717c1545f04f17c1345dc069770195dc0617885c5e21517883c5e20d1770165dc055770140024cd6bb4a5aed196ba5e5ae9697385c5ce1416ba565c80a1720245ae949708385c20d16ba4e5b89716e2545b80a16e0245ae9296ba465ae9096b8295ae0940092f56cd696a05056cd596903856cd395b34256c8f95b23d5981216604456c579648185920515b15a56c5595b15256c5395b14a581161604505801316004056c5195d95c5765515d8185760515b14256c4d95b12e56c0655b0150024ad5924456412159044520d794835a558d715635055817156050520d59483525500e154034520d394834a54316150c505429315084c54210148346520d094f23c5209294e2405209194812e5204a54803e5200f54803c5200c9480315228e948a365224a54803000249d1c35a51a1411c3565144d145038470d391c34250e4f11c2365084f1420304708d5412484705791c15d4fc9293f2464705713c1544f05313c1444f00613c0144705691c1564705551c1544de5713794c4de511378184de0511c1524705393595c4d65511c14d4705313215c4c8551321444c80613201447052930a404c28c11c1464bc5712f1544705152aa4a4b61012aa464b20a12aa3e4aa8c92b0204aa4951c14449c5712715449c5312713c49c061270144705091c13e4965111c13d4704b91c12d48857122154488531221444700691c0194700611e85c47a1511e84c47a1111c0164700551ca4a4729191c01400248d1734945cd151725d4661411725545c9251724545c5251714500213d0c45945491115144431145141544309750c2554305790c15d43015910a384428d10c04e4301190c03e4300d90c02e4348e10d2304300990c01e00212d06b5d41ad4506a5d41a94506a4d41a9150695d41a5450684e41a124008473d7165052443d7144f5a5d3d69550305c3d65590205c3d6554f585e3d6174f584e3d6118f583e3d60f4f583c3d60d8f58353e2d24fc1343e2d04f894d3e2514f884d3e2118f88453e2088f58343d60b8f58263d6078f60343d607400843398d78f3a383ce8d0e635a398d58f0a383c28d0f09383c24d0e63523988e8eea5c3ba950e62393b0934ec2453b2510ec0263988e0e62363988d4e62343984e4e61353a24a0e605e39a8e0e712839a090e60520020fcdc15a370558e4238370538dc14d370178dc05a370158e083c3820d0dc052370118dc03e3700d8dd95c376550dc02e370098dc01e0020eccac5e32b168da35c32b164cac58362170cac5635c8e0d723432b148d635c32b144d3a3a34e8d8d412434e0d8cac5032a934caa4132a534ca941341140d004c32a168ce35033a490ce34032a158cbc50332490cc34032e4a0ca83e32a0e400837326110bb95e3224d0bb95231d140c704c2ee518c604c2ee514bb85e2ee168c40502ee158c103c3040d0c102c304090c101c2ee148bb84e2ee134bb83e2ee0d8bb82e2f48e0bd2302ee098bb81e2ee074008332bcd68ba0502bcd58af25e2e0930b82442bc968af2562bc948af24e2d4970b52542bc928af2462bc908af1292bc494b22542bc178b10342bc148af04a2bf140af0460020bcae13427ed289fb4627e8e4aba442ae4909fa3127e5689f9562a68e09f94e27e5089f93e27e4f49f85e27e1689f85627e1489f84e27e128a3c5828f1409f84627e1089f836284570a115427e0b89f82627e0780082b2785209e144236d788db5a2721708db56236d489aa3426a0d08db4e236d2897c5825f1409794c25e5008db46236d088da5a2569408da562364f48d93124e0f08d85a2489409214423615890238242510901382361388f03c2361088d82e2360a4008271b2d286cb461b28e48b2441b28c48a0441b2578891341b25486c94a21d1408704c1b25188603c1b24d88503c1b24d46c85e1b21746c85c20a1506c85a204140810401b21586c8551e68e879a361e64a47e1341e64847984e1f2090798421e60e87b3401e60d8798261e60946c8541de1707783c1de0706c8521d88e0760381b21387405c1d01507401c1b21286c8461c4170710541c40b0710241b21086c83e1be1506c83d1b20b86c8261b20786d0541b2074008231ac9206b2441485785215d1a0928682461a24d0680461485705215a14855852155148550521521485386395c18e5505214a1485186095c1825506093c1824d0521421484f85e95c17a5505213a1484d85b95c16e5505b94c16e5105213216a5705205a1664d05904c14815856a3815e4d05712815a1705204e156570520421521705203e14a5705304c14a1505203200207c4015e1420d0401521005284f4501005184013a1004d84d15c1004b84012d1001784005a1001584983c1260d0400521208e0482341001384585c1161504583c1160d04004a100118400421000f84003a1000d84185c106150400321000984001e00206c3e2480f89103e0440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d61301d2460749081d23e0748e83313c0748e41d2380c60f01d2360c0570301540748c82f13c0748c42c94d0b25142d0440b20581d2300ac5202b12007417828a300a6480288340a20b01d05209c8c02702c0741282445009050025024092d002412007411822a3008a0b01d03a0824c0210440824801d0360788c01f03407a4801e05c0740781d01900205c0115a06e170011560688e01a034004538011420620900113e05e550011320588c01602c0044981502c004494140480041781301c00416801056040130100440400f0100340041480104e0041280d4580351400d0400041180a05c0281500a03c0280d00a01c0041080103e0040e8080300040d80505c0141500504c0141100501c0040c80395c00e5500102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 1273 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 608 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_19 : treeBlockF 608 640 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_20 : treeBlockF 640 672 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_21 : treeBlockF 672 704 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_22 : treeBlockF 704 736 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_23 : treeBlockF 736 768 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_24 : treeBlockF 768 800 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_25 : treeBlockF 800 832 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_26 : treeBlockF 832 864 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_27 : treeBlockF 864 896 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_28 : treeBlockF 896 928 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_29 : treeBlockF 928 960 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_30 : treeBlockF 960 992 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nj_27_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_18 (fun _ h1 h2 => treeBlockF_at nb_27_19 h1 h2)
theorem nj_27_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_19 (fun _ h1 h2 => treeBlockF_at nb_27_20 h1 h2)
theorem nj_27_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_20 (fun _ h1 h2 => treeBlockF_at nb_27_21 h1 h2)
theorem nj_27_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_21 (fun _ h1 h2 => treeBlockF_at nb_27_22 h1 h2)
theorem nj_27_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_22 (fun _ h1 h2 => treeBlockF_at nb_27_23 h1 h2)
theorem nj_27_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_23 (fun _ h1 h2 => treeBlockF_at nb_27_24 h1 h2)
theorem nj_27_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_24 (fun _ h1 h2 => treeBlockF_at nb_27_25 h1 h2)
theorem nj_27_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_25 (fun _ h1 h2 => treeBlockF_at nb_27_26 h1 h2)
theorem nj_27_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_26 (fun _ h1 h2 => treeBlockF_at nb_27_27 h1 h2)
theorem nj_27_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_27 (fun _ h1 h2 => treeBlockF_at nb_27_28 h1 h2)
theorem nj_27_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_28 (fun _ h1 h2 => treeBlockF_at nb_27_29 h1 h2)
theorem nj_27_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_29 (fun _ h1 h2 => treeBlockF_at nb_27_30 h1 h2)
theorem nj_27_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_30 (fun _ h1 h2 => treeBlockF_at nb_27_31 h1 h2)
theorem nj_27_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_31 (fun _ h1 h2 => treeBlockF_at nb_27_32 h1 h2)
theorem nj_27_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_32 (fun _ h1 h2 => treeBlockF_at nb_27_33 h1 h2)
theorem nj_27_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_33 (fun _ h1 h2 => treeBlockF_at nb_27_34 h1 h2)
theorem nj_27_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_34 (fun _ h1 h2 => treeBlockF_at nb_27_35 h1 h2)
theorem nj_27_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_35 (fun _ h1 h2 => treeBlockF_at nb_27_36 h1 h2)
theorem nj_27_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_36 (fun _ h1 h2 => treeBlockF_at nb_27_37 h1 h2)
theorem nj_27_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_37 (fun _ h1 h2 => treeBlockF_at nb_27_38 h1 h2)
theorem nj_27_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_38 (fun _ h1 h2 => treeBlockF_at nb_27_39 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1273 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_39
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff00
def s_28 : List Nat := [0x55550000555500, 0x33330000333300, 0xf0f00000f0f00, 0xff000000ff00, 0xffff00]
def g_28 : Nat := 0x1f1500001f5700
def ep_28 : Nat := 0x420000000000000000000000000000000000000e0400000e020000101000001002000010150000105400
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb015802b835c0ae05702b815c0a81d402a01500a804f167813819c04d066813409a04d02489240920470a3031808a0ab680d4001 0x202600f83c0741e032d70186a00b8500542602811013058004240480e0200e00e0380585c0282a0120b00084803a4c019220010d0008281295e090a90465282128c0213d0089d03c4d81c26a0052e002910361781a0b40b0560442901e1380d094060460202100a0f80407a0042e00215001098008440181e0080ec58d3e206970a3477bda1bcc93dd7496dda4765921af88fd5e476a2a374a51980153c00a9600547002a18014fc00a7600537002998014bc00a560052700291a3e13d13096810473c8219ca0fccd0765e037238198de0bc55056140270041180107c0083c0041b0020b80104c008240001f 13 8191 6 63 10 1023 21 2097151
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe11c03806c2d43a8350681c47883105e2b83686d0581a47406804e19071845f0a01401882082104000400000 0x7a129b846680f99032560b900227e07804127a4c1e03c70081c24074d41ca506e081aa3868081801c600818020644c1883c5e0716020584f1694c014f15830010f29b5ea4d6a6b5698d4a4b4e90d2a234686d094a3e068f4053e014f4053c014e40535844c805317c4c1d85a6c159984e5c109503e0a0f5502e520a4f02238084041e0104939484c110b81420051104c 11 2047 5 31 10 1023 18 262143
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0340661cc180f005c2b80a694024248090120240480694c098030048c809002004004208008410020002 0x1c081680b004121001c01279604c370ad6c156d629da450b389f6613d5226a084c8049700922c80bd8016af82b5e052ba09d7012ad82359042ae06ca40d404170082a0104c0208ab00f0201da82900251289ae50350012b93c542702e3902496270024d2501a350248e8b11914004a64514001278ac0f2081e4002c 11 2047 5 31 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf85f03d0f62e83c8790701d47a8331660c45882f123e402800e11a1340588b0122202400518a014028002800 0x64886a0901d260041e008240e931e01c3c13c4e288f24f1dc243aa4c3c048e6930c4122514c712791a97a292d44a56854a50693a0926bfa4c7e494fa919f122bda447a484ac8f8111e8052d00a52014940290bb05e740a4e4129c0233383a66072540d81018950265704a010780209090146d6a04c170881a3502c0e028d09307c120e834652900151048243184c62088c20b002120b81c 11 2047 5 31 10 1023 19 524287
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d026033009804c025832c09604b025812427a63d01e80ec23311900c806402e11604b005802c011148803051410a0050000a 0x9d2349903895034940249e34e9c3429b23d9a2359804e970429003a960366a02a2f0260081e930129002c00814bb45eb9452b834db7345b415eb3152a214d8f14ab1146af1456913a2e1360092e00922ae05eac05aa9056a4052a304ea204da103e5903aa0036080320082e9f02d9202c0082a008260082500824008229101e8f01d8c24c8b2444e05c8824c87244861280092439024841380093473048710444a034062442d0248113a009367904e750427303a800366802a2d0260081e00812 13 8191 6 63 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d060d3e1782d8d913015c2b0531a22440788f01c1380700c1180300508a0140280500528a010210820002 0xa4c0084ccb45eca45ac7456c6452bd34e9134dc524d7e24944245c42410094d009490094500941c205abf056be04ea304dbe03ebd039b1032af0317002e210220081e008129e02c9d02cba344ab0449c02c070449b02c9a02c9901c99038b6148b50449801c9702caa014b204c9601cb004cad02c00824ab350aa050a803ca7034a602c00824a501c008440724c0e028008249001c 11 2047 5 31 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3b0760682cc3907205e3b83686d05a0b0360291d209c44f8900e21c0380700a21021843006008210020002 0x604ca5014dc350b505cb2034b0044d814800944a5048aa01cc935c062440093cd113010030cf02c00824e445ee1452df34dde345dd15adb156da14ed914dbd1458f1427213e231320092e00922d705ed605ad5056d4052d3046bd045d203e5c03ad00360d0320082e0082a0082600822ce01e8f01dcc14800944c935cc805cc10344a034c304cc1350c0250 11 2047 5 31 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619609229019008e18e08e088388086153a5205014e14e04e04e04454214204203e23c109a061060060022020001 0xfe0b9f852002a200454aa080014f3d8980b83000829f4577ccad7f956fd2abcc53acca13a13e24264014b802917d85efa0bbf213b50257c046a4085ee0f9781d7a83611064010b802150042600845e807bcc0ed5b4cc80b9dc8e3b51a7613800a69820d0d41264244e8091860d3c5af7835aef6add6d4b39a75134d4947bd48e7a51abd23100a7a014e4029a80531e70bdcc14b68256c849be08d44106f81b698356b05466098020f00412c9089c6d1388a270144 12 4095 5 31 10 1023 19 524287
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0b82b61b22b01b00b00b00aa3aa0aa077a7417407026c26c06256206204ea4e04c14a14a048142340105e040040002 0x23c291000447f02a324d71566a0a50388c12645c910240511d15e8e0aec0c555e62a4dd14a610a31b84e87626c0092e0049146c15a060ab1a04e6b025464119580851603e3001d4540d8340640082e00415002098010451401e7980eaacd700103c00812649ae41c1721c270009346e024300111820690c13a0049b41c13a02084dc03a8581b1b40a87404c0081e004090e40920c07106240005ae41c9420a0700085c81a2f3d1176246bd1135d881ae3c0d658e6ab0f352869a8c28d42124ba8a2592692ac20944012ba00959004aa802546080bcfb05d8202740c125fe084fd0416d81d2fc0d8d8054360260040f00204a026a10005c 12 4095 5 31 11 2047 21 2097151
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0aa1aa0aa0aa0aa0aa0a43a40a40a40a40a409869809048e18a28818808805985805615605415025005004c23c801e 0x27c4993a3509c82e4e01426c4993523c9a09400249266051320249809c0024d0200704a034005220380a06a04800a34a1a2f50514a5c69b2c34a9f9a34f4d16784bd3b25a9b92b4c494a5e49d2e24d9691f4b08f40125a0092900492802484f405b2b029950128200840103c008126402e13817001289050449181e4880b23c095050467401f2d80c8ee05c270229080f00204a288bcfa45d659a6ca0d264e68aeb34129926c989264a48a85241004a6c905280129320148004a300251401288009418e82d470166080acfa0518202346c115ce07cb40323b0170940880103c00812 12 4095 5 31 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7da83506a0d41a8350605c0180300546a81486905209c5382704c194328231441880278400610c008810001 0x5ed17af28a57835abb1ab5d4d3ae869b48345961a15cc97ae04b56f256b59295a891a9048b6923e9611e8024b40125200925004909f80b6d005567029b101458409ac004b5f02406810802078010255b35c004ae568542b20b958050a81a25308d2ac27000934aa81c5500d2a469950350a7828530d400149800a4ca4814018d12ba8bd5c45aaba2b54d14aa26b54e356a41a74b4d369a4b54b256a51274bc9369447d482399f9194f48c40129a00949004a28025040127200931a38269701248808b460416f01cadc0c40103c00812a2122508d12744894024c 11 2047 5 31 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x90144110487823a09a0cc826403009704a84501280140090444122011008803051800c005042801400a004822400630204100002 0xe680e00487011ca008c40105200821caa2d64d15b246bd8e35ac69ab624d4ad269d2e34dba9255d09269448d2e241a511b5a88d401292009410049ee204e801273851380049b0024d401268009316f824ae01049207b8303ac101ce040e2fe06d7e035be81a1640c40103c00812ad9225980a2ca0517a344a91225900a26a46977350a011a4f8912c605135248b90145c4092b66b950244b7094002492da0516c024a49220d4092ca4696634eb21a158c8f69246a0081e004090384b00103200811 13 8191 6 63 11 2047 21 2097151
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c0440a2011008803f15f80f423711a04d006022e09700b805c024292009004802400d1450628014008084001430a00308180003 0x41e00412ce14ccd9440912ccd018004140041900411dab5dd5b5adcb56dbb55db25edaa5dda24ed9a4dd924cb5a4ad8a46d8245d724498a42d6a3ed5a3d0052dd412a00529d1928005260052500524005214282dcf82acf029ce828cc826cc025cb824088210041e004129b344a235cca0509b3489d34cc893800534c8038c7834a6234c613800534c5838c503400534c2038c0034c381ec3012c213800534250340041e004120823cc002800424 13 8191 6 63 10 1023 20 1048575
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02d002704a26500260930090248022091007453611b00a8c54022211008803c21e00f0048c24012009004801440a00500280005 0x1c135ce01a80025737e2a04e05c0040f00204b9c8bdad45deb1af754d77a86b98e359ab9aaf4cd4ba46a3d0350e792f6d89779e49dce249dc9216dc906ec4754b236004af002574012b800959004aaf2c548012a3c8150004a4802507880bdc305de102e1801649a0abbe052de828ef01400103c00812dd12e6bc8d3704b9a61280052a69c4a2a0489aa128004926880a3380480081e004094d893358479a9128004926840a336049ac24ad792300207801025ac2440051a69c97354499a9244004926800a334049a724dd3122e9407b48025a224cd09226804a00124839024 13 8191 6 63 11 2047 21 2097151
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8858808807c67c07c07824983e53e03a23052c22c02061e11c11c01c01251201200e20e00e00e0045040002000000000 0x135238f089c0024d3c0071df0349b126540913b825000924090140e409001259d9120f29af790d779c6abab352bc1a5534d1bc44adce255ef1275c092bba48d3b242ed91f6ac8f40125a00929004928024851405bda029ec0128680840103c008129d1ae0025739a2a1c705ce0828002078010255b35c004ae7305438c0b9c0050bb9245308d2ee475d1236004a48025040103c00812005ae0029739a6b9cc350004ae7141737e0a1ca01ee480905d1738e4b9c62500042e7141400109200841 12 4095 5 31 11 2047 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406203005800c006002d8b6c0b215902c81640a82d20a70892a4802401200882440220110080210c07043021800030000000000 0x7f8079fd0127ec8e1fa2347e44e0009343040d00081e002048a523c7d44a1f41247cc0a0008242acd00e20483888e50b2310020a4008218351760b45a84515a0f455838d7a0d35d830d3a0b34d5e4925412416248f60a23a8248e60823881c8da062358088d13123100256400951002524009410024f5ff13a0024e5fc1380024d8009350024d000931384124b90413ac0f5f803a7dc0e5f60387c80d9f10357c00d0a4031002078008127b4171ec0507a4d31e834076d179b545d574d35ee3497acd1589341794969e425973c959b525173c919e224500256400951002534009490025140094114c135ea04979c1145e041002078008126e8911b825456cd713a350002571e315013817017050 13 8191 6 63 11 2047 22 4194303
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41a40a21a01a009c29829809808c655c5405214c34c04a14a04814804423a53a03622a62432402402210ac0a00a0005 0xb5c540910aa45c00212400841858d70c805c858d3a123426508f54f2350020780081287917a0c45d87cd7a0e35d87cd3a1e349844d0a0f3418749757025955c9561c25164c8f54e235002574009590025540095186c17a1a05d864170d605931c1561805285c14615050002078008128108d21335c80c8d212050840d7000b54002d12052345308d2011380024d1fb0387d40d00081e00204a0524c4d48f200128002491fa0287d00913a3405e8921422408101020534a80cd197a2397448c400949002504009390024c4e30392e80c40081e00204a012388008d0009347e40e1f3034 12 4095 5 31 11 2047 22 4194303
def cc_28_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609609609608c58c08a153c5014e14a24a03e63e03e038338038038005a002 0x15b34c002532321408c413230040324d322745e8351762b35a8a8d661f356834d461f3468a4d155d24d8cc9262f2455ac9057b23950c8c40094d00252400945002504009390024c4cb04d8b81262d045350104e40392ec0c40081e00204a13344840d50c805c2a8141352385308d2281380024d0a50383040d13624c8980a2250248ad17a2a45d8791560b4528a4d5a1e35589cd3a0b34d654935512456388f62423988c8d53b231002564009510024f4009390024d4009313c00f6220398840d4ac03100207800812002d7216050 12 4095 5 31 11 2047 22 4194303
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_17 (Nat.sub p 544)) (cc_28_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x8b524c6050230099180408b522c5a1262d08a00b4f8862f443176216ad14138885a744a0a22504910a398851ac420e62106a00b4b855a742ad26154bb0aa518542f42a176150b90a85285428c2cd3a150a000b47849ae424141f08ad0835c7c22abe0d79f06baf834e7c1a6be08e9f0472f82387c11b3e08d6036950204080da33e08d200471002347c09d3fa079fd024f81387e51c3f28d1f9270f803a7c01cbe00e1f3250f99247cc143e00d9f006af8034005a1bced25ec0b8f605079da2bce125e8698f434079c2280293dd86bcec35d78ca83b0959df270ef83877c1a3b0939d848cee1287611f3b00a5d9240ec02500525b78d79bc6bade35c6f1a9378d45d146cde3506f127378925cc6b8e63506f0a9392079c9024de1507152e38a941c50a0de05e6f02eb78171bf6b8dfb506fca8378149bc0a2de05000523b74971976acdc25c65daab2e979974bacba4e65d26b2e9319748ccba456bd2332e9119747cd624465d1eb52931a9488cb92a69126b48915a403cd201265c94340931a0488d012865c1532e0a597050cd14c668a23340619704ccb82565c1200290d7d8b4ca0505f62b2fad798f270c783863c1a2fad697d6acc51386281c3140d17d6a4be93a6180f30c0497d270c21385f41d2fa0e57d070c00285f41b2fa0d57d06800a3f57e2f2f4d115f8a4afb5a5dda82bed595f69cafb4d57d2f2e20a171048afa5a57d2b2d84a16c050b602457d292be9195f47caf82a57c14ac6d3965468b1b4258d1eabe0a15f04caf82557c120028ed468bca345a561ae2b0541580b8ac05051a2b2a84e154070aa03451a292a4d31466b4a7b5053c2828cd59464b4a63505192b28c8f949050a323951826a8c1040146ea22444aa2f284d112a8a4a024c4a9a327c9312a68a9525e4a92d270d41380b89c0504a92b26493132478991284c8142640912a4a4981384a9272549352a47c9523d4a814a540940146690349481a2a409252048a9014a4881e2440b12103c9014800427a3c521142bc8a15d4502b2281391408c8ba4c45d222280f91406c8a01e00425a06d79036ba81b5c40da921c4e1036a28593a42c1b206d41034ba81a514152820c901050708184e40c2480211d006a08005c3ccab1fc170f32aa7e1483cc2f1e6174f309c798463cc1f1ec4c0f306c7981e3cc0e80210ce66bc7335a399ab1d88e0ec46876138399a91cc8e4e646a740483982f1cc1480107e6745e389a21c4510ce8a470144339a699cd14ce2b46e350338ab19c538ce29a6c1483382f19c168ce0ac670523382319c0f8d12606703633c1619c07801076661482f62f17b168c86b86405c2f62b17b148bd49a5ea4130c2617a168c06a0602502f42b17a0f8bd0720083723e2f174d108f8a447b4d23da296a520b50884795e23ca91641308f28c5804c23ca291e178ad0584785a2a9a81541408f0ac5283c2941a14a0b0a50384785223c2711e1348f07c4783623c16926d389d46849b4224d1e9268d4990704984e24c211260d8940684a02424c0911e0b08f03c4802c23c0e8020cc704bc45a4c22d220e0968704ac4324c2192210c4a0704a4421381c1270e093480274400361c1260e09287048c382451c1220e0908772783c13c1dc240e017875498380521cd260e01287127838046004178ac5686d6a02b156158a70d40b0562843424c1589f0ac4f4652902b05e184260c2110610582b05a1582b0ac1485609c2b04a158230b40b0560842c1301581b0ac078010562a1480a5af052d684e6b827350138a809c170296ac14b521289c0940d02969c14b4a1162c08b1404528014b460a5a10524c8400782002c0fc0f0524c03c2601e03c0a42d06ed40374a01c2400dc10052158344701a0200a42705e4c02f078180200bc0e0521082b2981613c0ac180520b82905200827098a404c110022bc01152008a50441300228c0f93007c1e0044d81d078011350082f004168176b80bb5005c28004158120980904404816024070020a4080380082701c07002094010460242e01215009058010420192600c9100207c0103d0080f004074010460001f 10 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 564 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 544 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_17 : treeBlockF 544 564 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nj_28_17 : ∀ i, 0 ≤ i → i < 564 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_16 (fun _ h1 h2 => treeBlockF_at nb_28_17 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 564 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 564 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_17
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def g_29 : Nat := 0x111f153f131f577f
def ep_29 : Nat := 0x20042400000042000004460000e002a000c0028000e040c020e020811101030131002201110150010105440
theorem epk_29 : ep_29 = edgePack fullMask g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 8, g_13), (m_12, s_12, 7, g_12), (m_15, s_15, 8, g_15), (m_11, s_11, 7, g_11), (m_25, s_25, 8, g_25), (m_10, s_10, 6, g_10), (m_9, s_9, 6, g_9), (m_23, s_23, 8, g_23), (m_16, s_16, 7, g_16), (m_28, s_28, 8, g_28), (m_2, s_2, 5, g_2), (m_27, s_27, 8, g_27), (m_19, s_19, 7, g_19), (m_22, s_22, 7, g_22), (m_4, s_4, 6, g_4), (m_3, s_3, 5, g_3), (m_18, s_18, 7, g_18), (m_20, s_20, 6, g_20), (m_24, s_24, 6, g_24), (m_26, s_26, 8, g_26), (m_17, s_17, 7, g_17), (m_14, s_14, 7, g_14), (m_21, s_21, 6, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_12
  · exact lb_15
  · exact lb_11
  · exact lb_25
  · exact lb_10
  · exact lb_9
  · exact lb_23
  · exact lb_16
  · exact lb_28
  · exact lb_2
  · exact lb_27
  · exact lb_19
  · exact lb_22
  · exact lb_4
  · exact lb_3
  · exact lb_18
  · exact lb_20
  · exact lb_24
  · exact lb_26
  · exact lb_17
  · exact lb_14
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd0abd00bc81ad9ead80a119a1009e069c049c009b818b218b00880687818603860086008581752174027302681668006408640063816301541e1eeb00bc0001 0x3db600ed80034d812a6000cb60065a0032c80d960070ae01055003ac01d569016b081a9b40d4d406a660c1328309781b4a401a4600d2280e8f8074640196e00cb681a568382ac0494e024a681a514092840693d0349d02a4d80d26a0a934034968124a80924c04925024920229a8284cc0da5e0912e81c9541b4a401a4600d2280e8f8074640696e034b1006558032aa0494e024a6868514092840a93a0549b0364b4092540492602492812490034f804a700c13001a5f0112d00f960015a40065102b090008440a8b60235b811ada02c6d0823480b1942c8c201b6d00db4806d940b6c208b5d045aa82a9b4074d20aa6501d308065b8032da0196900cb2812588032c20496000caf0065640d2a4019510a0a5006518010da0086900432802184244d004a5800d2a04a5a01b2c00a154024a40065b0010d815860068a200b1b8208d40f466016310371781b8ba11b5d071aa806d340b69201b4500da082a934074920aa4501d208065b8182c40d95a00cac806558032a20194d024a5006524092900194600ca28065040109a0084900422802104010b8158500042604e1000d2dc0296a014b301a588142ac12955048a304a5140727c0e93d01c9e01e4e80f26c1293503c9a00e4c80325c1292d0040e8020640102a00811025340069900e4b00d96c094ac04a540010d815860006280021700dadc02d6a016b301b588258bc12c5d00dae806d64036aa05b51029a6810d14154ba03a590552a80e944032ba0195900caa80654403292019410042f002174010b8008590042a80c148010a21585007eb78855ac05ace02d6307e378171ac408ce05c630fa2f81716c3c8ae05c53055b780edac156ce03b63055af80ed6c156ae03b5302da780ed2c0f68e03b4300d378069b8034d601a6700d3186c988034be01a5b0c92d00695c034ac01a5300d278069380349a01a4700d2280690c0948401a3f00d1d82a8e80346e01a3600d1983e5bc0d2dc1296b044b505c59c262cc0f963034b104457c162bc1295b040ad01855c042ac1295306ca900651c0328c0194501c9f80e4f80f2760793a0549b81e4d8072660393200c978064b80925a0086f0043580219c010c60085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c01032008170040a80204c010230945f7ba2d80b15c058a6f435f779adb94d5dc66a6ce34f629a5a70d1d206868e25f01d2da2495c074a68324f01d25a0091c074867323f01d1d81e8dc074660195f360ad80655ca22a60194f1e0a580651c482860193f0089d8064dc092660192f05c9580649c072460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c010260003f 16 65535 7 127 11 2047 21 2097151
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb81cc9e976b928992018e088d028c818c80868c818a818080037e837a887a0179026c996b825a235981580357815701568142a80f670e810d820a07050a000a 0x10981b1b8463508c660d8c4071780e2d01c560b8a500d69f9ab12b4e2569a1e9341d2487a4507482065340ca48194503282064e40c988084e0109a021300424808457c084021049c200fd6fa0ad60b59c16b18fc6f9c8d72d19c7e31ca45f928b72115e32298eb6f076d63ad9c1db18eb5f076b63ad5c1da98eb4f076961ed1c1da181a6f034d7109a80d3381a66034c60697c0d2f01a5d034ae069540d298da520349e0692cc92501a470348c0690c0d1f81a3e03476068dc0d1983a321f2de1a5b814b58296a862ce0a5987cb186962032ae065580caac214f0929c5a52c40a5411477a28c1250c24a10393f0727c2e4ec549d0e9371526c0e4cc1c990192f0325c364b404378086b010ce0218c042f8085b010ae0214c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081d0103602064040b80815010260204579380da58034a80a5f160ba0195c052b0065500ca801934094900691024ae2a1540b29836521d0a204940032a846510149202d7c70ae0069f1b9383617c112f0225d06cb80494c52288021f09c380da58034a80657024ac01954032a0125308ca213858010a8cc510ac24008440f6d80ed8024b604a48034881257140aa0194c1b290065100ca00292403ac03e5717ab482d61034dc069b4352e86a5a5c4ac1a954351e86a350d2da1a5a834b30d965032bc065746ca5261460727c0e4c834968692a0524c0a494149200c6c052c0335b866b682c6d038d2071940e30ac459058a222db42db488b650b6c22a9b41d348aa65074c23a974752a8196e032da065a40cb28c962032c20a5800caf019590d2a4065446ca501946010da021a4043280861092704718015b013860092700e9301d2006c6e118d423198363101c5e0b8b4071580e292a36a526cc46d7941a90db4e1b69a9c9383d2687a4c074921e914752103a41074803a8f43d1a8196e4c2c4365680cab0194d03292065140ca081939032620213404248084501082020e404188fd6f76ad60b59c16b18fc6f728d6d519c7e31b445f648b6c515d82298eb6f076d63ad9c1db18eb5f076b63ad5c1da98eb4f076961ed1c1da181a6f034dc069ac0d3381a635a4c40697c0d2e81a5b1b4b40695c0d2b01a550349e0692c0d2381a430347e068ec0d1b81a331b2de0a5b86cb58c96a1b2ceac59814b182962032be065780cae8d94f0929c3652c6ca50d9474a28c1250c24a10393f0727c2e4ec549d0d9371526c0e4cc1c990192f0325c364b404378086b010ce0218c042f8085b010ae0214c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081d0103602064040b80815010260204424920084c2b080749c1192c01a54202b84a56110aa08950034f84a9c00cbe01978032e81a5c034b608964010f84e1c0952c01a54232d8145900cae12958032a8065409c2c00854 16 65535 7 127 11 2047 19 524287
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0019f819d849d809c038332830080067e837e017d817d016c2233f130862f032c062b812b01260a23851e8a198a1803168316010a9707860486008800800001 0x844098a00b5a00eb00085cb60a007582d8a80085c03adc0b5ab02b481d6603ac4075840eb006c6ec08d20b188163086c5e0d8bb7cd742dacd73550b6a378d36e9a28aa5d074b22a9541d288696a032cc065780cae81959032ab705480ca8829500329c0652570a10194138274064d80c9703922010bc02174042e00859010ab681480428958500109a021140eb007a5c074a00a540042e1385005688364e00c9a00834056a0021300e3705c6a038cc071888e2f5845aae8ad5914835b706b62aa6b550d5835a706b4d0f49a0e9243d2283a410329a065240ca28194103272064c404270084d01098021240422d3042010824e100041e808350dade1b5af52b482d6705ac60b584363786c6b0d8ce1b18f422fe645bc68af8514c35b783b6b0d6ce0ed8c75af83b5b1d6ae0ed4c75a783b4b0f68e0ed0c0d3781a6d034d61a9a80d3381a66034ca0697c0d2f01a5b034ae0694d692901a4f034966c9280d2381a4603486068fc0d1f01a3b0346e068cc1d190196f032dc065b434af8295e0d2b61a56834abd9156052a60a54834a78494e0d2961a52834a3d214609286125081c9f8393e0d27a0e4f0349d8693a0d26e2a4d8349a8b934072660e4c80c978192e0d25a021bc043580867010c60217c042d80857010a60213c04258084701086020fc041d8083701066020bc041580827010460207c040e8081b010320205c040a8081301023149e00d2e0ca50052f00a5c07caa0193401078560c0252401a440b2985a52278a202940034a8225a016be4d570114f0069d260be02978112e85a5c0043e13870034b83694024aa13858010a8129200d220495c802a80653094a4019440328056120042207b6c076c0069b0b5300196c032d00659024b00494c7e288064d0041e15830094900691238a20fa548aad20b58435370fa6d194ca1a9880d2b01a55032cc065946caf0c95d192aa3254844a50f9460727c0e4c834968c92a0524c0a49414920ca78034e8329a034be02968052c012960252401a44092b01254048a20da58034a86892024ae1294809280021709c2800b50 16 65535 7 127 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe206e181de86dc84dc01cd1ecc02cb02ca81bb9eab2175eb6c136b81678863885f885c86286927811d941d01170c1700100e0f810e8206900503010800020000 0x35b605b68fe6c816d801d340aa640f499e0d702dac7d3540b6a02a9701d2802b4405490365200ca20086c0badc175b41636f8469058cbed1842db683b69076ca0ed842dac85b51074da0e9a41d3283a61074ba0e9540cb68c969032ca3258404370086d010d8021a40432fa062010c256180ac2400844032d832580042202c6ef08d5dd198163105c5e0b8ba16d642da883b4d0769216d141da083a5d074aa0e9341d2483a4507482065346ca4819451b28202137b025008492b09002118042280844010821b5b816b502d660dac4171782e2e85b5d076b20ed541da885b490b6820e9a8553307a5e074ba1e9701d2c83a55074a40e944552703a4d0748a0e9080cae8e959032aa3a544042e80859010aa02147f2b7fc56b05ace0b58c2e3785c6b0b8ce1718c2e2f85c5b0b8ae1714c2db786b6e0b6d616da82db3f93660b6c616d882daff535e0b6b616d682dabf43560b6a616d481da783b4e0769a0e9bc1d3583a6a074ce2a9981d3183a5f154bc0e96c1d2b83a53074a40e92c1d2503a490748e169181d2183a410746e168d81d1a8196f1d2d60659c74b18195f1d2b60655c74a98194f0b2960651c24a18193f0327a164ec249c819370326a124cc24988192f072562a4a40c938392307242021bc043580867010c60217c042d80857010a60213c04258084701086020fc041e8083b01072020dc041a8083301062020bc041580827010460207c040d80817010260b5b816b6c526a034cc06974652d01a56034aa325b414b502966052ca0657414ad01956032aa065500c970692d05249c49600d2a0f95c192b03e55044a813858010a81b1f0163a0594c192903e51014a015848010880b9e0373807b6c076c03e5b014b40f964192c0129200d220594c192903e51024a006d6f1fad7c95a416b382d6305ac21b1bc7e358fc670d8c7c117f7a2dee457da8a61adbc1db58eb67076c63ad7c1dad8eb57076a63ad3c1da587b4707686069bc0d3701a6d034ce069940d3186a62034be0696e212d01a57034ac0694c0d2781a4b0348e0690c0d1f81a3b0346e068cc0cb381966032ca3257c7caf0295b052b43255c14ab0c953192a43253c24a70c94b112943251c7ca304943092840e4fc1c9f0b93b15274324dc549b0393307264064bc0c970692d010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02074040d808190102e02054040980811052a00b5b816b681a6e5e4c4069780d2e81a55194a4749280d2301a3e074640a5ab00b36b1560d2aa1a4f4349a8192e0d25a325000d2e0da50052d9785908cae06958d22a80a5401c9e0a934270b002150363e02c74094900691024ae551540b2981a52338a204940072782a4d0ac2400844052482a9701d2802e780dce01edb01db001a6cca4c1905b034b4571640d2c00a572e8aa0494ca82880e4f0549a0193401078560c0252401a440b2981a52310a202940072782a4d00e3602960 16 65535 7 127 11 2047 19 524287
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe582ef07b0bdb8482c181e0a06fb157d01bac7dd406ea017481b15254e7a3ed3111c6ef3b72099052c7816145229c51106838a4180a0a04e3443b6d1b840d60c02d20002 0x9f36c0eb6012a6801a640196c01a6e6526216a5a01a5612a4a01a460696e0c96a0c966069620195e0495a01956019520194e0d94a01946019420393e0a93a0a936039320192e1292d00829008210081d008190081500811c456f06d6ec356b02d6a02d6702d66c256306d62c046fbe46b02c6702c6305c5f05c5e05c5dbc36f05b6bb936ab7367b436605b63b335fb135e9135db334fb134e05b4b05b4905b439634205b410aa6f03a6b0aa6703a630aa5fab25e07a5d07a5c03a5b03a5907a5707a5503a53a225203a5103a500aa4f0aa4d03a4b0aa470aa4503a4305a3f03a3b07a3703a330196f6e16b01967631630195f0195da015b0815901957019559e1539d1510194f4814b01947311430193f1e13b01937049330192f0a92b01927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b00817008130085c158509b364049380193411b4c05c589945402b7c9537408b5c02b5802b5402b50049380193411b5c05c5e05c5d05b6a9436611b5e05b5d11b5c11b4e05b4d0aa5e972520194d019450593a0593600c6c0086c05d6e05d6d02c6d08c6902c6508c619545902c5105b6d02b6905b6502b6105b5905b5105b4a943460aa6d03a690aa6503a610aa5d0aa550196d0c969019650c9610086e0086d0086c00869008659306200861158600085d0085502c6e08c6a08c6602c6200c5e00c5d05b5a05b5911b5600b5111b4605b450aa5d0aa5507a4d03a4907a4503a410194d0d949019450d9410084d1184a0084913848008460084500844008419a56f9856b02d6702d6305c6f05c6b05c6705c6305c5f05c5d05c5b05c5a05c579645605c5505b6f02b6e05b6b05b6a05b679236602b6302b6205b5f9135e05b5d05b4f05b4e05b4d0aa6f03a6b0aa6703a630aa5f03a5b0aa5703a5305a4f03a4b05a4703a4305a3f05a3d03a3b03a3905a370aa3503a3303a310196f6d16b01967611630195f4615b01957301530194f0594b01947049430193f0193d0593b0593a04939049380193705936019350193404933049310192f0a92b01927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b008170081302d6d03d6902d6503d6106c6e06c6d06c5e02c520ab6d05b690ab6505b6102a6d03a6902a6503a6103a5a06a5603a4d03a450196d0e969019650e9610086d00869008650086103d6f03d6e03d6d06c6f06c6b02c6702c6306c5f06c5d06c5b02c5906c578f45502c5302c5106b6f06b6d06b6b06b670ab6506b6306b5f06b5d06b5b05b5906b5707b5506b5305b510ab4f0ab4b0ab470ab4303a6b03a6a03a6903a6706a6603a6303a6103a5706a5603a5503a4f03a4b03a4703a4303a3f03a3b03a3703a330196f0696b01967069630195f0195d0695b0b959019570195506953069510194f0e94b019470e9430193f0a93b01937049330192f0392b01927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b00817008130aa44008448b56a02d6602c6e03c6a03c6602c620ac5e0ac5d0ab590ab510ab4d05b490ab4505b4103a5d03a5a0aa5603a5502a4d03a4a03a490aa4602a4502a4403a410aa3e03a320194d0d949019450d94100859008510084d8d04a00849158480084600845008440084100c5402d7c8b57002c7c02c7802c7403c7003a480aa440197c0b97003d6f03d6e03d6d0ac6f02c6d0ac6b0ac6902c6702c650ac638c46106c5f8a45b02c5702c530ab6f07b6d0ab6b05b6907b6707b650ab6305b6106b5f0ab5d0ab5b0ab570ab5506b530ab4f0ab4b0ab470ab4303a6f06a6e03a6d03a5f06a5e03a5b03a5903a5303a5203a5103a4f03a4b03a4a03a470aa4603a4303a3f0aa3e03a3b03a3703a3303a320196f0a96e0196d0196c0a96b0a96901967019650a9630a9620b9610b9600195f0e95b01957069530194f0e94b019470e9430193f0a93b01937049330192f0192d0392b0192701925039230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081310c640b9480194402d7c8657402c5c03c5802c5402c5003a480aa440b9580195400c6c0086c0ad6e0ad6d02c6d03c6902c6503c618645902c5108b6d05b6908b6505b6102a6d03a6902a6503a6103a5d03a5503a4a0aa460aa3e03a320196d0c969019650c9610086e0086d0086c00869008658506200861158608856f8756b02d6702d630ac6f02c6e0ac6b0ac6a0ac678446602c6302c6203c5f03c5e03c5d0ab6f0ab6b0ab670ab630ab5f0ab5d0ab5b0ab570ab550ab5307b4f07b4d0ab4b05b490ab4707b450ab4305b4103a6f03a6b03a6703a6303a5b03a5a03a5903a570aa5603a5303a5103a470aa4603a4503a3f0aa3e03a3b03a3703a3303a320196f0e96b019670e9630195f0e95b019570e9530194f0194d0a94b0a94a0b9490b948019470a94601945019440a9430a9410193f0a93b01937049330192f0392b01927039230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081302d7806d7002d6c02d6802d6403d6003a680aa6414c6c0aa4c03a400ad6f06d6e0ad6b02d6a02d6702d660ad6306d628246f8146b02c6702c6303c5f03c5e03c5d0ab6f0ab6b0ab670ab630ab5f07b5d0ab5b05b5907b5707b550ab5305b510ab4f0ab4d0ab4b0ab470ab450ab4303a6f03a6b03a6a03a670aa6603a6303a5f0aa5e03a5d03a4f0aa4e03a4b03a4903a4303a4203a4103a3f03a3b03a3703a330196f0e96b019670e9630195f0195d0a95b0a95901957019550a9530b9510194f0e94b019470e9430193f0a93b01937049330192f0392b01927039230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b00817008130085c15850 17 131071 7 127 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb12d8068db441a10c8c240304e8204085a32c0860028bd402a004d1a6052c261b2f09780b065802b09504a044e10ae8484012000 0xbf46c08b4c05b4007a6c03a6000c6002d7806d7002d6c02d6802d6402d6002c68bd46408b6403a6807a6407a5c03a50a725002b5c06d6e06d6205c5e05c5d08b6605b65bb35e05b5dba34e05b420aa5ea62520aa4d0aa450593a0593603a5006d7c08d7802d7402d7002d6806d6002c7cb847005b6805b4807a5c03a500087c1387011b5c05d6e05d6d06c6e08c6902c6202c6102c6006c5e08c5906c52b645108b6e08b6908b62b536105b4e05b4d0aa5d0aa55ad24ea52420aa3d0aa350086e0886205d6c05c5c05b5805b5007a6c03a60138480084405c5e05c5d08b6ab236600b5e00b5d00b5c05b4e05b4dac25ea32520aa4d0aa451183a0083610c5402a34158380083402c6000a5cb056eaf56a02d66ae56203c5e03c5d03c5c05b5e05b5d05b4e0ab420aa6aad266ac25e0aa5dac23e05a390aa3205a310195da1159019559f1510085d00859008550085114a5402b441584800844a735c02c60138480084400b5caa56ea956a02d66a856205c5e05c5da636aa5366a335ea435da334e05b499734205b4107a5e03a5d07a5c03a4d03a450195d0e959019550e9510085d0085900855008510382a0082609954a136c0eb6001a6c12a6001964041543f1440393c07934 13 8191 5 31 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xde88dd82dd01dc81cca0cc80c68cc00dbd85ae9eae80ae80ad82ac82ac80a0196aeb6a80658a63055b105a815a015a004a2014eb10090c08070a0681018a0003 0x2c7c08c6802c60b23440197cdf170d20480084400c6c0c9600cd6c0196c08d6e08d6d02c6d05c6902c6505c61dd45902c5102b6d05b6902b6505b6108b5d08b5511b4ab23460aa6d03a690aa6503a61dc16e0196d0196c0c96901965db1620c9610c9600086d00869008650086102d68d956402c7c08c7406c6c08c6802c6402c6003a6807a64138480084402d7c11d7002c7c02c7802c7402c7002c6c08c64c93440087c13870138480084401a5c0da5001954d0058008547126a01a6601a5e0da5212a4a01a4601a3e03a320696e0c96a0c966069620195e0195a01956049520194e1294a01946019420393e0a93a0a936039320192e0d92d0081d0081900815008110196cd316007a5c03a50d446e11c6ad246602c6205c5e05c5d11b5a05b5911b5605b5111b46d13450aa5d0aa5507a4d03a490aa4503a410194dd01490194511941008460084500844e256fe156b02d6702d63e046f02c6e11c6b08c6ade467da46602c6302c6205c5f05c5e05c5dd836f05b6bd736705b6305b5b11b5a05b59b3357b135605b5305b51b3347b1346c63450aa6f03a6b0aa6703a630aa5f0aa5d03a5b0aa570aa5503a5307a4f07a4d03a4b03a490aa4707a4503a4303a4105a3f03a3b07a3703a330196f7016b01967681630195f4a15b01957341530194f0194dd614bd51490194701945119430d9410193f1f13b01937049330192f0a92b01927039230086f0086b00867008630085f0085b00857008530084f0084d0084bcf04a00849138480084700846008450084400843008410083f0083b00837008330082f0082b00827008230081f0081b008170081305c68cd46406b7c02b7406b6c02b6802b6402b60158380083408c5c05c5008b54158380083405d6e05d6d08c6911c6108b6e05b6d06b5e05b52c934605b450aa5d0aa550086e088620583a0083602c6007a5c06d6e02d6a02d6606d6200c5e00c5d05b6ac936611b5e05b5d11b4e00b4905b4205b410aa5e07a5d07a5c03a5907a55c825203a5103a500aa4d0aa450195d1295901955c71510085d008590085500851cc56fcb56b02d6702d6305c6f05c6b05c6a05c67ca46605c6305c5f11c5e05c5d05c5705c5505c5305c5205b6f06b6e02b6b02b6a05b6702b6605b6305b6205b57c635605b5505b4f05b4e05b4d0aa6f03a6b0aa6703a630aa5f03a5b0aa5703a5305a4f03a4b05a4703a4305a3f05a3d03a3b03a3905a370aa3503a3303a310196f6f16b01967661630195f4915b01957321530194f0594b01947049430193f0193d0593b04939019370193504933049310192f0a92b01927039230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0583a00839158380083700836008350083400833008310082f0082b00827008230081f0081b008170081302d7806d7002d64bd464c136403a6807a64b025caa25002e7c02e7406c6c08b7408b4c05b40af26ca926006e7c02e7402c6cb637405b4802b44ae26ca8260158480084400c5002d7806d7002d6c02d6802d6405d6005b68c136407a5c03a5002b441584800844 16 65535 7 127 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb03e4a1f22078e06c6815f87af60d47e7a380cdc8203d6fc8a7e00bec09cf4eb26b58812c4016004af024dd3a6c052c149404428f13bb47d400a69044180e28020a0002 0x17161fe8a895374791b6022d7009270019344323a22d1b0078b803a580552a02e5200328803c5c0552600e900194f001a5c0652800a5e0032e0019540042604e100194d401a6600d2f0369484649401a4600d1f00e8c8032dc0296a00cb3006588032bc0195a00cab00a5480929c1294a7d0a30125080727c0a93a0549b00e4c80325c0c92d0040e8020640102a0081106538032960034a82c17407cb600657005ade02d6e016b680b59c05aca02d63016b100b19c058cc02c650162f80b178058ba06b6f799b5ba0d9c0d6c6e135f659adaf8d5d306a70834f045a6c18d2c0b69305347809a2bf8d0c0b68206a6f01d35a2899c074c68725f01d2da0495c074a6fd24f0552680e92c07492fc2470552280e90c074827c23f01d1d81e8dc074660196f07cb59c85a4032ce06963350b080657ca02b6019571d8a980653c0329afb14b7c8a480651c0328af8143064a08064fc4227601937024998064bc172560192701c918021bc010d6008670043180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103600817004098021b005ada05d69016b28175840d8dc06c6d0362f00b148056da05b69015b2816d840d6b406b566c9a6af4d14154da03a690553280e984032da0f96900cb283e584010dc0086d004360021a4010caf6062004308561800bade05d6e02eb681b1bc0d8d602c670163181b17c0d8ba06c5b0162c81b15dea8aa02c5301628816dac0d6d405b69035b381ad980b6c605b61035ab81ad58116aad834f02da5af0d1c0b68606a6f0353680e9ac0d4ce0aa6501d3181a97c0d4ba03a5b0352d00e964074b006a570352b01e9540f4a803a5301d2882a93c074960aa4701d218168fc0747607a3701d198065bc0d2d601967034b180657c032ba0695b07cac80655c032aa06953034a880653c1f2960194707ca18064fc1f27601937024998064bc152560192701c918021bc010d6008670043180217c010ba0085b0042c80215c010aa008530042880213c0109600847004218020fc0107600837004198020bc01056008270041180207c010360081700409817160118a8f236c015b2022d70056b002b54015a80124e00326800c5402da4002111e4ad402d66016370231a8118cc02c6202e2f0171740b6b405b595d1ab016d440b69a05b4a015a480ad217468c05b45015a082a974154aa0aa4d01d2482a914074820194d06ca48065141b2820085900428802135e2094008490ac240021180108a008440042081b5bde6ad602d67016b18171bc0d8dc05c6d02e338171940b8c605c6202e2f81716c0b8b405c575ca2b01714c0b6ce08b6602db2816d7de06bc02b5b015ad016d5c056ac05b5302da9016d3c0b69c05b4d0353780e9ac154ce03a630552f80e96c154ae03a5302d2780e92c0b48e03a4302d1f8168f40747603a3902d1b82a8d40746603a3100cb783e5ac032ce0696300caf93856c032ae3915300ca781652c0328e0494300c9f8064f40b2760593a0249c8124e00326e0593600c9a8064d0092660493100c9782a4ac0324e03923004378021ac010ce008630042f80216c010ae008530042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80206c0102e008137689c03e4d1da6880194406da603e8d1d2ad402d66016370171a80b8cc02c620462f023174236ba11b5a5a9ab2e0d540569a11b4a02da4bb8d180568a02b4402da080e964074a20aa4d01d2482a914074824d1591c0a8806535d82940d94906ca43ac5180328a0194406ca080213401092008450042080315005af8e95700163e00b1e0058e805c7002da4022d10010f81387000eb000a540010b81585006535006998034bc37252095250069180347c03a3200cb70125a8032cc0196206caf05a569ce2ac0d95200ca701a5280328c0194201c9f02a4e81526c0393200c970224b40103a008190040a8020440bade05d6e02eb68231bc058da08c6b0463480b19c058ca08c637523081b17dd08b602c570162981adbc0d6dc06b6d035af81ad780b6b605b5902da981ad480b6a2d734f02da5b28d296e68eb434602da18229bc0f4da03a6b01d3481e99c0f4ca03a6301d3081a97c154ba03a5b0552b82a954074a60aa4f01d2582a91c0748605a3f01d1d81e8dc074660196f00cb68225ac112d20196700cb282258dcc2c20195f07cad80655c0d2a60194f258a580651c6a2860193f1009d8064dc092660192f0549580649c072460086f004370021b4010d80086b0043480219c010ca0086304431002184270c00085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102606d6e016b500b5980dac406c6e016310171780b8ba05b6a035b3016d74056b205b55015a8816d240b6820aa5d01d2c82a954074a20aa4d055228065741f2b20195507ca88065340328a0085d0042c802154010a206d6f036b580b59c05ac605c6f02e368171ac0b8d405c67036330171940b8be05c5b02e2b81714c0b6de06b6e02db6816d7c056bc05b5b02dad016d5dc86ac02b53015a9016d3c0b69c05b4d0353780e9ac0d4ce03a630552f80e96c154ae03a5302d2780e92c0b48e03a4302d1f8168f40747603a3902d1b82a8d40746603a3100cb781a5ac032ce0696300caf83e56c032ae0f95300ca781652c0328e0494300c9f8064f40b2760493900c9b8064d4092660493100c9782a4ac0324e03923004378021ac010ce008630042f80216c010ae008530042780212c0108e008430041f8020f4010760583a0041c8560e00106e008360041a8020d00106600831004178020ac0104e008230040f80206c0102e008130463204e1200108802d7c6eaba00b1700b8b002c5401628016d2023688138580042a00b1e0058e008c646a024002111a609000844 17 131071 7 127 11 2047 21 2097151
def cc_29_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x5b01983c6794b039581260a42148008f811f0002780400001 0x217005adc05d6a016b300b588058ba02c590162a8171440d6dc06b62035af01ad759a694c134603d2e80e9640f4aa03a5100cae83e564032aa0f9510042f002174010b8008590042ac2c148010a213850016b780b5b805ada02c6b0163500b1a4058ce02c660163180b184058ae02c560162a81adbc0d6d606b67035b181ad7c0d6ba06b5b02dac81ad5e146aa06b5302da8b88d3d98696c03474d1a181a9bc074d606a6701d3181a97c0d4ba03a5b01d2c81a95c154aa03a5301d28a2093c074968224701d219f88fc0747607a3701d198065bc0d2d601967034b180657c032ba0695b07cac80655c032aa06953034a880653c1f2960194707ca18064fc1f27601937024998064bc172560192701c918021bc010d6008670043180217c010ba0085b0042c80215c010aa008530042880213c0109600847004218020fc0107600837004198020bc01056008270041180207c010360081700409b751d1d28d805c5c839ac022d502709000844801a241d1700b8a008b540ac1c0020d00b8b808b4c7f9a001e970074a003b4c03d2600b1b8058d402c6602e3100b1780b8b402c5601629022da8116cc11b5e4c9a9022d381169b0424e03d2681e9300749207a458192100e904074800194d094a4806516042820084d00424802114010830034c 15 32767 7 127 11 2047 21 2097151
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_8 (Nat.sub p 256)) (cc_29_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x858528535500c5f7c34f83c5c7c34b7c3478124e81242811417c3458034c7fc547c3437c24f7c2477c14b7d1467c1497c14300c5b7b0627ac5500b5f7856b78d6a7884a7835e00b5b75b4676b447594a759467346174d707345b739567316100b577235600b5367d6f67d6b67c6f6f97067c676dc596d96e6d96267c666cd6467b6f67b676794b679496846e699606846668345681496784a00b4f66c646356f6356b6346663b6663a52639516335600b4b4ed6f4ed6b4ed6360b644ec6f5fc6c4ec6b5ec644eb6f5d35e5d34e4eb6a5c4704eb675ac515ab614eb664eb4f593664eb4e5656e5656a56562562665623e4ea5e51d6e51d6a51d6253b5c51b6a51b6651b5d51b4e4ea5250b6c4e95b4fb6c4e9534e95100b474db6448d6f4cc5448d6b4ba5248c5649c5949b464986248b6648b5e00b4347c5500a5f4684a4546145d704545b00a574256f4256b42c59428624246600a4f40c6f40c6b00a473fb643a56f3eb543a56b3d4613d0623a3663b46a3b4663b04a3a35e3a35600a3f36d6938a5836c5f36c5b36c5736c530095b3595629569349542945f339442945b322603216c2945731144294532d4692d35d2d34d2d3452d1522d9502d0522915629c5a29c5629c5229b5a29b562984229146009531ed6b279441ec6b265702617c1ec671ec5f1ec5b1ec57239441ec5322d691ea6a1e9671e94f1e9471f35a1f3561f0421e9460094b12d6b1d14412c6b1b5701b2701b17c12c6712c5f1994412c5b12c5712c53175691725612a6216459129661336a13366133521324e13162129460094311258111540156b014670145f014570e5690e156012620d1450125a0c260011670a4610a96c0a14a01166092680115f0646a064660635506944061620115e04956049460115a03a580115701b4d01b4501852011560093b0003f 9 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 fullMask g_29 ep_29 268 bds_29 (dagTraceF fullMask rootStock 9 f_29) (cur_29 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_8 : treeBlockF 256 268 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nj_29_8 : ∀ i, 0 ≤ i → i < 268 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := block_join nj_29_7 (fun _ h1 h2 => treeBlockF_at nb_29_8 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 268 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 268 (dagTraceF fullMask rootStock 9 f_29) cur_29) i = true := nj_29_8
theorem lb_29 : LowerBin fullMask rootStock g_29 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def wg : List Gate := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [15, 6]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974146176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3974146176)) (11 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3974146176) = g_29 by decide]
  exact lb_29

end PEqualNP.Outside.L_meta_123288

theorem PEqualNP.Outside.L_meta_123288 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3974146176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974146176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123288.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3974146176) 11 PEqualNP.Outside.L_meta_123288.root_lb PEqualNP.Outside.L_meta_123288.wg 16 rfl PEqualNP.Outside.L_meta_123288.wfits PEqualNP.Outside.L_meta_123288.weval
