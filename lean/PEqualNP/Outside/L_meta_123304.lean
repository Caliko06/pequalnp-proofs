import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123304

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

def m_0 : Nat := 0x4444444400000000
def s_0 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_0 : Nat := 0x4044400000000
def ep_0 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4444444400000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf000f0000000000
def s_1 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_1 : Nat := 0x100070000000000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_1 : ep_1 = edgePack 0xf000f0000000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0f000000000000
def s_2 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_2 : Nat := 0x107000000000000
def ep_2 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_2 : ep_2 = edgePack 0xf0f000000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_6 : Nat := 0x4444444444444444
def s_6 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_6 : Nat := 0x4044400440444
def ep_6 : Nat := 0x40000000000440000004000004004000440040000404000000040000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf000f000f000f00
def s_7 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_7 : Nat := 0x100070003000700
def ep_7 : Nat := 0x200000000000600000004000000000000000000000000000000000001000200030002000100040000000400
theorem epk_7 : ep_7 = edgePack 0xf000f000f000f00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xf0f00000f0f0000
def s_8 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_8 : Nat := 0x107000003070000
def ep_8 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040000
theorem epk_8 : ep_8 = edgePack 0xf0f00000f0f0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff000000ff0000
def s_9 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_9 : Nat := 0x17000000570000
def ep_9 : Nat := 0x40000000000000000000000000000000000000000600000002000000120000000200000014000000540000
theorem epk_9 : ep_9 = edgePack 0xff000000ff0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x5555555500000000
def s_10 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_10 : Nat := 0x1115155500000000
def ep_10 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x5555555500000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccccccc00000000
def s_11 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_11 : Nat := 0x4044400000000
def ep_11 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_11 : ep_11 = edgePack 0xcccccccc00000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f0f0f00000000
def s_12 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_12 : Nat := 0x107070700000000
def ep_12 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_12 : ep_12 = edgePack 0xf0f0f0f00000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff00ff00
def s_13 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_13 : Nat := 0x13001700
def ep_13 : Nat := 0x4000000000000000000000000000200060000000000130012000000000010001400
theorem epk_13 : ep_13 = edgePack 0xff00ff00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_14 : Nat := 0x17005700000000
def ep_14 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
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

def m_15 : Nat := 0xff00ff0000000000
def s_15 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_15 : Nat := 0x1100170000000000
def ep_15 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_15 : ep_15 = edgePack 0xff00ff0000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffff
def s_16 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_16 : Nat := 0x1757
def ep_16 : Nat := 0x40000000000000060200000000000012020000000000001454
theorem epk_16 : ep_16 = edgePack 0xffff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff00000000
def s_17 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_17 : Nat := 0x175700000000
def ep_17 : Nat := 0x4000000000000006020000000000001202000000000000145400000000
theorem epk_17 : ep_17 = edgePack 0xffff00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff000000000000
def s_18 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_18 : Nat := 0x1117000000000000
def ep_18 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_18 : ep_18 = edgePack 0xffff000000000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccccccccccc
def s_19 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_19 : Nat := 0x4044400440444
def ep_19 : Nat := 0x40000000000440000004000004004000440040000404000000040000000000000000000004044400440444
theorem epk_19 : ep_19 = edgePack 0xcccccccccccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 5 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0f0f0f0f
def s_20 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_20 : Nat := 0x107070703070707
def ep_20 : Nat := 0x200000000000600000004000006000000040000000000000000000001020202030202020104040400040404
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0f0f0f0f g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff
def s_21 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_21 : Nat := 0x17005700570057
def ep_21 : Nat := 0x40000000000040000000000000000000000000000600020002000200120002000200020014005400540054
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 5 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00ff00ff00
def s_22 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_22 : Nat := 0x1100170013001700
def ep_22 : Nat := 0x200000000000600000004000000000000000000000006000200060011001200130012001100140010001400
theorem epk_22 : ep_22 = edgePack 0xff00ff00ff00ff00 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_3, s_3, 4, g_3), (m_15, s_15, 5, g_15)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_3
  · exact lb_15
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x71206220c3c38601971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189671286238c46188630fc61f0c3b186e30cce19042f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_22 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 9 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 9 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 9 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 9 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff0000ffff0000
def s_23 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_23 : Nat := 0x1117000013570000
def ep_23 : Nat := 0x240000000000000000000000006000000440000000600000202000011120000130200001114000010540000
theorem epk_23 : ep_23 = edgePack 0xffff0000ffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_18, s_18, 5, g_18), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_18
  · exact lb_5
  · exact lb_2
theorem sub_23 : ∀ b ∈ bds_23, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xab02ac0a80e39a8e023808b0e2817069c007001c006d0db406d01a05670535a4d013404d013404d01205480114345011014304a5a01a0001 0xa5c1d2500805c02c5e02c5d0c34d1e3491c3450f34100a4d04a4900a4504a410194d0394901945039410285a02859170560285117046028450e03e028320482e028220181a0181619138019340403400b5c02c5e02c5d1a35d14359073551835100a5d04a5900a5504a510195d0395901955039511705e0285d1704e0284902842028410283a030360082a008260381e028120195c131500805c1123800a34101380193404034082441535e1435a123560f35202b4e02b4d00a3d04a3900a3504a310193d0393901935039310e05e028520284a02849020460284102036028350082a008260381e0281200a5c0a2500195c091500805c0623800a34040340435000a4c0c45e0b45a074560545202b4e02b4d00a4d04a4900a4504a410194d0394901945039410285a030560204e0284d0203e0283902832028310482e028220181a01816df34fd634bbb3479a34300a4f9424b00a478c24300a3f7d23b00a376b2330194f6314b01947591430193f4d13b019373c1330192f0092b009271f1231b04f0284b16047028430d03f0283b01037028330482f0082b00827028230381f0181b01817028130001f 14 16383 6 63 11 2047 20 1048575
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6067126b52c2901c50e185081840400a000f827c03e01f00e84720b901b84dc06a13501a80d406223005800c006003001218024 0xd4e7e509f13a034d80e5e989480e4d829280e4603916595e9256a3956865480d4e03536113e014e805364c4c80d2e824b41c1d07068141905062001607055e814050440d34480515944034d11814685500524440500524420500e4805061b01401541a140645318944050618014014e014185a0500e40568c1495c5055014184e050141c489280646018f91a32035391142424e80d36010a40c2103064041176d68075601d39d34203979ca52709280e46038f4063a018d806356e579a95a6655979525c539614a545193142014f80d3d014b8052d010e41431030a41421070741c1a0506414184a0581c15400501411 13 8191 6 63 10 1023 18 262143
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00a46a40a40a0269c6806426406405a55a05a05055005005001da182180180142140121120120120085080042002000 0x38a002932f92048140bc0980a10004925b024c48b3851440d2eda25a034ac069540d274c2420347ce48c80caf0195dc029d3c52ae8a343142b827c024e8049b2f1320325d684b41c16818250703a0a0641c0a828118a24960052b12400a448a2900a122a8225313c01269204b0140c52014ae4b4069580d2701a4d0348b049080d1f38232a82bd4456a80ab4f1520328c06516709f0093a0126cb04c80c974112d0705a060941c0e828190702a0a04640923f014050312805240a84613c01269144b0140c4401401248f8051f0160281c 12 4095 5 31 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xde4a7ca60a41a40a02a00a00a00a00a009469409409408a58a08628604fc4c14a14814614604223a403c020001000000 0x7f24a00a4600a3e6e2328b45e8a4528935a00b5600b4e00b4d00b456d3428825e8525a842568225200a4600a4500a3e6d23d0192d81129019252c1210482d0482a028290282880026048257e0240282100a44762347a03400b50762500195c751507405c028507223c7112801924028287002400a346e0347c45e7b45200b5e7935200b4d6d34a00b4600b457825e7725a732566f25200a4e00a4d00a3e6d23d009393a1310192d6c12901925261210483d008350482d0282904825028210194401a444513801c585b02c0281c0194e5b1425813a019366a4596945101a5e01a5d01a555a2525724a01a4601956019556814e5114a67146491426613e0093a00936351320192e5a12d0381d0381a02819028186501603815640140281101944 12 4095 5 31 11 2047 20 1048575
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf407517a81d40a3251028813059804c01934c80620af09780b425a029107b43811a08b0850228014005142021000410200004000 0x2a3ca1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d8a2497b24100a3db023aaf239ae238ad23600a3500a346f23169159611510193daa13aa9139a8138a51360193501934431310f03da203a02839028389d0369c0359b03402831722389913801934028389803400b5e00b5d00b55913528934a00b4600a5600a559724e8524a962467724200a3e9123d009393b1310192d9512901925351210483d008350482d0282904825028217624000a348e0248e13c0292c8e24a00a4600a3e7a23200b5d9135a00b5600b5500b4e7934200a5e00a5d9324e8224a922466f24200a3e9123d0192d90129019252f1210482d0482a02829028288f026048258d0240282100a4400b44722347f034722487623c8712801924028288602400b5c02828830246e13c0292c 13 8191 6 63 11 2047 20 1048575
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804401f8a7e03e01f00e847403a01b08d806813401904a0a5002800f147803c01428a0050028014005142801400028000000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e00a5d00a5c8525900a55d2252d1251cf250cc15e0195d0195c5115901955c9152c8151c6150c105ec005dbf05c0285907055bc0520285102850ba35cb9250b735cb615000b5400b4400a34ac138a7134a4038a10347223cab128a612404828a0024ac238ab23401934a30389f0344523ca7128a6124038289e024a423804a34a31380393404034 13 8191 6 63 11 2047 20 1048575
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9018e18267667607227207204764223e23452862802802422402401a51a01a00e60e00e00a20a00a00a00a0005000000 0xba344b735400a5c762500195c481500805c028507223800a344513801934028380403402828da024de45edd45dd4455b1452dc356d4355db34eb134d00a3dd923900a35772316a159621510193dd813901935491311403d02839d70350283100b5cd025000b5cc71507645cce15ccb150c505c04850d035c00a5ccd15cca150c405cbe050d034eb93424845cce15ccd150c305c03850c745ccb25cca2500195cc205cbd050c7349b634102c5cc515cc4150c305cc2050 12 4095 5 31 11 2047 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x300c02c2b0016 0x2818e2014db45eb345dde35add359d5356b3351d5346dc34500a4de324900a45822418b2397c2310194de1149019454f1410c04d02849e004502841 10 1023 5 31 11 2047 20 1048575
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_7 (Nat.sub p 224)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xe0493c405380a4f00450169faf17b5e2eebb56d769db40935d1ceb939d706a02d2ef1a75e349bc4bd7894af128e834ebc4a19a57334a85e15eca4b994942f0a95e151c76937854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e5284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e609c4c0349549d2a91a549480a4b8d49d1a91a351ec69298d04d1c92a341200a437e8bcfd149f9ad3f25e862510c091f92d3f25683048fc949f894bf0267f494fc090051db645e6c8a4f40d1b1a93625e6c4b4e8941d0a83a05c6c4ace08f1c094380246c4a4dc0d1b11eb612901466c91659228b214e6428cc84f9900b3201401296b51656a28ad14e5e480bc13168a32d13e5b048b44b404a1ac0144e4b4aa92154222715e52278a405138ad271564e2a49c4f8049d9ea523d2bc94050f4ad241503d2ac884f11096220143d2a47a4f8f4969e8163e2847c4e8f40a00933206b440d0881291024a202bc6c05080ad1a140202ac60530c0a218014202a440538b40a1014a2b460405189cae139542702840508800b10a4a2146442508849d100140124638d2475280e3450109e2ed74649c0bb511709c0211c39af0735a132a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c8e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 228 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 228 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_7
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffffffff00000000
def s_24 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_24 : Nat := 0x1117175700000000
def ep_24 : Nat := 0x640000000000006004000000000000606020000000011121202000000001114145400000000
theorem epk_24 : ep_24 = edgePack 0xffffffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_12
  · exact lb_14
  · exact lb_15
  · exact lb_17
  · exact lb_18
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x82b29600d0001 0xad745ad0b5616aa6d38da10a5e54ba693bd257a46348428f851eb92d9252e496490d82dd0536097410fc5e38a42d685ab1b4e369aad14da17a5e14b4295bd291a46548a68f8d1eb92d9252e496490d82dd0536097410fb4f16962d1cda1aa4f1496291d1219a3f2476a8dcd19b94f1296251e4a1993f9276e4dcc99b92f5256a49e491d84f1096211f421983fd07760dcc19d82f5056a09f411c81f7036e05e409801f 13 8191 6 63 11 2047 15 32767
def f_24 : Nat → Nat × Nat := unpackForestF 0x190f1d81f 1 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 3 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 3 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 3 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 3 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x6666666666666666
def s_25 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_25 : Nat := 0x6064602460646
def ep_25 : Nat := 0x240000000000640000004000006004000440040000606020202060200000000000000000000000000000000
theorem epk_25 : ep_25 = edgePack 0x6666666666666666 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80fc03e01e82f407a03c05e00f007707b81dc0ee07703a07d00e80720b883bc2de06e07701b41ba85d02e81701b412bbc0d4001 0x682807120003100192880912405820026d20122600883003c2201c0700a25000d3002090014520082800ea4a06d230348f8184640b94a054a30284e81026c0692e00c968181240b08200c290061081206407022020440141600607000e9e5734b2a9a3801d0c00c9e53a4b2912380190ca347e4fa3b2651b9268cc00a9e4914b244a492051c00a86471412289f9104ec8026e3f1331e8978f04ac7024e37123002278da12c69094340471842300110c6007e2b03e14c1d8a40dc4d066198320c81785e0ac1f0540f0270181300408c0183e00c1e0060e801d3eca6975f347003a180193eb449754a4700321d3e8fe9147734a378c91980153e2b29710947002a1c2a4fe03276fc93770899b5a4bd8a256b41274fc9180113c0189600c4700221a700fc018769803700619a460bc0185689027006119fc07c018367181a2c40b802058018260001f 13 8191 6 63 10 1023 21 2097151
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360663cc198311620c03802f0bf0782e85c0b045c2b0550a8150098530222440880f11e03c0704d080d 0x1e898f0446a0e3a0e5c862dc486a124c5265a83284d8e254611a288b0c44841f410f5f85a902a7c133b095c048d81e680ea3090784839241a9a0097188a8c02c440c28050208810441e12220e5406294442412221207248b9495aa0ac1355894a8465222a7111307c903246130d095083c801d 11 2047 5 31 9 511 17 131071
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4290a06719866098251671905c9525054050140500e6308a2208802006218042100220802008002 0x2eb48b05000d38b0522fa4abc91aa23e828f4d12db8496d849b4106c839ae0c40c2903086484424092a82ca8072104c82530045ca2152803c9e0d2702c740d1b81c720d2201492111e824921124024800b1e0246e0e62031801109024 10 1023 4 15 10 1023 18 262143
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf13c0ec7b0dd361c9320c8311c4310bcaf0a5a728d212806008016a5455050531485114042e04401 0xfe962b94c03062a010e6090065cfa953e150f60905234f29604934030601810e8523a340e60f3bb5801d43b348ead039158e20f04234030937a500e4d0181c030533954030b00c2cd852405410111b3845d60fa3832560ab5026030780c1dce1224a4492d002344085300540ced38074dbe9273241018f72a35c8534d945c64e40531031240441c40e40431821000c28 10 1023 4 15 10 1023 18 262143
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9019008e18e08c17e77e07e07e07e07e07266854ce4824802902802612601e41c11441401401211201200e20e0026001 0x1302411124120249e45800c509d14c9c1409b04c9a0401002400a5c982549712896124950289402400a506c1586215401818008108c24e7f2427923a722365b14e4c1422e13a0c1360192e0192d0082e0082d018196c0118f45c0185c8924a822467c23e6f2325a14e4b1422d13a0b1360192e0192d0083d008358f02e0082d0081d008158303400b5c8d3548c1588b03401924892505914c5401c0181484140842408304c8745800c508624c85240821508104c5824c 12 4095 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2d702b814c4a6053027893c09e04e067012459009cb0d826c02e21700b8054224191048803441a00b0830a1020800304180003 0xeb984d5300ac5f9388b06801542f4a04084cbc08001542e8945c8287b0496c0f2ddac00750b52b1684c1c41e0042c00cbc0396b892cf025801cac01948072880650de49dba92b65236c242d647daa8eb451b6823201ab40355b38a764942c6275864d8069700d2d008bc03168062b00452be09c0312aec2300c42b807c030eacc1b00c32b205c030b6c80f00c1a0183203060060900c1101829604e2bc9a2f83c4706092112b0125685cab0a0ca11010223185417069520a2a0120b124018294c57294a8158581b0a82a090681e12030a2088280d2841450024 13 8191 6 63 10 1023 19 524287
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8940a010080391b2d86530580c0602911688399a4d068309108040158a0500c040200200 0xb5cdf35401924bf014dc45800c50db24cda240bd01400a5cd7254ba014d435800b50d3348d2340c423401924b4014cf1580193801830cb134cb148cd258cc154ca13401818c8258c715401818c515801930c412001838c1034 9 511 3 7 11 2047 20 1048575
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xbeddf02f817c0be05f02f81646b205902c81640a635206883440a00d0027832469204806209082820bf09a943a71810c00018000 0x34b401a568892743890a184750b236004af006568032ac00952850a742452a1028d041428189f4044ea0026cff13200c970064b40305401829590130060856402c018157200a3ed160018a0fa14c7c8a03e01300308000a5c7b12a3d44a1e824801828798121080509c028490140900a002571dc2a8ed13c7609a150090aa02804014004ae3a455006048050147309008c0501c028e62341800a23c524032820184a00c231080f8a80640302a118130060780303a00b4f00da5806d1c0168600a4f00d2580691c01486fd23f7e11dbdc8dde44660094f00ca580651c01286f113f7809dbbc4ddd6266ea12f74095b9c49dca2460084f00c2580611c010860183f00c1d8060dc030660182f00c1580609c03046018177200b00605401278018286792733490990474c52366002700610803074b503600c1523c09801034e1016 13 8191 6 63 11 2047 21 2097151
def cc_25_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023011808c04116002f827813c01d04e023101704b0254122210046863011800b045022801400a0028a101080010c080001 0x23a8b000c508e0a646c502340991502400c101c405003030b401400528454900016a00093c005af006d6a446b32135800dab002d48036a200b508f9a7478d2a3268d1834200d2d0069580347c01a3d8b89ec044e5a226b1613100c2d00615803095140468981f0060f62605c0182900c1100608403034b30162100a12405024029101548789a006490a804804014868aa00649006048230145f80a006500012b9071548309e4144d17a02801928004ae40855174028b4014 13 8191 6 63 11 2047 21 2097151
def cc_25_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21ee2ee0ec1e82e42a9ea80a80a80a239e298394261a6006006006005a35a05a05a05054a34624220bc081042040002 0x16b80181a6100b46813003030bf01400c2422c050016bc01b5d005ae006d68036ad3e3559e9aa002d480369c01b4d8f91ecf08e67646b272316f09ece84e67226b0413100c2d0061580309401849988230061066206c018359201700608803034be0169b0944d44922a048018304080a2f009003030bd0140052e002930018bc01c5a00e2b0031480369c01b4d9b926cb89263248b34241998a6c24525b228b321410042f00214a6209c0184d9881f0060e4030640183100c1545009803034bb016968a64b05023409800a5c9512a4a44a250249150245c81200606174028018383d80a002d723426801b5a00dab002978034b401a56005294bc93a5c4952b246939210068f80347ad612d93094c94495fe2420085e00429490138030840183a00c1cc4c0d8030631302600c128060697002c00a4c00c0d2dc058016b920354 12 4095 5 31 11 2047 21 2097151
def cc_25_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007847807807807427407217207207207206666606416215855425214e24e04a24a04a048148048048048038801c 0xaf94caf14400c18ae81400c18ac814ab9400055caa954aa13ca992c00c18a901400534020140055ca71540182400c185d01400524a20145a014a202c00c1ca495800550a3124a393ea2932a212aa1926a1049a084100c1a00c16b324eb2242a7a3da623ab1236b02350055eae15aad95600552ad14eac14aab146a8942a813ea793da692ea612d7282a010267f81da581a00c1900c18a5016a4015a001400c11 12 4095 5 31 10 1023 20 1048575
def cc_25_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c70200ef827813b05d02e416c1b601a82d406613301980c426203005782b81561ab0054228010107042061000410200004000 0xc80a002972fc4a977234b70920060a2fa04818014b98aa05c050014a0150140a00a04c0502402978458bb920040052ea02800a50b98a45c44f2e00296e2400049e03c052d62a80093c06812002d7b126b585356005a9610d3b066957f346be1a15ec96af44ad7924abb1235a88fa9a47b7415ab90ab5bc52ada28d6c13ea809edb04bad425362122b0090da40f403072d103500c18c2c075ce0341e0166180a818052ce26947014a300a5948d2ae24945014b189e50c052c2278e6028 13 8191 6 63 11 2047 21 2097151
def cc_25_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xa23cf0a7813c0942ca024832408634206004fc17623b01d02d846c03601b00c841b28c046002c116006142821400a00500280005 0xcf896dac4961a03ae901a1880b31c0544e029531381300a002573382a95712c00c0c66c0504a0280095ccc0aa5dc4d04804801818cb80a08c05003030b40140200a006573262a8030245d00a010050062499105cc802a0060731a2958c14600c0d00605b564b5aa256d412569c91b4c47da523db511ad308c8012bda415d004ae68856b422ada0155cf0aa00254b3a29d9a14acc8a365850b2a26d6a135ca0975304b61805ae802a178133180943e0490101dc900d006064030318f016c700ae2c050030221d0140e00a620d730e6a18605c00c2806c0503402982458006286045330009801840 13 8191 6 63 11 2047 21 2097151
def cc_25_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08628608608228018008007a37a07a07056e16e06a26a033c3202c32822802422212011c21441400c40a1005000 0x1be458de8a06e8170030a154238c08a66d81300308000a5cda12a5b849003051b3024c089a6c04d2e2249c135ae01ab6fcd2b7868c00a5edd92d6e4958014a5b824edb9256d491b644859423ea791eec453b5e285a613ad289cdb04da9e2636c126ca892b580b403053ae02500c10ba80686402c00924c68126b0050012998c014a98926a4052ce29963124cf8aa5844d29c2a82c02400c0c6440529c2a82b02400c0c68c050540280095cb589a0a40932603190014 12 4095 5 31 11 2047 21 2097151
def cc_25_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60d41ea01500a415202901480a20c62e2050c18604205f86f817c03d05b8cdc06c0b601a82bc65e02f01780ac40548104080001 0x1e014ef95cef154aa13ce992c1d824e6818e4014ee134ed814eb814ed14aec946e993aec136d812eeb1228781d7601a27816650151c01400c185f814e9014e9024e993400524e8824248140901400d5ce7954e713ce69342a0245e81424814090142a124e585ce5054e483ce403400c1ce294ae214600c1a00c16fb25afaa56f324de824af9a46f8a45d7a3eb22320055ef815d0055cf595af5156f4955f415400552f394ef314df293ef113df093ccb13af0136ee935ea934a8932ea12ee812d8702d7582a2682664825198248201de601a00c1900c18e3816e3015e181400c1100634aa234 13 8191 6 63 10 1023 20 1048575
def cc_25_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a43a21a01a007186e16c16255c35c05825805614a64814804614603a63812c62252011c21c01c01a10e60a2024001 0x16e1240060a1fe0240029300094c00317a0145a80115800c527ecd39d434d7fc935b72495fc915fd2417f0539e714d7f04f9fb1397cc4c9f113169c4a96d1267e813401849364114018413bc06852016770491db0247e0911da134002491f70247140500094c764491c40147d0531d81247c8531ef1547904f1df1341280900181872c05049014120051ef1547b84f1ed13411c090018187b005046014002571e313c7784d04502473c061ca014440074ee01a144058cc01510c0504201400251041024100051e415c78c551771340fc091ce018724050ed01a140059571306c04b1651200f80503d014 12 4095 5 31 11 2047 22 4194303
def cc_25_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1bc0ba1ba0ae6ae0ac1aa1aa071d6c26a16a06626606606416405675415025004c24c04c04c03c805c040002000000 0x5e0141740521c4580031418114c86c130018401700521901400297000b5e87cd6a1e356002d4a0c34e798d358423d8748e61a2356c88c61815a85c55a1414a84c525fc146798505fc13683c4d5b112e598488de03d0060e6160350060c51101d3c406860016338054560147d04d2070147c85100181884805153128002571ef1545504f177134150090018182f4050bf0147440b00181c8245600095081c4f9d11326a44a970126818126050410060680181685093a1324d7ec915d02426a08e96f23600257a1115a8405580095283c519fb1458384f99a13a8344d9581328304b9d012d3c00a8530264240760b01a0060640181882805a08015810050018110060e202034 12 4095 5 31 11 2047 22 4194303
def cc_25_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9902505940250094025008f163c08f023c08f022c4679198164098c162058025820d633500c833008b822c08b00290c98324080e10300003 0x1a5c9009523f1288f8491150248f05723b1540064b23a0188e40523624a8d491a3401d2580566835a99cd5a5734d954d2a64346988d1400a5e98497400a5c97096a5b2569689565925400294a5824e95c9365623e9548f5b212d9484aa501299344a24a126924496411245444852702d8f40a8018290060a2380268dc09633024006084f201a24c0586b014002501f81300024a06a0140024900181c8644f9f71326b04a975126384124008410060680081600297800a5d88895400a52860939f62426ac8e97423600255a221558c453a1114a8c0519eb1428bc4f9a213a8b84d95c1320024b80092d006164008510060b40182a1b4098018251a40900181d006068018190060622d0160060562c014006044009440061222a0447bcd50660147bd1406501453915064014002490018288940914e25c5cc4d0630140025706702488917800c5d8a4d761f359800d5628351002d3627345898975bb2596149562425188c92400a410025780095d00253a221490025080094185c4f9f51326a84a97212600617401859006154018510060740181a1a005801815184050018388800d05f014 14 16383 6 63 11 2047 22 4194303
def cc_25_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xac5626b3086be9f0f178389c0e05eae138984c22910882f0f070381c0e06230180180000 0x4c09525f2512f124006144ba09000cb92992892c924800a23b0487b01a2600b00191000c69231249512e4a69516e2491f8288e8121ea0a09504800c189440a49e06a4e02d2615c92caa48c4f1532591f0188e40a0030a0960487a0182500a48ad224849523a469191d4888da4303521016 9 511 3 7 10 1023 21 2097151
def cc_25_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0150028012c5960451a28110180240020010008003b15d80ec07213901c80e40682909068628312089003061800a08014000000 0xa000fa7f0329f51627c4506045327204c9ac101bd23c5dc4d0f9028268090018189e8051d70246f44b5d61259e006a770169d516274450006d327304c9c81009d03d9bc0d66d4580071426c14c9ac5011a04c00317a9045aa3d1668e458a2915800c52a2114400c50a14d3a5634da1893a5824da188fa852399908ca62231a0853a8114d9f85319a1495fc5167b1429e4506761406f04b5761259c413a7004d9b8130018494641166a042006104018403dc068990160028d2481248d809000a4c91c49235024914492664589949324412498c932602549504a24c1240060a23c024 13 8191 6 63 11 2047 22 4194303
def cc_25_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a41a40a40a029468868618607a67817807424584403862c62c02c02c0225220185180142121120120085004000000 0x9948d263244a6c17001850a2516000c5060453157140468130018400029726025454c4a16e1240060a1150242880500095ca5c5515413c28409001818a58050a0014a4c96000a50a78d3a9d34da14d165534200297a9c25aa6895800a52a6491a85245a608fa5523d6fc4f5791356dc4b695129a50495581214b80b401829a48094018213f00689f016002d728725ca105727d1509d41726d050a1c93a662426f84b5781253ec0689e016a251728d15ca305428b05c0061428935ca0c5727c1509d017001850a1d16000a4c00293284458a0d1415734c9cc1326c040274130018403e80609b014 12 4095 5 31 11 2047 22 4194303
def cc_25_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xfae7b0bd81ec0f607b03a8dd40e02ef066c5301960c90a3851428a0420e0830407e11d88e806c23601b00d026803011800c00018 0x2c945e00317400b5e002d7400b4eb24d2400b42002d06c825da709668a255b1094400a4dac4916c315d84456600155afc5440094d89c5140185d00616401855006144018490021040181a2a805a8924400612289458002902bb14cae8502b904c0061014e1540024f0a9024006062b70142a0052bd45900314400b5e002d76b0355002d4aa534e9a0d0800a56ac0956bc24ea7092ab824697090800a3e0028f40095d88c555c113d5ec4d5bb12dad84a6b5125570484018590021440183d0060d40182d0060a4018250060840181a29c05800a44980d526045000610000a5c006140a605c00614000934006062ae014007170a604daac116b045e003176b335da9cd668a355ac8d4400b4dac4d1400a5e00297400a4eac092400a42002906a423e99c8caaf15d68856585155ab4545c012d5e8496ac05e006176aa05c00616401855006148018510061400182d0060940181a29005801838aa00d000a5c006062a3014002d7aa735aa98d5800b52a60d3a5734da9496aa4256a7892a9d249a1891a57241a188da992356104f6a2139a844d59613147c0f401839a800d4018313f4068a3016 13 8191 6 63 11 2047 22 4194303
def cc_25_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc190720602b85686d05623f8688d01a0340680828e11c030460006 0x289358006062d00140060e0af0340068f2cc02d2bc09400c5e003176c945500314800b56b24d5400b4e002d36bd259002946a723db488e6d12359708c61f13db3c4e6ce1357ac4c40183d0060e8018390060e2cd0360060d6cb0340060c40181a2b805800b5c0060e260254b1c4a2c61240060a2c50242b4050ac0147bc552c213cb044d0ab024006062c0014 11 2047 5 31 11 2047 22 4194303
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_22 (Nat.sub p 704)) (cc_25_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_25_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_25_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_25_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_25_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_25_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_25_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_25_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_25_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_25_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_25_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_25_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_25_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_25_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_25_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x5968e6cb46b68014b2c9cd964d6cb06d6602db2c1a002d2ebf6935fa5db149458a492c50495fa51afcaed804f2c026960014afca8802d1eb58b35aa4eae4a6572502b90995aa46adc0a56a4a6b524a00a4baa9aed54d46aa68b55249aa8aed5c052aa2a35505eaac22d541700148f54034a81ad540d5aa04b550256a8c0a5404e6a026b500350051fd24d3a9269b4925aa6c2e52495a9248d4923ea58aa52c0529225349125a4d2c524094014773545a9aa2ccd51628b2b945950a2c2e4d515a896b935451a1e2c4d48fa6a47341c58a0e284d453a6a29b3f83e9fc194d45327c8b13e4509a8a14f40526a2833b81a9dc0b4d4502728b1394509c8264e41026a09d3504d9bc1acd41326b8b13594c9aca04d41080146f19b5a8cdab4cb1626549919b4698d26466d16334bb2ea54974944ba4925d04919a5a8cd2b466956334a919a4e8cd26c668fa3347b29a5c94d2a4664aa51029199299380d49c05a332512595c92caa46649a3324b2124a909234848ea45691212369080d48405a332491f2548f89447c492330551c95c8e4aa47206239029198268cc12c6892a3448d1a01d8cc120028ce2c29d161468b09f4584da2c02d16014004a5c54112226bb11351889a2c44976250491125188924c445240128f10034859ad42cd5a164730dc5886c2642c8d6190290b15a858ab42c0d40127f0224e81126c24052042b502156810a34084fa0426d0212e8100d40805a092b1020158149f40a12605083020140049dc040d1fa8b4fd4567e926bfc091fa482fd13e7e89cbf41340126efba447dc12386969c34acfa14c70d233e4531c348ae195d7b0aa3d84f1ec268f601470cad386559c32aae195470ca7386535c327cf195c78caa3864f5c3278e1936778ae3bc551c326aed93476c0a3ac529d628ceb13675c0a3ac489c3268e192e7449a3a4091d1048e192d734aa39a4f1cd268e181a7202e390151c8078e403470c0b386055c4294e214670c0a0024cdae6b4d73566b9a537b161bd280d73466b92d374171ae4acd724e6b92536c131ae48cd9a546cc1235c909ae29cd81346b8a135c0940125ed601462d2d316959a9028c5a4a62d233168f98b47ac595d68c0a3165698b2acc595567c96b165518b29ccd95466c0a3165298b28ccb95465c0a3165098b26cc592e64caa316069900b8c805462c0b3160558c294c614662c0a0024ad696b4c335c619a830c171696acb4b4e5a5a530116180298c004c5a5a32fa9517d048b4b425a52d2d295969494bbc585dd202d291975028b495a5cca42d255970278b80145a4a52dc9016928cb492e5acaa2d24a56907a0092759c9a28093965468a024258c9e2808d961278a0235574a62ba5115d028a015a500ab28053959028a014a55ca0280519522a8a913c548962a405140284a013e5009ea9c5514025ca012d5000d280059492b0a00155049f28c49141264a092a5049328212541082a001400491a72d55396a89ca394e51aa724e53926a0083f4c526a6a4a13524898a414c4a6a625053107c00837491272489292c29896140491232509512825094124491212484a52424a9204e00417a26d65136b09035444da7226d291a8b08d14c468a02341311368c89b4244c9ea264c5154808984644c1700209cff49c8795443c9a1fe9090d2a87fa3a3fd1b1fe538ff2947f946414aa20a4f1052687f9423fc9f204550ff2747f9363fc9900207ce447e7223b3e22c1f0530f82807c04c3911b9e6950f3250799243cc121c88cce427e7213b3909b9d8550ec27876134390999c84bce92a87212b390939cc8d0e4246720160040d164964e102c5925837daa164938b24946d458369261b4900b248c5924235d2a1648f8b247469358349a41a4d00b246c5923233cac164538ca4b06515432ca41944d0b228463a5831caa1644e8c42b0621202c89b17ed50c10685f9582fc9c164138bc2805e0402c8231724a0b90505903e2d1ac16c0f0b42b05a1302c81b1640780102e579382bc9a004d2cab0b8560242ac28004d1ca8050540240092594a570a52a0012470091f944110a0050500240091d9351609a2984d140268261341000246e4a25425094128490940504a0240091980452c022920114723c170045048b6a84595822c1a0044fc894a00113b2062c1029308148041a4020c2610254081098011371fd2c0044cc7b4a83d9501ec120044bc794b00112b1c5ac0e2d207168039b401cc1e0e256071078011271bd2800448c02096351491a81f0d40980209401047189a70c49046246a3114d1889c8c40e40208c0103f15d250ae9185d6902b92515c248ae104570722c14815c188040f8540582a01c0081d8040dc4e0a82703c1381a09c0b0020661a1490d0a086813448088240240d0250681183408a220310d0220680f83407a200440d0168680983c0981e0440d0128720e4390621a0240dc24068078350481a01d008190040bc300a81802c00815840524202821004d080250401182008a14031080220400f82508810032080130441202003c1001d0081500409c074940e24001d2300e8f81928803a3201ca502c1000728c0393a045a40224c011060039360382201c0700725c0384901c20814520070320414001c08804098030580204400c0e00408c0102c0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 723 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 256 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_8 : treeBlockF 256 288 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_9 : treeBlockF 288 320 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_10 : treeBlockF 320 352 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_11 : treeBlockF 352 384 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_12 : treeBlockF 384 416 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_13 : treeBlockF 416 448 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_14 : treeBlockF 448 480 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_15 : treeBlockF 480 512 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_16 : treeBlockF 512 544 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_17 : treeBlockF 544 576 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_18 : treeBlockF 576 608 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_19 : treeBlockF 608 640 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_20 : treeBlockF 640 672 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_21 : treeBlockF 672 704 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_22 : treeBlockF 704 723 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nj_25_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_7 (fun _ h1 h2 => treeBlockF_at nb_25_8 h1 h2)
theorem nj_25_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_8 (fun _ h1 h2 => treeBlockF_at nb_25_9 h1 h2)
theorem nj_25_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_9 (fun _ h1 h2 => treeBlockF_at nb_25_10 h1 h2)
theorem nj_25_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_10 (fun _ h1 h2 => treeBlockF_at nb_25_11 h1 h2)
theorem nj_25_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_11 (fun _ h1 h2 => treeBlockF_at nb_25_12 h1 h2)
theorem nj_25_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_12 (fun _ h1 h2 => treeBlockF_at nb_25_13 h1 h2)
theorem nj_25_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_13 (fun _ h1 h2 => treeBlockF_at nb_25_14 h1 h2)
theorem nj_25_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_14 (fun _ h1 h2 => treeBlockF_at nb_25_15 h1 h2)
theorem nj_25_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_15 (fun _ h1 h2 => treeBlockF_at nb_25_16 h1 h2)
theorem nj_25_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_16 (fun _ h1 h2 => treeBlockF_at nb_25_17 h1 h2)
theorem nj_25_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_17 (fun _ h1 h2 => treeBlockF_at nb_25_18 h1 h2)
theorem nj_25_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_18 (fun _ h1 h2 => treeBlockF_at nb_25_19 h1 h2)
theorem nj_25_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_19 (fun _ h1 h2 => treeBlockF_at nb_25_20 h1 h2)
theorem nj_25_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_20 (fun _ h1 h2 => treeBlockF_at nb_25_21 h1 h2)
theorem nj_25_22 : ∀ i, 0 ≤ i → i < 723 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_21 (fun _ h1 h2 => treeBlockF_at nb_25_22 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 723 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 723 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_22
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x5a5a5a5a5a5a5a5a
def s_26 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_26 : Nat := 0x1012125212521252
def ep_26 : Nat := 0x240000000000240000000000002004000400040000000000000000010121202120212020000000000000000
theorem epk_26 : ep_26 = edgePack 0x5a5a5a5a5a5a5a5a g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb625b02d816c0b605712b03580aa0d502a814c2a605302885440a204f0a7813c09a14c066012c166c3301902c80620ae0c0da001 0x4493085201014c1f2803a0f0701a0d82c1a0482e0e05c9e0a93c14260240b044120793c0e268180f02c1a0401008248828fcf11d9da373a466724fce09d999372e2665a4bcac959412725246480fc8c1d8f03719066300bc581589827100461a07c280d8481707026060500c0a029240405804073a9a7f0b4be068fbed0f7927eea4bd448f9690f291fe423bc146f748cee4a7db14bb528f5c50eb49fd513ba926f484ce8c97cf12b9d24f3448e6427cb04b9508f1c10e341fc503b8906f080ce0c17bf02b7d04ef408de40fbc01d76036e6069c80bae0164602a0c05004098001f 13 8191 6 63 10 1023 19 524287
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9090747070707070707070545050505034292821202012101002000000000000 0x804a1f9247c0a1e8246e931b2406a131a040644f18934600617814584e1623c540f148304e0613014 8 255 3 7 10 1023 18 262143
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02806b9a0681a0681a0681a05916058160581605094050140489204812013840100401000400000 0xe2277012b788da842d21f680eb386d9032c617600aaf84d7822ba0f02076c0795c34ac165509280593c24981e4b0d2d89d684ab2235410a987d483aa21b4e0ca685d282a92134808a383c101d8a9c444d218710834 10 1023 4 15 9 511 17 131071
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xddd1c9c1ab9a83807270705b4340404040404040242020202020121010100200 0x4a492084c81112002c7f0912414030500c1448491f02c7b0911c24750511c1677055d0145d491dc24750597415740511c1c5d06014106e0f1b4346c0b1ac24660b19424620f18434 8 255 3 7 9 511 18 262143
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbedc6d361a5d0673318dc4613017cbc5d2e157a8532913d9c4d2612c9445a210c8441201 0xa253285446009280189f0517c14030500c145e09270189b0516c14030500c145a492602c970916414580515c14560515414030500c1454492504c93112483c910d2402c8f0914c14030500c1452492302c8b0914414500513c14030500c144e492203c870d2182c8509134144c0512c14030500c14 9 511 3 7 9 511 18 262143
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0e02f371a6d0673318dc4613017cbc5d2e157a8532913d9c4d2612c9445a210c8441201 0x9814bd0509814bf4a2f924bc0a2ec2425051c414030500c1470092e018b7051bc146e051b4146c051ac14030500c14b4532cd44b24f2c5346a092c018af051a414030500c1468092b018ab0519c14660519414030500c14a84f29d34640929818a50518c14620518414030500c14 9 511 3 7 9 511 18 262143
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8d26833998cc2532190465ced968b4192c1602e5627f35184a449241047238188341001 0x72050e00a1b814360286a133640a1a84cd6029b8d736da86d15cd82a1ae1735428198143202862053440a17814ce0285e0534d2669244d02519e4933414660242e02992920b40a16014c969856050a81e630142a079860531ca662940c409984100a00a60014 9 511 3 7 10 1023 19 524287
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9d1d0c9c1c0b9b17f7169686159585149170901 0x4502888053c00a21034ed028840d3c92478a44ef291dc513b024758444102880050fc0a738143d049c8050f41274a38e8469cc4e3949a71838e206878050ec0a1d014 8 255 3 7 10 1023 19 524287
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_7 (Nat.sub p 224)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x3ae48eb913c014eb523ad44ed053ac48eb110074fe28e38a34e70538938e24d39014e20e3883401d2c074701d0c064f0192f575cd5d43555cd90535550d51735814d51400647cc9333244d10533128cc4933814cc0a330240190c063fc9d30063bc25331814c2503084cc30530840018df0014bb4a2ed24bd052ec28bb09006330153edc18b7050054b0151ebd4caf512bd3caf4d2bc18af0500543014feac18ab050053b014de953ca54d29418a50500533014be7d4c9f5127c189f050052b0149e6c189b05005230113e5c2c97090044b0111e3c4c8f1123c3c8f0d23c2c8f0900443010fe2c2c8b090043b010de143c850d2142c850900433010bdfc4c7f111fc2c7f090042b0109dec2c7b09004230107c041d77090041b74059d0140106804175d139744a5d119ac3c6b0d1ac2c6b09174425d0f9743a5d0d9942c6509174325d0b9843c610d1742a5d09974225d0780416471391c4a47119543c550d1542c550911c42470f91c3a470d93c2c4f0911c32470b92c3c4b0d11c2a470991c22470780415424e10934420e10834078fcf5283d490f4283d0901e3b078dc1e33074fc1d3b34930d24034130d040074dcbd3c2f4d0bc182f0501d33074bcb23c074aca43c290c01d272606098140748c1c3f070ec7e4c1f9007d4c1f5001c371a0f068341a0b06824070cc1c2f174f01c2b144f051300709c442c110901c230e4f039340707c2c3c0b0d01c1b0705c21240704c041402490082c03050081c0104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 243 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 243 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 243 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 243 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 243 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := nj_26_7
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x55555555aaaaaaaa
def s_27 : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def g_27 : Nat := 0x1115155502020202
def ep_27 : Nat := 0x440000000000004004000000000000404000202020211101000020202020000000000000000
theorem epk_27 : ep_27 = edgePack 0x55555555aaaaaaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_0
theorem sub_27 : ∀ b ∈ bds_27, 0x55555555aaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007803b05d80ec0740ba01cc1e607303903c80dc26e03683b40da06a0f501a41d206903403a00c826403183881bc231b40e0001 0x78a603a5001b2500d1240601a0224c0154980a24004098026130114600824403c9e01c4d00c04802930025a4010d00042400383c015180088d001c9400e460020f00107401e9e00f4b007a3803d0c01c9e00e4b0072500391c01c8c00e430811f83e8ec1c46e0ca33006a780352c01a9400d47006a300350c1727e0b13b0489b81a4cc0b25e0512b0189380648c0089e0044b0022380110c0087e0043b0021b8010cc0085e0042d0021580109c0084a004230020f8040780083a00f4fbe5a5dded1c01e8600e4fba125daa92acd48f5aa4600721d588fe9f477412379751980353e562971d94a8cca3c2251801a870313f7d89dba44dda5266c892f5e495aae49d1a24600c4f0022580311c008868883f0021da0e0dc008667602f318168010acab04e45825002118d007c4203a0041b0840b802054008260001f 13 8191 6 63 10 1023 21 2097151
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c0440a2011008024001f82fc07c0bb0dc84dc26e03701b02d806a0b015800c005c12c09600b00521a9014029c14c08098000000 0x7e931f2405c911e13c764d005240149129306ed21b340484813a34014900538300d179305e8c18a4c6090005405c4c0984c584f15934014a06024014c139200e0f12a30488d0042c03d680f56039780e5a039580e528293a024a7a919d242728f9c23a6a8d9a232035780d5a035580d5266539914a5a5195142524f9413a4c4d91932014b8052d010f40435440b8042d44078041d040700419010480411 13 8191 6 63 10 1023 18 262143
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9214902481201900470638110384142020830408204006000e867403a01c82e016c13601a82d406a03405a00b860368100002000 0x30128be492e014b4092ca4cb0902b130aa5129124aa4d29134ac9100d5ca8552993ca24d280149a0525120925123134924923124948d00d5c90552394c8a512201403d3c0f4b03d1c0f430393c0e4b039280e47039180e43cc8ff2a3bc28def2330353c0d4b035280d47035180d43ba4fed93bae4de79339c4be612b9649e19230113c044b0111c0443010fc043b010dc0433010bc042d010ac04270109404230105c1016010540524 13 8191 6 63 10 1023 18 262143
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x800c0020010008003f05d88ec07603b01b88d816c03601a04c826403105880c40600ab142cc14006103001800c00408008000000 0x5387a248f8931ed20005407926003571dcaa3b13c75268014a00298389206e288d64d1b892359246f46803571b4aa3614c6a28803d6807ab00e5e01cb40395807294524e894950c91a0d214123e81475008d9fd1900d5e01ab40355806a93f14e7d294f0519d0a13993e72274e04d9a4990052e00a5a010f4021a8042a00852440980212810240084244058020a8043867068c651190a631140 13 8191 6 63 10 1023 19 524287
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04e027013809814c026012829404a02483240900c802209100860c205f0846d2200f087023801810c005821850c00408182003 0x271264da4099279304d2540a479309369124d0238904883c8f4611c8d002970052d018940311807a780f4b01e8e03d0c072780e4b01c940391c072300e43a947f508ee911bcfa3301a9e0352c06a500d4701a8c0350e789fce93b9a26f2e4ce5897ca12b9024f1a48c02278044b0088e0110c021f8043b0086e010cc0217c602e0085a0107c020e8041b0082e010540209805245c028b4092212643a407a268f2912149e4213400a48a00500292268146f240e28d0029222014 13 8191 6 63 10 1023 19 524287
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a2430a1810818404202082f057803c01d04e416e13701a84d40641b1058022a6140090448024010088002081000608300180003 0x5db4400c69804a2fc9200638aa069724c2e51800640bb46174532e0a05284cb62516a490031a57a3400a68014f2540a00630af241220f0911a0053c01ebc03d6807ab00f52c569d88d2b05a35f34201cbc03968072b00e52bd49d7892add235a24200c7c018f406ad00d56b327ae44e4d49ad9131b125b604a6b892d6921ac07c010f6b0170042d8c058010a40211004210083a01056a81a51a30a24614e53298a05284ca326144d12849450124 13 8191 6 63 10 1023 19 524287
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x920431a18104282041020810017c13e01f00f027803b05d80e817013801b82dc06e03605b00c0607683001020800400008000000 0x7234401cb9c495384946f924de048010e3701a6c244d9499ae903549e6a134d20499c48334a265134cd24994493391a00d5ccc2a99653324a26401401e9e03d2c07a380f4301c9e0392c072500e4701c8c0390fad1ff4a3be546fba8cc06a780d4b01a940351c06a300d43db27fb44ef589be9933d125fa04af3c93e39230089e0112c0223804430087e010ec021b804330084f1809802128041f0083a0106c020b8041500826018d30ca661140 13 8191 6 63 10 1023 19 524287
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x820c1020810018004001e08f007803c01c08d826c03505906c416202f084cc24012008044001c10e0040c1040800208100080001 0x6387e124006407da307d14c7c94000e5c7ba547b1287a9240063469024379207723400534640140053c006307712000f5e00f5a00f5600f528334e82b4a813467fb4200e5e00e5a00e5600e527f24e7ea4a7c2467a2420063e0063d00d5a00d567993d7913978935781311c92d7792976925349210043a004395603600435460340043156026004250041d004157502474034722307394c7314071a447012471a3470234 13 8191 6 63 10 1023 20 1048575
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf217903c03cc5a50d202901480a0150028014009c13079800c006002e09700b805c02c095822e016009084022000c10600282005 0x47c8d0012491d02c8e11a0024d001248c803c22016554d6aa86ad5234ea81a153896a9a4ad4b24ea49214848f63c47547236a291ace88d0032bd3515a980ab00654a5e29d2b14a930a348c50a4427d2113d900974784b5e007aad0353f81688c094d203a008198d80a80204630299171408a12644c900038bc01c5200daf006d68036ac01b52005a7002d34034b401a566291ec648e62c46af423100cad0065588227b151398909a9d04c40109400849840230021061006c00835004168020940103a0081587894438492162790a13400526007178038b401c5600e29006d78036a400b4e005a6806968034ad1024d7e924b049161a4820195a00cab430534fa2923d145848a0802168030ad0804e00426c200f80107200832004188020b40104a0081d0040a8028d1d4048e8034820a640c501f8468fb3440051a4044a200248de024 13 8191 6 63 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c6709c261639715c170585334c1304c121354d0304c02c483200802007110c40100220800200000 0x941248e814a224aa0a469fa3e9f2329c94a989469713a939369e92e9e12d9d82d120253781d8e0159b9349b9249ca349c14c9b1449913800e549a24800d54999489892496944969249723400d5c96154941309524094940939249293c9212c8fa3400534 10 1023 4 15 10 1023 20 1048575
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x84142021010027c13c09b8a5a12c0130c90248020110007043801618a0450020210006083001410a004041820c00600108080001 0xaf93c97120aea40ae1400053c8f92c0053c8f92c00630005309d920488240381400f5ebc35aba35600f52b934eb8b4ab7346b6b42b625ab4a56b3a4ab2246aca3e9023db195ab0156af14aad946ad13e9113dad12eac929a3922a29219d120ac03d004391a835004317882d570254001d13015ab2349a15400d34a0a549fa3ca9934a8a3495134a7a349995400d24a0a549fa3ca6134a523494924a413ca313c99144a1a40a104ca0024 13 8191 6 63 10 1023 20 1048575
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c7063031418222180e0a7003609a04a8a50122191008804401e10c0c5822c0160080c4001820c006002040c10600300006000 0xb824cb31348f9208fa340053c005244a8342682cc835ac7b56c734ec6342c5a5ac5256c4a4ac3a46c323ec2a3daca358f23200d5ec215ac095600d52c014ebf94abf146be942be136ac935bd92e8f12d7903d580354082d140253901d00419bd01500411b5b5400e30b1154a213000d20a1920a1010bbb5cbb350a0920ba85c00450a00109f92000438b9834b824cb794cb32349f130ae9249c92000e50b5a48b5150b423c97120b3240b29409c92000e50b1248b0950 13 8191 6 63 10 1023 20 1048575
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8603f11f02f41780bb05d80ec07213805c00d8264212809004021e08f006842c21600a045002020e086043001800c00210082001 0xe54cf24800d58cb94492a389523cb794cae92400d5ccb944b7934ca134af92400634005286903c06014d235ad1b56d134ad034600e5ecfa5acea5600e52ce24ecda4acd246cca42bda3e90a3dcc15acb156ca94ec9942c313ac2939ad13690931ad126be1257983d588351c82d00429c9025004214101d1481500d5cc1944b8134c6a34b4134c125400d2492124c4240a614ca4124a313400e58c1a4400d54c1148921389492c 13 8191 6 63 10 1023 20 1048575
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804b065812819404a024832408243e0de04f007803b05d80e817403905c80e405a62d01680ac24e205881840c00408200004000 0xb3134dc934dc934de24adda46dd14adc1466a82ddb8254281d1601594930ca12ca51209293cd412cd904cd813494130d9a4ad8a46d794ad7146d413ad6936ca12ed6122d582d4c0254201d15815d4134005246a93c4c134005242802ce835ae7356e625ae5a56dfa4dd3a4ae4246e3245c9a3ea4a3200d5ee195ae095600d52e014edf94ddf13ede93ddb13cbe93ada936da135d513491932d492ed392d6983d4b8354182d150253a01d00419d301500411cf35400e3492a34a9a4cd0940 13 8191 6 63 10 1023 20 1048575
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x940480a4011c18e047023030458203f09f02e843111800b04580281130470a3021608b004062000e087003801420a00110080001 0x3be499de240ec898764900036a1dc348ed9287684f3b026000a4ceb0a000253138498d7240004a004c050038bdf545af8a2b00714ba869da934df792d7b495bd849deb24df392666c926dc48be6242f2920f80903ba2b5d7156ea8a7700537aa27dd4139e40997184c70e2555b126e98268021247a08a008416b016a680950c03a2d015de09e7444d39e2b9b1154d8092734913842a9ba13cd789a00649370259ae1249409272890392299ad124e38a67144f388269bc258d892a0065538429000944 13 8191 6 63 11 2047 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e09e09839429219208e28a24fe4644604604603e43e03a23a03623413403403403212281e218318018018018000c000 0x3fc91001aa8fe9485c126254901242509293c5989a0014905c05902b5a811ab40696a024ad00a4e80126ba8915a7484c4a3a5791b003579ff2b4fe156006a93f6519d428afd13e5fc9d3f24d92b264fc12e69c969b40f49d06a4482d0c8128fa07400832fb81500208bd48f1e4460ee154006983e8971f34a0f905c002283e0931e4480f53587b9a82549305a038f524a7a5233be529da28c4e02d7a0129100743102ab824c758a63104e15c268ae924791253c6919de294ec1467589f3944c988254f112635c16bc20948703a18015 12 4095 5 31 10 1023 21 2097151
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60610b003800c005e0af01780b815c02e016c1b212cb5600a825402a01500a4152029013849030cf06002040820400104002000 0x43e9021e0990ea54006a6434512186b10bb508502642a572132a800f4f8c9a7003d363149f1824b8b123c4c90c01c7e00e3b0071b8038ce2529f1214b880a3c3850c01a7e00d3b0069d0034dc01a6c00d3386c97c324ae1624f09123006278031340089600c470062280110c0187e0043b0061b8010cc0185e0042b0061380108c0183e00c1d0020d80305c0182a00413006ac4125116f29800e5c825220014e0dc0580c014007af420d6a0f6ac00f527e1a737ed360e4b506a565c91ec188e60b46acca31828ad41055a0129500149754a337e505d526cfd935654972964884107a0043981c1a8010c4db05a4f0252280e86605401a98ff1447f52a003491c9268e3944 13 8191 6 63 10 1023 21 2097151
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07c07c092ed940ca025011848a0c30a1027263021800b825c02c0950478c3c01e00d0860230012189004022000e0860400c000 0x23e1249008d1331548fc5323d144006d3c01b4b006d1c01b4300693c01a4b00692801a4700691801a439548fe5423b9448de4e23300651c019468c85164d13f9304ee491379104ce4312f9084ae411278f048c0184f00212c0184700210c0183f0020ec018370020cc0182f0060b40082b00609c0182500208c0181f0060740081b00605c0181500204c019448e48e23823476c51001934006511611340064900095c8d117801c5d8e8d76103597c4d56373518d89759f2595d09563525100692801a460065780195d0065380194a8d052632148006508019418204fa0213a75c4d9cb1326584b98a12a5804994d12200617400859006154008510060b40182500607400819006054008110025380194d0060b4018258249122b2408a84c1dc35c8a49022f15c8b85422d05c0021422b1408a8131b91348a4d522812889c4919714487c5021e030588d722325c8889421d14088417000850 13 8191 6 63 11 2047 22 4194303
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc223f89f02f807c03a11c82dc223311008804402200f087803c01a10d00602300180090c40220010007041880c00408104002000 0x63418094034490de0794035a9fdab4e6d36716953e3469e9a280397a774b53aa56007294e893a7349b3923e9c51ec9c56a122acc613954098b324b670255379299a4944d049a6724b2f92448c909fe0f4b406a7a02d00214cbc094008422f01d0640a8034e25b4992d240006a039a4c001a5000d3053c90003d6801eac00e5e0072e80395a344ab192540072941493a03494eea46731213308f98b474b1a365391900355a342ab2e14e7fca54b2519c32852c13e6109d4ae4d93526400d2e006968030f40186a00c2d002148030940084200c1d0020c803054008232994c948a04a04a24f248fe95492d2649490248261231249189a490911c22a92393c9149a304552402411f134 13 8191 6 63 10 1023 21 2097151
def cc_27_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02b1a0e809c6709c2529421484201801e2745d0741c1701b16c138448e3380d1340d0304c03000c 0x4a0924fc9327d281311249ed264f24a27824800e549d9244a0562132a8006440031a4c64915d249361349b09a4dc92a6d48d2814a9aca32020b4b604a3001d9a80acc64f124258952306349c2a24c26646894130995254c891a6347531236984a54265198d252f11214001696a0966003a0d015 10 1023 4 15 10 1023 21 2097151
def cc_27_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb225902c81640aa2530a9814819a2cb0a5032419204902481240900c021f04ec37603b01d02e807403a01718a84111070410a002 0x2982540068c21813c9484c29d15ca705429b05c0021429014ca2850289130006d4298348a5c9428f13ca204c000a4ca1c50000a4c4a4d30e801c860d2a91346a4052a8f1460780f68e035410074ba015a1c9316f14c6848f1652345984d289240a2892a88246a1c8fa7d23294852a861466844b5ac12540c0b4b8025188076850150029001e14c188500a502400717a9e45aa6915801c52a50d3a7234da6496a96256a5493a7424da548fa942399f08ca7a23194456a16156a4c53a9214da345317f1495b85168c142a2c506841406804b564125a0c13400849304114008414080b4b70251840741c015998492813449d895001a349b84a2651249b44a264124 13 8191 6 63 11 2047 22 4194303
def cc_27_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a062808906201821a08082020027f054ad520140250014004e093804d052832c78a822a00a412804a002800943230884220048001e0801e 0x306512b92815c0305adae57a972bc4a15b940aec2e001142b94815c04cadd2a003d3ecc69c00f4db2d27d9492ec648f602430071f8038ec01c6e00e33afca7d7c52eba28f5b1430069f8034ec01a7400d370069b0034ce0d25f0212b7b493b9c48c0189e00c4d0022580311c0188a004430061f8010ec0186e00433006178010ac0184e004230060f8030740083600c170060a80104c01cb158a440072e56291170478006382a8120ce07001ebd5a35aacdab003d4aa369d39b4dac92d56095aa949554249a55234e69069546d52235954ad4365597227b57939ab89aafa4c58e252a91213141e8010e6ad06a004314181697a0946603a10015a99aa0038d27e4693da440072a54c9221a288b794c4a4a02484a15d2489293c0031a1d40f2ab6b555356aa5a7550d369468b38b420072f54e96aa54ac00e52a9123528916a347d38a3d950ad432559a227ab393566c96d444a6a124a959214141e9780d4fd05a00429a80128010846503a0f815 14 16383 6 63 10 1023 21 2097151
def cc_27_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xee27607b01d41e80f403a01cc1de242b60830408203d11e02ec172113987883c01c08e006823010c306003001020608300006000 0x2e23449d8952e1128b7c4919e254b68482d8134b60492da2344d0552d914cb5c51001b4f006d2c01b47006d0c01a4700691acc245b9c8fee623bb8c8dede23300653c0194b00652801947006518019438384fe0513b7bc4ddd0133b744bedc12bb6c49ed612300613c0084b00611c008430060fc0083b0060dc008330060bc0182d0020ac018270060940082300607c0181d00206c0181700605400813006912972440068d2d3138b484d000a5c0069516a2340064d2d045e007176d435dad0d669a355b44d4401a5e00697401a4e00692ad0249b3092001a42006906b023eaa88ea962369fc8cacf15d61056574155b385440194a006519a312d63c4a5691255504840185d002164018550021440182d0020a4018250020840181d00605400a4e0069340181d006056b1244b14902c4130a60d72c3240b24572c8150b1c17000850b14502c404c9b04d2c3354b084a2c1124 13 8191 6 63 11 2047 22 4194303
def cc_27_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf217903c81e40ee15782b03580ac05602a05500a805402904d1e660b301980bc45c0ac0834c1800a085002800830208100080001 0x30013cbfc4c2fc23cbec8c001c5e007176f845500714801b56be0d5401b4e006d3401a5a00695ab423dc048e6fe2359dc8c40195a00655a1013dbf44e6fa13570c4c40185d006154008490021040183d0020e4018350020c40182d0060940181d00605400b5cbd84a2f5124bc84f2f1134be117801c5d006d7801b5d006d3af8349006d0801b41bdc976a7259a68956f425100692801a46bcc575ff1597c4556f01510065280194600617400859006154008510020e4008310060b401825006074018150068e001a40a048c2ed14cbb05000193c0068c156130006d7801b5d006d5ad0355b30d5001b52ac8d3aab34aa64d1a8034200695ad0255bb893aa724abac91a772420068f801a3d006568019566904f5901395b04d55513167c4b6ea129ba4495351210060f4008390060d4008310060b4008290060940082100607401815a98952e2230b94532e4140b80492e0234 13 8191 6 63 11 2047 22 4194303
def cc_27_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_24 (Nat.sub p 768)) (cc_27_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_27_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_27_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_27_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_27_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_27_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x2fa4737f93cbfc985f48d6fa2737da3cbed185f44d40169778349bc12edea4a2f524978251bc0aede24f2f126978151005a3dd293aec29976140ba5235d24a6e924a00a4bb591fdac8eee429972140b591bdbed12df25170234b7c925ac8ced625f6b12bb5893dae8d2d72996c124b5ca25ac48c014956735db489c5a44d2ce6a367249b38aed9c5440148f5b34ead927d6c92ec72b963950b1c2e56c91ec42816204cb05aa5824a2c12495b243ad8a7d6c52ebb4b95da50aec2e56c51eb84815c04cadd2a56c50c0148d56b5aab5ab55a96ab148956a56ab49cd5a4d6ad06a00a3fa81ad540d5aa069d5034da812d54c922a04ad50246a811f5404a6a024b500250051dd0716a9b2b94d950a6c2e50715a834b54bb48a5d2850695a8347d41a39a0ca75065368e68d4714aa38a351c0d68329941942a0ca0d0a92a8948142a46a151f50a51a8502b41940a0c268028de816892f35a979ab4fa9327d2812f3469ed264bcd16782513c1249792d4ec9225e4ad2f24e97926cbc8fa5e47b2f12a97894cd492a6a48d361349a8a34d40565e2512f12697892ccc8d260495302469811d4c08da602953001d978924bc094014672b94e969264b49025728d2b93e95c9b00252e3c47f1e23b948a64a45023c46f2792893c924788ce3c27f1e13b929264949023c26f22a449149e48c4d2452691e1338f097c784ae3c24f1ea348f4a647c4923d2891e123004a5468d76384711c2348d1a8c68976344a31a149004a3c24d3a1249f0924b8b4ae45a5422d0b9092478a8a0454132276a91392889c9242490e1229f0914b8852e442942210b9091478792043c1321d4a90914384897c34512122570bb5885da842449e132b90a04c84caa42448c0128d03b5a81dab40e96a074ad03a3981d1ac0e56a094890395681c1a8024fdf76b4fbb567dd2d3ee959f749cfba4d7dcad3fa911fd290fb9567dca33ee4f9f726cfb92e7dc0a8024edd38b4f925c7c9283e4171d38acf824c74d2d3dcd41d34ace9a4e74d26bd0929e848cf402574d263a6909d3482f0a4a785233c2499e104ae9a40779263bc901d32b4ec348761283b04f1d9480ec13074cab3ac501d327ce993974c268024ddd1268d335a73cae34cd59cd488d325a6992b392901c9298d324671ca634c915c4278e2134698ad384521a62acd314e698a6b4c4f9a627adba4a6dd2336e529b9268db9466dc12b4c4f1a626cd31356ad25364131ab48cd81346aca5356519ab26cd59226ac16b4c4d1a625cd413469896b4c05401266c935a649ab324d29a1280c93466492d33c921924acc924e6492532491992484c915a65ca23245599229cca134648a13240940125ebd35a5e9ab2f4d398d468bd3425e92d2f49597a494c42405e9232f48f97a47abd15a609223045217a2acbd14e5e8a52f45197a284bd1365e8972f405401256ac35a5d5ae2ead41750b8ac3565cc1a2b0d3958694b7a4c5bca62b0d1958684ac25a5a9242d4541584acb423c561252ca90165280ac246560ad2c2921612a0ac15657c9e2b05295c480ae140560a32b04b958252ac03d00493aac8d11b6b48db5654c9a236d39514688db4253d1a2369691b4aca613446d272948d11b484a413c46d1b28c4f11b46a9da4a509202841313b48ca00244ed1f2768c93b25c9d92d4ec16a368d1364689b14c4dc9226c5111b2b498a484c4a42644e1312488d95646ca72588d12d2489615446ca524e901272809413049c92236519242789212c46ca12364f91b27a8d92e47d1a2364b51d0588e23446c0a80248d124728b94c45ca02248d51227289a4c44d202244d40107e8424d4389421c491084828414d4289e2144d1082828403e0041b9dad38ed6948194c40ca01dad1900250801243b5a11da938ed4947e1243e5181f2530f928076a463d52a1ea4a0f524876a423b49e9da4e4ed26a769313b4949dc480ed24a0082f31d1f9d4090c747674034398a61cc500c746e6f34438d1a1bc950de25070234378921bc090c74666e03431c9f98e4ecd74986c24435d2018e4dcd42786a13431c999a4090c725e6392b31c939908d0cd24864154320a6194490c82886401431c918020b4ac69c5634a308a6184500ac68c5f9282fc92158d08ac49c5624a2e118170530b94605c1402b12316a4a0b5248562422b09e9584c4ac25a561292bc90158494ac2425602e004139540d08c47e4623b294a614a500a50984623728c98140d10a025050124231199184fc8c2764da4c26d201184dc982784c134230999184bc950284612b245a4122d00910784612723d1811c8d08c2464602e004128d29386949443a4c21d200d291884278421341a5210d28f86947434a361a5190d2538692943ca4c1e5200f449079260349461d4aa0ea4f075268349421a49f0d24e871240349361a91a0dc4906a2a83514c1ac920d4510692640081f19c1a0868fc434763114c18ca20c45004346e2f92817c920868cc4327e2e01410c9d8b4090584982c24010c9b8a091055268281541409e0a44d0502682801410c998864bc4d0282192b10c938888d04924822154110a608c490442882201410c918020742249c1124a0f92607c9002248c1d93c0ec9a0449082247c1123a0d9a406cd002246c11232088a70445282e498172400bd1805c4c02228c1593c0ac9a0445082227c1113a09c900444d82546012234088990440780102e0123f0091d83a5301d2800123706894034490024660c0340089f8044ec1349809a4004c260044dc11460072440389e01c4d00226606024008978044ac0769003b4001c1e00449c0546002234008918040780102a0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 770 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 608 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_19 : treeBlockF 608 640 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_20 : treeBlockF 640 672 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_21 : treeBlockF 672 704 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_22 : treeBlockF 704 736 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_23 : treeBlockF 736 768 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_24 : treeBlockF 768 770 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nj_27_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_18 (fun _ h1 h2 => treeBlockF_at nb_27_19 h1 h2)
theorem nj_27_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_19 (fun _ h1 h2 => treeBlockF_at nb_27_20 h1 h2)
theorem nj_27_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_20 (fun _ h1 h2 => treeBlockF_at nb_27_21 h1 h2)
theorem nj_27_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_21 (fun _ h1 h2 => treeBlockF_at nb_27_22 h1 h2)
theorem nj_27_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_22 (fun _ h1 h2 => treeBlockF_at nb_27_23 h1 h2)
theorem nj_27_24 : ∀ i, 0 ≤ i → i < 770 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_23 (fun _ h1 h2 => treeBlockF_at nb_27_24 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 770 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 770 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_24
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xc3c3c3c3c3c3c3c3
def s_28 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_28 : Nat := 0x103034303430343
def ep_28 : Nat := 0x240000000000240000000000002004000400040000000000000000000000000000000000100004000400040
theorem epk_28 : ep_28 = edgePack 0xc3c3c3c3c3c3c3c3 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_28 : KnownBin bds_28 := by intro b hb; simp [bds_28] at hb
theorem sub_28 : ∀ b ∈ bds_28, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_28] at hb
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_28] at hb
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40da02c83640b205902c81640b205512a81540aa05502889440a204f0a7813c09a14c066012c166c3301902c80620ae0c0da001 0x3a0c074a20cb48186802e4f058980a04c13088240b044120794c0e288181302c2204010082488a8fd111d9fa373a4666e4fcd09d9993731266604bcbc959512725246440fc7c1d8f0371c066360bc68158a827100461a07c280d8481707026060500c0a029240405804073c9a7f8b4be868fbed0f6127e8a4bd048f9c90f351fe623bc346f748cee4a7da14bb328f6050ebc9fd613bab26f484ce8c97cf12b9d24f3448e6427ca04b9308f2010e3c1fc603b8b06f080ce0c17bf02b7d04ef408de40fbc01d76036e6069c80bae0164602a0c05004098001f 13 8191 6 63 10 1023 19 524287
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b094909082808072696861606060606060444040404024202012101002 0x3e251e924f014760939071c034d80c6a05322619244b9a45ad02c0795830a4a65051270313014909c464d210590024 8 255 3 7 10 1023 17 131071
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02806b9a0681a060980601806018060180601805114050140489204812013840100401004010004 0xe2276e12b688db042d61f6a0eb486d9032c617600aaf84d7822ba0f02076d0596424a4265111280593c2498264b112d89d604aae235610aa87d503aa61b4e0ca685d282a92134808a383c101d86a64250208990040 10 1023 4 15 9 511 17 131071
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xddd1c9c1ab9a83807270705b4340404032303030303030303030141010100200 0x4a492085c81152002c7f0912414030500c1448491f02c7b0911c24750511c1677055d0145d491dc24750597415740511c1c5d0601410700b1bc24681319c44660b19424621318444 8 255 3 7 9 511 18 262143
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbedc6d361a5d06733194c85faf174b8596c15cac5369144a04f271349845e210c8441201 0xa257285546009280189f0517c14030500c145e09270189b0516c145a0516414030500c1458492603c970d2582c950915c14030500c1456492482c910915414030500c1454492382c8d0914c14520514414500513c14030500c144e492285c89152203c870d2182c8509134144c0512c14030500c14 9 511 3 7 9 511 18 262143
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8e431381a7d06733194c85faf174b8596c15cac5369144a04f271349845e210c8441201 0x4c052f40a13014c24b982952fc945f124bc05176090940a3881470028de0500c0a01814b82796e4d1b8125b018b5028da0500c0a018146c04964062c40a358140302806051a81257018ad028d2051a00a3381466028ca0500c0a01814aa2b952552a09e53934640494c062940a3181462028c20500c0a01814 9 511 3 7 10 1023 19 524287
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4506733898ca60b007cbc5e0e970af554a1492250279389a4d0612c960a21f088241001 0xde01438034db01438034dd148dc144da048d904437014d701435014d401435014d6128d5124d3028d202434014cf2403301432014cf35431014300142f0142e0142d0142c03cc80142c03cc5014cb458ca450c914cc7140c604cc40402a0142901428014c0014 9 511 3 7 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9d1c9c1b9b8b1a9a8a16f615958514948413907 0x45028880510c0a2101441099da051042675014f04b9de943b8ae76150eb0b9d2140fc0a1f0143d029ca050ec12710143b049ce8e3991a72138e3269c20e3801a1d014 8 255 3 7 10 1023 19 524287
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_7 (Nat.sub p 224)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x2d3c05a5f4a5ce94a1d2573b40a74950e90b9d4053a42800b47e0471c08d3940a70138e0269c4053801c7003401687bc05364a46c944db029b2123642200a4fd7029a44a348926a014d2051a4090052580a47cf6a80290c051f80a3bc48b18914310a664014c428188133140a620400146f76972ed2a60014bb25176492f40a5d828bb048028cc04a7da93cb52696a062d40a0094b0128f62062c40a009430127f5a062b40a0093b0126f4a57294aa5293ca52694a062940a009330125f3e5727caa4f8189f028024ac0493cd8189b0280248c0427ca83c950692a0b254120084b0108f220b24412008430107f1a0b234120083b0106f0a172142a4283c850690a0b21412008330105efe171fc2a3f82c7f048020ac0413bd82c7b0480208c040f8081d770480206dd00b3a014010340205d74273782c6f048ba12974232e8425d07cba0e9741b3284c65088ca0b194122e8325d05cc213184222e82a5d04cba089740f008164709cb20b164122384a4708c8e1091c1f2383a4706c9e1313c222782c4f0488e0c91c172584c4b0888e0a91c13238224703c020541d1f83a3b40298805010026200400746e764a0ec921d8283b0480e8cce01c1c0340727e6a060d40a0393b0726e649101c998392f0725656d20ada01583c2b0600e49c98a613144260304c0501c9191938232680e0fc801610024070760e0dc74a2038330705e0e0ac59a40b340162782c4c01c138884c11088220b04412038230e2981c5101c0f8584c0b0880e06c1c0b84124070260205008920102c030280407004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 243 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 243 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 243 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 243 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 243 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_7
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcccccccc33333333
def s_29 : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def g_29 : Nat := 0x4044413131313
def ep_29 : Nat := 0x440000000000004004000000000000404000202020200000000000000000004044410101010
theorem epk_29 : ep_29 = edgePack 0xcccccccc33333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_0
theorem sub_29 : ∀ b ∈ bds_29, 0xcccccccc33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa17d03e03f00f60fb03d03e80e837403a01c82e407107881b83dc06d07681b01d806b07581946ca06503185881bc231b40e0001 0x2112807c4901d034054500141300071601a4500649301824004c4c01704c054d0014230048090132440444f010134038090061300144c001b5802cd400a348024d00041200200f0062400148c00423400693801a420020780081d006d3c01b4b006d1c01b4300693c01a4e00692c01a4700690c01a4209c8fc2523b0888dc1e23300653c0194e00652c0194700650c019420704fc1b13b0584dc0f1330344bc0c12b01c49c0312300213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0201e002076f934f006d2c01b47bbcd0ee824fb5493801a4b00691ecd243ad490aac23fa7c8ee822379748ce5614f8ec5380194b00651e3314384450a0513f7d84edd11376944cd9112f5e44ad5812746848c0184f00212c0184700210d1103f0020ed070370020cced02f3380b40082b2c809c8b02500208c6b01f1300740081b0a005c0101500204c0001f 13 8191 6 63 11 2047 22 4194303
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c216004f827c03e01e82f40780b715b02d806813209900c805e1af01780b42580ab042cc1400a003081800c00210100080001 0x584c00f5880d41fb487cd0159205e8d00524014e0e8346e4c1ba3072931c24001501b1302e1309024684f19934014a07024014c17920100f16a40588c15a34010b00f5e03d480e5e039680e560394a5a4e9492a32468690a123e828e9ea36788c80d5e035680d5603549d94e74529a94664509893e604e97136544c8052e014b4043d010d5482e010b5481e01074101c0106404120104404284c091214c465010140 13 8191 6 63 10 1023 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x920460e2831408a044062010048004001f82f817a0bd01e80f0178038105da2c01408a005002800c206003000840400104002000 0x5f24cbc481704c2d0925a134b84896c4f2c89a58014aa02948482809a50124a44694453278a24e0140369e06d2c0da381b430349e069380d2581a47034860690b511fe923bcc46f8c8cc0ca78194e032960651c0ca181942c427f804eee89bd7133ac25f504ae9893cd1230109e0212c0423808430107e020ec041b808330105e020b40415808270104a0208c040b820160102a024900e2c49450904991c901b1224513c882680249004922d130 13 8191 6 63 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81e80e80e80e80e41d44d40d40cc2c81c80c80c02bc1bc0bc0b81ac31661401401401400c20c00c0042040040001000 0x14e1e8923e24c7b48001501e4983b93c76268014a00298391206e268dc491c11a3794c6d28803d7807a900e5e01cb40395807294524e894950c91a0d214123e81475008d9fd1900d5e01ab40355806a93f14e7d294f0519d4a13a13e73274e24d9b0990052e00a5a010f4021a8042a00852520980212810240084252058020ab414c67280ca4a1909230814 12 4095 6 63 10 1023 19 524287
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40500a8014009e0cd0a681340980cb06581281940441a2011008414105e8842d2000e087003801810c005821850c00408182003 0x27d264f2409b481384f2689a4b814902611e4c007ac4ab509469126d0238904903c904811e8c2391a0052e00a5a03138062100f4f01e9603d1c07a180e4f01c9c0392c072380e4301c85608febd1dd5237a34660353c06a700d4b01a8e0350c06a15113fa02773a4de6499cc12f962572249e34918044f008960111c02218043f00876010dc02198042f8c05c010b4020f8041d008360105c020a8041300a48c2052212643a407a268f2912149e4213400a48b005002922a81470240e48d0029227014 13 8191 6 63 10 1023 19 524287
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x882c306181042800be09f00f02780390dc02dc123311008024001e08f0070238010308004001820c005042800830400200004000 0xa40c2230c114cbf140ab04ca6014bd128bc12400a34b6234009340093c9701400a30b61209203c2b2340093c01b5e01b5a01b5601b52cd34ecc34ac8346c534201a5e01a5a01a5601a52c424ec324abe246bb24200a3e00a3d0195e01952ba13d731393d135b9131b812db7129b5125b4121b303e0083db302e0082d8c02c0082900822008210081d00815b1034a9240a823001c58ae450a7230ad14cac140ab04ca9340a8130a6014a7344a5128a412400818a1014 13 8191 6 63 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c04602205100880420a1010418204005f82fc07e03e05f00e841b68d006023001800c0040820010004101040800208100080001 0xde24cdd240db13cda134d8024d4120d2134d2124d4234d314cd1144d001401b4f01b4b01b4701b4301a4f01a4e01a4b01a4701a4301a42ec23fea23be7237e12330194f0194e0194b019470194301942e013fdf13bdc137d9133d712fd612bd5127cf1230084f0084b00847008430083f0083b0083700833008278c026008250081f0081d0081b00817008150081300a3401c58cb450ca14cc9140c234400a34c7128c612400a38b1034c0130c0230 13 8191 6 63 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x800c002000fc17e03f01d88ec07603909b84dc06c0b30d902c806010a9850028012089004801830a085002801010800010000000 0x6387e124006407da307d14c7c9407b9287b124006346c0243812077a3400534680140053c006307792000f5e00f5a00f5600f528334e82b4a813467fb4200e5e00e5a00e5600e527f24e7ea4a7c2467aa420063e0063d00d5e00d527a13d7993979135789312112d7812977125361210043a004395983600435460340043159826004250041d0041575824732307494c74140721247223473344729287192471024 13 8191 6 63 10 1023 20 1048575
def cc_29_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf017803b83c85a30d1028814409e14f027813c09a12d81680b405a02b09580ac0560290940229e14008084002000c10600282005 0x23e468009248e8164708d001268009246801e1380b2ae6bd55352a99a7544d0aa04bd4e252a612752890a4247b1e23aa411b5188d6784693715e00cad00655a602a52f14e958a549851a462852213e9089ec804ba3c25af103d5a01a9fc0b45404a6c01d0040cc6c054010231814c8b8a04509322648001c5a00e2b006d78036b401b5600da9002d380169a01a5e00d293348f632473162357a918806578032a44b13d8a89cc484d4ea2620185e00429002128010930804600420c200d80106a0082d004128020740102b0f1288709242c4f21426800a4c00e2f007168038ac01c5200dad006d580169c00b4d00d2f00694a2049afd24964122c34904032bc01952860a69f45248c28b09141840270021361007c00839004190020c40105a008250040e80205401468eb024820a640c501f8468fb3440051a4044a200248e2024 13 8191 6 63 11 2047 21 2097151
def cc_29_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2a1739c0701c06c56550940501314c121354d0304c02c483200802007110c40100220800200000 0x8e814a224ea1a42a0a3ea02329c14e9b1429713a939369f92e9f12d9e82d158253801d8e0159c9409da5000e4c9d15000d4c9c1249a134990149a124991249b2349a94c9994400418988149681496924972340041896014941309524094940939249293c9212c8fa3400534 10 1023 4 15 10 1023 20 1048575
def cc_29_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404202004f827813714b425412a0120c9004022000e086823401418a004042000c1060028214008084001820810400104002000 0xaf240ae9400053c8f92c0053c8f92c00630005309e9204902404014bb35e00f5a00f56bab52b9b4eb934ab7b46b7342b5a5eb5252b424ab2a46ad23e9023db115eb0952af94aae146ad93e9113dad92ead129a4122a31219e120ac83d004391e835004317902d5a8254001d17015a224cab2349d95c00d34a0a3caa134a923495134a224ca7a349d15c00d24a0a3ca6934a5a3494924a493ca393ca2a389c94ca124c94124 13 8191 6 63 10 1023 20 1048575
def cc_29_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c6062831018022080f827c03819714b024c326013009804421c18e007002c31408a0040420010006083001800618204100002 0xb8a4cb39348f9208fa340053c005244b8342a82cc835ec7b52c734ec6342c5a5ec5252c4a4ac3a46c323ec2a3dad2358f232c115e00d5a00d56c0952c014ebf94abf146be942be136ad135bd92e8f12d7983d5b8354082d180253981d00419bd01500411a2920bc348bbb44a2120b6b5c00e30b215ca193000d20a1120ba35c00f54a0920b8a4cb814cb3a34a0130af124b6a5000e48b61489b120b4a3c97120b3a40b3140b225000e48b19489b120b013c97120 13 8191 6 63 10 1023 20 1048575
def cc_29_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc4fc0f81f41f01ec1ec0e42e40e01e00d82c844a04024003c13c03423402c22812802021c1181180180084080041001 0xcfa5000e4ccc15c00d4092a389523cb814caf124cc15c00d44b8134ca134b012400634005286c03c07014d235ed1b52d134ad0346cf25e00e5a00e56cea52ce24ecda4acd246cca42bda3e90a3dcb95ecb152ca94ec9942c313ac2939ad93690931ad926be1257a03d5c0352102d00429c9025004214101d18815c215c00d44b8934c6a34b4934c1a5c00d2492124c4240a694ca4924a3934c225c00e40c195000d4c921389492c 12 4095 6 63 10 1023 20 1048575
def cc_29_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604a065012419204902481240900c021e86ec27603b01d80ec0740b905c80e405a62d01680ac24e205882800c20408200004000 0x544b393409014dd24edca42dc14edb9426d82ddb0254281d1a01594930ca12ca59209293cd412cd793494130d924ed8a42d814ed7142d413ad6936ca12ed6122d582d4d0254201d19815d4134005246d93c4d134005242c02ce7b5ee6b52e625ee5252dea4dd3a4ae3a46e2a45c9a3ea5232e195e00d5a00d56df952df14ede94dde13edd93dda93cbe93ada136d9935d513491932d492ed392d6c83d4c8354182d190253a81d00419d301500411cfb5c00e3492a34aa24cd0940 13 8191 6 63 10 1023 20 1048575
def cc_29_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x960cb025812818a2c5022031008414202004fc17621988c805c22e015089844811a28c0460024312008044001040800400200004 0xee0987708e3be6a001b48ef1247744f3b6261d924cec12675c90001499d5140004a627c931ba480009400b80a7cd178038b401c56f922974cd3b5269bf025ef71297b493bd849be824ccd924dbc917ce485e6241f012076857bac2a5d414edf0a6f504fba6273c7132e2898e1c4aab824dd204d0042491811401082dc02d4e812a180746a02bb214ce80a26e44f39c269b812cd80926bc49396489c415cdb89e6b84d00324928124e49207205335a249c614cd91266e4903882a00194ce109e7044d001031c0014 13 8191 6 63 11 2047 21 2097151
def cc_29_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09829809429219208e28834de4c04c04824044003c23c03823613603413403402482021a31a01a018118018000c000 0x1fe2a000d4c5c526254901242509293c59c9a001490a10683082c811af406d4a024bd00a52801273fe935d348ad3a426251d2be8d9fd2bc00d5a006ab3f8549fb28ce99457e89f2fe4e9f926c959327e09734e4b4df07a50035224168740947d03a004197dc0a801045f5490fa2447a91e3c68c1df2b800d307c5a43d4d01ef498f1a404a9263b2501eb49cf5242774a73b05089f05af48252200e87205571498ea94c6209c2ba4d15e248f2024795273c6909db29ceb9427549f3924c988254f112637416bc20948703a1c015 12 4095 5 31 10 1023 21 2097151
def cc_29_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806b0728d940c80e307085840c2060070017c1b232cb5486a4052029013849c04c0a60120490044104782001000800208082001 0x8789a444911c42b91093c87c9a0010621d028c195c8609042c4d2140290b124850924308d13a2b90b94c854a20010621302800f4f007a5803d1c01e8600e4f0072700392c01c8e00e43007214628fe30477162378a51980353c01a9d1414d89c9fc4c4ee2326f0e13386c97c344ae1924f091230062780112c0188e004430061f8010ec0186e00433006178030b40085600c270061280108c0183e00c1d0020d80305c0182a004138352841257001a8106b5c007aa2e0532094b800e440029c03a052106bc00f5a007ab41ed49f869cdeb4d8392f4189497347b05a398291ab328c6082bd03952800a53fe525d428cde9417509b3f64d59525ca612212c1e8010e60606a00431380169440948a03a1d8157f92e003491c8268e3144 13 8191 6 63 10 1023 21 2097151
def cc_29_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2071037850ad820c0060010007823b05c844e6260110888044022010047043801c00c084082000e086043000c30210100080001 0x11f14c8f4a2003d3c01e9d1434d0072780392c01c8e00e4394d1fc9c8ee4d46f26233006a780353801a9600d47006a180350a4927f2313b9149bc884ce4325f2112b8fc93c7848c0189e0044b0062380110c0187e00c3d0021d8030dc0186a00433006178010ac0184e004230060f8030740083600c170060a80104c00aa800d388e12646e90001a80e5930006940034c14f24000f5e007a900397a3a4bb1425c0072d00395801cab03a4e805253ac919ca484cb23e6291d2c28d94e46400d5e8e8aec72539fc2951b1466fca146a4f9812751a1364c0990034b801a5a00c3d0061a8030b40085200c25002108030740083200c1500208c64d7001ea9170148bca645a5022b25115124006a30015140185a00c257f8ae3b29322549912240888984404921e02910134 13 8191 6 63 10 1023 21 2097151
def cc_29_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82428a1010807c23d05d84e8129313049803c41e00e047003801618b00502241120051028010106083001020800400200100002 0x28d06512807c490e203ca04d7a7f3529c8d367034a9f0d1a7a3459e097801a5a00695a742529cc93a7224d9c48fa7023d8f057a291526304e5511316644b66f12a9b84a6691289a049a6712597c491231213fc0f4bb0353d40b4008299780940082118c0741e0159708e25b23477851001934006571631340064900195c00717a3a45d7ccd365a349964d160f34100697801a525d89365824995c9159d24100656801959006558019528e854628150006518019458204fa0213a7684d9cc13265c4b98b12a5884995012200613400849006114008410060b40182500607400819006054008119488e1df35c944922551389504d252138944d325012893c4920925c9204e16435c92c8e24a23491c5224823891c9319815c904d2240340 13 8191 6 63 11 2047 22 4194303
def cc_29_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42c1a4e90a06809124090240812007c5f0749c1701c0701c06c538448e3380e0344d0304c03000c 0x941249f9264fa502622493da4c9e5280039323e299159409dc944ec490008513a824003220018d263248af124298124da93a6c4853594e8aca12020b4bd04a3281d9a80acc64f124258952306349c2a44c26546894130999274c890a63475312368f8a74c25098d252f1121400169780966003a0f815 10 1023 4 15 10 1023 21 2097151
def cc_29_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805c02d05584ac0550680b3829814b06503280920c9024812019004021f04ec37603a05d00e807403a01718a841110608282005 0xa785229d144a6897001a309004f22d130a284c29a350006d2299248a444f289130a3c53288140002932871400029312934ca405029034ca48d3a40342a4453a8f1420900f68e035410074c1015a1c9317014c6848f16623459c4d28a238a2493a88242a1c8fa7d232a1853a2d1426844b5ac12540c0b4bf02519c076850150029002414c19c500ab024a7117801c5a00715a9b452a54d3a7134da6097a97252a5893a7324da588fa952399f08ca7a2318fc57a2c152a5053a9314da345317f1495bc5168c142a2c506841406804b565125a0c13400849320114008414080b4be025198074220159b44a266124994492803449e497001a349b04a264124 13 8191 6 63 11 2047 22 4194303
def cc_29_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a02241870a1c0870218186021417f194ad4f0d3c04f013424d013404c052822c78b002a08a412804a002608980240888221048401e0c01e 0x2bc2415d134ae00a574492b82495e2344ecae576532b928800418adc0a003d3c01e9600f47007a180393c01c9d6624db2d1fd948eec746f60233006a780353801a9600d47006a180350a0c27f0193b7b89bb9a4cebf25f5f12baf493d6c48c0189e0044b0062380110c0187e0043b0061b8010cc0185e00c2d0021580309c0184a004230060f8030740083600c170060a80104eb24b800e408c8a856497001c88b8a3c0031c162092b46bc00f5a007ab566d4aa369d3934dac52f56094aa949554249a59234e49069646d5223590caf4625497327b57939ab89aafa4c58e252a99213341e8010e6ad06a00431418169880946a03a13815a9dae0038d27e4693da44a9d280039317029894940490942bc49125278006343ac1e04c052ab6bd55352aa5a7550d369568b38342a992f00396801cad52a52a912352a916a347d3823d908af460549a227ab413566c96d444a6a124a959214141e9860d4fd05a00429a80128010846903a12815 14 16383 6 63 10 1023 21 2097151
def cc_29_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f707b81cc4e607207883c40e00c3b61030418204101e88f0174114988084001e08e047002c31210900480201100070408c001 0x15925cb689c2dad72dd4716e234b64a45b48e2d9498c215c007a7803d3acc69a00e4f0072580391c01c8772a3fb811ddbe8dede46600d4f006a700352c01a8e00d43006a15b64fed82776b937b5899c1c4be04256f812773c9180313c0089600c47002218030fc0187a0043b0061b8030d40086600c2f0021580309c0084600c1f0060e80106c0182e00c150020980195001c7000e40a01185a4532d128000d3c007182ac4c001ebd6a35db31ae003d6801eac00f55ac1a7554d2a9768d3fb420072f5a8976d349d52a4ab41234e890801c7c00e3d006af003549a327ac79395a89aaaa4c59d25b67929b3892a604840187a004390061a8010c40185a00429006128010840183a00c15007230019140183a00c15a9d2e520d32c64616494cb20a0588492c204962234b091a58cd12794b962928b0c920010a2c1048cfa5c 13 8191 6 63 10 1023 21 2097151
def cc_29_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03e01e82f405a82c83640b205902b855c0ae05702a84dde6e03701988c816012f044cc20110004102000c10600300006000 0xbf44f2fc13400717af845d006d6801b59006d5af8351006d1801b4500697801a52a70936ff249bf8916a5241006578019527cc536fb149be8515fc1410061740185500613400849006114008410020e4008310060b40182500607401815002d52f613cbd44c2f223cbc48c2f845d00716801c5600715401b5ebe0d7401b4e006d3401a5e00694ab323dbdc8e6f42359d08c40195e00654a0f13dbcc4e6f01356fc4c4008490021040183d0020e4018350020c40182d0060940181d006056992440068d2ee138bb44d001a5c5b08d00193400693001c5eb511769c34dbb0d26eb345accd0401a5a00696401a5600694ad4251b3094001a46006916b123eaac8ea98236a048c80195e0065497614dba8526e9145604505a412d6404a56b12555c4840184d002124018450021040182d0020a4018250020840181d006056e4238a68d72e3248b9c4e2e6134b904e2e334cb884a2e1124 13 8191 6 63 11 2047 22 4194303
def cc_29_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x882 0xc0528c0124 4 15 2 3 9 511 20 1048575
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_24 (Nat.sub p 768)) (cc_29_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_29_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_29_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_29_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_29_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_29_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_29_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_29_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_29_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_29_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_29_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_29_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_29_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_29_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_29_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_29_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_29_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x30025180124be924df4916fc2797e134be8a4df45140169f7835dbc11cdea4f2f526178235bc09cde28f2f146178135005a1dda4e2ed26974b49ba5a2dd2526e928a00a4fb989c5cc4d2d647f72138b85a65c24a2e12496b23bb591bdac8cedc4716e234b589fdb48e2d94996b13bb589bdac4cc0149d6725db39275a2532d128167246b3894d9c494014875b24dad91fd6c8eec829964140ad91bd82d12c125162234b04925848d2c10495b233ad897d6c4aeb624f5ba34adca6574492b72895c124adc0a56c48c0148556b5eab5a9564972ad4bd56a52ab49cd5a4d6ad06a00a3fa81af540d4aa069d5034da9d2854097aa04a550246a811f5404a6a024b500250051dd3a5229d28941c5ea0e29532d429949141a5ea0d295068fa834734194ea0ca6d1cd3a8e29d4834ca38a151c0d68329941942a0ca0d148e28549d42a42a151f50a53a8502b41940a0c268028de5e6bd40344979a94fa9327d2812f3469ed264bcd16794a12f25e9d4944ea492750492f252979274bc9365e47d2f23d978954bc4a66a49d352429a8a74d40565e2512f12697892cc093a65469302429811d4c08da602853001d978924bc094014672da3896d1a4aed265768b2ba4995d2280253e542712a1348f11fca44e24f6992792893c924788ee3c46f1e2339291c4948d23c27f2423891d264784ee3c26f1e1338f097c784ae40691203408f093c7a5323d2891e123004a74685763429d1ba4c8dd2046851a3427d1a136004a1c64d721247f0923b8b4a645c0522d281092378a894454492124670914d8489fc244ee24499122408489bc3a9121d279101348749a43c4d21d0290913384897c244ae1224f09a3484ca642c492132890a12484c0a42448c012850335e819a940c97a0d6b9032528191cc0c8d6094b90315e818a940c0d40127efbb5e7dda93ee979f74a4fba4e7dd26bfc541f72bcfb9527dca33ee4f9f726cfb92e7dc0a8024edf4490fa24474a2f3a5149f1690e925e7bd263a4949d249ce924d7a5273d2909e904ae924c749213a4905e149cf2024785213c2499e104ae924076da83b6921db278ee23876c983a4579d9498eba4c75d203a4549d5280e913e7489cba41340126ee8144699af39c4d1a66a4d325e72d2234c949c8480e414c6992338c531a648ae2150698af3804f1c0268e0014698a934c539a629ad313e6989eb6c939b6484db14e6d8a136c095a6278d31366989ab56939ab484d594e6bc9a356509ab26cd59226ac16b4c4d1a625cd413469896b4c05401266c935e649a9324d29a1280c934667d28324979924a4c924e6492532491992484cc15c648af3245499229cca134648a13240940125ebd35e5e9a92f4d398d468bd3425e92f2f49497a494c42405e9232f48f97a47ac1a5c60ca82f45797a2a4bd14e5e8a52f45197a284bd1365e8972f405401256bbb485dda22b2d79596a4ba35c565a72b2d2970498b814c565a32b2d096c4a0b61485652f2b294969478aca4a599202cc5015948cb1a5058ca42b2579592a4b013c564a52ba9015d280ac946564972b24a55907a0092746daf2ac8d11b6a4aa13446da72a48d11b6848da5e53d1a2369494d2688da4e52d1a236909492788da3651c9e2368d5454709ea4e4f5212849313d47c9ea324f49727a4b53d05a8da344e128270541392809c12446caf2628d1312989a1244c4a2264491310288d95246ca72588d12d2489601446ca524e901272809413049c92236519242789212c46ca12364f91b27a8d92e47d1a2364b51d0588e23446c0a80248d124728b94c45ca02248d51227289a4c44d202244d40107e8424d4389421c491084828414d4289e2144d1082828403e0041b9dcd38ee6948194c40ca01dcd1900250801243b9a11dc938ee4947e1243e5181f2530f9280772463d8941ec490ee4847713d3b89c9dc4d4ee262771293bc901dc4940105e67a3f3ac1219e8ece82987414033d1b9c4d10e225072234388921c4090cf4666793f33c9d9ba930dd480679373689e1b44d0cf2666c02433c9799e4accf24e68234340a61a4490d02886801433c918020b4b369c59b4a32628192530c928059b463189418c490b368459a4e2cd2517e8c0bf298602302fca0166918bc2505e1242cd211664f4b32625992d2cc9496c480b324a599212cc1700209cb10684623f2311d957140ab298559402ac261188dca868054130291a214c050a425052124231199184fca10284613b2792613c9008c26e4d13c26d201344d08c2664612f25c0a1184ac926a049348249a01240f08c24e47a4023d1811c8d08c2464602e004128d89386c49443a4c21d200d891884278421341b1210d88f86c474362361b1190d85386c2943ca4c1e5200f449079260361461d89e0ec4d06c2843613e1b09d0e44806c26c36a341b4a60dc4906d288361320040f89a8fc4d4763394c19ca009a8dc64250321241351989a4fc610282693b179260bc9004d26e2c2441609e0b44d0582682c0141349989a4bc550282692b1349389c8d04e29828124138a209c0504d2460081d0a527052928478a023a4c11d2005291844278221340a5210528f8294741f3500f9a407cd002946c14a320a4a7052528364981b2400dd1806c4c02928c1993c0cc9a0525082927c1493a0bc900524d82c480162300ad1a0524c82903c008170091f84c090024761194c08ca00048dc1f2501014007c920048cc1d0680113f0089d82f140174980ba4005c260044dc146800a2300412202409010278081340089981c0900225e0112b021a8010d20086800403c0089380a9000546002234008918040780102a0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 770 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 256 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_8 : treeBlockF 256 288 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_9 : treeBlockF 288 320 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_10 : treeBlockF 320 352 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_11 : treeBlockF 352 384 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_12 : treeBlockF 384 416 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_13 : treeBlockF 416 448 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_14 : treeBlockF 448 480 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_15 : treeBlockF 480 512 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_16 : treeBlockF 512 544 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_17 : treeBlockF 544 576 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_18 : treeBlockF 576 608 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_19 : treeBlockF 608 640 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_20 : treeBlockF 640 672 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_21 : treeBlockF 672 704 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_22 : treeBlockF 704 736 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_23 : treeBlockF 736 768 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_24 : treeBlockF 768 770 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nj_29_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_7 (fun _ h1 h2 => treeBlockF_at nb_29_8 h1 h2)
theorem nj_29_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_8 (fun _ h1 h2 => treeBlockF_at nb_29_9 h1 h2)
theorem nj_29_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_9 (fun _ h1 h2 => treeBlockF_at nb_29_10 h1 h2)
theorem nj_29_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_10 (fun _ h1 h2 => treeBlockF_at nb_29_11 h1 h2)
theorem nj_29_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_11 (fun _ h1 h2 => treeBlockF_at nb_29_12 h1 h2)
theorem nj_29_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_12 (fun _ h1 h2 => treeBlockF_at nb_29_13 h1 h2)
theorem nj_29_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_13 (fun _ h1 h2 => treeBlockF_at nb_29_14 h1 h2)
theorem nj_29_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_14 (fun _ h1 h2 => treeBlockF_at nb_29_15 h1 h2)
theorem nj_29_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_15 (fun _ h1 h2 => treeBlockF_at nb_29_16 h1 h2)
theorem nj_29_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_16 (fun _ h1 h2 => treeBlockF_at nb_29_17 h1 h2)
theorem nj_29_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_17 (fun _ h1 h2 => treeBlockF_at nb_29_18 h1 h2)
theorem nj_29_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_18 (fun _ h1 h2 => treeBlockF_at nb_29_19 h1 h2)
theorem nj_29_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_19 (fun _ h1 h2 => treeBlockF_at nb_29_20 h1 h2)
theorem nj_29_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_20 (fun _ h1 h2 => treeBlockF_at nb_29_21 h1 h2)
theorem nj_29_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_21 (fun _ h1 h2 => treeBlockF_at nb_29_22 h1 h2)
theorem nj_29_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_22 (fun _ h1 h2 => treeBlockF_at nb_29_23 h1 h2)
theorem nj_29_24 : ∀ i, 0 ≤ i → i < 770 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_23 (fun _ h1 h2 => treeBlockF_at nb_29_24 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 770 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 770 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_24
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff0
def s_30 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_30 : Nat := 0x110075003500750
def ep_30 : Nat := 0x240000000000640000004000000000000000000000000000000000001100200030002000110045000500450
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff0 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_1, s_1, 4, g_1)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_1
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x97025819602502844210083060427f09f817e01f807c09ec17b01c4a7005bc16e05b416d01ac26b01a816a01a416901a015a38aef01a8001 0x3c4a001a600e1200bda705ad082c494142460951f0308f42427a0493508c968424940187200c310801483e0841d0320d811018120320b01803802134006160030b013068040240181202a4a400a420a04e048210220e81006c00426010128030780183a020280061c0104900624805340006180105000625000520035270189080b47404a36002a500e5180527c00532010970014b4018520042100c0c801044b069e5634b299a3940d0c9d49e0064b2652380190c9647e0063b24d1b8018cc9029e4794b228a391250c8627e4293b2009b8fe4cc00a5e3f12b1e0948ee49c00a46371211b4278c8138610963004716c218881084307e2003b0c41d0600dc1a06c0b8330021782c0ac0f054070270081300108c0183e00c1e0060ed9ad3ec06974eb479c5a1cd093c00c972e24700321c928fc00c771923700319c5653e1b297091477a8a1bac4fdba276d01375f0998014bd5b2569f92700291a7013c018969804700621a460fc0187689037006198010bc0185600c27002119fc07c018367181a2c40b802058018260001f 14 16383 6 63 10 1023 21 2097151
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x80600801e2781d1741c1701a268191604bd284a028082200802008014c50140320c0300c02104401 0x1b014ac1a7809060493834d00cec04740513134fc94fc487d09dd842e81b4a0d7905a882ae0136e0975049981ec80eca0e2b4697124ad205453290813824980e440c1e250e120 10 1023 4 15 10 1023 17 131071
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4188310566a4538a704e094528221c4088100a003c2780f01e0382700d09a0321640c04880e118228412001 0x15d5cbe265e11004797434b816530d240394934940a2b0d26849402c98124607298334811a01a0809268793034900cca04640511834b494d9486c09d5c4dac1ebb0eaa86d5035a21a4f0b4905538269612c9092383d141d741a270d132689544011e420d20858d01c 11 2047 5 31 9 511 17 131071
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8258017e17c17c07825ce5825615605605225205014c24c02d02a12a02812802802612602412210ac0a0062022001000 0x18c0a938064d00c1801043a034ce930f234f4d03903cfa93be242f68ebca36cc53ad1427e4e8e936034b80d2d010b8042d03064a811de8f00c3c03493aa40e81339024388d00d24ec92b9a46e28fb8232ca53ac9427c4e8d936034b80d2d010f40435de0b8042d010740415ae143614cce4a33940034e3134eaed357a3dd68d4693dd44d74849d01040c39030c73019ca045583410093182cc4072c05c 12 4095 5 31 10 1023 18 262143
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xec6f371b8d564f1388b65a2b535984c228f4783a5d0e85f27130983e170b051281404c04 0x9f1489e1440d04c120409b034080249c05c9a05007024060242304498038970340502422134018149514c9414011048090442103400a48922447d12891044762306915c6201c01814751208e35c8d3508c25c00a50731208b05c7c2386815c018186201000a388823471120870347b2382014401818180107a12884458834508224c00a40791288104c702301f1441801c01814 9 511 3 7 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42d2029013849c04e025092809404a0248310586097b0a8454028094008864012000f047803810e387003801c00e0070008c001 0x1923092260948bf25122112f4a8005208b0b978142e89c00520b90710e0d2d41e5ba4c00c816c502d0944084c00859c297b812d6e256db4a5b293b61256a246d3484018f8071d69239d0470038d8031900e3100c619c57b24a96314ac328c034e8069b00d2e01a5b7c178062d5d856018a57013806255984601884010f8061d00c3600865640b80616d901e0183403064060c00c12018225e130ec20578242c0895c0e2b41a1502429268560d2ad2e00650aa2b952542a02e5385028068018e2951a52138a3269440e2841a00c14 13 8191 6 63 10 1023 19 524287
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0a9291a42729866098260891f3749d04711038cd1340c1300842008014c50140140401004001 0xdf35cde350dd25c00a50bd01400a38da234ba014d7458d6450d524c00a40c524401924b60140093c01828cf24ecd242c823ac4236bf04e018420183ab40360182a6f0260081ad101601948cf12801840cc134cc128cd238cb144ca13401818c8238c71340181801940c5130c412801848c0034 10 1023 4 15 11 2047 20 1048575
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xaadd502a81540aa05502a813c69e04f027813c092348063831c08e04606282fc67e03e05d08e026e0b5095941270800208004000 0x88a5e872528624a85a4600e3a00e368515e8495a84156821528194e8094a801467f9420053e00d3a00d360053200d2e00d2d00c2a00c295902600c215901600c15720147da5c006507d15c7c9507c05c00c50006387b2347a9387a13400c38798342c0142e01415814040147714c769440053c761343102431814030140053c749340c0240c814731301d0141301473244208143792900d212c04e310420c03a1d03600c2a00c2600c1e00c1d7eb4f7e34b7bb477934300e4f0064b00e470064300e3f0063b00e37006337894f7814b77947759437513f7413b73937729330052f00d2b00d270052300c4f00c4b00c4700c4300c3f00c3b00c3700c330042f00c2b00c270042300c177201600c15006487124400d2460814 13 8191 6 63 10 1023 20 1048575
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9204902481105860c206004f827813c01d04e023101704b0254122210046863011800b045022801400a0028a101080010c080001 0x11f25c005284785723a2a11c05c8a81a00293003034b701600c1820405003030b60148a9a80024c0014980094090a2f48116a368ad1a45200da7006d363249c01a4d8c1260029240348a01a42005208029000347a01a358b8a6c04525a828b1614100c2d45015a2609c0184d8981f0060e4030640183100c1500609803034b30162c00a0ac05010029101448789a006490c4048060148689a006490300483a0146080a0065420e299061440049e4144d17a028019380049e4084d174028b6014 13 8191 6 63 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0ec1ea1e62e22de2a3ea20a20a209c39829238e25ba5a05a05a05a05435405405404a54434023c205c040002000000 0x470170016b80181a6100b00606182028018584880a007178038bb2134d9f1a4cf4d164e68201a4d00d25002924014913c24600d22cec91001482e114d9d0a4ce4516082820185a00c2ccc4158030a33104600c22c900f8030640182a00c130060697c02d361389a89a4540d0030808b0145e0120060617a02800b5c0049c007178038bb3735d971acc6cd56686a201a5d0052c806954014a33315d848acb70556642a33105e00c2ecc4138030920184200c208060ea2806c0082e004110060697602d2d15c960a8470170014712a2349489c4a04d22a068b902400c0c2e805003090870148e1220025225e6bd2e35a959ab49cd480369c01b4d00d268069140347a00a3900d1a8028c5b227b261399289abfc4c6480bc0185200c250061262608c018418981b0060d40105c0082200c0d2e00580149122244 12 4095 5 31 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0070034111638a0420e100fc37e03d09e80ec27603a05d00d456a0320d882bc25c0ab0d502a80540270d3809424a02309084021 0xb08a757c50abc2755d136688148020840303400816bd92f5e094aec495752460051f0028f68046a00a32ba0af5c856ade2ad6b152b50a75a052ace28d631420049b5004d40125c0092d00c1c8020c40305a0182a0b0130060941e0480181d00c0d006064030316201600c0ad700500302201848ad0220340500124801828ac0125308d0180294a2340580a028052a48b151450a8026006100120280092400c14538090100294c2500380a01805294471421440280a0029228e2880092ca300a0024b28802800a40a109e0024f0080495935eab9ad558d5aaa6a55434ea99a553cd1a9a68400a5aa592b524938014854023e0051ed2057a8a2a54314aa08a30024f80127a0092ea0094802488012420183d00c1c8060d4030620181d00c0d0380580302a02014 13 8191 6 63 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408484dc4a14624603c53c03633413213202e22e02c12822802612601a61811801040e10e00e00e0064022020020001 0xc214ec1142c093ac0136bf829bf02100c1a00c16cf25ece252c624dc4a4acd246cc245cb95eca95ac9956c7152c694ec614d0053eb193ac593600532c512ec492d7282a0b8267f81dc401a00c1900c18c3816c2815be81400c11b0814b8944b0014b8254bd14400524af824bc81400524af024bb814ae8140a01400c18b9814b893400550b814009814b714cb6944a61340902400c18b601400538a51340882400c18b481408014b315cb295400c18b20140052400c1cb0034 12 4095 5 31 10 1023 20 1048575
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfaf1dbd8cac8bab8b8aaa8a1a0a0a0a0767069684532291a180a080801000000 0xcf944c2014c1814cea44ca124c1014cd94cc0014cc94c7302800c18cb014ca150c914c0053cc8934c812c00c18c7814005440053ca51340c02400c185d01400524c08145b014c082c00c1cc313800530c1934 8 255 3 7 10 1023 20 1048575
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0eb135819c4852c1060810408204101e0aec1760341d982c81620ae0d682ac252129014809c24e02605282901421a100042000 0x300a0604937e079be03400c0e5dc4aa8824c0181a00c0b75096ba64add224ee8926e88917124857623aa191b74057b9a2b5cc156e48a972051b4428a0093ee389e8024f2d0275c6136e289af0c4d001265c212ec4896c300b5d005440026630128c40920203bc001a00c0c8060637a02dbc015dd80a0060445e029b725c005286d85736a0b8018501700a6bcd1001471b3234d309a0060e3640682d0141600a0ac05054029af350d712e0a005048029421241180a002d0042029a914cd400a698d400149827014004a668c4d04a049b945edc22d6d115b628a5b035ad69ab688d3b1469bac24d00524d3c91401483ab23dd511ae9c56b4a2ada414ec68a6e904fb442739a132cc098dd44aa8224da104d00c24b50114030830b01d7380d0c00598602a1a014 13 8191 6 63 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c19c09c09829619609229205bc5a05625415214e24a24a04a04054003e13e03263012842611c51c00e70a2081004000 0x2d13b809801840db12276451352269e945af322b794d7bc86b5e2356ef9a9708d3b1869bde24dee922d508f401473db23500518f6857bb02a5d214ae88a4e9051b18283a4136e409ab640f403073d703500c18ba80688602d90124ea80a67c5733626999144e209a6405207a0280093ce789a6504b003031ce0141e00a6bc51001279cb1341d812006063940283a014a509a0e409003031bf0141c00a68c5100127837024e080c6f80538827ba31358680eba40688402cc70151a80a0060616c0280601400c9e7044d030048ba014 12 4095 5 31 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80db06a8d4059c14d06681301921c9024031c182341020030007e0b919c80d441948b045802c012108044002000a18500280005 0x268141300a3fc531fd2880053c12c123e6061ee0288781d3b00d0ba058ca02a248140060c182051f8028fc0347e4a2001491f7048158140200a3ea531f428800d3c7cc9a0c4090bd028158140200a0c4491f1098f80447bc1e3dc0d001838bc92a518930030680182d0625d7d92d42095a0e4aaec24e671212f08e94546d0695e830aec1653a0a29b0494c724a541051a0728b01944638a10014fa0027a0053c5ac9d3fe4d9fc26afd934002993f44b9f625a8702d3ac150b6098c904a220244100ebe40680183200c187b40b3d8055eb02800c11649a23d0971e72a0c93486d8ae3c6170018a0006387851a34c4d001870f0034 13 8191 6 63 10 1023 21 2097151
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00e00d0899c9809809239208e28c18a18a05b85a05625605415214e24e04263e236428728028026110b1000e1026001 0x87c539f71427544e9a81368780a61d021006068018168a897a2925d850955f6252750929a72468a055a1415589c539cd14a898519951420024f97213a8944d8009328904b9f612d3c00a8610264240762301a0060640181888805a20015870050018116984d0018388640d00184885c11000b5c0025721445e7e91761a35d790d65b4355860d461625d002965562550029461515e8345761514e85052610142838505d313a6944da1305d006164dc055006144ef01a18005a1115c8184d20f15c1600500095415c091af1448084f1fe134158091f50187c4050ee01a17c059941407644f19d1301540519214c8044f1fd1347e44b0540247d0061f0014814051f914a818519d913e8104c97a12a51c4991001d3b40685e01632c054510141400520214c8045114c13413c090018187bc0504e014 12 4095 5 31 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc066031878c0c215f0ae85740b41d906c815c26b13501a02d005c32d0568041d1c10d046803011800c0028e1010410200004000 0x28e23e1348f40d23b3500060c000a4c0061009504c0061000094400606237014006d309503d8d00d64745e91916a4145690114a3f35e8f0d4800b4e002d3400a5a8e895a3924e0029363923e0028e400a320028c63814d5a05254f1458d8505dd13d6a84d63504e0061363304c00612401845006108018410061000183d0060d40181a24c0586c0148c097000a506d85722f05c0061406b0141a80522445e831175b934d8c4d262e34577cd055924d0029262d2450029062a15a8a456615156830546151468a0515da13e6784c97b12a520498e104d0061262c0450061051101d3c40686d016338054640148445121f01483c55190138648531af1440024f14c134188090018182f4050c10147dc0b00181c8844e000930 13 8191 6 63 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc805e1a1390808404201f86fc07e03f01f80fc07233901c80e40682b209900b455808a885002020e087003801c00e00214082001 0x9805325f1445304d09a0240060625e01400317800c5d99cd7656359904d566335198897800a5d98893800a4900290800a410028ea3a236984575721595585565d1510024b54b12500617401859006154018510060a40082100606899016002d125a1349640d000b509149725515c9505425305c0061423b2349444e2501340060e24f034914910018480025314a134260090018189300509701496d17a5845295cd7a5635a948d5a4e352002d3800b4d93497800a5200292800a498e491800a418e48d800a35778535ab1455504f64b1399284d5631310024b549125006134018450060f4018390060d4018310060a4008210060689601600612248044002d124525c91057243150908170018508ec8d000b48 13 8191 6 63 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe35f02f817c0b42da02d01680b405516a81540a222d91680b015802a094049c14e025084b824012009004801050410104080001 0x28334aa04d1a5a13d8f84d68002a9fc09801a389f48d27c1389ec4d1150340068f2791289e0492770289d80925913d8f44d67302d28c0969645da5116a9a456a611569735ea58d769534ea50d365824d8f09164e23da4c8e800a390028e292236a448d6902340028c5df13da344ea8b139a204e285136a104d67e1346384c52703d9e80e8018390060e2750369d00d6720340060c4f201a28005a4525c0060626e0140061209e044006d326a03d2780d400c5e0031764734d9c0d266f345938d0400a5a00296662256002946622460029164d23e0028c95914d9b45266c1455ac5040184d006128018490061226b046006116690440061040181a27405a3b2349984e2651340060e264034002d70018382700509b014 13 8191 6 63 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2aa91500a414c1a601282940480a4011047453029800b045802c011148803441a00d005842c016005180880400200004000000 0x2a125c006942a015ca7c5411c05caf917a9545dafcd7a9735dafcd3abe349a68d0a98341af497abc25dae897000a59904956b925200294400a50ad857ab515dac8571cd1596d0556af152ab4546aa1507984f5ad135a9417aa405da881700185946c1569e052006144018503dc068a6016a084929c35ca6c97281134a64d7000b54002d12831348ec8d28f138a1c4d0018389e40d000a3ca384a2861249f40a2780243d8068a5016a3c8e28e2346984d27c0389dc0d0f502828809001818a300528a01aa2405a8324c6408f287128a184927b0289d80900183828c0d0f40182840528214c 13 8191 6 63 11 2047 22 4194303
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xccdbad1689f456211076b3190c85d2e1709548198c0591e0e070381c0542010010000000 0x2d7000c5caec972b815cac4542a905ca84142bb23ea6c8c9e812d6b8494fb01a2ac05a4525cadc572b0150aa017001850651172b815cadc542a705ca80140aa05c006140fa0182a0052b404eacc10ab125cac0941b615ca981729f05079c931af1443e40a0a7024006062ae0148140d1e713d8104d6ac01aaac05801c5caa4572a8150a9c172a60502a8136a3045 9 511 3 7 11 2047 22 4194303
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09c09829809806986616415864c64c04824614603a6381380342058002 0x6062d1014b2517a9645db30d6acb359afcd5a96351afcd1aca34591c93400a49b4891400a4196c8f63f2356e4536d0149b3c515c914148413401849b38114018413f4068b0016a70d129935491497000a506d857194150470170018500028e23b2346404e1a61340060e115034b200f0018302bc0519214c0024f2c61342b809001818b14050ad014b088f000a30b3117acb45daf915694452b28d5abe355b24d3a9434d9588f400a39b1c8d400a317a4535b01457904f6c4139b0c4d5951314b80f401839b040d4018313f0068ac016002d72bb25c 12 4095 5 31 11 2047 22 4194303
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_22 (Nat.sub p 704)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x59c916d102967149b38a2d9c1140169f60c5eb062ed82d5ac169d6403cb051ad8a4d2c502960939b049ad848f2c106a00b4ba79a753cd269e4bd4f25daed1f53c9729e4a55b95cadca853c57a9e2bb5984eacc2153c572b04b958250a78a955c0529e2a35581aaac0b53c542a62b953150a982e54c1429e0bd4f05da8c22d3c1729f4b94f95ca7ca853c1480168f4db5ca6d2e4e515a996b9394559c9af4e4d767269d3934d9c91d4e48da7246b39234a391c51c8d272275460149c89cd1206a8902d39138a189450c4927226d391359fda55045327f68d3f82a9fc134e44d27b4693d9389ec9a4e40ea762513b1249d8144ec0927206d390359cc16ce40d00168734b499a5a2cdc05269293349459a4234d40f66908800a4f975aecc84e26426932034975a8cba93a5d2bb2f14c978a24bc0525d2a200a4792a2f4b24d25906925452929af494d6a532b92995094c2e494d5a4f2712793493c1a494d4a4a4bd260149289cc944d40147f240448ce2f46716a424b92115c908a8484172338ad19c528cdaf47a4d23d06919b528eda846695a3347d1994d8dc0a4665063309d1a0358cc260028de2c69317a5c8bc2e458d162c48b16045004a7c3897a1c4bb0e156870a743851a1c26d0e12e8700d43805a212710e015874a743a0a61d0430e014004a5c26d761906909b5185c224269761329d0994984c2e80251e112b8f5a5683cae3d6955eb2bcf595d7aca73d6535eb298f59467aca2c0851a05029021327aca240253201288f593d7ac9b3fa531fd288f59357ac9a3d64b9f7288fc0347dc123d64b5f3298f99447cc9a3d6069ee098f70447b81e3dc0d1eb02cf58157ac0a00250dd78b4f3a5c79ca83af159d76bcebb5a78c2e3aed59e0468f003475da93ae935d748aee04c75d1abae579d9288eb95275c1a8024fdd5028dda5a6ed2b376939bb49add95e7389a39c051bb2b4dd9567289a394051bb2a4dd9466ec9eb764d9bb26ae213d6ec9a3764b9c1268dd81a6f81e37c0d1bb02cdd8156ec0a0024eda18bcd0c5a6d52e36a571b50b8d0c566c91a3640d1a18a4d0b5a6b9a835c971a16acd0a4d6851eb428d5a8298d4014684ad34cd41a12acd093e68c9a3424e5a109a0093767ca22fa9799d488bea5266ca62fa91999298bea455f4af32c0517d2b4ca1505f4ab31e5318f268c792c63c0a2fa5497d29cbe94d5f49b2fa4b97d25abe81a5f40b30c4e17d02abf14e60c9a2fc5097e274bf1365f814afc0857d028009335712f2f251179028ae2525dc0a2b89295c48cae15e5cc0a2b856971268b8140570ab2d85316c288b6014570a92b853969028ae14a570a32c8571642a8b2014570a12b80595d29cb0034574a12ba4e95d26cae01400495ab4111406bcac024501ad280d59406a4a034e501a52a1161508a0a804c501a329c09140684a62505012b2948e14049ca015e518a228c051402a4a2014500a52844f14028ca012900493a72d253968a9ca464e5222725253928a0084f4c5aea6a4e13526898b514c4aea625453109c00847491af248d692c2b896150491ab2508d12827094134491a92484e52426a9205e0041fa44911138bc89c5a4712e2385711c2a08e05c44e2b2271491349c89a4c44ca6a26505156a08985644c1f0020dcff4bc8794443c9a1fe9490d2687fa4a3fd231fe578ff2b47f956414a620a511052687f9523fca72044d0ff2947f9463fca100207ce469e7234b3e12e1f0570f82a07c05c391a39e68d0f3270799343cc1a1c8d0ce429e7214b390a39d8530ec28876134390a19c84fce92687213b3909b9cc910e4266720160040d1c4910b24bc5925a375ae1bad40dd4b8592562c9291b48d0b249c5924a3562c1ab140d5498592462c9211648e4d102c5923833c94164578ca47066128328a21944d0b22a463a3831c9a164528c4260621282c8a317e910bf290600342fc94164178bc2a05e0502c82b1724e0b90705904e2d126168500b50785a1282c8231640780102e0134f2bc1215a0e0ad0680134b29d2e14e570a72a05385c29c28004d1ca1468509382849a1420e0a106801343278a413c5100249e4d05c26c1a1341400248e4b83825c1a0048fc942984a1400091b922910910880114f008a5916d708b6a045a5c22c2e00451c0228643a3421c1a0044fc0227640c58206281029308109801137008998044ac7949c3ca421e51d0f4d007946c01129008938de928744803a04c1bd230e40906f47c37a321bc170044840209e3614c1951a8ca4d4650923284119ca00ca064650220104e188160c40700209601047170260b81105c0682e02c0082188a4a4452422284e1142688a0f44506c228351480c8a404445068280341141688a0984c078260341141289404445048240281140f08c0d04503a010420081f8820d0410580103b0c8948644843209c1e0240c8210640d83205a190260c81286c044320481a0280c80f064074020740103706da705c4901b6840da4a0a520052530290800da460981204c0701b47c0d93d06c968440c01b24a0d82906c1083c4a01b0320e12006c088040d8180580c01c008198040ac102520804e04c1a02010810074080360081500409c0349c01a4200d1d014d000346c0414000ca300c4a00327c0192e00c0c8040980102c0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 723 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 723 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 723 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 723 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 723 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := nj_30_22
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f00f0f0f0f
def s_31 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_31 : Nat := 0x1010105003070707
def ep_31 : Nat := 0x40000004000000004000040000000000000000000010101000030202021010105000040404
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f00f0f0f0f g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_31 : KnownBin bds_31 := by intro b hb; simp [bds_31] at hb
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_31] at hb
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_31] at hb
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d03507a02d006803401a00ce0e703381981cc06507281940ca0650320360cb005802b05580ac0540aa01500a60b1880e0001 0xf13000f25803a4800281e00302c0176800280500480a00692001a49c0329080611d00b23601529c0265080449d00813600f25c01c4880180e80601500a0780120b00181a0018240030280c2d7817da902eb4a05b68c0b49781612902b24a05548c0a68f81491900292d0022540a04981349282585e0470b40841580f42901c84e0360940661180b42101603e02b07a0420f007c1d00e03601b06a0160d00201900382e00505a0080780080ece334f9af69731ad1e58da1cac24f92a49d22892e40523c752438ae48511e8fe1bd1dc1da3a81946efaa8d9e8d19bca14f74a29ce5652dc38a3b7794366d284c8a4fd8849dae613a5a226ea264d934c99a5e12f4a12568ec49d0bc91a0a04f3cd0966c211ccdc2197403f2bf0765260dc814198f102f1bb0562d409c4441187401f0bb0360c605c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf86d361b0d85d2e170a9542a1148844221108831580b1582c160a15028140a0488602001 0x2084c80111f83c7c0d1e238768d1d1386a4d1c03c6e0d142482c911a944684e1905c62151803c5e0d1702c400d1192446491524e52909423a4e8d9314e4a509213a444d90034 9 511 4 15 10 1023 18 262143
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa04ca612289425cad95aa89409241200f2713816cb03c1c0e07023100804020020000000 0x500f2f034b8130b0444c0b0a82428092c92498171283c260d2182424092b92468111203c220d1d024440b080241e0d2a0243a0d0f024a20b068249e8c060349c0b0d24c52902615088532503c920d2402c8c9722a50885721950 9 511 3 7 10 1023 18 262143
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1fc0f81e45e40e01e00d82d80d80d02d00d00d00cc1cc0c81b45b40b40ac2ac0ac0a42a01a00982122100082080002 0x7d070fa48204a8401487f250fc481f0243d24c79470f08c1d91c3aa306f060de481cca03913871250e0481b820362306b258d24c1a0900182c65460060b2e5af5bb52b569566d1ac12f56a5aa74ad4a94a85275024a9b48d2e90a591f4aa3a934731c8e2311b45a3289463048c1ecaf3b95274294da519a89d339366425c084b598170382d6603cc80654009268111a098c4110a41e30034 12 4095 6 63 10 1023 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2709c2348c2308c1f4785e0781d1705c0701c052140488f33c0d2340d0304c0300c00300000000 0x9f4589e4509d24c9c2409a13c991349812c731249423c9413c7a1407f24e792427623a712369214e911429013a8f1368a23c8d13c6c23868234691246523c8a13c871347e24e782427523a702368814e861428513a841366c12d83125650294f021 10 1023 4 15 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8017c27823de3c03823803423403023002c22c02c02822802802042002002002002001651600e40e00e00e0083004000 0x348248a471288c0281e10034e76bdccd4b95a572346e34bdc494b852570246df47dbc8cb74976e12d6424a0448b642f6b05ad20ada214b38276684acb08d8c10b141f6003abf06d7c0caf41332025bc03c04076e92448a40b84710c8c2d91c42a309049168902c92458a44af2795c4d2989640124ac6b956d42a92e54a50a82b902972449c43130a6241488e28d1a5113472489204e214984c120 12 4095 5 31 10 1023 19 524287
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2e9e1e0e0cbc8c8b3b0b0b08d8888886c68685a585858583530292821200b01 0xc4070d6091440a27024db4a1b457298a06c03cd706900093552e6a250d34815057298a868238cf469304e2889a4c148cc26994173242a6403cc7068e60930c2661920c446184173042a4693c 8 255 3 7 10 1023 19 524287
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1b93706e0dc1b8322e40c81902f1de0bc160eb0d41a8148690520a0328c7f0e0144280500620c018011001 0x7fa5c7f2502215c241507da447d2387ca34171381a9347b2341a9447a9387993c791341d12c049280f12c759347592476a347614c751448835e87b528734a86b468625e85a528524a84a468423a83a368295e8015a7e9567e1527c14e7b94a7a146789427813e7793a77136749325e12e0292d6e82a6e0293302602821330165e8156d85c698546d05c540445104c6603446824 11 2047 5 31 10 1023 20 1048575
def cc_31_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x820c10208104082041020030008003f05998cc064090888004002000e087003021410a004821c20e005082801400a0050000a000 0x8f8248cb40069209124e902428f23a8ea368e14e8d9428d13a8c1368b929419218b02d8a82501814b4b5eb3b52b2b4ab2346b125eb0252af24aae246ad239aca319913d8913aab936aa135a905ea705aa4856a2052a004e9e84a9d0469a0429983e9903d9882e9802d9302c5f02a92026918258a024040228981e8901d7d93c7b1348325c241247aa4417124049242a13c76920831502214c8214c819448113c809342192c 13 8191 6 63 10 1023 20 1048575
def cc_31_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf070b81c0c26030180c06026b3089442030080401e2f0783c1e0e1341806612080400200 0x9f82c9f0249e2449da38949488c1449c85c9c0549b83c9b02c9a824018348b02434824941249412497a4e9724296a3a962369594e951429493a939364a2308b938929308b03c0482c90824 9 511 4 15 10 1023 20 1048575
def cc_31_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2f0e2e0d2c2c0b9b1b09b987c78787863606060604440404040242020200400 0x9482caf824ae84c8c0448b834ad824928344a024ac03c06824ab230aa83c8a824a9a50a6a4c8e14c95140a883ca802ca7824a6a5ca6250a595ca5150a404ca3844a302ca2824a1a389e234a1138a0934 8 255 3 7 10 1023 20 1048575
def cc_31_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804b065812c09604a06501280920c902480f4c7a03d01d84ec07213805c00d82291120888230516086142041000410200004000 0xbf038bd030bb934bea4ebe242bda3abca36bc14ebb142ba93aba136b892d07125b6029ab021b923cb893010230b79200193cb62300183cdc35edab5ad7b56d6b52d4b4ed434ad1b46cfb42cda5ecd252cca4acaa46b5a3e89a3dc995ec8952c794ac6946c613ec593dc093c7793946135c0132bf931b9930b812db7125b683e9983db682eb5829ab822aa0219782c9102490814b4134a985ca60349702c900248f814b31349d844a18349682c8f0249602c8e8248e04cb18449502cb0824 13 8191 6 63 10 1023 20 1048575
def cc_31_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02809c625809e2781e074585601625814250122481023c4f03c0e1380e0380d1340d0340580c803 0xbf120cf250cea48c512cbe920ce048c493cbe130c413cbd930bd120cc240cba38c392cbc920cb040ca248c2240c913cbb130c813cba930c1a48c72400f13cc324cc3140c524ec4a42c423ac3a36c294ec2142c193ac1136b623c4693cb8a3cb7a3410134 10 1023 4 15 10 1023 20 1048575
def cc_31_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f07c13de780f01c1380700c1180300600c01802654c0790f01e03c060c821002004008008410020040004 0x2288e01205869024f09af780d4bbe695de346ee92f77094bb6495da246ec91cf608c7ae27dd613db589ac484cba60bdd005ae602b72c14b9009dc704ae282370010b7e06d6b035df0173000ab7a04c1f022de00f44807774291b9144d711e6748d36e251b6124da1ae6ccd43644b9b115cd80a8678d735c4618412cbb0906b08d356271aa134cb9a26888c30625975120d3a2c6991434a299a4140d111e6608d342251a0124 11 2047 5 31 11 2047 21 2097151
def cc_31_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xfaf8eae8e8e1d2c9c1c0c0aba8a8939090906d6868684c48483a383838381502 0xd604ce3034ea05ce68544502462038b9024ac024aa834eaa5cd7240ea150ce834e902ce8824d925cd7250e795ce7150e6940d1238d6234e5138e4934d1248e3234e205ce1854cc034e102ce08244693c0f130 8 255 3 7 10 1023 20 1048575
def cc_31_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a0740d4ba8350624c4188310585b0160291d20a4130e604c0981302604828c308a00c000bc00800000 0x1fe498fea445311e3f84a1fb248a6a5c545283f2571f82a09ba384f11a3d2511f5270fa1344f1223e28e1e8268a1a3c7bc943dc491e9278f41340291a2b68f0ed2400513c811af406d4a0269500b467fd2f3f4969f74acfb2527cd273e4929f048cf6a426f11f2648f5ec2bcf59527a8a53ce519e627af293525896bc84a5e324a7492175c1d3ac0e56d06c990315b41337e095d50b8d9044 11 2047 5 31 10 1023 21 2097151
def cc_31_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04916481240920490248124082441020810408204101e0af007803c01e00f007803421a00d0064106b03001020410200100002 0x8841722005487c0f21e0341cc0921c24e86c90a1a23a8648da1814e85c5089813a0d44da1405c84c1521203c8440d02e02c83c93a0e2428348ea0c23682c53a0a1422604e83513681c15003014a4917a91452a3cd7a8d352a2cd2a89346a1c97a85252a0c92a802469f057a7b1528e45360614a9dc51a751459c017a6f05d9981726005a95015a530559081523b0528e813a3904d8e00fa3503d8b80f1c003a8b40da2a03588c0d1340328880ba1d02d8580b0c602a85409a100258240902d02282007a0601d800d71512347c4d11372348009414d24c 13 8191 6 63 11 2047 22 4194303
def cc_31_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x94250941f66d1a1681a068155541505415054150360d0340d0214802008020080200080000000000 0x12085c9001e47e0d23e0591e8248f00e2868e1ac4681d1382889a006112370b91b0546601a43e0b2120491a24e8cd213448e93c46d1914e8c4a14604ea2f26d1605c8ac2a26e0f21e059088248a527450909a24749e23689ca744c50a2527512136 10 1023 4 15 10 1023 21 2097151
def cc_31_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2709c2709c2709c2709c2706b54650140501405012248120481204090040100400e20380000000 0x4bed42526992f25c975284b89325b4812d15c964a84b0532572812b05091c264aa102410b91b03c8ac1a4400b2130490381c9249248a0924924922024914924880925269d28b429412749e90a4e47526a36930a749650a4a2752413691c2748c10a0707521836 10 1023 4 15 10 1023 21 2097151
def cc_31_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2618ce12805f17c1b46c1a1681a0681a04a0d5340d0340d0340d0340d016050140501405001400 0x4fc9327f6b9238549f4224aa1525602922844910224f48d279269218549e0264ec132744b939a508a526466902722b93895082ca642e502650a91b83c8b01a4420b2140493724e9b5214d88ea6b46d3514e9a4a14d04ea6726d328549901e4c60d26205930824 10 1023 4 15 10 1023 21 2097151
def cc_31_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60b22b20b01b00ae1ae0ae0aa2a81a616be6626416405865804c64c04254203473402862801c61c0125101100027001 0x29f13ca784d279020a6813298350a5c9400324c00c132be45eae516ab2456ac514a9434e820d36b025eab094aab24d7c8925a3245aa0906a723aa988daa515ea8454aa014d3dc5249b145a745069c13aa6c4da9905aa5815a9504e8e81369503ea500e6770329d40c67f15c9481525f0449d01725c0548a4132900448700b20f0249cc1725b0548cc0f28e03486c0b20e0249b01724e054a300d21a02c834092822349e84d26b05c9341528a04c8640b20c0249c81725805482c132880448c80b2270249c4172570548c40f22603485c0b2860249a01724a0548c00f225034a1009249044a088d27913499c17248054a041322f02c8900927e044 12 4095 5 31 11 2047 22 4194303
def cc_31_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0c0c0c096909090909090664b484848483330303022201918181818030000 0xabc942bd238af08d2a4150aec4e2ba134ae0d72b725cad8942b515cad0542b305cab8942a3150a600d2af458ab9142ad234aa84a2a91249e8082a4458a8d142a2134 8 255 3 7 11 2047 22 4194303
def cc_31_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40f40f01ec1ec0e81dc3d81d41d01d00d00d00d00bc5bc0bc0bc0bc0a85a80a80a80a80a80a02a00a00a00982806020 0x2dd2348f00527e04cb68d42d934c9f4172780349d81123c048b500f2d3034b480b2d1024958072b835cb3c972ce250b34572cc150b1c4f2c6130b0c8e2c2230904172650544dc0f1980340b80b073024b9d17ae5452b90d7ae3352b88d2ae1346b8097adf252b7892adc246b6c56ad8156b5c53ad614da5051606142b5417ad005ab2c15aca052b2411a94045b200f9c703ab140d93d032b100b8cd02ab0409836022b0007a0601d 12 4095 6 63 11 2047 22 4194303
def cc_31_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x88044022011008803c21e00f00721b901c80e017003705b80d816813401a00b08560aa0424c08204001040800400200004000000 0xbfd275fc90afd4757e236beca75f4508982741a9360e9265f04a2f724978940bc09a5e04c2f168177924bd1a75e6d089847a1aa35bc8a75dc50aed25576126acd225340d3366bd98b5acb1ab64ed4ac069d1cb4dc952f64494b21495902466a51ee3e8eb1e4738da38c691b6328d716468f6a31c48af61454b07295821462849ee024eb002737c938bd89b5ea4d6eb26878931ba82f5d214ad70956b049a54234721069506d64835b64aa570112e62896ea34 13 8191 6 63 10 1023 21 2097151
def cc_31_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0ac23880e00801f15e1705c1704d13048502400f1384e02549024063180600cc300c00300000 0x63a93b1c484d123a4f11b62853b112858493ac189b286933022517b924c40a0630d3b17684d123d4f11ae2653b0f2858412ac14935e8933154898a128c4c9261c4d31068186924c391861a4931147187a34c30a25f44e30b26984a38c211a5024d28449983128c14926068e30246851134 10 1023 4 15 10 1023 21 2097151
def cc_31_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629609609609228a48814de4444404404404403a53a03a03a03a03053003003003002652601e41c11c01250c3063003 0x1a013ccfc986788e33b460a883c6741a0900b08004801814d81af6bed4b5e695ae346d6d2f6b494b59495aba46d30aee7056b502ada7155ba4a74f650b4d0bda605dd142759412b4208d1d842d041f3960eb3e06ca2032cf4171a20ab3a04c1e822ce40f670077184998e240bd0a65f45025f6999aa38cd11a6664e3322699825ccbd2865c5732d2a15985ccad1c6548d32927194134a601a630933264897f928bc8925de493244898e238c8d1a5fc4e2ee26945234bf49c5da4d28c4997e128bb0923588d3032717c134 12 4095 5 31 10 1023 21 2097151
def cc_31_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0bbb8b1b0b09b8a88818079785c585150494848484848481e181803000000 0xd751434b03cd100d352154d611434803cd0c0d355240d4c50355340d4cd0356350d5090352140d441734f05c00c1534b244d288e349234d2051347138d184d344234d0c4d256040 8 255 3 7 11 2047 22 4194303
def cc_31_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025811858c0440a2011008804306180f077803c01e00f007803c01b0cd806c03601b00d806c03019800b825a081b0080001 0x38035cdfc9737e250df45737c150dd890353040dd8d037a35cde4d437825cddc94375240dd057352040dc8d7371350dc09736f250db85736d150dacd736a350da497368250d9c5736615000cd736425000c1736245ece5177cc35ef2cd77c635ccc4d66b2355f14d4bc0351ee8d43b834dedcd17b425eecc977b125c7e8965af255eb894bad251eac943a724ee8c90b9e23ae648db9415ee4c5778d15c400564a7155e2054b87151e045437b14edcc50b6c13ad944db6305ed341776304ed8812750042d38106d803aa580db54154 13 8191 6 63 11 2047 22 4194303
def cc_31_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x81a0080200801a6681a0681a0555505415054150540d8340d0340d02148020080200802000800000 0x3a26b9d0b50e812e73e9438f2b9c2150e75ae738d439b4b9cd250e38ae706540436b9cc25ce5d2872c573952a05334e111a16d68f79246bc894ee40a171e4ab8e24dc635ce2da8714973894a05415ce192770a90b84475c1a36110a714c50b6d275c1136 10 1023 4 15 10 1023 21 2097151
def cc_31_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390e4390afab0a4a81a02808d6308c1b86c1b059560580e8380e038095240721c0070000000000 0x3b934d944d17a824ee9490bbf23aef88db7e14ede450bbd13aef04db6404ed5810ada03aeec0dbb9350b640e265450530d73b625ced49439615ce28541ae34e534d0b9d23dec88d77d14ede050b7012ad9c49bb035cebcd41b225ce5457389150534939ae242e7c8ebac236df053b77142dbc4eb66136ea8d73a925cea09439115ce1854376140d54103a635ce94d43a425ce4057385150dd450354040 10 1023 4 15 11 2047 22 4194303
def cc_31_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606303103841b245902c81640ac1d602b01580ac05602b013889c0289918a6c83601b00d806c02640d186803401a00d0001a000 0xf748c1ee0923e324e7c4484f848e9ef91b04414e14c284f784e9ed89b3d803c7ae0681200b1ea9273d42427a6474f488d8220a70a61427a2274f404da099af412352820695034d1a0612f40b25281249501891a028af40415d6c42aace05496d8a52991468060acd88155ff0272d004a7fa08c980109fe01f3fb03d7e20787400e9f801b3ef0357d00685380c9f38173e402d7b40583580a9ec8133d602579e04811c089e700f33801d4be6b8ed8971d812839815c7182a0e74931cf9203a2238736468dac531b68a03721386d2268ea4939d31213ca23e792464dfc539bd0a13c813e78e264ae0d71da92e3af25072e2b8e2c541b202e3b945c4ca6a8e84921cd1223c4238786468dc4521b40a23c2138782268b681214b822298034 13 8191 6 63 11 2047 23 8388607
def cc_31_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x95614841e3781d1741d0741c1701b164918440e3380e0380e0380e01a060180600cc300c03008402 0x8048e200a348004e1ff9344780e1fd2487da911ef1487a0510ce8347cc0b1ec0247e6491fa1347e84c1fab407e6490a6a4e35c909fd23a7f28d9fc14e7ee509fb13a7e44d8a883c7ca0b1eb82429a938d72427dc8e9f6a367d8539f59427d44e9f49367cc0f1f2834100091ee9347c0d01ee124 10 1023 4 15 10 1023 22 4194303
def cc_31_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812819404a024052009004801440943441a200f087413a01814a864832400e1068234010287043020060000000000000 0x10709420d09e41913479c8bcd31176171aec2c35557c69b09cd26131a2b2734184a4bd090948dc126c2124984048a7d89060f91d41e23683a2bd06c548580a6c1814982e28a3f05060b09d41513680a0b5010165b182b34c0516c608d00c1157501f27c032748088f8c0b1ea8123aa0347c4058f50091fd01e4110347c2058f4c091f001640f45081c098fb4111ef8163d20246e8088fe00b1f60123f703c7d6068e00091fb01e3ea0347bc059028091fa81640845080e098f40111f90163e90246a2088d3c1515c1ae25f3503644b8530940540ae043150 13 8191 6 63 11 2047 23 8388607
def cc_31_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40f40f01dc5dc0dc0d42d40cc2cc0cc0c42c40c01b433212822802412402402402401050c10c0081080080002000000 0x43d1282784890fc8e01a8a243e1388782490e84f21c8964342340062690d08d00189200d1208624682504c00f09047535e8e66a51c4d2a381a346f25e8da4a51ac92a3512343623d8664751a08da3311ac5b2348ac2bd14c56a280ab44815288a29d10052a1d8a343814286e27d0d84f61a89743312d3b00725640c46f0148520211d203b0c80661800a8080114828a89fc0c21682824135c8564710a88d21489c4281345660b907054211894422124 12 4095 6 63 11 2047 23 8388607
def cc_31_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42d0b05ee781e0781d161580601625816049102401003c4f03c0e12549024054104401003100c00 0x68248c893a31a428c48ea2fa368ae53a279428884ea1e1368bc4ba2e92d1880a62e0211da076188158b05022d25029a9322c9500885322b9248aa4f22a12c29a972292500885722895089a4d22501489a4922512489e8d22714c8985122581889205223a382788d22313806a4d2210148844922223488606220814 10 1023 4 15 10 1023 22 4194303
def cc_31_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404202100fc37a13b09d80e032f09604b004c3260100c7823811c00b0c5802030e087003021800a085002020c10408200100002 0x8fc9023ea388f85000193c8684b00193c8684b22e2300400d03482493cd7a4eb5a934d5a4cb5292cd3a4ab4a920d1a47b4291697a4525291292a42a468f28fa1aa3d90257a401528fe52a3d9468f44fa1b93d8f44ba3c9298d048a331218b64823c03d1800e4460358ee0c4f282d2dc0948381d0ce0563224c8e88d22d15c8a44d23923487e512239348be9123224c8dc8d22c95c8a24923623487c512231248be9123493c8ce4f2328388b05321e9348c2d0230030 13 8191 6 63 10 1023 22 4194303
def cc_31_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9cd26130913f5f0f87531580b95c2c51a6c341a0d053249048040200ac50281404c1201 0x46412094009127c110d711e48d23414c25120c4924e12e49b15c91c6b86b88c2420ae46313014c2412608d24b89a4873443444611f4512310980981208c22411804824a22c4934508be241248132488201a223c9104682604a23f09248e25091a4912305222789044412091048121c8e2430a048425090649120852227890444120 9 511 3 7 11 2047 23 8388607
def cc_31_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80e3061c10428204101f84fc07a13b09d80e81720b901c80d446612f11780ac45602b015809c44a124051828814208180002000 0x503c11a4b26935e9a2d4a6834a99ed1a66a5e99896a65a5699494a64a4e99092a6324698a90a5223e86c8f66195e98454a6094a97e51a5993a9644e63d13686c4c63d12694a494f303d2e00d44b02d97c0a65e82517c0846f8190a60465895c9385124c14c9524d25825c8a849254244872492349248ce4d258a5c35c90258150088532469348a24b24e25c35c9402215c8a8540d12389308d21c93806a4d0d12489528d01a9449504e24413488c4b21a1208688d00482c1144e25db5e974d4a5cb4a970d1a5ba5e96c94a5aa4a96891a59a3e9648f63ca358668ca5795e95c56a5695695854a5594e95452a5394694c50a529368f24d65212e8664b4ec8392b40c48402d0d40947781d9460665101503e04632920 13 8191 6 63 10 1023 22 4194303
def cc_31_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x86386086086086086086086076876076039f3803423023003002842421c41c01441401400c4082080042040040040002 0x9c04f26f9340064926ea4e9b890a6da3a9b48da6c94e9b05081a9369ae4d688b5ea1ed4a86b4aa16d1a84a5ea1094a7924d9bc92a83246a089168115e9fc56a7d1569e854a7994e9e45367893e9e04f67513c94c4ea749369d04d6711348704ca7092e9bc4b66b12c1e20766a8199a80541681199cd722aa3498ed121d23499c940a6a4c988570531408a48f24192429a9722aa50936570531508748e09e2341304e24b93427891263a381305226013488e8f23f1249885724d94492e53260134 12 4095 5 31 10 1023 22 4194303
def cc_31_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x88e2088220791e0781e0781e065563545504c9304c1304c1302e0b02489024090240900600100000 0x28093ca004d27f92c9fa9727e2500885727d9509f24f27c1349ee4b27b0189ea05223a389308d01a934006512441349c04b277a4e9dc908d123a2788da7694e9d850a7013a9d64da1d13c9be4b273a4e9cc908d123a2788da7294e9c850a6f93a9c64da6ba44 10 1023 4 15 10 1023 22 4194303
def cc_31_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05606b015419e34f02781342980cc0248672d380190cc805832c01408a004822400f0c50a2800e187002841400028000000000 0x14641028c01851e458a3a8a01c89328e0a651b140a2e061464d028c098023124a2e2894580b28a8125a034fb3a69d660d2ec91a3d91343b1e68563493ec4925d7f247af24875e08febb91f4d623daec29f5c453ab60a5d69147ac828753850aa689fd4c13ba8e26f50c4cea0897d4012ba702554dc49e9209352112382a09f01812db2823b57043a4007f47c0ee8d01bd1403360805eb700ad4d813a800233ce03e76806cc680b95c0139ce2994485126e8964ee13ca202693704b28709a4db12ca182993684b2850a24ed12c9ca24940c5727609e4e41349b02593ec492838a64eb12c9c62494145326b8964e724c9dc48140c540220a64d8140 13 8191 6 63 11 2047 23 8388607
def cc_31_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0700c02f1b4ad09624190213841f270dc06c592641816016258160508f53c0f00f0300c01204001 0x29d940a584d29db40a604929fb4ea7cd0a9ea3e9b68f69e14ea7450a9c926a4c49693128a66d0297a44a6049296234a5c4d299b40a5691296924a584c297230a540c297230a588c294830a548c294930a6090297a30a5a50295930a501029b34ea6ad0a9a24ea6490a9894aa4e51a9313ea444f69292e9b44b56e8195040469194ca444b066034 10 1023 4 15 10 1023 22 4194303
def cc_31_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5690a4290a066298251942418c62188220881d53f8f0384e0344d03046618060108310c01200400 0x2ad09ed3b13aab026d5584d6a809a52c134ab46814c0492ac120556240a584794b04b2aa09f553139aa42655444c6a809856334eac2693580d0aaf9a0d5e340aba47d3708f6ae0a755b14dab225b4e84aaab893555125a9e2493004d2a30a0545130a968b15291423e926544130a92099520102a31a0545030a884895089329c892526234 10 1023 4 15 11 2047 23 8388607
def cc_31_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02c0b02c0b027594a14806007c5f07c178585605814241100400d3304c0300b11d0521042204401 0xafc4995f44a2be09257b028af40494f48e29291a57224eaba4840d44f84c09ed5b150ac46995b4d3aad9a6d7524eae84854d84f6b989ad7212e9ba25b5884b2b11a0530124ae08a15bc532b70a256d12cad66b95a8d42ae0ae566144acc4815a1142ad92e56713caca269588d32aa09252c134ac449954c4d2a909a551134 10 1023 4 15 11 2047 23 8388607
def cc_31_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x820e61c0b806e2dc19a330660cc1983305acac9581cf362594b01602c0490901111c6380688b216028441008 0x59c34eb2069b67c8dacf11ad7514eac62854fc4aa9a093562140b36249670932b08a859a128b32249620d72cb92e59615cb2a2a1650172c982859045cabe2a1638d36c31a2d8824eb2049b3608eac391b57414eae029358050ab40a0d5e140a7c2754c84da04024b58041a76281638d42c41a64d8340a6c2994e8502c6126531134b1625162849296892584140a562696041029609a584340a602494a44d2c09a0528124b106b961cd42c31a058515cb062a149c492c102e580050 11 2047 4 15 11 2047 23 8388607
def cc_31_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c8023830c4840c009f82f817c03e01d08e80720b901b06d806c0360188ac406203101706b41580ac01600a040530200004000 0x5bd244b7a4816fd162df2285bc234aba27125c4d23e09a47e124a7a2714944a2db1a858834cb6a691684912cd8925b314cb642596c4492c41ae5af350b2e4b96b8572d68a800324cb542516a4490018a60a21440dc2496940f2d201a073024b968bd72116ae122b5c1452b4e69d384d36e012f5bb252b7449b32092648122db9241b704756dc8dada0af5b015ab582ad6ac54ad40a74f314db5027d5e04ead389cd77138a0c2654104c65f8974b412a8f624d1a848ad30268cd04913608b68c1048480e8e00190da02a154046c81a85a1244 13 8191 6 63 11 2047 23 8388607
def cc_31_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04d066032c19604b025031848a0c502281140841c106081040800bc107da3c01e00f0050a2801400a005002800a28110002000 0x950512ed920bb2052ec924bb68d21f144bb4062ec0141ea512ea238ba68c2e8810b9e092e7814ba24901a044ba00f2e7034c40d3f0eb4bc30d1f09b43c2493f0824ec1a92f05247c1290f03242c0a8ff0223bc028eb00237bf88dafda33bf453ef994ebda52ef5147bd050ef0142af04deef936aee4d6ef12fbba4aeee127bae48e0b04f81212db60476b210d8383f5bc0ed4e0375060ccf502f3b60acc78272bc08eeb01fbaa06ee9017b9a04edfa50b948e2e4a3414c4e2da934b8e972e3250b8a572e205cb86142df250b6c572d793414c4c2b9128 13 8191 6 63 10 1023 22 4194303
def cc_31_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae292a0680a0280a0280a01ea781e0781e0781866018054d504c9304c130485024010022008 0xbc8502ffb4ebfcd0afea3e9b68f6fa14ebc650a9c926a4a4966da3ca84492f11509b0d3af134dbf2936fc245b108f6cf235bee53afb142bea4aafa126be4512f893cbe04d26c12cbde062f7014bd8972f5a509b2572f125cbd251297134bc8d0296924bce93af3242bca8eaf1a369b253af114db0e4daf0935b10d3ace3429ae8f84c23dab853ab6942a444aa9c926 10 1023 4 15 10 1023 22 4194303
def cc_31_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0313c4310c4310a9ea0a82a0a825590640721c0701936419058d5154141320a2244902401800400 0xc3e8e30f234afc4d30e25cc36942cf15c9b0542fc14cc341730c850c2e8e30b234b184d30a838c280d3042509b8d3b0434dbfe8f708a35bee53af3942ab849ab91259b88f307928c1c4926ea5cc1857305950c10d72981249ba93b0424dc048eb03a36bec53af3142ada4daae9359b48d291934bfad1301a4ec0490a6d236bfa8d6fa94ebca50a91136a7a4d6fea38 10 1023 4 15 10 1023 22 4194303
def cc_31_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa804f167813c0981c8124012008a1c30a1810038004002001000762bb01d80dc46e03605a82cc2601af05780bc0562059800a000 0xbe45131f93cc7c4d26c12c9ee4931e25cc769428515cc68972f49449fe4926c120c708e31ba34a0e4d26ba44a0a5131a1500885327b948c644f3189349f64b318018c5e05316a5cc589402215c9fe5426b9388724a2231308d84821d13c9104d04c12c05c0b312138c464c01d1200ae0832235ec86d4b2134ac82d1b2025ec7a96b1d256c7294b1b24ec6a936bc246b4e916bba449bc90a60a3e96a8ea3fa368d68cb1995ec5c56b15956c5454b14946b4e5171413e9544eb139368804cb1312e9bc4b48502d1c20a43a0250ac0847b81dc4a0671101506c046ffa4cc04902fc95cb105326c140 13 8191 6 63 10 1023 22 4194303
def cc_31_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219208a48628227e27e07e07e06e86a26a06a06815885805805804e54e04e04c146346046009f061041021001000000 0xa604932f244cac8e32ea34ada4d286234a444d28724ca724924c234b544d32ba4ecac908d123a2788db2714ec9650b1c13ab544da23a4cb5249325140ca4d3b28b423448f49e235c9a53b24942c6e4aad4926c9e972c424cb8a91327128c9a49325340c968e324a34b664d33635ecd2d6b33356cc2d4b1334e9e4d372fa5ecb894b2da4acb491a4b23dcb28eb2c239caa8e32a236ca68d72823498a8c72615ec9054b1b14ac6a526d41469e4506d4136c524d6ef9341420f723839c8c0d463031ae48d2aea44a7a91292a34 12 4095 5 31 10 1023 22 4194303
def cc_31_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05702b034069e0cf02703380961c90a481240900c8024011c182314b478a3c01e00c0c60030010208004002001000314180003 0x33e924d048d22c95cd025333f944cfc0633e01420c5703d14ccf08e33ba30cea04339834ce009339814ce00533a9240981733a04cce41133883ccde0d37734fdd4d2f72347dbed0f6f24fdb893b6ca4bdae91f6b243d9a90b6523fd928ef62a3ad848df5d236d6c8cf5994fd5a53b5514dd4a4ff5213bbc04eb50937d164db43133d0a4bf4212bd0649f3d92383613e0584b6e611dad0436140fd6f83b5420dd428333d60bcee02b32209cb0023cf407f3c81bcec05f37013ca49332b240c9e572c414c14c50335a38cd48d2da934cd097333a50b8a57053150cca8e332234b5e4d331838cc40d32924ccc0912ae124 13 8191 6 63 10 1023 22 4194303
def cc_31_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xc06d3b06c0a8a8294e418c63088620846017c5f07c1f0694bf2c0b02c0b015850104310481004001 0x34d830d345034f924d3c0934893ca5c4934d824a5c8c296130ac4d034d240d3249296924a5a4934ab40d26d029723ca5c4f348a3ed208e747a32d1c8c746a30b10d3ace342d4093b4ea42bc28fa6c23dd3853b4c142d2e4b74b12ad2849b49125d184918602d5440968195cd144f3449349b04b344018d0e0525815cd0448340134cfa05340124 10 1023 4 15 10 1023 22 4194303
def cc_31_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0731b96e083a008020074dd0741b26c1b06c1b06c1384c1303d0e1308c02c474148501042204401 0x347934d1c4d35493dbc84eb4a936d464d746934d82d3b5fb49d7cd0b5eb41d78d035da3ed728f75714ed565375412dbc64ab4a126d4449746124d728f35c128d6e4935aa5cd689405334ed64d36c423db3c8d75894ed6050b5792ad5c49b5623ad568d82214614c51697134d52d0296924c94d0354244d4e8e353234b0e4d2f0a44c6857351b40d448d2f0938d224f297130 10 1023 4 15 10 1023 22 4194303
def cc_31_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87e0da360d8342d0322c4710bcaa5a82a0a828294d9c641905514150140488a8280911503208402 0x1b449436d9a76d134dd8247bb748d7588a76b514dbce255a7049b6d91e6da124da44b9b60573689ae6d0134d36069b3c9136011a69a144ac4269b500d2960926d0024d80681b3c9034c8926d5349da6683b4893b68926ec723ad9c46dac053b5a0a6de613ad3026d070135ba822ec6234d2e289b304e36589a6bb344d806814b4493641276c7242d8c46daec8d7578a76ac14dbca275a584db498a26c4458d868a1aec8e34909a6c034cd222494b84d360126690134 10 1023 4 15 11 2047 23 8388607
def cc_31_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0053169814819c24d06585203900480228710188044020086a62a29500a805402221100880440220110060a3001410a00404008 0xe009137fa38dfc8d27f93806a4d37e340df68d01a9449f6502f49388a84a2289308dc4822a93c91a4d05312cdec8f37aa340064902402cde44e3789300864802c820e1ad7b86352e16d2b84b46d6697b80a5dd549737a25ae0a95b81a55c9093b1ca4ab5691a842429848fa5b23a9008da36a32e0457b8095ddfa53b1514adf451a7a142df24fa5613adf04da24132dee4bb7a12d2160b4710290ee0942c0211f807779819de00541e811d8293363a40b105326c140d404d36aa50dda8e376234dd64d374a5cdd09437395cdcc17372850d809034f934da85034f034da694371a38dc48d34e9449b04e2ce134dc20e370034 13 8191 6 63 10 1023 22 4194303
def cc_31_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d0ba0702e01c0351ea0d4190f20640bc7706e05c03fe704d09812c2390700e01c020c4004204200400000 0xe3c6b9ac45738e12e6b015ce344b9c64943578ae71735ce2c6a1ab8570019ae71415ce262a000c57388a2f6f745de546bb9a4d66e11aaf27351e4c4bdc949779192e4cc2599344abc8894b90928f1f250e3a49dc6c90b8c11d715236e242bdc08577568ae71214ee22293c1450b818a0e3a13ab5826dc401746b02c8a7055e1e0a3ad49735a12e6ac25cdf8289c291435592e70013cdf6269c209738392870615cd644b9c10573590a8003154 11 2047 5 31 11 2047 23 8388607
def cc_31_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60be4b45b40b02b00ae1ae09e89e09a29a09a09a08a88817887807803bf305300300284242240240148102100100008 0x39fa38e7c8d27b93806a4d39ca48e649126c14806a512f913891a4d37b12cb36490a6a4e35c90b9ca3ae708db9b94edec50b1f93ab644da2a93cdea4b0a6a4e35c90b99a3ae648db9894edea50b1f13ab624db5925cda493b6da42d728eb6323608853b5914d9b04eac3936e92d7ba4352e8cd2ba1b46e8497ba0a5de229577a252c7a92ad8246e8055b88955e7a53b1714ae7851a7f142e764fb9d13de6c4f25713ae6a4db9a135e604d229932e5e4bb7a12de5c4b08001de5a0679601508e0478ba4ce32902c414c130502cb934e528e3942341304e2d79348a4d738a15c35cd38a6b42e2e8f792235e2853b84142c784aad71269389738995c29a938d7242e328eb90236e2653b83942c764ead6936 12 4095 5 31 10 1023 22 4194303
def cc_31_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xb045706b81581ac056027113809c04b0e5032808c246022831408a0420e10104129692088044001a18c046002040a18308006000 0xd7269dab0d369f91ef61235ec029dd7c50b57093759125eb2251b00d33631a76ab34deb849dd6c90a9a09ef5a135eb225dabc4b7ab8a6756144d5e259d440e0409ae754138ea6269d40123a889c75014ce9e059d380906d02e6b334fe5c69daa8d37c9927f9024bf1648fe1890fc291fd9d23df04477e048dfbf11af79233ef029fdd453bba0a5f73147ee4287db850bb589ff6813bece26fd984cfb1897f6212bebc255d7449fac09375512383a09f03012dbd823b5b043ea407fd340efa601bf4b03362405eb800ad52813a870233d803e77406cc980b962013e38289b484b38f09a6db12ce72279d1c4d35c8966c012ce8a8a1d10533990a26c612ce0c289cdc4b398892704154d642592709722912804415c 13 8191 6 63 11 2047 23 8388607
def cc_31_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6a90a4290a423688620881a8609625455054141320b12c0741c0611445010440100130040000000 0x26c3499b2d06cfa4eb10937c023eefe8cbbb93eee24cbb092aeb449b27a5cb10933be928ef8493bd828ef4093b8150da4d3b5ab4dd6093bb824daea4f7bb935eb84b7bb125db05135812cdb4d735895cee0972aa13cdb6d3b5a34dac68f7b8a35d6253bb814debe4abb7926ed44e24235ced2523b6838ed80d3b5038ed29326215ceca933b2244d5c493aca34 10 1023 4 15 10 1023 22 4194303
def cc_31_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x960ca064051c18c0c5062811408224004d4c5452a0150090648024012009003451a00d006803400c384082001000218004000000 0xd6a2a1ad05424109a4831249362b9ab0543558a807c124f30079e5c0d0400120a814ce5e8bdc05176e59a6fa0349f3e68b984d07cf12f79d25293c49be70927cd922cca241f34475e648dba10ad741159e242adacc54b808a8eaa150e2428dd005172609f64013ab6826d4244ca618974b712a90224d1bc48858026f96049f2a08a3441048600e8e30190f602a1680466c1a4588340f00489d704f3af8986e7244f24251e44493759ae78f15cf1c2a1e34173c602877f344b10499364913c5094789124f10051e1c092db1ae59f244b3c489e104a3c189259f23c 13 8191 6 63 11 2047 23 8388607
def cc_31_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x9458e38c18a18438408408407487027007007007007007006085c25c05c05c05c05c05c04c84c04c00ff0e00e0064003 0x3e1a3cf844a3e0924f800a3df8242788d22313892e4d001a44f6ed1001a34f624a3d4924f7293bdc2422788dbdba35d5e53b5c9429b64ea91136f628f23f124f6693bd9242f628ebd8236f5e53b5c1421304e81a936f524f21c92cf5693bd5242f528ebd4236eae53bd39421304e81a936fa6d7be9352f78d37dd34afa0d1be7345f9897be425af8895bdf252f7a93bde24df768fbdd23df6c8f3aa95ed6c54afd94aa4251a6292df6a4abda129f5c4a3d6926f58497d3124870484f682df4a0a7d2025268087d1238f428d04c138b6a4d2e295c130562d0934 12 4095 5 31 10 1023 22 4194303
def cc_31_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60520660d3009804a0a4832408c199b4c8058322291007063801810c0038a1c00e0070020610008004000080000000000000000 0x7da0307e04587df45019724c7de14c7dd1407d90307db3407da1301281247d91447d802c7d702481734f81434e80f34b80934780834380634280424f80024b7f62477f02437ef23f7ee23e7b623d79914f75814e74314b7151477091436ba1427ed13f7ec13b7e71377e313365a12f64112b5fc12a5b712752412650b12341e04f40d04b39904735c0437e203f7e103b7dc0377d603332002f2e102b2a602728902310d01f0e401b0b301705b0137d42447b31287ab1247cd25c7b823c7c72347b21287aa1247d124c7b01287a81247cf24c7b723c7cd25014d24c7b824075714c6b81407cb23c7ca1287c912414d25c7c72507c615c7c5150 13 8191 6 63 11 2047 24 16777215
def cc_31_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xa86739c26190a408c61266190641906419051522390e0344d0304c02c456140500c8210801104001 0x14c0493fd8a052f134ff00814b84d3fd9a052d124a54269fe0d02940927ff35cffc6a1ff4d03fe0ae7fa150a4e249fe4173fb8287f524cfe8251fcc493f90147f1024bfa2714984d09e11f1a223deb229daec50a5489a7e6140fca261fad163f522848724cfc8261fa4133f40207e6340fca061f90910e301a7db040 10 1023 4 15 11 2047 23 8388607
def cc_31_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xb815b06d816c0ae23199880bc25e02f013909814c0250528084442021010808404201b18c84640147890420a1000800400008000 0x4862344881341ac24419613419803481c02c81b02483a45e83745a83145683045282034e7bb34d82d25e82925a82525682425282124e7bd24d82123e7ef23a8202397ee2387d02327ce23175d15e6c215281f14d4aa14949014581e14160013a5371364cf12d4b812948512547012181d04d1c70491a304581a04120102d1de02919502516402180735081824481334e80734d81623681523575c14e6c11425ff12a5361266c014081212481324c6bf1508111288101247ff35c80e25c80d15c80c15080b05c80a05080745c6bd15080534d7fd3457ff24e80724d7b823a7fe23675b14e7451496be14270a1416bc1405fe13a53513640f04935d0415e41408053507ff34c7b834053414c5e314080324c531134802128801124 13 8191 6 63 11 2047 24 16777215
def cc_31_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40510668882d40020010006c53601b00d806c036016149084802400e107003411a00a0c50028014005142801400a0020c082001 0x20f81242013413b08907e0b20f41243734f86b6970ccd1e185a1c3024f85d49d0ae92e15123c2924384f484fde8de1391b3f723579a29eebc539d18a5b8c14770b286d8a50996c9fb2113b601274b704dd4e09b28693384d25f0984ae12c93c2312341f09e82012ce78239af04332107e5c40eca9c1b94583384505f0880ae10413c1e02310e03e1ca06c2d40b82e8131ae47105c8d1b10a841c93883826906c9720d4ae41a1508330b90641420bd2e4142341ae460d865420bda83ffb4c82e6910309120489241624c82b251054491ffdae41435080e4b904e572098a8001a4c82325104449000d2624c244 13 8191 6 63 10 1023 23 8388607
def cc_31_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xc828aa0280a0280a0226882207cdf0749d074158360c1300b1284a02809115041100401001300400 0x1ee1a7428b4d85f49b0bc915ffd1ec0aa3576029cd9050980c9529e12685c488f708f216c9442d1248590510b0091ee52e42b15c8552a10a2d7214d223dca4e85149affc8da1411abaf94e6c7284c044e94e89b3ffb4e813684f6e8f86891eb5714e6c62849b44a94e493263a4484a2410900521209242523443f28909206211c0a0f8a448432790844c21001041f014 10 1023 4 15 10 1023 23 8388607
def cc_31_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00500258b2c09604712381181861c206004fc17e03f01d8856620290008003431a00d006803400c386003001800c00114002000 0x7c74791004a21fc9243f02887d04829a971f2d2843d95c87a2a0f6e8e06891e21c92847e2488744f111d182391301370782868c21c89643892016606111cd7a22dad4443568876a5108d3a20da6bf7b4682068afdcd11ee9a1440a5e87c4b50f295a1e12943ba4682048b0ec8f9ee91ebb115e6c92a4c08529500a326813d4b92729124d51c498a6412d8752530e84951009090103d1df0723320d4594188f902d8730530e00944f410c2fa5c7ff498f709014fca62f29407f54690da4e21b09a40aa5c7b84a10bc9321a8ae4349508680b90ce14200d1a4329388642690c60e21881a428a50 13 8191 6 63 10 1023 23 8388607
def cc_31_68 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e28e08e08e08e07e87a27a078178078076166866066029f2802802801e51e01e01831041001000a3062060003000000 0x411a3449726913893a26d2144323a82346d134539b30a104c13a03526c88c8f20889244a140894480eca93a2592104c23a03546d12a53a24ca144293a82226d15ad7a2a9ad453b568a26a50ecd39ef1a6c5025e89f4a510892a20d24c10a467bc4830428da1dd1ac272347632bcd94549814a52a094649627b13c4ea2749cc4c93889826d12e4d62489a2531311a907b1220e62401a8e003185c488f708f1f0d1a44692888c248fa8972228ae4449508826b90a6911f2d1a3dc2307d146910c4e22149a3dbb447cf489104940535263e1a48 12 4095 5 31 10 1023 23 8388607
def cc_31_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805b06a8d501a8053069814039c14e027013419a04d026031863369414a0050022191008803441a00d00680340102880018a003 0x8be2491868d1168ae46114c8c028917e0622f40a10025c1862991724f22e09845b0208b40691620522d0124588248b62682a61722d4264598448b20591600923a5a7c72b4b8df68f1b4d0e36527c6ba4e8d649b1a68fe3491dc27a3a8d146f1988da31d19bce94f76e29ce9052dc6ca3b861436cd284cb84fd90c9db0313a5bb26ea9c4d943c99c6312f8c525718849e2f091a1204f41209674611cd7c2199103f2e30765580dca3419c5d82f8ba05716e09e2bc1188781f0e603616e05c17c09c50a5c7ff49835c901d94a636614082e4691584e22ac9a41b25c1ae4a11525722a0a84142348a627114a4d22901c4518348a14b8ffe9320d92244e1288952490588d226c9c449934 13 8191 6 63 10 1023 23 8388607
def cc_31_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x86104a083f26f0d49a82d8528a4140a44444808f89e13a268c5f8b01602c0580560821001881202004000800 0xac490233c9a4671346d408119a911ee11c409a346d32a11bc4e23749a46e0388db068ee0571b44a80d734e8d869affe8f60551ab5894e6d22849ba4a9570930a6a461ae48ac104e956c9b44a2407fe468ab25123549c46a1348506891049721411c2aa934554278a584c1b40183679408cf24919c091ffda7409b428d049d19a90a1411f3dc23d76f29cd9c50997896b0392a55724cb7849553c9219202d2ad04af9a971ee11e4659288ca2491920a23201226725c8c32411824d22f80a460924 11 2047 4 15 10 1023 23 8388607
def cc_31_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xa404f0e781342980cb065812c08c2c211f86fc07e03c0dd82e42700b801c00d041d3091448024012005102801400a00500280005 0x24012e47f95c8fe2a11b0d723f12e46c2500034a8f968e04f11a2b39448f82711ee4d04f1223e3a40853470aca4d06b91e22a1284832480068d23cc9c4791344552788a48c11d0980a883c14c4611da4b23b0900b40308d96bd1f2d76359ae478b5a8fd6ad1f6d5627da7443b4a82468cfa4d0a3e92f47ca5d8f649d0f092a3d5233df2428f447d1e28f5dc8af36b152609294ac85193449ea5d13948a26a8e64c532896c781298ef24a89048480c1e8f003919a06a2ce0c47d816c770298eb04a288085ffd263dc2408d0468ac6531798a04742346d52a11ce4e23989a47225c8e32b91c45423842e470050 13 8191 6 63 10 1023 23 8388607
def cc_31_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e21d28ce2ce0ce0ce0be8be0be081f7657607606e46836616226206206205284e24e04e04e03e83e03e001f000000 0x81212491e24e8f324288d23a82b23604414e0a614260f13a91d1368f213c45412c91924e8f224288c23a82a23604414e0a614291813a56e13692935e92835d90e3558f135288b34a82934692725690e25592424e87c24a9232467c824292223e8f123d92123c77415e6d915260d14a56c1464cc12d92012a91f12991c12891b12691a1259171244531211fa02d91602991502514e0217ff24c1a224080e23456b14c60b1401a223882823491213891113400335c90a15c90615000325c45145c90a15c0a634904434156b24d90b24590a13e8ff13288a12a82712690625c49b15c90624e8fe24288923a82623604414e0a614260b13a90513690e45e8f445d91335d8aa35983135591035190f25e8fa25d8d725c90f24e90e2498fd2428fb24188823a82523690d15e90c15d90915c4ae15949a15590815290715190415077314e6d714260a13a56913690305d1d00591af055902051 12 4095 5 31 11 2047 24 16777215
def cc_31_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xc205b1ad03680ac25602a83501a8053069034809c24e026833409a04a0e501241396990cb8450328014008082c51408220004000 0x450a5c7ff4992824a25009249f82893e0492724e1239ae49c14893c0712760d24e41c49c24c4b12b92620e0679ae49a1389332692601224c49c49814c92f05925c0907542e46cb4f92169d1acd3655d27caa24b94f48f29490e5251fc0a23d94647728a8de5091ac9ea3379e29eeea539d24a5b8e94770d286db850a4e89fc9b93b93626f26a4cd97c97b2212b610254b8049d5c49328892342509e82612ce9c239b004393207f25a0ee4b01bc9583332505e5c80acac01394782311003e1ce06c2e40b83081390048923c4a24649247e2548d847829a97126cae2289507c34702788d24989c4929347b84902789121711c30794856e2891b0d705352746c24d7b8474ffc8d9ac0a736d9424dc274ada4da3cd1e241924 13 8191 6 63 10 1023 23 8388607
def cc_31_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xa014f067813c09624a0524c7c53e01f00e067003801c00e005c52e01700b805c02038e087003801618a045002800050000000000 0x48c23448d13449c24c19c13419d03495c02c95b0241b224c92245e8f945d83a34d96034995f3458a234192925a92825990f2568d92528f92518d625090f2469272458a023e88e23a82d2367d323277815e6de15249e14d95e14995d1454ac14161213a5761364d212d4bb12948b1254751211b804d95a0499590451cb04120402d1e102919b0251690217b83487ff34094424457513c5e71308e42449561289551248e835c95315c95215095105c9500509433447ff24c7b924494e12894d12494c02894b02482f35c81624481524494812894712481623c7b83497b934181624e7ff24d94423e94323277613e6dd13261112a573126 13 8191 6 63 11 2047 24 16777215
def cc_31_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd846c036019c5ce05f22f817c0b42da02911480a4052029013459a045222811408a04501f8cf427a03d018981ea0e00700188003 0x7ff24e8132421a223a13c23678914e6e214261613a57c13697d23897c2345af13497103896a03494e24e8de24286523a7f42364d914e4d814209813a0351364f723c97812897712497002896902458824e59c24209823a03523694d14e8dd14286413a7f313697323897223497113897013429803494c24e8dc24286323a7f223678814e6e114261513a57b13696625c23c23c96c12896b12496a02896902425f3402e604896634d9653452e62393bb23194b14e8db14286213a7f113678704e6e004261403a57a03698645d98445a98a45698845598735e98635d98534e98434d94a25e8da25286124a7f02468a223d98323a98223998123898023697f23597e2347be23178615e6df15261314a57914666113d97b13a97a1399791389761369751359741344f41312e504929104132703d96f03a96e03996d03896803696703596403423b0311a223882e23496213896113483625c1a2258818234 13 8191 6 63 11 2047 24 16777215
def cc_31_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xe806c23601b00d806c0338b9c0be45f02f817c0be0591ab855c096621a90808403e11f00e846442e113109023451a0052000a000 0x95224e8e224286923a7fa23604414e0a61424d813a58713625645c99c15c99b15099a05c99905095113e8e113286812a7f912678d03e6e603261a02a58202698f35c99525c99425099315c9921502b305c42d15c26505498f34e98b34295024e8e024286723a7f723678c14e6e514261913a58013642d04d2460459ad45e98545d9ae35e98735d9ae34e9ad34998a3429883419ac25e9ab25d9aa25c87c2598312559a92529a82519a725094f24e8df24286623a7f62369a415e9a315d9a215c62e1595c215599f15299e15199d15078b14e6e414261813a57f13699805e99705d99605c2d00592b205599105299005198e05042c04d3b704598c35c98b05098935c9650347ff24c7b824058814c4d81400033549660347cb23882e2344ff1385b513400334482823497d13897813497303896c0347b924e7b82421a223a13c23678a14e6e314261713a57d1367c323c97c12897712497202896b024 13 8191 6 63 11 2047 24 16777215
def cc_31_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xe21f103491a40d20660f301788bc05e02d876c0a645302980be45a12c0538a9c03e41a14d00488240120068a3400a40500280005 0x7cb23c9ba1289b512414d24e1ae2421a223a13c23679114e6ec14261e13a58a1369bb2389ba2345b513495624e8e724286d23a80223604414e0a614209813a0351364ff23c9b61289b512404424e0a624209823a03523695514e8e614286c13a8011369c545e9c445d9ad4559844529c33569ad3559c234e98434d95425e8e525286b24a8002468aa23d9c123a9c02399bf2389be2369bd2359bc2347c823179015e6ea15261d14a58914666913d9b913a9b81399b71389b41369b31359b21344fe13133103d9b10399b003526003100335c98f05000335c7c745c9a615c9a115099c05c9950501ae34914d3417ff24d81524578f13e6e913261c12a58512683625c9a515c9a015099b05c99405014d24e1ae2427b823a7fe23678e14e6e814261b13a5831364fb45c9a615c9a515099a05c9930500a634904434158824d59e24595313e8e313286a12a7fc1269a125c9a02505c515c99905c992050 13 8191 6 63 11 2047 24 16777215
def cc_31_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81df16f81742b02d802c01543aa05502907402a004b165812c09604b0230b1808c046023010453341804b82446163080c400008 0x7ff24c9e014c9df14085f25c7ff24c8d02349db14c9d214053b34c55412458e35c4d834c7802349dc14c9db1409d913c9d81344d812c9d624c9d524058814c5e434c6911249d324c9d22405f915c58814c6a013424105c9d003c9cf0349ce02c9cd0242b834c9cb24c9ca2409c914c9c81409c245e98645d9c535a9c43599ae3569863519ae3469c334595725e8e92529e424e83a24d81424c9e12499de2459dd24287824184f24086e23a80423679315e6ee1529da14e5cb14d59d14c9d71499d41459d114262a1415e014062013a58d13642e05d3b80552be04d9cc0499c70452ca0412e703929203198c34498935483625c7c72505c515c4fb1502b305c2560507c32388282344f71385af13423c03829803482e2349bb1389b613414d24e1ae2421a223a13c23679214e6ed14261f13a58b136 13 8191 6 63 11 2047 24 16777215
def cc_31_79 : Nat → List (Nat × Nat) := unpackCursorV4 0x3b8c0c00 0x8056b8f70d325111a4ee14c9d3280f708f278c944f1124 5 31 3 7 10 1023 23 8388607
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_79 (Nat.sub p 2528)) (cc_31_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_31_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_31_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_31_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_31_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_31_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_31_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_31_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_31_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_31_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_31_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_31_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_31_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_31_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_31_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_31_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_31_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_31_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_31_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_31_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_31_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_31_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_31_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_31_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_31_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_31_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_31_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_31_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_31_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_31_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_31_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_31_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_31_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_31_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_31_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_31_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_31_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_31_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_31_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_31_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_31_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_31_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_31_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_31_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_31_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_31_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_31_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_31_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_31_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_31_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_31_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_31_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_31_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_31_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_31_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_31_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_31_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_31_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_31_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_31_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_31_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_31_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_31_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_31_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_31_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_31_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_31_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_31_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_31_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_31_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_31_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_31_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x4e3a4e9e22513c449271d24cef94c9df28138e91671d214ed94c9db28138e53a7609e4ec1349c72933aa932755204e39459d24993a490271ca14e683c9cd06939a0b2734124e38499c8499390902720a64e41409c708a002d3e6c22f4d845d9b06ad360d3a6c11d4d82399b04713608da6c11acd82349ba4713748d26c09d4d81399b027136a4a26d4924d81369b026b3604d26c01ccd803500169731cd3a639a4cc725e98e4bb31c972639294c725198e4a134a572694a84c715e98e2bb31c5726812e4d025098e2a531c546638a84cc95c9992a1332172664284c705e98e0bb31c1726492e4c92509922b9324542638294c705198f69d31c140005a3cc5b5c98b0a12c915a625ae4b24559646bd2c8d76591a74b234d9644752c88e65911c4b223696446b2c88d25f11c4be2349642752c84e65909c4bb9289772492c84da5909acb21349704712e08d25c09c4b81349640752c80e65901c4b49289692492d20a25a4124b203696406b2cad36595a2cb20340016872c24e25849a4acb4995968b2b2526564a2cad82c95b0492b212656422800a4f92b49f2aa4a255492495a4b9502b92a05425402e4a805092b48f2964a252c924a582894b04925690e4ad1fca39289472492568ee4ad1bca1a3e9434652568d64f89449f12493e05127c0924ad19c9d83893b0692564fe4e41c49c24c92b2772564de4ac99c999389332692560fe4c49c49714c92e05925c0924ac1dc9583792b06600293a455af48ab5d9154ad24a4e24949a48aa4e91548d22a8fa4551e48a92a91525323a93a4749b48a92891524d22a4964612748c13a91524922a0a645412800a4b9026bb2224e24449a48135190249d204926408af48115d90a48b2144fa408ae4811529022a320a93a4149b4811509020bb20414400523c7f25c8fe2b91fc5423adab47e25c8eb6ab1d697a3ad2ec7b9388f72691d693a3ad23475a3e8f22711e44d23ad1ec759298eb24b1d60a63b0964761208eb04a00290e2bda7c732348e62711cc4d22bda5c7025c8e02b91c05423802e4700508af68f1b64e236c9a46d8388db06915ed0e2bd27c6c34d8af49d15e9363509c46a1348af47f15e8ee2bd1bc66a4e8ce24919c09233521457a368c8251190492320144640248af46715e4be2bc95c579278bd46917a5323049245e9448bd03117c4922f40a4579238af05f15e0ae2e09e45c1308af04f1604d22c02645a0248b00891600b22c4124580248af04600290a241af4559388ab269120d6a2a0ae4541508906ad1464e228c9a4518388a3069120d4a2852e44825e8904a51204ea2409cc4d24e89a48513453a2409c44813689026b12690a24ca744a2408932851204d22401cc4803500147f0e0d7a230944461248706b5112572224a84383568706a510a4e22149a43834e87069b1049421c12f43e92887d2490fa0a21f41243825a87a2b90f45421c12b43825287048d0e08fa1c094c381258700530e24b21c490438025001477078d3e1b09c43613483c6970ce57219ca843385c8670a1078d1e1889c4311348620710c40d20f1a1c1e24f85e49b0bc9160f12742c2448582510b04921601442c02483c4970aa572154a841e24785348907890e14126c2823583c4850788da0f097c1e12b83c24f08e8d211c0c42412484702907848e0f017c1e02b8422790844c20f013c1e93483d05907c0920f41241e02300147503517a0e09c41c13481a8b50649720c8ae4191508320b906414206a2b40d45282e6a105cd220692f41524c82a2510544920692d4133508262b904c5420692b40d2528222510444920691f40d23981a29b03450606826c0d82c81b0490341040051bc0c2447d669f02a8da0551abeb34e810499024492040944081247d6697014972028ae40515080a0b9014141f59a3beb34380749afacd0a015a83eb24f8014990024a2004923eb24b7f76b8feed41fdda03fb95c7fb680fee541fdc2e3fc3407f70a0fac91dfc5263f89287f1248fe20a1fc4123eb2437d647efac8f9f589fbeb13b7e88b0fd1141fa0263f40407d626efcad01f94183f22447d6266fac0fdf581dbeec587dd8a0fba531f74a03eb0377da680fb44c1f5ca23eb82c7d7048fac0cc0051b3ea2447a46bcf48d49f45263d23467cf498f48d15f35283d225e7c9478f924a1f24923d225a7c54a0f8a571f14a83d22567bf478f7e4a1efc923df8287bf048f48949e91273d224d7a447cf488f5edd273dba427b746af488f1e90953d21297af49cf5e909ebd1d3d7a367af29cf484a1e90933d21257a749cf4e909e9d1d3d3a367a7284f48491e9014bd2025001466f428e1e851a3cab4979568af2a979e55293caa4979548af2a8e9e551b3cb83c797068f2a125e542280094f74b49ef224a1e44923a5a4b78c2b8f18541e302e3c605074b48ef0e4a1e1c923c3828787048e9690dd2d1fbc1928783248e968edd2d1bbbfa3e77f464e968d5de8943bd12477a050ef4091d2d19ba594f77626aeec495d2ca73a594b74b28ee9650ddbd1abb794d76f24ce96509db01c3b603474b27eed40e1da5263a593b74b26ee964cdd91263b224474b25ee964add7d1abaf94e75f284e964a9d2c93baca4e759484eb24d5d64973a5926756298eac511d2c91ba9938753268e960fdd449c3a714c74e058e9c091d2c1dba583774b066002539cb1af396352747268e58d29d12283a214c72c68ce58979cb12eb9615673e470e7c8d1cb0a739614672c27ce584f5cdd1d39ba3673729ce584f1cb09b396135731474e628d9cc4a739613472c25ce584b1cb00cb96015001296e1ed75ca11c39423470f6a2e1e979c3d2eb9223570f4b8e1e949c3d28b9023670f4a0e3cd71c3d2738e25c70f484e32971c6528387a3a7166b8e2cd41c3d1b38995c7132a0e1e539c3ca4b8785d70f0a200251dbc1af3783526f0694e15141bc1a338325c7064a0e0c571bc12b38215c6f04aade0579bc0aeb7f2446fe470dfc8d1bc0a737e3406fb468de0519bc09f3781366f025cdea8f1bd51a37812d6f0032de24e1bc498378015001286cdcd3dbad1c375a346eb268cdcd2db952e372a506e52b8dca171b94283373476e0470dc08d1b801c37003466e686cdc93db751ab3724e6da478db44919b925b6c15c66e48ecdc90db39a4b6a0346ce682d9c939b3926b680246cf480d9c8d99b9213659386cb268cdc8fd9b91db6324e6c6484d8c8d99b91d361c586c38a0cdc8ddaeda736024c6bb692d76d09aeda0b5db406bb47ccdc8d9add1e35b9286b7248cdc8cdad12e35a25066e29ed5cd35ab8a73571426ae254d5c4999b8a7355a3a6ab46ccdc535aa5a03532446a6470d4c8d19b89fb3713b6a3680d448d19b89bb4624e69e248d3c091a312134614e69b048d32901a649234614268c25ad184a9a55a0346126693680d18495a351f346a3968d464d1a8c5a351834612466e26cd0e4f1a1c9a343818687028cdc4cd9b897b3712b66e24ecf88d19f0a634012467c288cf80619f49233e01466e246cdc07d9b80db3ba38677460cdc05d9bc9233784c673028cde1119bc1e33801466f068cdc04c004a132335e66a470cd48d1919ad333a5c6674a0c8cd599891c331234662070cc40d1919a93302446464bccba9119751a323252646494c8c9199191d32323965649ccac9099191c32323664646aca2d39945a132323464d4b8c9a4a19349232315e649470c94d019251a323152646072c8c0d40049fb1135e6226a4c44d29889a331125e63e278c7c4d18892d31da5c63b4a0c449598892931ba38637468c4493988926b1a1506222bcc5e4f18bc9a31781862f028c445698b12e3162506222acc44549888a331113e62226cc444b98880cb11938623260c440540049dae6b4f61e470c3c8d1735a5b0ca5c6194a0c32171864282e6b47614470c288d18501c30a0345cd686b9a93d8451aae6a4e60e250c1c49173525b0595c60b2a0b9a91d73521b03a4d60746cb9a9097351fae6a3b60249cc049097351d2e6a375fd69cbfad097f51f2e6a365cd466b9a53d7d126afa2455f429cbe85097d0952fa1265cd29cbdc5117b89e2f71345ee030bdc051734a5af5a5c5eb4a0b9a51d7a4a22e69435e149cbc29097851d2f23405e146cbc25357849aae69425cd26cb9a4bd73495ae69275d8468bb0061764922ec0145cd246b9a07d7340dae9a385d3460b9a05d738922e703c5cf028b9c0d17340980093a5a38bcb928e17251a2d1c5a5c34b8b8694170cae2e185c5c30a0b4715968e292d1a5e5bc8b0b791416f5202de2345a34a4b4693568d20ad1a3a5a346cb6ad416d5a42d195e5b1298b624b16c4922d195a5ad6a0b5a5716b4a82d19565a32a4b524a16a4922d193e5a3272b461356901e2d20345a30820024dd6852228a34f59e46cb3c8d5451a72cca4c59b248b324a16649228a34b5934b8b2657164ca82c985c5930a0a28d1d451a1ac824d514684b1cd4145127ac524c58a250b1449145125ac035c5806a0b00d01600ae2c23405802a0b00171605a02c005051448eaf49315e8942bd12457a050af409145121a8a23f51447ca2853d5c9272b924257226aae44b9450a72b6c5056d298ada5115b49628a14b56a6b8ad4d41450a3ab2c50565278acc9015949a28a14354f69cac493153da4aa7b4254f682a9ed0153d1f2a794e54f29aab4d0153c96aac24054f24caac90153c92aa813e550272aa04c954098aa813054f248a285094509fa8a13b5488b0a91141520262a404051426ea8ad01514182a2244514266a8493145097a8a12b53969ca72d094e51f29c94e53b680a725094e49328a12a51424ea4ad39495a1292a4e533680a4a909494a5294240528460a5c8c14a0a0296230528260a528c14a49829404052528ca4a4f94949728a126522298a444b145091a8a03f514076a3716146e2828d94c51b280a280dd461a028c130515288a2a0b14541228a03300126ca24511351af2881344d46a4a1c4d1351a528614c4d468ca145113512f26a2525072989a8919414a626a2455032a09a85793fc9e27f9344ff2589a85693ed2e27da504fb2a09a85593d49e27a9344f52589ea0613d40a26a1524d429c9a85353509f26a13d4eb49c9d69093aca72759424eb26c9a84f13509b26a1354e349c9c690938ca72719424e326c9a84d13509726f93c4df2689a84b535d2726ba424d74749ae8d935ca726b9424d726a9a84b13500ca6a01500126697ad792f5a925eb4a4bd68c99c9412f52f25ea5a4bd4ac97a9492f52725ea4a4c747097a9192f52126215c4bd2bc97a5492f4a52601344bd28c97a0a52f41280092f4a26bc944d49289a52513464a24bc944949289252512464a247c9448f52c12e2581504a22bc944569288ab2511524a229c9445292a11a2541384a228c9445092889b25112e4a203294405400495a4f84849f0888eed791ddad24da5c49b2b88eed591dda924ba344972688eed391dda5248c584918a09221312442023bb46477684918941231242461484774bc8ee9491dd2524324048647090c5011dd232412504824909045211dcaf23b9524772948f89011f11c23e14047728c8ee4b91dc94a3b83d47706200249d0c1af23a2344306a48e48d10c1a52183464304bc8dc8d10c1292362344304948609191a49e2182364672788608d51941c22e24e45c4848b88e9181a023003045c46c8b84b917096a2e0214304688ae94115ca822c1404572488605791509e22a12c4302b48a2941144a8218156449468892531134922249444490308944911240a21815244647088c4e10c0a7220a344410308844911040a21814a43c4708784e10f49421e12443028c8724f10e49621814243027c8604f50c09721a23443025a8600650c51a21801500124682ad750b42820ab554284708508d10a09c21413441569282ad150552f20aa5242225084449105524a0aa4541547482a8d9054af20e2504152a48324f10649a20a94941528a82a4e90549b00084f3ce6bc79cd490441a1e734a40e8a081c130f39a31e725e3ce4a4814090f3925203c5040709879c918f38af1e715d3ce0ac7fe8e0ffd1a1ff9383ff26879c138f38231e703e3ce07a7e48e8fc91b1f914e3f22847e44e8fcda01fa1303f32487e44d8f381e1e70363ce06a7d28e8fa51b1f494e3e92847d24e8fa49b1e70343ce05c7ca0f0f941a1e702d3db49c7b6908f6d1d1f03403db46c7b64e8f75181ee1243db26c79c0b0f38131eb83c3d706879c094f41271e82423d04747a08d8f409d1e81363ce04879c078004259b135e3626ba78e8f8f1d191e393e3c72646c4d70d89a91e0a383c14687824e0f049a1b13513bb4747768d8eec9d1dd9363bb06c6c4d40ee5a81b134d36268a76a970ed5281b125e3624ba7648d4d892e1d7b5c3af6a06c4948d89289d62363624a0750d70ea12e1d425036249c748d70e91a81d225c36248473ed70e7da81cfa5c39f4a06c48e8e69ae1cd35039a4b8734940d891b1caa5c3954a072a570e54a81b115e3622ba71c8d4e38a71c714238e25471c498d88ae1c4b5c3896a0712970e25281b11523622a2704938e09211c123a38246c7044d8d88a81be35c37c4b86f8940df0ae1be15036229c6e8d70dd1a81ba25c3744a06ecd00dd1201ba15c3622846dad70db5a81b6a5c36d4a06da570db4a81b113a3666b86ccd40d992e1b32503662b86cc540d889b1b225036209c6c41240042399c35e3386a4670d28d762819c3463384bc670948ce1251ac45033848c6a2d40d55a01a8a403536806a2500d442e19c15634f0b8670554ce02f19c05d34648868c8e0d191a1a314434627068c4d0ce0271a1a34343268670118ce01f19f93c33f2606700d8ce01719da3833b460670098ce00f19c01d0010865d2d78cc91c1992343322706644d0ba5ad196a5c32d4a065a570cb4a8174b563284706508d0ca09c1941342e96a464c910ba52f191a443234685d2948ba525174a462e94745d28e4c712718e2422e94705d28d8ba51a98bb4e3176845d28d0c4d221899283132485d2578c2d1c18834030b46861c8c0c349218594430b2685d2548c211c1842342e929460a4a0c14921749463024706048d0ba49d1749392fa49c5f4908be91d17d2362fa29c5f4508ba49c17b9282f72485d24d8ba49a97634e2ec6845d8538bbda01781302ef2485d8508bb0951761262e92685d2178ba42900083f2c08bc5cc510b022916035e2c06a4580d28b01a316025e2c04a4580928b751a1602462c02b45b2d40b65a61601562c029c580534b002f16883c2d10685a20b0b441216005a2cc4b8598940b30ae1661502c00ac580148b002316003e2c627858c4c0b001b16002e2c24705848c0b001316001e001076529178ae91c15d2342ba2705744d0a522d159b5c2b34b8566940accae1599502b30b8529158a522914a25e2ad8b055b140ab51a14a25229449a5524a0aa49214a2412944745288d8a50af1514582a28a05444d0a50a914a14d29e27853c4d0a50a094a13a29426c534130a502d14bb502974a0528158a501f14a03900106e40d17881a291480442066bc51c0d0819a9146034206694514130819a31440442064bc50c090819291420242064945028d0a042610324627d6b84fc9309f42210315e2062a44f08d09e09a13c04c20628c4ec130818a2938a5c2714a04e25709c4a810305e2060ba4ce93899d21133a3a26746c4ce53899ca113393a26726c40c1709842a13083c2610684c20b09841210305a2556a04aa9709552812aa4c2554804aa570954a812a94c2552804aa140954201030562060aa486d3890da1121a4e2434844868e890d1b12194e2432844864e89249212193624309c4861089109212202424306c40c1508f02e11e03c23c0684780b08f01211e01c2060a440c1388182690303e2360b846c1508181e917a4e22f48445e5388bca111793a22f26c40c0f08181b11585c22b0a840c0d48912711224222429c4485088909d11213620606840c0b88782e10f05421e07843c0d08181690ba4e21748442e8e885d1b10b94e21728440c0b08181310885c2110a84220f08441a10302520a49c4149088291d10523620a29c4145088181210301e2070a840c074004198f1b5e1e36a43c6d2878da31002501e34bc3f69307ed220fd9281fb2483c69687e0ae0fc1501e34ac3c69487d09c0fa1341e349c3c69287c51c0f1a461ee2503dc49078d210f195e1e32a43c65287a09e0f41341e328c3c64f478c9a8f19291e324a0020bc6f1af0de3521bc694378d186f12f0de2521bc4943789186f11c8de2311bc27c3784f47512e0ea1501bc0bc3a20b0744120de05a1cd2b839a540734a00de0561bc0a43924e07249a0de04e1bc09438c8d06f0230e085c1c10a83820b0704120de0421bc06c3780b86f0130de01e0010563725206e4a20b5b5e1b625036c4905adad0d835c1b06a03609706c0ae0d815016b6ac35c8c05ada90d52341aa2703544d05ada70b5b4a1a48b0349140690a60d214016b68c3408f0680940d012416b684338940671240ce04816b4bc2d69485ad250cb24019647032c1005ad230ca24816b2bc3244f05aca90c813c16b29431c9005aca30b593e16b27a304938609210c123a18246c30c500608a70c11421822743044d85ac9e0b593216b2622fc0e05d1270ba2421744742f40c05d11b0ba14e1772682e85085d09d0ba13616b2602e28f05c4980b592d16f2402d64945ac170b623016b05200209c449af0b41341126a42cc4d0449a50893461630882249785841208925215f0482249285742608924615b0482248e4449188ac03c11226c2aa8c05541e0891351534a022417853c1e0a782c14f0482241685292e0a525014a2b82945404482b0a284c14508828a0b0514120890521414702824e05049a08904e13e05827c0904482509da4413b4702241184d42e09a85413507826a0b04d41208904211207c2240f44481708902d12749c24e90849d1d093a3612729c24e50849c9d09412412726c2240b04949808902611204a22a9384841208aa4211f04822a8e84551b08a94e11528422a4e8465a008a93611525222a0b44541288902411203c22407400411874b5e0e96a41d2d283a5a3074a5e0e94a41d29283a523074a3a0e946c20c5403a4af08094c1012882024f04049a07495a0fe4b81fc9403a4ab0749520f94881f28e03e51a07494e0e92941ea8d03d49c0749460f22781e44d03a4a107493e0e92741d24d83a91a07514c0eb2481d45103a49900081f0bc6bc178d482f1a505e3460bc4bc1789482f12505e2460bc47c1788c82f09705e12d0da4a01b45702f02f06b83c0d706817816834d2e069a500d34801781582f029067a380cf4681781382f0250661340bc08c18e17031c2a06383c0c70681781082f01f060a300c32401821703042a05e03a0bc06c1780c82f01305e01e001036174920191af05c2380646a416c8e0191a505a24006468c1629202c52203225e0ae27815c4d01912d05435c0a86a01509702a12805415c0644ac14c480191290512380a24681444d01912703224a09c8b01391402712604e24006448c1304f02609a04c12c0644840c88f81911d04a13c06447211e53823ca104793a08f26c0c88e02349e0322360644641144f01911884194e08726810650820c9d04193608324a0c88c01f0a803e14807c2500f84801f49003e0480642bc0f49301e11c03c2300642a40ea8e01d51803214a06e2800dc4e01b89403712006f2400dc100190a3035a3006b2580c84e81a09803412006426c0c80781951803201900102e0c4110009af0300340026a40bc0d0009a502e04c00268c004978164920012520572480049280092302a02400247c0048c81441600112604e46009c0b0008928261500020bc0900f01201a02402c0020b408697010d2802195c0432a00041580f82601f04403e07807c0d00082901d23803a4680744e00082701b83c0370680041280d0a201a13800208c05c1700b82a01703c02e06805c0b00082100103e00207a0449380892101123a02246c044538088a101113a0232480444d80081e01003400207403a4c00749000103600206a0189380312100623a0176800188d8030a700a01400c2840240500309d00613600c25c018488034900060150020680120f00241600103200205c00c0d00081680101e0030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 2533 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 256 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_8 : treeBlockF 256 288 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_9 : treeBlockF 288 320 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_10 : treeBlockF 320 352 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_11 : treeBlockF 352 384 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_12 : treeBlockF 384 416 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_13 : treeBlockF 416 448 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_14 : treeBlockF 448 480 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_15 : treeBlockF 480 512 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_16 : treeBlockF 512 544 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_17 : treeBlockF 544 576 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_18 : treeBlockF 576 608 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_19 : treeBlockF 608 640 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_20 : treeBlockF 640 672 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_21 : treeBlockF 672 704 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_22 : treeBlockF 704 736 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_23 : treeBlockF 736 768 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_24 : treeBlockF 768 800 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_25 : treeBlockF 800 832 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_26 : treeBlockF 832 864 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_27 : treeBlockF 864 896 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_28 : treeBlockF 896 928 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_29 : treeBlockF 928 960 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_30 : treeBlockF 960 992 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_79 : treeBlockF 2528 2533 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nj_31_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_7 (fun _ h1 h2 => treeBlockF_at nb_31_8 h1 h2)
theorem nj_31_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_8 (fun _ h1 h2 => treeBlockF_at nb_31_9 h1 h2)
theorem nj_31_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_9 (fun _ h1 h2 => treeBlockF_at nb_31_10 h1 h2)
theorem nj_31_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_10 (fun _ h1 h2 => treeBlockF_at nb_31_11 h1 h2)
theorem nj_31_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_11 (fun _ h1 h2 => treeBlockF_at nb_31_12 h1 h2)
theorem nj_31_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_12 (fun _ h1 h2 => treeBlockF_at nb_31_13 h1 h2)
theorem nj_31_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_13 (fun _ h1 h2 => treeBlockF_at nb_31_14 h1 h2)
theorem nj_31_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_14 (fun _ h1 h2 => treeBlockF_at nb_31_15 h1 h2)
theorem nj_31_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_15 (fun _ h1 h2 => treeBlockF_at nb_31_16 h1 h2)
theorem nj_31_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_16 (fun _ h1 h2 => treeBlockF_at nb_31_17 h1 h2)
theorem nj_31_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_17 (fun _ h1 h2 => treeBlockF_at nb_31_18 h1 h2)
theorem nj_31_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_18 (fun _ h1 h2 => treeBlockF_at nb_31_19 h1 h2)
theorem nj_31_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_19 (fun _ h1 h2 => treeBlockF_at nb_31_20 h1 h2)
theorem nj_31_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_20 (fun _ h1 h2 => treeBlockF_at nb_31_21 h1 h2)
theorem nj_31_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_21 (fun _ h1 h2 => treeBlockF_at nb_31_22 h1 h2)
theorem nj_31_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_22 (fun _ h1 h2 => treeBlockF_at nb_31_23 h1 h2)
theorem nj_31_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_23 (fun _ h1 h2 => treeBlockF_at nb_31_24 h1 h2)
theorem nj_31_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_24 (fun _ h1 h2 => treeBlockF_at nb_31_25 h1 h2)
theorem nj_31_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_25 (fun _ h1 h2 => treeBlockF_at nb_31_26 h1 h2)
theorem nj_31_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_26 (fun _ h1 h2 => treeBlockF_at nb_31_27 h1 h2)
theorem nj_31_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_27 (fun _ h1 h2 => treeBlockF_at nb_31_28 h1 h2)
theorem nj_31_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_28 (fun _ h1 h2 => treeBlockF_at nb_31_29 h1 h2)
theorem nj_31_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_29 (fun _ h1 h2 => treeBlockF_at nb_31_30 h1 h2)
theorem nj_31_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_30 (fun _ h1 h2 => treeBlockF_at nb_31_31 h1 h2)
theorem nj_31_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_31 (fun _ h1 h2 => treeBlockF_at nb_31_32 h1 h2)
theorem nj_31_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_32 (fun _ h1 h2 => treeBlockF_at nb_31_33 h1 h2)
theorem nj_31_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_33 (fun _ h1 h2 => treeBlockF_at nb_31_34 h1 h2)
theorem nj_31_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_34 (fun _ h1 h2 => treeBlockF_at nb_31_35 h1 h2)
theorem nj_31_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_35 (fun _ h1 h2 => treeBlockF_at nb_31_36 h1 h2)
theorem nj_31_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_36 (fun _ h1 h2 => treeBlockF_at nb_31_37 h1 h2)
theorem nj_31_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_37 (fun _ h1 h2 => treeBlockF_at nb_31_38 h1 h2)
theorem nj_31_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_38 (fun _ h1 h2 => treeBlockF_at nb_31_39 h1 h2)
theorem nj_31_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_39 (fun _ h1 h2 => treeBlockF_at nb_31_40 h1 h2)
theorem nj_31_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_40 (fun _ h1 h2 => treeBlockF_at nb_31_41 h1 h2)
theorem nj_31_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_41 (fun _ h1 h2 => treeBlockF_at nb_31_42 h1 h2)
theorem nj_31_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_42 (fun _ h1 h2 => treeBlockF_at nb_31_43 h1 h2)
theorem nj_31_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_43 (fun _ h1 h2 => treeBlockF_at nb_31_44 h1 h2)
theorem nj_31_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_44 (fun _ h1 h2 => treeBlockF_at nb_31_45 h1 h2)
theorem nj_31_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_45 (fun _ h1 h2 => treeBlockF_at nb_31_46 h1 h2)
theorem nj_31_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_46 (fun _ h1 h2 => treeBlockF_at nb_31_47 h1 h2)
theorem nj_31_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_47 (fun _ h1 h2 => treeBlockF_at nb_31_48 h1 h2)
theorem nj_31_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_48 (fun _ h1 h2 => treeBlockF_at nb_31_49 h1 h2)
theorem nj_31_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_49 (fun _ h1 h2 => treeBlockF_at nb_31_50 h1 h2)
theorem nj_31_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_50 (fun _ h1 h2 => treeBlockF_at nb_31_51 h1 h2)
theorem nj_31_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_51 (fun _ h1 h2 => treeBlockF_at nb_31_52 h1 h2)
theorem nj_31_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_52 (fun _ h1 h2 => treeBlockF_at nb_31_53 h1 h2)
theorem nj_31_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_53 (fun _ h1 h2 => treeBlockF_at nb_31_54 h1 h2)
theorem nj_31_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_54 (fun _ h1 h2 => treeBlockF_at nb_31_55 h1 h2)
theorem nj_31_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_55 (fun _ h1 h2 => treeBlockF_at nb_31_56 h1 h2)
theorem nj_31_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_56 (fun _ h1 h2 => treeBlockF_at nb_31_57 h1 h2)
theorem nj_31_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_57 (fun _ h1 h2 => treeBlockF_at nb_31_58 h1 h2)
theorem nj_31_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_58 (fun _ h1 h2 => treeBlockF_at nb_31_59 h1 h2)
theorem nj_31_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_59 (fun _ h1 h2 => treeBlockF_at nb_31_60 h1 h2)
theorem nj_31_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_60 (fun _ h1 h2 => treeBlockF_at nb_31_61 h1 h2)
theorem nj_31_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_61 (fun _ h1 h2 => treeBlockF_at nb_31_62 h1 h2)
theorem nj_31_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_62 (fun _ h1 h2 => treeBlockF_at nb_31_63 h1 h2)
theorem nj_31_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_63 (fun _ h1 h2 => treeBlockF_at nb_31_64 h1 h2)
theorem nj_31_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_64 (fun _ h1 h2 => treeBlockF_at nb_31_65 h1 h2)
theorem nj_31_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_65 (fun _ h1 h2 => treeBlockF_at nb_31_66 h1 h2)
theorem nj_31_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_66 (fun _ h1 h2 => treeBlockF_at nb_31_67 h1 h2)
theorem nj_31_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_67 (fun _ h1 h2 => treeBlockF_at nb_31_68 h1 h2)
theorem nj_31_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_68 (fun _ h1 h2 => treeBlockF_at nb_31_69 h1 h2)
theorem nj_31_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_69 (fun _ h1 h2 => treeBlockF_at nb_31_70 h1 h2)
theorem nj_31_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_70 (fun _ h1 h2 => treeBlockF_at nb_31_71 h1 h2)
theorem nj_31_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_71 (fun _ h1 h2 => treeBlockF_at nb_31_72 h1 h2)
theorem nj_31_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_72 (fun _ h1 h2 => treeBlockF_at nb_31_73 h1 h2)
theorem nj_31_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_73 (fun _ h1 h2 => treeBlockF_at nb_31_74 h1 h2)
theorem nj_31_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_74 (fun _ h1 h2 => treeBlockF_at nb_31_75 h1 h2)
theorem nj_31_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_75 (fun _ h1 h2 => treeBlockF_at nb_31_76 h1 h2)
theorem nj_31_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_76 (fun _ h1 h2 => treeBlockF_at nb_31_77 h1 h2)
theorem nj_31_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_77 (fun _ h1 h2 => treeBlockF_at nb_31_78 h1 h2)
theorem nj_31_79 : ∀ i, 0 ≤ i → i < 2533 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_78 (fun _ h1 h2 => treeBlockF_at nb_31_79 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 2533 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 2533 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_79
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ffff00ff00
def s_32 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_32 : Nat := 0x17005713001700
def ep_32 : Nat := 0x40000004000000000000000000000600020200060000120002130012000014005410001400
theorem epk_32 : ep_32 = edgePack 0xff00ffff00ff00 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_5
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d02340861e180860218081160408101f447d01f407d01dc67701dc0740dd007401d007401d006f15bc06e0598866019805e20c6d01c0001 0x75c007a803ed001e2b80e9500022e0031401b4980d128064920030a0008480b14c002a2003060008280075c051a8026970124a00045c0062801e930018500042402cae0145500929800c180020a0034b000e9c03b420031f0038f40089c0044d0061500c09800e9c023420031f0038f40309c00c420021300109400e9e0074e003a5801d1c00e86123420892784092c1c48e0c2430031f8018f801c7a0b94f054a582251c102860053f0029d8014dc00a660712f0349581849c082460044f0022700112c0088e00443014210010fc0087600437002198010bc008560102a00213801098008460041f0020d80105c008270c34f82da5be6d1dd3686e6a4f70125b3891d90486c1a3f5cd1daca8dd2b4660054f444a700352c00a8e00d433b0a10014fc01a766913a0029b95a4d801a660052f0069580149c01a460044f1ec2700312c0088e00c4315c210010fc018761283a0021b8020d8018660042f0061580109c018460041f0020d80105c008260001f 14 16383 6 63 10 1023 21 2097151
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8409f477d01d48720dc807009c006e09a456901a40680570c5b05681570d581560154153094c051093833f3c4ad082820003140c0000c000 0x7e8d1993482d12025c7c9519144034a005241e0900f4e01d34063d788d5584e03108042601095c344038d1504c6e4c0043c6e8c1483c03901c2306c500044c500f1994401d39d34272929aa46018f80e3d684a591214e1380c42010980425030c148245e5000c40500900c18039300634034900d30520c1524050510053403d380f4d609357245018f406355a5256141561380c49031080c41031000c2a4e09ab34faad2e93479ed0e724f9892e42478a90e223f868ee12377a8cc054f765380d4b0151c0d4303508053f034ec0d3a014dd8936034cc052f034ac05270348c0c4f4c1380c4b0311c0c43031080437010d80435030bc0c2b0309c0c230307c041b0105c0c1346d34fb4501938064d038e80e36011383842080e8043646d40074c03d00044c031010a4c030a00424 14 16383 6 63 10 1023 18 262143
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60e3231818c0c606302c94b2d4e2a3111808423241900c80505280140078a3c01e00f0048c240120060c1860810208004000000 0x1130074ebcd08063e038f4044e011340c2ab2098074e01d0ae24eb69080e3e038f6d04e031080c2ab209bd34ff0d2fa347e2d0f824fdc92f5247d290f3a3fcc8ef2a37c28cc054fbe5380d4b0151c0d4303508053f034ec0d3a014dee936034cc052f034ac05270348c044f01138044d030fc0c3b030e80c37b00d80c33030bc0c2b0309c0c230307c041b0105c0c13015300d4060170044c03101c944034e00534360d1b1345e132a25ca6940055c03541a934011700c505c1328a38a08d00d38014d10834034a005245a1700c289a0925b5c94d40055c03542485c031423a4c8c911605c034e00534120d1a144828c1fa44 13 8191 6 63 10 1023 18 262143
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60e302d90bad522a9013069804c0260108a8404201a1cd006802e19700b805c024292009003841c00e007003801c00818400008 0x84803d3803a68063d7e46afa1380621004260084a01d3c07a70074dac49f5692ea123d2a4300c7e018f4031d80637a146a018ce80a7cf94b9c28f3250c029f8053b00a6e014ce5897ca92b9124f1a48c02278044e008960111c0221bf8420087e010ec021b804330085e010adf015004270084c0108c020f8041b0082e0104c02a600d400089803101701a00d3800a68f20d1dd2e3b25000ab803541d42e39a3872468034e0029a2d84401870010d00694005246f048dad71b1a80055c01aa0d6170069c0053401870d00d1912e31a5401a500149006143102401e9c01d34031eb02350089c0113406152d026 13 8191 6 63 10 1023 19 524287
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8382c5f10c06f1b86e0a5690a4290a42639826098206801e2655905c943501404c530448f230c0c 0x26ca0428406f6b93c97275284d140008b80314210204da409a4a80109261a20064c97488030a002124a358936a12491240ae4795400a991c510060c00414894690609221a200e448b249040d00212449240084803d0221184082485480034d20c0a00e3000a400190208a04093401e9c01d363124c524100c7b0e8d618a6c21450089c01134061540026 10 1023 4 15 10 1023 19 524287
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0750378dbc0de06f03607b00d21e807383981cc06603205900ba3b0b558a9c44e0270110a8804011820b82581261843c182003 0xb5cbf350be25cbd2500085c01850bb450ba13cb9134b724c018280082434038b3120b1144b112433028b3234b215cb0154af14c32038018180081400b4f00b4e00b4b00b4700b43d1342cf24fcd24bc8247c424300a3f00a3e01a3dc314fc014bbc147b81430093f0093b0093700933b612fb512bb4127ae1230084f0084e0084b00847008435d0420083f0083b00837008330082f0082b3102a0082700826008230081f0081b008170081301b4800b40a42440083c01830752448c05001828008247935caa15ca91500085c01850a32348b040a234400a4c01a44a7128a61248a05001828008240082c89020a3124880300082401b4901b4100a4e00a4da423ea22329812d921250083e870320082d7e02a008260082500824860506b1440181800814 13 8191 6 63 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0711b881b83dc06e03701b80d22e9034817ca656a33d1027453a01910b065802a093085902c01600b0030a1800a0850000a000 0xe035cdf350de15c019500085c01850af1340183800834d825cd7254b7124018280082401b4e01b4dd524dd424500a3d00a357d04e018420182a03026eb34fea34be7347e4343e324fe124bdd247dc243db23fda23bd9237d62330194fd314e0194b0194701943019420093700936009350192f0192b01927019230084f7c04e0184b0084701843018420083f0183b0183a0083702036018330082f0182b00827018230081f0181b0081701813d034dcc34500a4e00a4d01a3a01a36c2149bb1410084e0084d0084c008455e0423a03a008360084cd035000b4c01b400084c01840ce24c390380182800824ca1400084c3803837038ca3403602800b5c01b50cc340cb15cc91500085c0185035028c724cc6128c5124018280082400814c2450c114c009440181800814 13 8191 6 63 11 2047 20 1048575
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20e8074018c5c606303181803c006003001686b20d806a87501a80453cc5a4c52019000800247120090020a1000800010000000 0x1fe680fe354778a20064e1f8268018380041a3e5161f08a0ee1347b12e3d495003250f412400c14002090030608303c788922081300305001828005a7002d09e449cf024200d1f0068f5de25aee12540027006108030540182900c14018098030431034f871a5c28d1e0e6870624f82125c0091dfa486fb23f7d11dbdc8dde64660094f004a70025340327e0193b00c9d0064ddda26c0193300c978064ac0324e01923004279fc138030960084700c218061080107e0183b00c1d0020dc0a06c01833004178060ac0104e018230040f80606c0102e018136a8ae002530032800084c00c2031c4d003070008347492e3a0940012b8019506a0a6002170030a0e62387291a3384d0030700083400c943884900305000824 13 8191 6 63 11 2047 21 2097151
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc21e103081705b805c02c09600b005802c01600a4325b500a8003821c00e007002e29700a843481808c004862400e1070000e000 0x8094400c180041482b5c8ea5c8e2500045c00c500064c8ca4400c28004248a95c8a1540054c8994400c18004140074f00f4e0074d9524f94a4b9324791a430063f0063d0063b0063790235006338f94f8f14b8d9478d1430053f0053b00537005338c12f8b92b8b127891230044f0044e0044b00447004432f8420043f0043b00437004330042f0042b1d82a0042700426004230041f0041b00417004130054c00d40791340044c00c40879344605c00c380043486a5c862508595c0045c00c50789344584c84a38842347814400d38005344505c00c38004344305c8292400c28004247fa404284c81b5c813507f2408095c0045c00c504204c 13 8191 6 63 10 1023 20 1048575
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc226007001800bc15e02f01645b205902a0b500a80540278b3c09e04f0250a7ac322960cb0058022291008802871400a00014000 0x19380049a0060e00106800a449d92a0028d2724b938254004920060a25a0493615c9a8aa0064b262030008149992e4c89500325131124004124bc5725c2a80192c9680c002052c88bd63452af9af578d4a7a69b3a34aae1a3568d16b24bd5825da992e54496a9a4ad4c255a112a4fc94a7c49d3d24d9e11f4e88f6242bcf31526b0a52b85180125b3712a00c948064a26824c00925004920064851a0bc610521e8250201180105b3002a00c148060a25804c00825004120060840369000b40911220020f0030610b24400c140020921e6b92815c938a8002170030a121344005260069124a2512412400c140020900369201b41005270029364447d212320041f1800c87805400826 13 8191 6 63 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x90520222440862ee1b2b606c0d81b02e85c0a5548290520734b31602c0580b0142280500a01400dc18030006 0xa7254a7a34a3a54aea4c5993420838ada4c8a95c7b1500054c00d404805c320500044c00c40a92549c9289b1249982897824ab94eab1426c13a59136aa84eaa0422003a05836a925400d280052400c2800424a8350a5b4ca7a50a4a4ca72400055c00d508a14c7a9400045c00c504784c31840a0a5c9da3c9c1289a9249902897024589241f828a5b4ea5342a4a4ea42429da3aa3a36a314ea29426b93a58136a204ea18421f03a05036a0a5ca023c00d280052400c2800424 11 2047 4 15 10 1023 20 1048575
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe207007687b01d60ea0728b805c006002d0cea07403419a00d005c32b0d580a815402a014049c14c088783041410808400182003 0x16124cbf1a85f4d32c04b95d234ad9225009229e47801928004920060a0010497035c004ae006540010b801850a092e548950032500092400c14002093048bd80452bf9ad5f0d5af669d7a34db31a2ce8d0af24bd7825abb92b5d894aea48d66245ba11f4e88f62e2bcfa1526d0a52d45180125a01929004928064852a0bc66052218250341180105a0182900412806085f22a0019380049a2501700307000834b81ae5bc970012b8019500042e006142d4468f81504982e5b0932d46a16925000526002932e48bd7145ab722b5b514acc69d3c34db592d5a095ace49d3e24db391f5988e6b84655a2318b0af3dc5480129a01949004a2806505b2274b41364882f1941480109a0184900422806104840740c036b11ae52c952a048961244b0926588d72924a960244 13 8191 6 63 11 2047 21 2097151
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002ac57fb1f427d01e447901e017801dc17119b836a11a414b791c44214f453814dc13604cc3300cc002d0cb402a0c12602080800104001 0xd01ae67cd433c2b8019500042e6ad17b248bbbf35edf1aeee4d731c6b36e355dc1a96dcd47626a1af34dd71a2eb097b2c4bbac24ed5924e6490b2e4837c23ab411b6a0578012ba0095c00cac8025574a2a40195100ca846c53a00284dd13a5e09b684178010ba0085c00c2c8021573a0a40185100c28270138d40844803a0881b3fc501360999b350cd12e3f8501340999825c0052a2e85100327000934238240060e0010694f2405c89a1180e0032500092400c14002090014699535dc89ad664d5b2e6ab8a34eaf1a165897b2a4bb9424ebb12564c91a7e4859223ec891ec68579fa2a4dc14a5c0a30024b4032520092500c90a64178d20a44504a080230020b4030520082500c10802530032800084c00c20540d30032700093400c1c0020d2de4b80095c00ca8002170030a16a23400c9c0024d00307000834b79225b08d00126801838c281a0068f30e0500082400c9c61c4d00106801a3cc28140020931e6bd8e35ac69ab630d4ae869d3d34dc592f62894af64957a249b39234f4906ce46d752358c0af3ec549b6294b61460049ee244e80327201938c409b0024d401268019314b02f19c148880940e0460041ee180e80307201838c201b0020d40106801831be9aa5c09130268940234 14 16383 6 63 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa3e0f83e0f8368c1a3d8c2308c2308c15e5413248520408f13c0f0294a028055140501400500000 0x1298019407009c2f84d001098018402581c04c0d23a29d03142de89f6f04c93c09c6d042dd81f6e80cae06b9ad25cd48ae698543460b99f050d822e548d52fc49169244b511a37c5217a288019380049a12812024088018380041a6c0d369468bad24ecd9215f88eb6c46d1c14e810a16d44eb6826c9d04e360216cc0eb6406db0350be91c549140016b9ad2500052e007173544b9a92500042e6781434e6b9a6350004ae688170030a001c5cd212e68c940010b9a2050 10 1023 4 15 11 2047 21 2097151
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa02a80a516940a502940a016800a0028009b15c6a6f09bc06e05a45680522047051814018ec53710dc0340cc433100b832e00ac30598005 0x3479de128ee8927640a001049db238ed11a0064e3b22680083400d1e75c4a3ac249d5028004127b1177d48b5f0456f722afb4d7bd86bbeb34ef51a6e00926c64838c23df491d7a08e7ce471e6236f291af888d27e4632315e838a93905298828c0093def89d0064e403271dc1360049a8024d003262a505e3882913c1283008c0083dec01d0060e403071d40360041a8020d00306341454b1118744942826b8019380049a0060e0010696f25ce3a2f655177a46bbd0355b91a6f3cd279c68b8c341e612d72c967584ad95251d61237289171647d5f2328f8af4185480129a01949004a2806505c6274c31365002f1c01480109a01849004228061049c07417036cd122660952e06b950350004ae006540010b801850a011c0064e001268018380041a00652001288018480042200249003051c202400c967100600102801928e209200209003259c20180040a730d7b966bbab355c89a95fcd2ad668dca256d592af2493af0495c8246a892171c8fb2247b1e15e820a93845298028c0092de30950064a403251c512600492802490032429f05e370291301282a08c0082de18150060a403051c102600412802090030435035cd50ae69c543480b9a0050 14 16383 6 63 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc06e0348ba40d20690320b900c806402f8ad6a6a03501984cc06212d115849c44c0a11508064826311088804400a60500280005 0x7f8971fd250002571f905c00614001c5c7ec571fa150002171f90507dc971f62507d4570019500021720945e7ad1760a35e7b4d760a34e824d25f03427b8d060825e81c9760625c5e09656e25581494a04251808941d024d6b8915ff15e0025740095c006564009557f0548019510065412614e428508e713a3204d9f805e0021740085c006164008557d014801851006140a804e1d01085203a0700d9f235c7c4941ef35c78c8d00094c0065000084c00610000b547908d0019380024d0018380020d000b445a88d1e11387784d1db03875c0d12514e424508e613a3184d8a704e1cc1085103a0680d9e425c5008f1e0128774491da02875809150340604921e434d78cd15812396d88c52414e420508e513a3144d8a604e1c81085003a0640d9e12387808d0009340060e1d5034 13 8191 6 63 11 2047 22 4194303
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e16645990250594023c567a198165057c659196405901583530d4c0500d4004d0ca642708981211484019204c6110844005301400500005 0xd035c006d31222340021321a0403545700094c3c84d21c04c0061002335c006d30a42340021321c040868530019400c01700084c1700d21445e7b11761735a858d660a3567b0d460a346854d15d225d6bc9557224d8809261f2455d8905822395908c52a15e44054a1e14e0025340094c0065240094587450801941006500eb13a33c4d8ac05e1e814a1b04e0021340084c00612400845864108018410061005603a0880d9f23447bcd516f25c53c9400095c0065400085c006141402385a88d0019380024d0018380020d0009340060e20d0340068f20f0280020900193883c4d0008340068f20d0280020921745e859176094557a914a15356824d561434e7a8d358e23d84c8e6122355448c52915e438548ea14a3345180093d8444e8019390064e2101360024d4009340064c4ab05e1e01485504a0801180083d8380e8018390060e20c0360020d4008340060c400b5c80c94000b5c53d1720115c7f8541fb05c7dc1412813e4344c8e912a32c498aa03e1dc0c85402a07809a0335c5bc9720015c7f4541fa05c7d8141d135c5489520334e7c4d09d124d5209152714e430508e813a3244d8a904e1d81085303a0740d801c5c80457200150002171f5050 14 16383 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb45 0xa0a5c00d280052400c2800424b834c0054c00d400044c00c40 6 63 3 7 10 1023 20 1048575
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_17 (Nat.sub p 544)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x10ca4986522c3253a192850e040864274345321908400b4f8322f4191760c6ad0634e8311cc188d60c2750613683c9a4180ea0d05106036005a5be8d39f4692fa25e7d12ebe8971f44a4fa25180da73e8942002b9001507d0af3fa971fd4a0fa1527e4ae3f2541f90a0fa05e7d52e3ea941f52b8fa052005a3be2d71f14a0ea4567bdae3a9155d46bcea35d751a73a8d35d4474ea2397511c3a88d9d446af1b4d78da2ba88d1e0470f02347509d3ba4a1dd248ea1367651c3b28d1d9268ea03a754943aa491d5050ea036005a1b9cd75d14a0e7355739a4b9cd140149ee0b5e705aeb82959c149ce0a467051f3824a9c124ce212470415384061c104c00a4b675af33ad75ba27cdd1326e81f3740c99d6b8ceb52675a8b648d9b2274d91366c81d3640d99d6a0d8350675a6b3ad15ad4a0cea4e67524b52971a94a0ce95e699ae34cd419d2a4d125c689283441419d0bccf35c679a833c5719d0a400a47669a8334971916accc25c645aab22979914bac8a4e645233228f99147a00a43611af308d69846acc23526112f30894984274c213661c9a3080e985050c20360051fae917981688ba4525d1ad2fad417d698ba3565d1a72e8d35744bcba25a5d12b2e89497448cba23e0051dacd179668b4b7b5c5bd2e2cd159668a4b624c5992d2d2d41694a0b32565991f2cc8e40146e9645e4b2292c0d7161498b02444b1af258d495d4989634656d26258d152c4bc9625d550a72a85095409caa0424b12e2a49512c4b4a73505392829c9012c4ac9625550da7286d094349ca1a4250d1b28653943284a184e50c21258951404b8a023c4b1292589392c49a9623e4ed2a2588f5384b89c2544b09526a571352a8961264c52e262951312489602a4b4ae25a5512d0309602600519a2493d124969395c49ca822491d242509212444921a428f92146489235448a7a2452d1c4b88e250448a3a2450d194888912f44895a2449d132b88995444ca222448c0129c76b4f43c9a1dad2d0b4b885a5042cae1dad1d08470842343b5a19da93d0524876a4b405ae202d41012b876a473fda01fcd50ed4867e1343b51f9da8ecf88b07c4503b51b9e8970f44a87a1243b5199dc938f1248772423b8969dc494ed26c0094234da79a6d2ce84b87425034da39ca8e0e546869b4334d279c4490d34966f35c379a81bc570d348e69a4334d1f9a68ecd346e6ba5c35d2a1a68ccd449a6a24534ca70024e8ae684683502b92799c930ae49664b40324ae194d00c92a0572473152618a4a0c5248572432b8a7983140c12985714b2f5a817a970bd4a0571472e6281724f0b9268571432dd2615c4bcae256571272bd1a15e570b1248579542bca615c48c0126c3e24f1f125952570a92a03e2472989414c4907c4865123e28c921448c87c46a3e14f1f0a593a9709d4a03e14726d201349507c2864bb4425d220f84bc7c25649358249a81249107c24e4715c238aa11c5107c2464024922c9210090489248442302011a900534854804014520c0a10250081268400261f0210fa8d47d09c3e02a004270b0d3c790682c34b1d52e0ea940750b82c3471c91c0e48d0586862c24f1bc120b092c6b6b835b501ac2e0b091c58486340341611f8b08ec5846e3125c1892a0c40905846630235160a70bcd085826c2ca4e165210b21385904c2c0360042104cd3c2669629a5c14d2804cd1c5047028234099a184c93c4d0481324b125ae092d40490b8132471192608c910264861323f0991d84c8dc3e6881f25c0fd1a07c950264661e235098a7064d08324941b2300dd1806c5003248c191290cca20644842626c13a4d0bca004e914272921394109c27050900290601414409c1304c138010740134208da800493c214980124b075a003a5701d2a001247065260324a01924801243008a782c53002296093500492e0249400228e0114303d260044bc0225601127024ae0125500929801123019a100c0980208401b4200c270040a80106c0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 545 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 545 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 545 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 545 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 545 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := nj_32_17
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x1117175713571757
def ep_33 : Nat := 0x240000000000640000004000006004000440040000606020202060211121202130212021114145410541454
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 8, g_24), (m_23, s_23, 8, g_23), (m_22, s_22, 7, g_22), (m_25, s_25, 8, g_25), (m_30, s_30, 8, g_30), (m_26, s_26, 7, g_26), (m_28, s_28, 7, g_28), (m_19, s_19, 6, g_19), (m_20, s_20, 6, g_20), (m_6, s_6, 5, g_6), (m_21, s_21, 6, g_21), (m_7, s_7, 5, g_7), (m_16, s_16, 5, g_16), (m_31, s_31, 8, g_31), (m_32, s_32, 8, g_32), (m_27, s_27, 8, g_27), (m_29, s_29, 8, g_29)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_23
  · exact lb_22
  · exact lb_25
  · exact lb_30
  · exact lb_26
  · exact lb_28
  · exact lb_19
  · exact lb_20
  · exact lb_6
  · exact lb_21
  · exact lb_7
  · exact lb_16
  · exact lb_31
  · exact lb_32
  · exact lb_27
  · exact lb_29
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x91fbe46828c4adfce971dadb2a96b2319ca0670059b02654315bf356c05482644fa5130140098cbe92d4b4b4812ce08b3012ac40aa8126a80948c16dcc5806154181feb002f80001 0x275be156e1f5ac3d670f58c3d62231bc9c6b271a88c672719a04631b17c6c5e1b1746c571b1546c531b1486b6f7cdb83b6b0eda86b670ed986b6316d886b5722d586b551ad3c7b4e1ad35426f0a9ac9a670a98c7a5f0a96c52570a94cba4f0a92c4a470a90c6a3f1a8f42a3b0a8e46a372a8d42a330a8c4196f065ac19670658c195f0656c19570654c194f0652c19470650c193f064f4193b064e41937064d41933064c4192f064ac19270648c086f021ac08670218c085f0216c08570214c084f0212c08470210c083f020f4083b020e80839020e008371a0d80835360d00833020c4082f020ac08270208c081f0206c081a0205c18160204c0b4c228d09d6d0f5948c6e231b43c5e171685c560f1488b6d26da88b6622d946b5e1ad647b5222d443b4d26d285b4922d183b450ed105b410a9a42a612a9342a492a9142a4106534194906514194102134084a021240848741180845321100841020681816235bc8d6e235ac3d6a0f59c3d662358dc562271bc7c6b0f19c3c631b17c6c5e1b1748b6f22dac9b6a22d9c8b6622d8c6b5f1ad786b5d1ad3c6b4e1ad2c6b491ed0c7b4222d04ba6f0a9ac9a670a98c8a5f129742a5b0a9644a57129542a530a9447a4f0a92cba470a90c8a3f0a8ec4a370a8cc196f065ac19670658c195f06574195b06564195706554195306544194f0652c19470650c193f064ec1937064cc192f064ac19270648c086f021ac08670218c085f02174085b02164085702154085302144084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c7d6f275b87d6b0f59c3d630f5888c6f271b89c6b2319c9c63271886c5f1b1746c5b1b1687c571f1588c551edbc3b6e1edac7b6a1ed9c9b660ed8c3b621ad7c6b5e1ad746b4f1ad386b4d269bc2a6b2699c2a631e97c2a5b1e95c2a532e93c2a4b1291c2a431e8fc7a3d0a8ec2a391e8dcaa350a8cc2a31065bc196b0659c19630657c195b0655c19530653c194b0651c1943064fc193d064ec1939064dc1935064cc1931064bc192b0649c1923021bc086b0219c08630217c085b0215c08530213c084b0211c0843020fc083d020ec0839020dc0835020cc0831020bc082b0209c08230207c081b0206808170605808130f5b42d690b5942d612b1b89c6d271783c5222db46b6922d946b61269b82a6d0e9b02a690a9942a620a9842a5a269587a4e0a9342a450a908aa3e0a8c8196d065a4196506584192d06494086d021a4086502184082d02094081a060585c68131904b6c0ada02b640ad802a382a8d008683a1900838360d05c6e17189645a2f1582b6e0ada85b660ad887b5e1ad686b561ed485b4e16d342a4d0a9142a3d0a8e42a350a8c4194906504193d064e41935064c4083d020e40835020c4081a060583b44021a0c864591a04c642adb06b6854d905b600a8e0aa34021a0e864020e0d8340b5bc2d6e0b5b49c6f271ac3c670f18cac5f2b1749c5b0f164ac57651543c530f144bb6f26dac9b6760d8c4b5f12d74ab5b5cd64ab5712d54ab5316d449b4f50d2cbb4726d0c2a6b0a9a82a690a99c9a660a98c2a610a95c9a560a9542a4f269382a4b0a91c2a430a9082a3f2a8f82a3b0a8dc2a330a8c8196f065ac19670658c195f06574195b06564195706554195306544194f0652c19470650c193f064ec1937064cc192f064b4192b0649c19250648c086f021ac08670218c085f02174085b0216808590216008572a15808553a150085302144084f0212c08470210c083f020ec0837020cc082f020b4082b0209c08250208c081f0206c081a0205c18160204c0a3c271a89c66271789c5216db82b6a0ad982b621ed786b5a1ad587b5226d389b4d269b82a620a9689a560a9342a450a8f42a390a8d42a31064f41939064d41931020f4083a020e40838480d80835320d008310206818160b5bc2d6e0b5b49c6f0f1b49c6b1f1a43c670f1949c631f1849c5f2716c3c570f14c9b6f12db49b6b26da44b6712d949b6344d849b5f26d6c9b5726d4c9b4f26d2c9b4726d0c2a6f269b82a6d0a97c9a5e0a96c2a590a94c2a520a9442a4f0a92c2a4a0a91c9a460a90c2a3f0a8ec2a370a8cc196f065b4196b065a4196706594196306584195f0656c19570654c194f0652c19470650c193f064ec1937064cc192f064ac19270648c086f021b4086b021a4086702194086302184085f0216c08570214c084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c0a3c271a89c661f1787c5216db89b6a26d985b620ad782b5a1ad582b521ed387b4d269b82a620a9687a560a9342a450a8f42a390a8d42a31064f41939064d41931020f4083a020e408383c0d80835320d008310206818161f5bc7d6b0f59c3d631f1bc3c6e1f1ac7c6a1f19c9c660f18c3c620b17c2c5e0b1749b6f26dac9b6726d8c7b5f1ed6c7b571ed4c4b4f12d347b4b38d247b4712d147b431ed042a6f269b82a6b0a99c2a630a9882a5b0a9682a590a95c7a560a94c2a510a91c7a460a9142a3f0a8ec2a370a8cc196f065ac19670658c195f0656c19570654c194f06534194b06524194706514194306504193f064ec1937064cc192f064ac19270648c086f021ac08670218c085f0216c08570214c084f02134084b02124084702114084302104083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c9d6d0f5949c6e2b1b43c5e0b1682c560b1489b692cd848b4d16d248b4516d042a6d0a9a89a660a9947a5e0a9482a4d0a9282a49269182a450e9102a412a8f82a32065a41961065341949065141941064b41925021340849021140841020b4082502068181612d50c84c021002c500f9e0b670131b0746028db05b682ad905b600ed7093540a8e0aa343a1b00860020e0d8340ed10bc6e1d1886c5a1b1585b6e26da89b6616d886b5e0ad682b560ad486b4e1ad342a4d0a9142a3d0a8e42a350a8c4194906504193d064e41935064c4083d020e40835020c4081a060584c6c1b1802b6c0ada04b640ad802a382a8d0e86c021800838360d0ad6f2b5b89d6b0f5a83d670f598ad63315889c6f1f1ac3c670f18c2c5f0b1782c5d2edbc9b6b26d9c83632ad7c4b5d2ad6c6b5912d5c4b552ad4c63511ed3c534b2ed1c7b430a9bc2a6b0a9a82a67269982a630a97c7a5e0a9742a4f1e9382a4b0a9242a430a9082a410a8fcaa3e0a8ec2a370a8cc2a32065bc196b0659c19630657c195d0656c19590655c19550654c19510653c194b0651c1943064fc193b064dc1933064bc192d064ac1927064941923021bc086b0219c08630217ca85e02174e85c0216c08590215c08550214c08520214408500213c084b0211c0843020fc083b020dc0833020bc082d020ac08270209408230207c081b0206808170605808132edb09b6826d905b602a9b02a601ed70ab582ed507b500a960aa540d5bc256b0f59c3d63231bcbc6b2319cbc632317cbc5b2315cbc532adbcbb6e2adac9b6a2ad9c9b662ad8c5b622ad7c7b5e2ad6c6b5a2ad5cbb562ad4c7b520ad3c2b4e0ad342a6f2a9b82a6b0a99c2a630a9882a5f0a96c2a5a0a95caa560a94c2a4b0a9282a490a91c4a460a90c2a410a8dc4a360a8d4196f065ac19670658c195f0656c19570654c194f0652c19470650c193f064f4193b064e41937064d41933064c4192f064ac19270648c086f021ac08670218c085f0216c08570214c084f0212c08470210c083f020f4083b020e40837020d40833020c4082f020ac08270208c081f0206c081a0205c18160204f045fb516c3c570f14ea35fa4d6e635790d4e234f78d2db34768d0d325f0a96d02570a94cd24f0a92c42470a90c123f0a8ec4a370a8cc195f0656c19570654c194f0652c19470650c193f064ec1937064cc192f064ac19270648c085f0216c08570214c084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c003f 18 262143 7 127 11 2047 18 262143
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x81ba606017d489c1e770209ad275e3a5446948d09043e31fe4b4271f7b45ebe091d41897046380023 0xf5bc3d6e0f5b43c6b0f1a83c690f19c3c660f18c3c610f15c3c560f1549b6f26dac9b6726d8c9b5f22d749b5b26d649b5722d549b5316d447b4f26d2e134926d1c7b4326d049a6f0a9ac9a670a98c9a5f2a9742a5b0a9649a57269542a530a9447a4f0a92c9a470a90c323f0a8ec4a370a8cc196f065ac19670658c195f06574195b06564195706554195306544194f0652c19470650c193f064ec1937064cc192f064ac19270648c086f021ac08670218c085f02174085b02164085702154085302144084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c0a3c0f5b83d62271a89c661f1787c5216db83b6a0ed983b620ed783b5a1ad583b521ed387b4d2a8f42a392a8d42a31064f41939064d41931020f4083a020e40838bc0d80835320d008310206818160f5bc3d6e0f5b43d670f5943d630f5883c670f1983c650f17c3c5e0f1749b6f26dac9b6726d8c7b5f1ed6c7b571ed4c7b4f16d347b4bb8d247b4722d147b431ed049a6f0a9ac9a670a98c7a5f0a96c7a570a94c7a4f1e9342a4b0a9247a472a9142a430a904223f0a8ec4a370a8cc196f065ac19670658c195f0656c19570654c194f06534194b06524194706514194306504193f064ec1937064cc192f064ac19270648c086f021ac08670218c085f0216c08570214c084f02134084b02124084702114084302104083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c0d6c229b03d6d175a43d65175848c6e231b49c5e0f1488b6e0edb43b6c1ada43b651ed886b6126d685b561ed388b4d22d147b422a9b42a692a9942a61065b41969065941961b01b8086d321b00869021940862021840860020681816175bc5d6e175b49c6f271ac3c670f18c8c5f231748c5b0f1648c57ad1543c530f1448b6b26da88b6916d9c5b6616d8c5b6116d5c5b5616d548b4f22d388b4b22d1c8b4326d08ba6f0a9ac9a670a98c4a5f129742a5b0a9648a57129542a530a9449a4f0a92cba470a90c8a3f0a8ec4a370a8cc196f065ac19670658c195f06574195b06564195706554195306544194f0652c19470650c193f064ec1937064cc192f064ac19270648c086f021ac08670218c085f02174085b02164085702154085302144084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c9d6f275ac3d670f58c8c6f271b88c6d1719c5c651718c5c622317c9c5b271688c57271589c5316d9c5b6616d949b5f1ed783b5b0ed689b570ed589b531ed485b4f16d385b4d269bc2a6b2699c2a632697c2a5b2695c2a532e93c2a4b1291c2a43268fc9a3d0a8ec2a39268dcaa350a8cc2a31065bc196b0659c19630657c195b0655c19530653c194b0651c1943064fc193d064ec1939064dc1935064cc1931064bc192b0649c1923021bc086b0219c08630217c085b0215c08530213c084b0211c0843020fc083d020ec0839020dc0835020cc0831020bc082b0209c08230207c081b0206808170605808131f17c7c5b1f15c3c5316d7c5b5e16d6c0b5716d4c5b520ed3c6b4b1ad286b471ad186b432697c2a5b2695c2a531e93c2a4b1e91c2a43228fc2a3b128dc2a330657c195b0655c19530653c194b0651c1943064fc193b064dc1933064bc192b0649c19230217c085b0215c08530213c084b0211c0843020fc083b020dc0833020bc082b0209c08230207c081b0206808170605808132717c1c5b0715c1c5326d7c9b5b26d5c9b5326d3c9b4b0ed1c3b432297c1a5b0695c1a531693c5a4b0291c5a43228fc8a3b228dc8a332e57c295b2e55c29532653c294b2651c2943264fc293b264dc2933224bc292b1249c29230217cc85e0216c08570214c08520213c084b0211c0843020fc083b020dc0833020bc082b0209c08230207c081b0205c0813175bc5d6e275b45c6f171b83c6d0f1b05c6b171a43c670f1945c63171887c61a11809c5f2716c3c570f14c5b6f16db88b6d16d7c5b5e16d6c5b5916d4c5b5216d448b4f22d2c9b4a22d1c8b4622d0c5a6f169b84a6d129b02a6b0a9a44a67129942a63169882a610a9809a5f0a96c9a570a94c9a4f0a92c9a470a90c8a3f0a8ec4a370a8cc196f165b8196d9c5b0196b065a4196706594196306588196106580195f0656c19570654c194f0652c19470650c193f064ec1937064cc192f064ac19270648c086f161b8086d3e1b0086b021a4086702194086302188086102180085f0216c08570214c084f0212c08470210c083f020ec0837020cc082f020ac08270208c081f0206c081a0205c18160204c8d6e0f5a83d66235889c6e0f1885c5e171745b6a16d986b5e1ad743b591ad546b520ed443b501ad386b491ad086b412a9742a592a9542a51269349245065741959065541951065341945021740859021540851020681816275bc9d6b0f59c3d63171bc5c6d171ac5c6a1719c5c66171948c5f2717a045b2315c9c53271485b6f22db85b6d16d7c3b5e16d6c5b5a16d5e53560ed4c3b5216d3c9b4e16d35826f0a9ac9a670a98c9a5f0a96c82570a94cba4f0a92c4a470a90c5a3f168f42a3b0a8e45a372a8d42a330a8c4196f065ac19670658c195f0656c19570654c194f0652c19470650c193f064f4193b064e41937064d41933064c4192f064ac19270648c086f021ac08670218c085f0216c08570214c084f0212c08470210c083f020f4083b020e80839020e00837160d80835360d00833020c4082f020ac08270208c081f0206c081a0205c18160204c7c5f1f16c3c570f14c9b5f26d6c9b5726d4c7b4f06d2c1b4706d0c8a5f2296c8a572294c0a4f1a92c6a471a90c1a3f068ec8a37068cc995f0a56c99570a54c794f0a52c79470a50cb93f0a4ecb9370a4cc892f0a4ac49270a48c085f0216c08570214c084f0212c08470210c083f020ec083a020dcc836020cc082f020ac08270208c081f0206c08170204c7d6f1f5ac3d670f58c6c6f0f1b86c6b171a86c67271983c630f1886c5f1f1786c5d22dbc8b6e22dac8b6722d8c9b621ad6c6b5a1ad646b571ad586b531ad446b471ad188b45269bc2a6b2699c2a631e97c2a5b1e95c2a531293c4a4d0a92c6a4a0a9242a481a91c6a46129144a440a90c2a41228fc2a3b128dc2a33065bc196b0659c19630657c195b0655c19530653c194d0652c194a0652419480651c69460651631440650c1941064fc193b064dc1933064bc192b0649c1923021bc086b0219c08630217c085b0215c08530213c084d0212c084a0212408480211c68460211508440210c0841020fc083b020dc0833020bc082b0209c08230207c081b0206808170605808130f5b83d6d271a89c661b1746c5a271588c551adb43b6a0ed983b651ad743b5a0ed583b550ed507b4e1ad34083a1a0d8081a060585c7c0f1d07c5c0edb06b6426d703b4c0ed203b440ed000848361100838360d05d6e175b49c6d0f1948c5d0f1648c550f1445b6a16da45b6616d845b5d16d683b590ed605b5616d543b511ad386b422a9742a592a9542a51065741959065541951021740859021540851020681816 18 262143 7 127 11 2047 18 262143
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_33_1 (Nat.sub p 32)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xc5fbc1b5cd2418b7606eae2a82d7c16b73c609cb602d5e56ac0b538ca202d3dfadcfc637db702d2dd08ce56205a382d0d48aaa36351acab1a156c8a34b052fa40d916c20a573c1b1cd24149e2d62273812db096a82b631e310ad4456960a470ab7855ac147e003f 6 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 49 bds_33 (dagTraceF fullMask rootStock 9 f_33) (cur_33 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 49 (dagTraceF fullMask rootStock 9 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 49 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 49 (dagTraceF fullMask rootStock 9 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 49 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 49 (dagTraceF fullMask rootStock 9 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 49 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 49 (dagTraceF fullMask rootStock 9 f_33) cur_33) i = true := nj_33_1
theorem lb_33 : LowerBin fullMask rootStock g_33 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.and, [5, 4]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.and, [15, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3970492584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241320 * 2 ^ 32 + 3970492584)) (11 - 1) := by
  rw [show canon fullMask (4008241320 * 2 ^ 32 + 3970492584) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_123304

theorem PEqualNP.Outside.L_meta_123304 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3970492584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3970492584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123304.table2_from_lowerBin (4008241320 * 2 ^ 32 + 3970492584) 11 PEqualNP.Outside.L_meta_123304.root_lb PEqualNP.Outside.L_meta_123304.wg 16 rfl PEqualNP.Outside.L_meta_123304.wfits PEqualNP.Outside.L_meta_123304.weval
