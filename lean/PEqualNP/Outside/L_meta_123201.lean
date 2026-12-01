import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123201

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

def m_1 : Nat := 0xa0a00000a0a
def s_1 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_1 : Nat := 0x20000020a
def ep_1 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a00000a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa0a0a0a0a0a0a0a
def s_2 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_2 : Nat := 0x20000020a
def ep_2 : Nat := 0x208000000020000020a0000000200000008000000000000000000000002000002000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa0a0a0a0a0a0a0a g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_2 : ∀ b ∈ bds_2, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xc0c0c0c0c0c0c0c0
def s_3 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_3 : Nat := 0x40004000c0
def ep_3 : Nat := 0x400080000000400000008000000040004000c0000000000000000000000000000000000000004000400000
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c0c0c0c0c0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xcc00cc00cc00cc
def s_4 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_4 : Nat := 0x40044004400cc
def ep_4 : Nat := 0x40008800000040000000880000000000000000000400000000000000000000000000000004004400440000
theorem epk_4 : ep_4 = edgePack 0xcc00cc00cc00cc g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xf000f000f000f0
def s_5 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_5 : Nat := 0x100050005000f0
def ep_5 : Nat := 0x4000a000000040000000a00000000000000000000000000000000000100000000000000010005000500000
theorem epk_5 : ep_5 = edgePack 0xf000f000f000f0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xaaaa0000aaaa
def s_6 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_6 : Nat := 0x2000022aa
def ep_6 : Nat := 0x22a800000000000000000000000200000088000000020000000000000002000022000000000000000000
theorem epk_6 : ep_6 = edgePack 0xaaaa0000aaaa g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf0f00000f0f
def s_7 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_7 : Nat := 0x5070000070f
def ep_7 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_7 : ep_7 = edgePack 0xf0f00000f0f g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff00ff00000000
def s_8 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_8 : Nat := 0x15005700000000
def ep_8 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400000000
theorem epk_8 : ep_8 = edgePack 0xff00ff00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cc_8_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_8_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_8_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_8 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_8_2 (Nat.sub p 64)) (cc_8_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_8_0 p) (Nat.blt p 32)
def f_8 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 64 bds_8 (dagTraceF m_8 s_8 5 f_8) (cur_8 0) s_8 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_0 : treeBlockF 0 32 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_1 : treeBlockF 32 64 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
theorem nj_8_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_8_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_8_1 h1 h2)
theorem nc_8 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := nj_8_1
theorem lb_8 : LowerBin m_8 s_8 g_8 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xffff00000000
def s_9 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_9 : Nat := 0x155700000000
def ep_9 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_9 : ep_9 = edgePack 0xffff00000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cc_9_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_9_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_9_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_9 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_9_2 (Nat.sub p 64)) (cc_9_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_9_0 p) (Nat.blt p 32)
def f_9 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 64 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_0 : treeBlockF 0 32 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_1 : treeBlockF 32 64 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
theorem nj_9_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_9_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_9_1 h1 h2)
theorem nc_9 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := nj_9_1
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xaaaaaaaaaaaaaaaa
def s_10 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_10 : Nat := 0x2000022aa
def ep_10 : Nat := 0x22a800000002000022aa0000000200000088000000020000000000000002000022000000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaaaaaaaaaaaaaa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 5 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccccccccccccccc
def s_11 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_11 : Nat := 0x4040444044404cc
def ep_11 : Nat := 0x400088000000400000008800000040004000c8040404000400040000000000000000000404044404440400
theorem epk_11 : ep_11 = edgePack 0xcccccccccccccccc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_4, s_4, 5, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1531e288e35c03a803971b4a0d05c64282c0817030a81402262411106b80750072e1e940e2b869502890160b090481820071c0a8c020201920089201d3e069c074b03a381d0c0e840e4f07258391c1c86063f031d818dc0c66f94f74a5b051d4286053f029d814dc0a660d2f0697034ac1a4e0d2306912613d109660472021810fc087604370219830bc185c0c2b06138308c1844381f180d8805c1026001f 13 8191 6 63 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd2ed22c2ec22 3 7 3 7 10 1023 12 4095
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 33 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 33 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 33 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 33 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 33 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 33 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f0f0f0f0f0f0f
def s_12 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_12 : Nat := 0x50505070505070f
def ep_12 : Nat := 0x208000000020000020a0000000200000008000000000000000000000002000002000505050405050400
theorem epk_12 : ep_12 = edgePack 0xf0f0f0f0f0f0f0f g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f0f0f0f0f0
def s_13 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_13 : Nat := 0x10101050105030f0
def ep_13 : Nat := 0x4020a000000040000020a000000040004000c0000000000000000010101000100030001010105010500000
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f0f0f0f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 5 f_13) (cur_13 0) s_13 5 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 5 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff00ff00ff00ff
def s_14 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_14 : Nat := 0x150057005500ff
def ep_14 : Nat := 0x4000a800000042000000aa0000000000000000000400020000000000100002000000000015005400550000
theorem epk_14 : ep_14 = edgePack 0xff00ff00ff00ff g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8), (m_5, s_5, 5, g_5), (m_4, s_4, 5, g_4), (m_0, s_0, 4, g_0)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_5
  · exact lb_4
  · exact lb_0
theorem sub_14 : ∀ b ∈ bds_14, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c022828906240890210583060c08301f465b896c05b016c05b016c05615580560140650013824e013414b08b5e01b0001 0x185100a9e09a4401a4803940489a00d4802a9834510312e0154c172880c4d0020c0b01402a982652848a30043d0086a010b402128f35e01ea403d280fa30ea5a1c4ac038f8071e8123501c643657864ad0c156152a4055380ea68154c03a940751850a28894402a84034d8089a80d2e01a5a0113402228043d0086a01074020c80415008221ad700ba80625c0b0b8011400b2604a44064680349002140402402ea00c94007280154c00a781ed7839ad05356076a405d380fa501f4602e8403968152b0164e01c84048f8071e8215a032ac034f8069e80d2e022520348806908044d0088a010f4021c8043500862010b40212ce34f02e972cd1c0ba1c8a4f01c971691c07218163f01c76078dc0719c314f7d296c851cf4a18153f2e2763e4dc0a9980d2f102560249c06918044f008960111c02218043f0087a010ec021b8043500866010bc02168042b0084e0109402118041f008360105c02098001f 14 16383 6 63 10 1023 19 524287
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a219a4640988260097c15f017425c057005c015c5560558056014062e88b802e00b802e00b802914a4029008c6230084221008011e0801e 0x238a6c614a8a28d10516181ec20358205afc096f12ecd25ac44ad80956f8af5e15d0529d7453414a63314ab828d6c516c8a2029420327d5c4f40c9e1513aac26d4c4d6889a01932a025d344b40426808450107a020d4040e8081a0103202062400b008157c0280204558a20193c624680a49015a83012405290064f1c09a2b35c48288064f1a89a0081868028064f188a5301460107a020d4041680825788bc0b14815a683b45764b4e8958152702a4d4048a0a909c8af3715a6c2accc54814a3201450327c0e4f40c9e0393a0726cc84d5789a019320525c0a4b40426808450107a020d4040e808190102a0204559ae2a25c034a0a4170042824344034709c8d0149a008384c06890d400d2802b5001298064f16a2f2c45a508ac9514815ad233564069c0ad341d2681a490748a069040d1c81a31442b48455814a70294d0527c804e41499029310109a021240422808410107a020d4041680825 14 16383 6 63 11 2047 19 524287
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd556a126903d9e0cd64321909e4c1b8d068341309048241202e10080402010048201001 0x3548e0a245101e795534010c4c0501699613ca89a4f4b004312c149ea55a518047a02350116808941e9961440c9a008625029554ca8a201cf272580218920a4e52a928c023d011a808b4044b3d449c9a00c9230291c5c98264b112507924348c160087200490034 9 511 3 7 9 511 17 131071
def cc_14_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf235b7ab0b580a424d16681340902c8022091007e2be05e82f407a03d01e80e056e0b701b80d816c032103581800420200004000 0x294c241440193c06134008187f0148525e8425d702554d2523b24a222461d23a0423682156701550294e3714a81146029420193e1913a80136019327e12e4d12d0084d008450083d008350082d008250081d00819008150081102b5c7825c732506f05c008500083d008350082d008252b35c7725c03a506e05c0085001b5c7825c772506d05c008500083d008350082d008257335c03b500c25c6c05c0085000b5c0095c00c5c6f25c6e2506d15c6c1506814c6814c6a24e692426714e661427045e5045d7c35e7b35d7a35c02b59283557935202b5102b507625e7525d7425c01a590a2557225201a5101a507115e5f15d7114e7014962142601413a13a211361c12a031266b05e0085d6505c00859008550085200851008500084d008450083d008350082d008250081d008156315c5a13452124450146115c44014 13 8191 6 63 11 2047 20 1048575
def cc_14_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb802cc59772542940640490023c16f81bc06f01bc06a1539c4d0524447091c046049a02600902240088208681c1060418000180000000000 0x2b34c9f24c01a409e04c0084002c5e02c5d02b5a02b599b35602b519b34602b4503a4d01a4903a4501a4101a3901a312d14da01499d145331413c139029310084d0084900845008410083d008350082d0082500b5c01a5001c5c0084d008450082d008252414402c5e02c5d9b35e02b5d9b34e02b4902b4202b419a25e03a5d9925c01a5903a5503a5201a5101a5002a3d03a359815d3715928155971510293d231350085d0085900855008510083d008350082d008259434c02b400c24c9304c0084001c5e01c5d03b4d02b4903b4502b4101a5a01a598e25601a518e24601a4502a3e01a320f14d9514992145151411e129019210084d0084900845008410083d008350082d0082502b5c0083d008350082d0082500b5c02a500613401c5e01c5d9035e03b5d8f35c02b5903b5503b5202b5102b508e25e01a5d8e24e01a4901a4201a4101a3a03a368d15d191590a1558c1510192d051250085d0085900855008510083d008350082d008258a25c01a508835c02b507e45e5e45d2d34d02b498934502b410f24d01a498724501a418515a84159711565e15171146821450085d008550084d0084900845008410083d008350082d0082563144611542b35c02b500c25c01a508305c00850 14 16383 6 63 11 2047 20 1048575
def cc_14_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_14_5 (Nat.sub p 160)) (cc_14_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_14_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_14_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0x4e9499e4993c13274a280b4f9769d2e97a5d2e4b95d972a202d1e48a4c9b4c93099245140527c635e8c6b91893a30aec61510148f149721da2c435c8748a0253df92f3f25d830b8fc559f8a33f1367f028fc4b804a5b2b5e656bacad7195a93ba5c774a0ca979952eb2a5c736b8ca94994a7329496c4b8d8941b0ae36150650bccc93999213414c6629ccc509942e00947632b87c95984ae1f2553e2bc7c574f8a69f1463e28ab4518f8a22c1443e27a7c4d950a62a1443e26aa4518f89a1f12e4e2889c4d0f896a484c49088920f1241a1f0163f29a7e528fca31f9453f07a7e0d4fc16a00343f04a7c05004a197c5e2f4b45e958bcaf1c1342f2b45e558d09a1a0142f2a45e4d4c0a5181462f268024ec822f1045a296b852970a42e10456264684c0d0822912350206ac4056880ab101390126e22d78452d08a56112bc3451044ad08956162882c05044a908945122942451844a20092b026bc04d682dae05a5c0b0b804d58212204024026a40c940092b0115a022ac044a404938001f 8 11
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 161 bds_14 (dagTraceF m_14 s_14 7 f_14) (cur_14 0) s_14 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_2 : treeBlockF 64 96 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_3 : treeBlockF 96 128 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_4 : treeBlockF 128 160 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_5 : treeBlockF 160 161 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nj_14_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_1 (fun _ h1 h2 => treeBlockF_at nb_14_2 h1 h2)
theorem nj_14_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_2 (fun _ h1 h2 => treeBlockF_at nb_14_3 h1 h2)
theorem nj_14_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_3 (fun _ h1 h2 => treeBlockF_at nb_14_4 h1 h2)
theorem nj_14_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_4 (fun _ h1 h2 => treeBlockF_at nb_14_5 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 161 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := nj_14_5
theorem lb_14 : LowerBin m_14 s_14 g_14 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xffff0000ffff
def s_15 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_15 : Nat := 0x1557000037ff
def ep_15 : Nat := 0x22a8000000000000000000000042000000c8000004020000040000001002000032000000155400000400
theorem epk_15 : ep_15 = edgePack 0xffff0000ffff g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 6, g_9)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_15 : ∀ b ∈ bds_15, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 6 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffffffff00000000
def s_16 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_16 : Nat := 0x1515155700000000
def ep_16 : Nat := 0x42000000000000004200000000040404020000000010101002000000001515155400000000
theorem epk_16 : ep_16 = edgePack 0xffffffff00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_16 : ∀ b ∈ bds_16, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 6 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x6666666666666666
def s_17 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_17 : Nat := 0x404044604442666
def ep_17 : Nat := 0x40222000000042000022220000004200400040040404020400040000000000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x6666666666666666 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac05602b01580a425202883440a205102881440a204d126813409a04d025852c09604b025811c48e046063011808a0a9700d0001 0x3c1300e8440380f00d8340320e00a85c0281500983c0240d00713001a0c00585c0141500484c010110018240060501d23e0728c81b15a0685581894a0605181793e0564c80292d0044a81412604a4941185e0401680f8560341480c04e02e1280b0460221080803e01e0e80603600e0c80302e00a0b40201e0040760d34f7ecd2df33477aed0de324f77092dcf24771e90dc023f6ce8eda823764a8cd8214f5e852d759475aa50d5c13f5424ed461374e24cd2d12f47c4ad0e1273e048cf384f3a212ce404734610cc703f2f00ecad8372740cc9182f2180ac6d82715008c4501f0da06c1d81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc5983112bc54098930241404800f09e0382608c01802c2580a08e31c0380510a01401883004108010001000 0x1fa30060b1ea30060b33a5ecc96b1a56c494af24eba92ac246ae90ab23eaa8ea9a39a48e27a369c8ca6231968c2415e8c549e12e084b6185e80149f02e0c0b5f01e7806540124a04571301c091c1206e49120146a171992064490c8145a4d169205c8c161441a0515230520b13a304c0b12048440b1081c 11 2047 5 31 10 1023 18 262143
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9ec361b0d86c2e970b0d82c151a8542a12390481e678381c0a450209008022100800400 0x3091c60234be06971162da285a24cb2481508f2a09e4d23ca2279400f1e91e4d13c7e0792493a39214404e84084fc0b9e814aa0224e043285224890472308a2911048211184102c 9 511 4 15 11 2047 19 524287
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782a2d40a81502a05409c738260ca1941282314228404e090120240480900850841002000200000000000 0x100131fc223f03c7d06848071e01e3b834190381a071449e3904c710889a8e1511844a3e884650e57a18a94292e8425a7849408914185e820b502159f0293d84e7a094f2119d8213a83e74074e60d9c019378263c04adc078080eb63486b688d4921a522340444a2488a051952e32250 11 2047 5 31 10 1023 19 524287
def cc_17_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb83702e05c0ac7582b0560ac150690d20a4138a60cc0943206404611f8304600a11021842084004200400000 0x44542711c4da345f0681c4b1401e4902441028d01717c26280248c0894c97a95295015e9f2b53c55a74a94d14e992953051a5ca14b13e95275284da4c993712e0525b2216a402b4784a8e08d1a0fa2c194282a840527c09814109f0166f02aa2090d42210814290284c091281210850 11 2047 5 31 10 1023 19 524287
def cc_17_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf07e03b0f60ec1d83a0f40e437aaf05e0bc160ec0580a8550281500a013088f1001c2304600c018030012801 0x168132bc1e5501c2d04172082dc905e929bc2437613ae8215782daa0557009ad812c601e2c02568132cc1e5901caf088060d1511806820aa08806053691ceca31d82bdae54ab89ed493ad426da24d62c9715922d00bd9616b242b62852c409d8613708266004abf08d7c116d42258842b007d5c0f6b4173802aac04c0e08aac0f5481da70904449291a451b44a249142911a02222814 11 2047 5 31 10 1023 19 524287
def cc_17_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe45c837133e602a8d40a42442880e19a134050ca0140280500a00c4180284500a014010c2002104008000800 0x193c6f8306ea300183c83b5e8335a8135680b527f34e7eb4a7c3467bb427b25a7a25679a4a78a466e23e55a3d7813e7793d7713c4a939279357693276131739307284a700466f03e5803d6f02e6e0296a022688215e844171305e0442a0245d8345d044650145c8346b1305c0446a83c5b83469a305b0446903c6784c670446682c66024650506404c638446303c6084460844 11 2047 5 31 10 1023 20 1048575
def cc_17_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x88a208822088220791c26c5b06498160153505405011344110441104046a18051140411003100c00 0x8009c3fc4d1f88b0fb4507d0a63e4501e4468e4024758983d4941d4240e9130791203a0481c60680e13c6e91e1444f1be078e2024759253a8919d2474e82367301d3840d9be05cdd0296b01134c085cc260e201071092390901c6268e1020 10 1023 4 15 11 2047 21 2097151
def cc_17_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb83686d05a0b4150ea0540a8138e60cc0981286314608830088c100200400800841002004008004600400000 0x6a824690348d82c8d0246501c8b84c8b0447a83459038790342893c0713026a385a04c608449123990a319014a8f9468f13e8e93d6e135549328e05e8c85a8c0568a8528a04e8984a8904688842880366e0358782e3a02a87026078228681e5481d85b488534484948841448295c821508185c7aa34 11 2047 5 31 10 1023 20 1048575
def cc_17_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08c08825985615605415215205205204c34c04c04c04634604414404404214204013e13e03c105c021020001000 0x9e03401814a494d9d94aac946ab945ab05ea805aa7856a5852a504ea484da403ea383da303c8883aa2836a2035a0034588329f82e3b02a9f026088229e81e9d81d632349c05059a349a34899b44632489815c979508185c59a38720242803c81944928349cb5a9bb569b34a9ab469925e98a5a9725696a529624e95a4a9524694a4286a3e5723d2b12d9412993925499219305e920528f03a8e8396f036570316f026880254681e178122682459014 12 4095 5 31 10 1023 20 1048575
def cc_17_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a8740ade580a094024248090120240480900d29a0340680d0143280408800e11c03804188010020002000 0xb001e57c090064980304cb9a2f5c116ade8ad6e452b59ad5a4d5ab869d3d34db4126cac925f048b67241b311ed948d6c829a991492c0a2d8c506c20bd5e052ae827528136ba07d5c039ac81955c0c63e054e00264700f0c004ab409942024ac0265040d2aa07954034a9816548092a20394e04ca681e5300d006089430347901a50c131660793c01ca181ecf00ea8406d41035 11 2047 5 31 11 2047 21 2097151
def cc_17_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190320621b495891d220440881101a4340680a1940242480900e21c0304600821001081082004000400000 0x19820be238bda300c820190105983c79034c695ec5952c514ec494dae1459d9429013a729364792e18922c405ec285ac2056c0852c0046ae045bf83e8983abf03660032be82e3d02abd0260b822bc81e9d81dbba48bb244ba948ba144b9138b8934b1034b5344b6a34b6038b535060a447202460b40718242f834b1348 11 2047 5 31 10 1023 20 1048575
def cc_17_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81702a2540a81502a04a594128240c808c3182304602f0580b0122202384700e01c02884088010008c10001 0x33e6b14e348cf124674913364719a234cc89c6604d2c4068b43445a12668516b408ad9c35ecb9ad658d5b2a6a57934ea49a6e509372648afe23dc911ce448d6524625e13dc809ce3c4d52e2638a04ac4824d7411a920835d036c001ae300d2a20295a034ac02261c0b30c04951050b502260c0f304068b2028 11 2047 5 31 11 2047 21 2097151
def cc_17_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8414201f86fc07e03f01f80f037803c01e00e047003801a86d40680b305980c816012a19482a404e127012840e2060000c000000 0xdf81d5800da9c099b803cd881a6e413370088f5034da89e6d04c1940612502cd90266c41118c079ad020d60126b00435a241ab034d78976b848b180755f036928176a8088420302202c2501269449006029c215dd20ad71855b882ab8b14aaf0a34904f9ae2648612a2009370c17b840bbc104ee0026ef813302095bd046de022eec11296085ba03edb81eed80f22a075b3036d801aea40d18a065a802e3e01569c09834045a601ed200ee7d1729c689a2234 13 8191 6 63 11 2047 21 2097151
def cc_17_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e19e09e09c19258e28e08c18c08c08a17e676443a4204204204204014003e13c11161000e10e00c10c00a1062003000 0x250120e0083b8471db230120102480706e0202202cd280e754083aa241d8129eb890f5813b4a0849201eea009538132d4088c603c7a81a79857bca2bbc9155d20a92444b86c245e4056e482af8c13b0a095e2046a80217840fa32075e00366581977c0bbbc05bdd02c4101576809bb204bd30241001174807b4803a68044019ae00c173928bda645de81aee5cd66de6abcf351e712ecc4966044abcd251e60aea7c564c62abcb151e502f70c1779409dc9049e30217101052003c34012e382e714170060a960044a881c5a811372079b2034 12 4095 5 31 11 2047 21 2097151
def cc_17_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x90190090090090090090088488086186084184080245e4404403e33e03e03c13a13a007a022001000000000000000000 0x1ff2387ec571fa1547e4061f801400c4d0031241504c00e12086cd6a1835685cd2a1634684c97a122527d48f5f323a83c8da0c23582057a0315a80455a001527f8539fd14a7f0519f71427d84f9f513d7d04b9f312d4840e4d90312200a43902124c075f20197c4054070117bc8e1ee2345880d10305c114051d245e7091757334d7b4d25ec345654d050724d7ac925ea2454b49046714d7a4525e8145274505e605a794165ca056708145ca0467901158d03a5840d92602e3600888701a10c059c7044758051c5054 12 4095 5 31 11 2047 22 4194303
def cc_17_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc15913c241480901011e13c0780f01a2302600c014228050081100200400518a01402805002404000400000 0x43e4ba1e2530812283490c70d7a376b519b568c9a945cd3a2d6951434689da144a8f9f447b1313e7d89ec4c4ba252530792283090c480fa2307b1103c1d01c89e0d62106510031874184124d21a4b90c8507fc9a42a91214091011248449e4200c20e2790683082da4414d12094910394c818a240a0620402901150 11 2047 5 31 10 1023 21 2097151
def cc_17_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbeae0b82e0b82e09164090240901e3781e0781e060d8060180601804110030882184601800300000 0x25935a95cd5a5634a954d1a5423e94c8f6252357cc8ca5215e93c56a4e15692c54a4614e91452a4414690c50a421368944d64112e7cc4b5220393680c49501d9000663f01503c0463d3488f0d123b2448e8122390448d85723505c8d0142312348c00e22f0348b11622b4508a81322904000c4f21f03000c4f21e0300348f21e23c87c4f05003c 10 1023 5 31 11 2047 22 4194303
def cc_17_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb87702e05a1570a81502624c0889009e1382700e01632c0580b0122202400800e10c81803006004408010001 0x1301548d8a24be120512593825e9bd2d4d895a674a53324e995254c891a6148520a3e7d51ecbc57a5d2a52a13a94c9cc4c4d9f526313126908928ac0b65c0532d8251c0109120643a0231d95c960284625324a279089248389a47691202259288189400a49a5324c289240249209a494912314692483891c1a0a00f00d06026938 11 2047 5 31 10 1023 21 2097151
def cc_17_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4168282d00a0121230c608c118220c40880658c018030060082100200400800650c0180300600c000c00000 0x28113ca004d27f12c9f80627d0147fc8e2312340640e05f03400c51003124a2d16a8a4569e09367424aa2091a86245a0857a7c15a9ec55a7a1529e453a7814d9dc4fa4313a9d84d9f71329d44ba7412d25c076730199c8054110118d85726014c9b81726d0509ac9326a2448248f2690289a0091ff23c98c0a262024 11 2047 5 31 11 2047 22 4194303
def cc_17_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c138270445881101f1be07c0f81f03e0782f01d0b81700e006b0a1140280408800c21803006000600000000 0x2a0344a7c9229e244a741229c044a4c4d29a038a640d29334800c9300314ca6d17a9845aa5d15a96452a3cd3a7534da54936652498a091694241a4857a91152a4053a7914da404fa8f139a204ca86131a381347a0491601168d041a145128914ca1c53285348a1092283244 11 2047 5 31 11 2047 22 4194303
def cc_17_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x86086086080380080049c4804614414404214013e13c13a13a03a0362341340340302300300300300300300018000000 0x1923caf44a2bc124b50d7acf35ab38d5ac9352a90d3a7834d8b88f6c823ab1c8e6c6238b148dac4235b0c8d261231ac452ab0149a4051a78141a404daa71351780f6c003aafc0e6be038aec0daba035ae40d076031adc912a015cad0d227f124a244d287144a80d12ae018ab40527f150aa84f2a9134ad916ab5456acc97ab2252ac493ab024da3c91674242abc57aac15aaac55aa8152a9c51a8f145a984fa4513aa944d9fd132a904ba7412d264076a3019a8805417011 12 4095 5 31 11 2047 22 4194303
def cc_17_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a8350643c05802e15a1b409e9302604c0981301c5380700e01c0380494618c018018c300600c018001800 0x101130b741e5b80c0210302281400c925b20902205972a5db612d5d295ae74ab5924aa45234ba8fa124657315eb94aedc053aa82956f9469e8a15bc4fa4b2756d936800995b44bad825a5282d1181293a076d70336b01506808da68e2d246949934b441c5a00d28569966a38b311a5960e2ca06918a34b081c57a0d1ff49960828af0125848e2c14682f834 11 2047 5 31 10 1023 21 2097151
def cc_17_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208208018008007c27c07c07824984804804804804614414404401d41c01a11a01810c60a10a00a00a00a0005000 0x45014b640b02101cbd853ad9142c0c97b0225dbb8956d8252c0455aee155c0053aac14abfc51a7c142bf84fa4f13abf44da03132bf04bad812d27c076fb01abe8066f9018be005af7015bd40502001100cd700315cbb917ada45dbccd76cf359a5cd56f2351bc49766f2598cc956f0251bbc57ae615dbbc53aee149ba450ae7141bb41748205918c156ec051ba8572e815ca14d22a03448249223b2440901206804400c552e4238b8c8d27f138b880e2e1034 12 4095 5 31 11 2047 22 4194303
def cc_17_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0470238108584042021010807a2bb09d80e427203901c80e40682b209708b805c02e01700a4552029001cc0420008000000000 0x31d348c70d123b244c4012309044824d7318238c5c8d30f038c200d23615c8544831414e85450b12348c44d1310248c3c9106804429c4b04a02497c4ba1412229c075d4015090d330b238c288d309138c204d2fc45eb951769b34dc90d2b23349c84d2320346c7cd171e344b24d063824dc6c92b1a249c6492316246c549171324499c9070315ac08566ef156b94546ef146c04516b313aa484da5e12e84c4886704dc3812b0d049c3012307046c18117050441f0104a601d120056ea144bd8052e8154 13 8191 6 63 11 2047 22 4194303
def cc_17_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0be03c0780e85d0381700d85b03606a1d41a8321e40c8190320640c8190320640a90770928e21c028802800 0x34323cd084a341124d000a33f024cf00a33b02400c9132a02400c8d3290243900932a14cca44f0b212ccb8d2b2d346cb092b2b246ca88f72923aca08db27235d3d16b4e456d34d6b4b356ce0d373634ad24d1b47345d1097b3e25acf495b3a252ce493b3824dcdc8fb3623d9844b735129cd0495f71214a40b73302acc80a731028cc009b2f025c98090b1021a80d131d248c6091312048c2c112b4148a4c4d2b413ac884da8535cc708e317234c440e30a034 11 2047 5 31 11 2047 22 4194303
def cc_17_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8990320640c4378af05c1b43606b0d60ac1488de162282408800c2180208400420801000100000000000000 0xd8857361150d801735f050d6c0935c348d689235824c00c9300324c8c4910c10443c80d36445ed8d16b5e456d7514b5534ecdcd375925ed5c94b5624ece49375623ed548e749232d1c8c75414d91452628145d4c506551298584875204d44c124f8045d441059303d5940d53502d3c409746244cb80932d024d148d32c024d309732b024d2893328024d2093327024d18d2345248 11 2047 5 31 11 2047 22 4194303
def cc_17_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83887105e2b83686c0d61ac1582b0560ac131650ca08c518230460806f85f007c0c01801100100000000000 0x37f344d989737c348d3091343234d288d348244d98d1343250dd457374150dcc17372050d148f0b2028390091ff230db00b36b0202cc0f37e45adf515b7b35ede8d4b7934ede0d3755345cd8d0b7725edd896b71256dc094b6f246d549176e23ecd88f65613985c4c66512ddb44a76a1257f44853603d3cc0d52b02dda40a76802530008766344d949135c234 11 2047 5 31 11 2047 22 4194303
def cc_17_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe2fc0f81f80f41ec2e81e41e40e40e01e00e00e00e008968418408408408407057006c1681641640640601600018000 0x3b345ee55177b735de24d675e355ed8d47b425ee64977b424eecc9279c242e689078523ed2c8cbb215eec4577b015c93c56633155ebc54bae151eb454257129860487aa05eea4177a805c46416502055e9414ba2051e7c1413702d3d00979d25ce6c97346348d98d1003254d0c8e003234e60d779435ae70d5b9a355de8d2b57346e6497b9825de5c93b7024ae5891b3a242e548fb9423d99c4b793129e48496001214b40b791029e40094c5021d949135c234e344e38c134e2c0e38a034d18d3358234d94970b404ce38d7b8935ae20d5b87352db8d3b3834de1896b85256de492b78249d5891b38241d588db6f2358b84f784139e0c4d643131650135660453f80f782039e040d511031 12 4095 6 63 11 2047 22 4194303
def cc_17_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e83d0743e43c81fd3c1780f01c1361606b094122344088110220386700e01c038058cb01601c838060806 0x209230ef40b3bc0203180f3c435ef0cd77b3355e50d4b8634ed34d0bc2256ecc957c124edd892bc0246cf890bbf23ee508f65913986c4c66f12def84a7bb12580c4853903d3d80d53102dee80a7b902532c0876524400cd73b523800c9720245ceb0173a70508ec9521a12086852b141468d8573ab05ce98140ca45ceb0173ab050e9c573a615040c1713813ce90133a30443d40d1ab0249604a619121e840f7a00354e00b5aa025 11 2047 5 31 11 2047 22 4194303
def cc_17_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08e08e08e08e08e067462262060156554154054052146644144044044044044044011a1000c20a1024020001000 0xcd13e045df7916be4456f89157e135ef80d77df34ef78d378723df748e7dc235ce88c6c913df6c4e7da1359e84c59503df640e7d803552c0c766344ed49135b134df09235a244d708d3d5038f500d3d0024f40493c524aed491b7c23af488dbd103af3c0db4635cefd17b9845dd90d37d634af4cd27ce348f34d1bcc345f2cd1387341f1096bc3259ed095b98251ed091bc2245dec8eb592368e0537ca149f245164b14141c137c8049f1c11515041f14d239d244e6c9523615c8085410305c32814345240 12 4095 5 31 11 2047 22 4194303
def cc_17_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb815c02e01700b805716b815c06333101784b815a0ad01680b405a02d0140aa00500280140094316d0b005022801208708302006 0xdf81e96c0352a2478ff44a1fe0923fb0287f404906117a0ba2ebf34557bc8a5058d59f99aac1534e7bc69adf8925a7920b8923d82847504c8e60911c41123682046b03c8d19f118ab6149516282b3c4f60609d40b13981427101c4da0309ac051344f8262684134b582299703d800074ffc0e5ff01c3f90367f006afdc0d0a801880335c7ea47000cd71b31aa2a03547e04b0fbc951f702c3ed0542d4088fa40f1f401a3f345e7be8bafd0d79f09aebf434e7e6692f90d09f11a0bf225d6ec4b2d78955f8928b7d23969c462fb0575560aca971557d62a2ad44e545098bea05d30a0b25bc155f38289a003d2d206af94d71f19ae3452486ca48800cd51a191c35c2344fe270a4c4d0a881c162034 13 8191 6 63 11 2047 23 8388607
def cc_17_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008005185004c24a14a04a04054004003653222a42a02a02052002002002001651220e20e00e00e00e0045002 0x82a8bcf811760c1ad4173597e86acf80d45fa1a34163456c849b09092a11924c2224884248d0809160f92237024153629b0785260e8a2aa81412e609b0701260d8229810417ca689064921f19aa35c23481c2710244d20201c3fd0346864790344a2040924030287f8048d18d01bf92437f2397a44626880f4b681ac0e23881a468a4c4d20101c3fb0344fe4790244a2040924010287f4048a14d015b8a42b72396444630108e20191a4021388022685880d0b60a214e04c 12 4095 5 31 11 2047 23 8388607
def cc_17_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec6100 0x1fab446ca9120cb4a7ead19a2b4c 4 15 2 3 10 1023 22 4194303
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_17_33 (Nat.sub p 1056)) (cc_17_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_17_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_17_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_17_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_17_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_17_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_17_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_17_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_17_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_17_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_17_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_17_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_17_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_17_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_17_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_17_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_17_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_17_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_17_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_17_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_17_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_17_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_17_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_17_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_17_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_17_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_17_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_17_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_17_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_17_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0x20da4a8369260da4883691a0da458369120d9498365160d84983611400b4f832921fbc5e7ef175fbb567eed39fba3a7ee8e5fba387ee8d9fba357ee8d206a3881a8d1fb93a7ee4e5fb9388104a2041247ee4d9fb9357ee4d200a388028d2009388024d1fb83a7ee0e5fb8387f44a1fd1247f40a1fd0247ee0d9fb8357ee0d000b4b7ea8e1f3b4e7ced25f3a5d7ce945f6a587da951f68587da151f395d7ce545f385d7d00f1f40347ce14400b477cad71ec4567c6d71ec4557b0d79ec35d7b0d39ec34d7b08e5ec2357b04e5ec1357b00e5ec035002d0de3b4a7a80e1ea03478ed25e7a3679e0e9e812479e0d9e3b4878ed19e3b4578ed11e394978e515e384978e11400a4f78ad21dcb5e772d75dca56772939dca467728f9dc9297780b1de020772495dc82977209400a4b73ed75cfb5176a8e1cfa4e73e925cf95e73e575cf95c73e549cf95173e541d585c756141cf85e73e175cf85c74c571d315073e149d184c746111cf8517400f5d003573e14000a4773a971c8356736971c8355720979c825d720939c82467208f9c823d7204a5c81257200a5c802500290dc0b5e7144e1c51347140e1c5034702d69c0b56702d49c0a5a702959c09397024d5c08397020d400a3f6fed11b445a6d1159be3486d0d79b43526d0d39b434d6d0979b425a6e4571b91506e4171b90506d0959b42526d0919b423e6d04a5b582c6d6081b41256d00a5b40250028edb2b446ca911a8c5e6a3169af95c6be541af85c6be141a8c566a3149ad3486b6091ad2486a2979ac24c6a2949a8a3e6a28e5a894d6a2505a884d6a210400a3764d1699345664cd69a625c64cd59a524c64cd19a424c64cd15a2b4868a9219325e67e8f19f92867e4919f82867e0919325a64c9599d8286760919325264c9399324d64c8f99323d64c4a59312564c0a99302964c0a19302664c09593b4a64ed1993a4a64e91993a3d64e8e993a3664e8d5930240028cd82b4a60ad259113660ad2182b4660ad1582b44638d218e34460a92982a4960a9218ba3862e8d182a4660a9158a14e60a91187b4861ed1187a4861e9118284a60a125828486108e1842346104e18413460a1198284560a1100094f5ea9797aa5d5ea5597a94e5ea5197a93e5ea4d97a92e5ea0697a8195ea0617a8165ea0557b14e5ea0500094b5d8d75763515d8975762515d8539761495d81757605100251d7515c5ac9597415c5ac9556b15e5ac57570a385c28d1708385c20d16b14e5ac5196b13e5b80f16e0305ac4d96b12e5b20916b12d5ac0656b01500250d5cb5e5a08e1682345a00e168034572d695cb565948e1652345940e165034572d495ca3a5728e55ca385728d95ca355728d160a385828d15c83a5720e55c8385784a15e1245720d95c8355720d00093f56e9115145a5451595a348544979512525449395124d5445795681855a0515115a5445595493c5524d1511525445195113e5444d95112e544065510150024ed4e3445389214e2445381214e04451b1794c8385320d146c5a51b15946c5251a93546a41526d214695e51a5494693e51a4e54684d51a104009374e5169394565125313924650e53139245506d2141a485069113915e4fa4f13e9344fa4b13e8184fa0513915a4e4559391524e45393914d4e44f9391364e44b93912d4e4065390150024cd2da5e4b69693685c4da1412da564d0931342444d00a1340244b69492da4e4b69292da464c40a1310244b69092f9544be1212d95e4b65492d8294b60940092f47ed692c05047ed591fb4a47ed191fa3e47e8f51f95e4a00612801447e5691f9564985312614447e54923a4448e0e12413448e0d11f94e47e5291f94647e5091f93647e4b91f81947e0540092b472d211cb444729111c8484721110eb5e43ad691a15c4681711a05043ad590eb5245e8d11783845e0d10eb4e43ad2914c584531411484c4521010eb4643ad090e92e43a4a50e83e43a0f50e83c43a0c90e83143c4b90f12943a0c0009273e2d690ca5c432140f8b563e2d28f8b464289110a0483e2978f8a524204f1080303e28d90693c41a0c0f8a35412d2104b44412920f895e40853102144408061020143e2569011503e2558f89523fe8e0f894e3e2528f89463f0570fc1543f0060fc0143e2508f893e3e24f4f892e3e24b4f88193e2054009233dc8e0f72343d0d24f43453d0924f42453d0524f414500213ce915e3a4574e90563a4138e90463a40f8e90363a40b8e902d3a40b0eda383b68c0e90263a4094ea1293a8484ea04e3aa480ea0123a4090e901e00212ce4b5d392d44e4a5d392944e495d392544e484e3921240084738e170d215638a170d2155348178d205d348138d204d37e0e8d204c348118d2045348110d203e370130dc0443480f4d203c3684f0da1303480d8d884c362110d20353544b8d5122356480d60103560d0d50223480d0d202e348098d201e34a490d201d00210cd123431f168c7c5633ad60cea4833a910c7b5e3308e0cc2343304e0cc13431ed68c7b5631ed48c7a4d31e914c7a3931e8d4c793931e4d40083f2f2578c60342f2548bc94e2f2534bc85e30c0b0c30242f2168bc8563040f0c10342f2148bc8462f20f8bc8362f20b8bda382f68c0bc8262f20780083b2e8920ba2442e8520ba1442b9178b89382e24d0ae45a2b9158ae4522d88d0b60382b8d68b53502b8d58ae24d2b8904ae23d2b88d4ae14d2b8504b13482b8178af83c2be090ae0522b80f8ae0390020dcad04c276518ac04c2765149d85e2a20f0a88342a20b0a88242a20709d85a276158a604c2980f0a60342761489d84e2761349d83e2760f49d83c2760d89d8352820f4a08362820d49d8342760b89d8262760789e03427607400833248d689c050248d589234a248d1899b48266d109225e2489689795c25e540922562489489224e24892892246248908921292484949205e24a0d0920520020bc86a3921a8c48694a21a5188693e21a4f48685e2340b08d02421a1688685622c1308b04421a1488684e21a1288684621a1088683621a0b88682621a0780082b210d2084344210520841441b8d786e35a206570819502061706e3561b8d487f9381fe4d06e34e1b8d287cc581f31407c94c1f25006e3461b8d086e25a1ea9406e2561b8928792401b89186e13e1b84f46e13c1b84c86e1311d0928742461d08e8742361b84c0731301b812870a401c24d0711241c20806e0461be0c06e02e1ba8c06e02900209c54a391528c45495e1525486a9301aa0f0549361a48c06903c1524d45485e198130660441980b066024152168650501521586304c18c1106303c1521485484e1521345484c1821105484a1521185484516c4a45b12116c1385b0421720805b02616e4805b0251521105904c1640f05901c1521085483e15e1105483d1520b854826152078550441520740082314e12045a5e11694850b48142d1050a481429104595e116568459561165484da381368d04594e116528459461165084593e1164e8459361164c84902411616845856116128458461160f8460441160c80081f0dc8f8372320dc578371520dc4b83712d0dc1783705a0dc1583e84c0fa1103e83c0fa0d0370520dc1383704a0dc1183b83c0ee0d0370420dc0f83703a0dc0d83884c0e2110370320dc0983701e00206c343480d0d10342480d0910340440789781e25a0c8970322500789581e2520be8e02fa340be0d01e24e0789282cc580b31402ca4c0b29001e2460789081e23e0788e82a13c0788e41e2380a04f02803c0788d81e23209a4f01e2310788c0249480924801e15e08e8c01e1520885202212007817820a300820b01e05207e8c01e01e07a8c01e01900205c0123e0048c81c12006e4900115a06a1700115606648019124004528011460044f81623005a480161440044c814a300520b00112604c8c01302c004494120480041781082c0420700105a0041580d84c0361100d83c0360d0010520320e00104e00412801046024170090540240f0090340041080103e0040e80693001a0c00103601017004054010130040440040c80102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 1061 bds_17 (dagTraceF m_17 s_17 7 f_17) (cur_17 0) s_17 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 128 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_4 : treeBlockF 128 160 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_5 : treeBlockF 160 192 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_6 : treeBlockF 192 224 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_7 : treeBlockF 224 256 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_8 : treeBlockF 256 288 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_9 : treeBlockF 288 320 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_10 : treeBlockF 320 352 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_11 : treeBlockF 352 384 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_12 : treeBlockF 384 416 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_13 : treeBlockF 416 448 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_14 : treeBlockF 448 480 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_15 : treeBlockF 480 512 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_16 : treeBlockF 512 544 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_17 : treeBlockF 544 576 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_18 : treeBlockF 576 608 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_19 : treeBlockF 608 640 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_20 : treeBlockF 640 672 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_21 : treeBlockF 672 704 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_22 : treeBlockF 704 736 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_23 : treeBlockF 736 768 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_24 : treeBlockF 768 800 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_25 : treeBlockF 800 832 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_26 : treeBlockF 832 864 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_27 : treeBlockF 864 896 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_28 : treeBlockF 896 928 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_29 : treeBlockF 928 960 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_30 : treeBlockF 960 992 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_33 : treeBlockF 1056 1061 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nj_17_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_3 (fun _ h1 h2 => treeBlockF_at nb_17_4 h1 h2)
theorem nj_17_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_4 (fun _ h1 h2 => treeBlockF_at nb_17_5 h1 h2)
theorem nj_17_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_5 (fun _ h1 h2 => treeBlockF_at nb_17_6 h1 h2)
theorem nj_17_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_6 (fun _ h1 h2 => treeBlockF_at nb_17_7 h1 h2)
theorem nj_17_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_7 (fun _ h1 h2 => treeBlockF_at nb_17_8 h1 h2)
theorem nj_17_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_8 (fun _ h1 h2 => treeBlockF_at nb_17_9 h1 h2)
theorem nj_17_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_9 (fun _ h1 h2 => treeBlockF_at nb_17_10 h1 h2)
theorem nj_17_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_10 (fun _ h1 h2 => treeBlockF_at nb_17_11 h1 h2)
theorem nj_17_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_11 (fun _ h1 h2 => treeBlockF_at nb_17_12 h1 h2)
theorem nj_17_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_12 (fun _ h1 h2 => treeBlockF_at nb_17_13 h1 h2)
theorem nj_17_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_13 (fun _ h1 h2 => treeBlockF_at nb_17_14 h1 h2)
theorem nj_17_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_14 (fun _ h1 h2 => treeBlockF_at nb_17_15 h1 h2)
theorem nj_17_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_15 (fun _ h1 h2 => treeBlockF_at nb_17_16 h1 h2)
theorem nj_17_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_16 (fun _ h1 h2 => treeBlockF_at nb_17_17 h1 h2)
theorem nj_17_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_17 (fun _ h1 h2 => treeBlockF_at nb_17_18 h1 h2)
theorem nj_17_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_18 (fun _ h1 h2 => treeBlockF_at nb_17_19 h1 h2)
theorem nj_17_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_19 (fun _ h1 h2 => treeBlockF_at nb_17_20 h1 h2)
theorem nj_17_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_20 (fun _ h1 h2 => treeBlockF_at nb_17_21 h1 h2)
theorem nj_17_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_21 (fun _ h1 h2 => treeBlockF_at nb_17_22 h1 h2)
theorem nj_17_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_22 (fun _ h1 h2 => treeBlockF_at nb_17_23 h1 h2)
theorem nj_17_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_23 (fun _ h1 h2 => treeBlockF_at nb_17_24 h1 h2)
theorem nj_17_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_24 (fun _ h1 h2 => treeBlockF_at nb_17_25 h1 h2)
theorem nj_17_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_25 (fun _ h1 h2 => treeBlockF_at nb_17_26 h1 h2)
theorem nj_17_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_26 (fun _ h1 h2 => treeBlockF_at nb_17_27 h1 h2)
theorem nj_17_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_27 (fun _ h1 h2 => treeBlockF_at nb_17_28 h1 h2)
theorem nj_17_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_28 (fun _ h1 h2 => treeBlockF_at nb_17_29 h1 h2)
theorem nj_17_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_29 (fun _ h1 h2 => treeBlockF_at nb_17_30 h1 h2)
theorem nj_17_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_30 (fun _ h1 h2 => treeBlockF_at nb_17_31 h1 h2)
theorem nj_17_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_31 (fun _ h1 h2 => treeBlockF_at nb_17_32 h1 h2)
theorem nj_17_33 : ∀ i, 0 ≤ i → i < 1061 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_32 (fun _ h1 h2 => treeBlockF_at nb_17_33 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 1061 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1061 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := nj_17_33
theorem lb_17 : LowerBin m_17 s_17 g_17 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x5a5a5a5a5a5a5a5a
def s_18 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_18 : Nat := 0x101010521050125a
def ep_18 : Nat := 0x400208000000420000020a0000004200400048000000000000000010101002100012000000000000000000
theorem epk_18 : ep_18 = edgePack 0x5a5a5a5a5a5a5a5a g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_1
theorem sub_18 : ∀ b ∈ bds_18, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee03605b00d806c03601a04ca1e4071838c0c606207101841be153329814c0a2151027853c09e04f025892c092129800d0001 0xc480e84c004440d04c004440c83c0c034004440182c00c1c0882000c140803408010089200784400d2e0a9220a04a0984600c3a004360902e070220181d00c1a00c1600c150584c004440493000c300385c030540284c004440184c0042400e3e132321295a121560054a005461193e0f9320112d00d2a00d2600d250f05e0e05a0d8560b85200c4e0b04d0684c0044a0044600c450044400c420603e0503a040360203200c2e0102d00c1e00c1d0074fcdb4b00747c9343c6a4fc224bb4247a9a43a1a3f0063b006379aa3300d4f9814b00d479414300d3f0053b0053700d3300d2f8b92b00d27839237f84f7b04b76847698436183f0043b004375b0335282f4982b380271b8231381f00c1b00c17008130001f 13 8191 6 63 10 1023 20 1048575
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205902b855c0ae05702a84d606a03501906c806403201900c41600b001800bc15c0ae0168245c1c18b0c5022410e10604204004 0x1e854010d1c854010537a39dc8c7615ed254b414eca509e13d704eb1136be4d5412e3e48af05eba176e05cb416ab856ac15638548614a104e0112804467e109f03e780f5d82e030a80c2608089d01e70075b2486a9100c44124b00c3c031700c24521500e4e03909a15e665699156625480d4e01528054603509813e5e4e971365a4c80d2e044b5605a56158044a01119503e500c80c2a030a40c26040840c160305511302a130482403490a04c03050983c241310944220f0802c42480783c448c101541c1300c14 13 8191 6 63 10 1023 18 262143
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x84201802007c5f0785b360d805c5705c16154550541414c530485204445c14050140230802008002 0x16c54b62a51092c8a14c4cb02046171e878e41c421052042884938109a124b0824a415529a890d313a80853c3e98193d0b5c85528269012a90790025185c8a1e4407208b90054 10 1023 4 15 9 511 17 131071
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9418488408408028007e17e07c17637607227206e237c3412e32e02a22812421e31c11a11621030e10e0083061060003 0xee0d1fd253f2467c094ec119d0173902964044c2085f0983d83c77020ee4d1e5283c14476040014f1d018392300087922d7a41ad463568b6a50ed3803a500746866850a96a0d2b38a3e3a47b044f8069e80d3c2f272034d60499401317d260f4169d42b3983e3e07ae60b9c414b10225f042aa15088982a05401848a6151b422290346b240a2111a89a2c054590289e151381a339204d088cc4d1302a004144b088c84c1282a3183c49088c28c1202a3003c 12 4095 5 31 10 1023 19 524287
def cc_18_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3b8370645c8188710620bc5782d12b8540989302604c0980e2982300600c0104200384700830c200c00000 0x440913a13002224e02c01848b2072101a00d3c092608c1716c2a52239a34634456a84ab5013e9f27ae24d4e0994f05e9b0b53415a64294c04e008940111a5c214b0367106b2a0b8061500c260a04528078e00ec914801a8801d723da800d5c8e2a11a172111a3c8248a6b912d52209c00d347f26108941f8903c04409278e48f0069e3a03c 11 2047 5 31 10 1023 19 524287
def cc_18_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09c09c09829619609418c459a5615605225015004e14c14c04c04c04c04824804424214200bc081080061041021001 0x2f41e5e03400888ce080069e5c13000860cc08308ad60956ba29a0152802a300545a627cca4c8069500d26c00bd7e16af82b5d8520089d74136e41f4b83ab706c7e0c8061700c2a0184c03088020f0041d4546968142ac2622a488d0b8f2092ad2a46944a9068f6090029a5ab5ab36ad6497ac52d58256af4a55c938032500646ad485288f8f11e80d2dac25203494b490d505ea80a54e13a98215003a9f072e60d8f018b98269604a540788c0900c2444028da1718c1230034 12 4095 5 31 10 1023 19 524287
def cc_18_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a60a60a60a41a029089009009008c259a5805614e44e04e04e04644604604604414404404213c305c021020001000 0xda040a40d3689028844df25dbc48b7426ea84adc08db6116a4176c822d5068010539caeea15aeb2add2556a09f34932e80bdce17798270044a0088d7610b941f7203de3079320eb841b70035d8068860cb5c1700c2a0184c2e08b580f6a01dc6089a4923452262854008899e8e3391a6693801a6801133189a0075c00cb98a93341af6635acb6ad94d4803a75d34d8747b928e7211ad6a3101a9a01514069e80d3901a6a034c71c2d62056008940112402235d0410086c010d69c17340220183403058020a00448 12 4095 5 31 10 1023 19 524287
def cc_18_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa019e19e09e09c19c09c098265a6406406026005c25c05a158121c2001c21c0182180142140140121120101065003000 0xec044ea054440284503c84034fe15efd15dee155d4152c714ec2142a213a7a1362c12e25122fc056ee055fb04e0084a00846bf042fa03e9b03af90365a032f802e0182a018261c022f701ed401d5b254790245b4507802400b5c0085cee45ed645d00b5dcc35900b55f5351f425db12598c255f3251f224df12450195d3315901955f0151ef05ee805def04eee049eb042e9041c403ec1032a102a750262b01e24012ec05cdc024ea05cdb03400854dd034840346b0200193ce213059030a902c6a020dd05c4503cd501c 12 4095 5 31 11 2047 20 1048575
def cc_18_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b0330b980cc066032832da940ca023871818a0c50228110188044022010047e0bf01e847603a01c04e006823209804c00018 0x47c530012891012c8f00c474050032712735a929ab002d280168c01a3e00d1e8068d6144652015e8e0ad46c55a342a40194e004a5002518032840193600c9a8064ba1425aa4039378188bc0763203318015050088064d0016b801a5c8a8284404900349110150870a60025121a0310c014004920064c0122411635a8a1ab002d280168c01a5e899290069380348401a3d8511d0068d80346b1215e888ad43c55a162a40194e004a5002518032840193e00c9e8064ba1425aa3039370188060a44c0422d01d8480cc200540802246454820282ac0b08c4b88d05c7ba2f39d1740169b06349005a2b28d060a4bb0325548926c089260248aaf24100ca6c005240328a311417f02d3f4165de0ace7051778233f01155405c6c022 13 8191 6 63 11 2047 21 2097151
def cc_18_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40b40b21b20b20ae2ac1ac0ac07d87c07c07c07c04d84c04c04c04634414404401581401400c40a10a00a0081004000 0x27a6a13b0289d012002910018bd42452a09ad500d5a7069a00b4a005a3002d167e4bd3e25a9e12b4e49480149d3824d0051f0028f40325a0192900c928064855a05b370299b0128fc084018ba00c5500d2f006974034ab2b25200d27006908032ac0195500ca70025280128c019429a09f4704ea6626d1113200c974ac4b46603b320199880a870046202612e03c96818002490018ba00c5500d2ecac968034ac01a5500d1f44c8c8032bc0195d00ca70025280128c019429789f4684ea5826d0b13200c974ac4b46203b2a0199480a85c044016b80195c920a649814244069221449212a0069124609121044 12 4095 5 31 11 2047 21 2097151
def cc_18_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08c08638608608608608607e44f84e04c14444404404403a53a03a03a03a0381342340340096061041021001 0x3c824ac15cab93c2212cac24daba4aab246aaa45b135dafb5ab3356b2355b1a5eb125db0a4e0064a006469ca42b023eafa3d00d2daf12900d25859215782dae82aae029ad828ad026ac825aa02421821a4144a3a5400644a9048a88449eb4ca793800d34a7038a6834a40340065ca3a4ca835ea635aa5b56a53520074e9c34da4a5aa32560064a00649006469c241006360063500d3d00d3900d3500d314383da2839a20354b8319ea44006340075c00648 12 4095 5 31 10 1023 20 1048575
def cc_18_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0ce0248b240920441620110088044022011007e2bf01f80fc07e03f01f80e856c230184502000c106002041000410200100002 0x2972208b801a5cbe9285d0172da0a17b35cbd1a8006572e60b96c0502ca2e5d8972ea4a17405cb98285bcd72dc6a16d15cb60a8234172082b8b413c2d82a2100d24c25315121820269401156805ad9025bf22f581177066bc00b5d005ae530d64016ab82352c09a8e00d42fe4bd6325dbf9275f8926cc48564241a311f5008caf82bc0195d00cae470564032ab79152bc0a8ddc5424a25314121b902f5c4176e00b89b0594602adac14ad40a36905081826bc41156605a83025b392e558092ca4b9550240052a5600900146957024 13 8191 6 63 11 2047 21 2097151
def cc_18_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0ee0ee0c74c41c40c40c40c40ba5ba0ba08f68e08e08c18c06165e15c15065004c24c04a14a017a0c5025020020001 0x3178018ba00c55cd229002d58016aa00b4ecd1a6d308f73e4739e2359f1188064f4032720193500c98b300f73a0739c0355f818802d127a6800193ccc09865c0f32c06000c5dcd22d003158018aa00b5e005ae802d3b3469a00a49a1120d288f732473952359c9188064f4032720193500c98b280f728073930355d818918173108bd6245d005a6e44d240168b4a341c612d62c966fe4ad62251bf9236289140329b9014900ca2c685060a0baf205548826e3c1271c08a99041b3922594950016b93d35000cae4405411a0b859050220141e40908a0798c35ec59aedf8d56be6a54934ea09a162895afc4ab8924e0052500291a7c4858823eaf91ec9c4e62c2620192dc389480649622242b503d4281aac40b70c053850252d010cf4d70032b97b150bb02e5bc140016b97d15cbd0a85d4172dc0a000b5c 12 4095 5 31 11 2047 21 2097151
def cc_18_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_18_13 (Nat.sub p 416)) (cc_18_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_18_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_18_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_18_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_18_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_18_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_18_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_18_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_18_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_18_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xce239ce235ce039ce03500b4bc9b4dc9a39cb130cb03ccb030c9a35c9839c983500b43c7349c7149c7049c704500a4fc2b5ec2b5dc2a56c2a4ec2a3ec2929c2829c282500a4bb4b5eb4b52b4b51b4b50b4a4eb4a49bea50b495ebd35cbd350b4952b4951b4950b9a5cb9a50b985cb9850b485eb485db485cb635cb6350b615cb6150b4852b4851b485000a47b3a5caa356b2a5caa355aa25eaa25daa24eaa23eaa23daa129aa02aaa029aa028aa026aa025aaa4daaa4aaaa46aaa45aa02400a43a8848a8844a235ea6938a6838a6834a235aa2356a2352a225aa4034a3a4ca2256a2039a203500a3f9b4529b35a9b3569b25e9b25a9eb509b2569d0289d0249b2529b24d9b0299b02500a339893e9893698819988150094b9493e9683c96830949369492d9481994815009438c35a930508c35690a549084891144908448c15e8e94c8e8188e8148c15a8c1568c1528c0198c0150092b8435a8a85084356842528415e8415a88150841568614c8601886014841528412d840198401500923803498025d82050802558024980245801490084f7b95e7b95d7b8567b84e7b83e7b8367b82e7b81e0084b773517725d772517724d77245771517704e77049008477605c6a1567505c6a1556a05e6a05d6a04e6a03e6a03d6a03c711306a0366a0356c92e6c9226c84d6c8466c8456d1206c8226a0346a02e6a01e6a8346a01d0084368a4868a446235e66a3866a34669386235a623566235262239622356205a6313462a4c620560083f5b95a5b9565b85e5b85a5b8565e03c5e0345b8525b84d5b83e5c1305b836008335335a5a050533565325e5325a53256532525324e532425312955a545305e54834530525304e530420082f4a2394a2314a15a4a1564a13e4a13d4a05e4e04c4e02c4a05a4a0564a0524a04e4a0424a0364a02e4a01e0082b4914838b5e38b5a46b50469504685c38b5638b524435c443544413838b4e38b4238a5a4225038a563893e38932389313f24a3f246389303d9303d83c3885a3b2503b1443b9343b020388563a0303882e3923038829008271c2391c231368441c15e35920351341c1521c14e33920331341c142319303183c1c136302303003c1c1351c05e1c05d1c05c2d8541c05a2c0502c0401c0561c05524129241212404e2901028824240422403e270102682424032258202402624920240251c0542205c2203c2201c1c0521c04e2005c200541c0421c03e1e8541c03d1c02e1c01e1c8541c01d008231aa481aa441415e1415a14156141521413e1413a14136141321405a140561403e14854140320081f012320115a011560113e102301092010154011320105e0e84c0105a010560c04c0c03c0c034010520104d071220704a070460702e079200801007844070220104c0103e0584c0103a04930010360285c028540284c010320184c0102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 416 bds_18 (dagTraceF m_18 s_18 7 f_18) (cur_18 0) s_18 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 128 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_4 : treeBlockF 128 160 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_5 : treeBlockF 160 192 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_6 : treeBlockF 192 224 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_7 : treeBlockF 224 256 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_8 : treeBlockF 256 288 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_9 : treeBlockF 288 320 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_10 : treeBlockF 320 352 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_11 : treeBlockF 352 384 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_12 : treeBlockF 384 416 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nj_18_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_3 (fun _ h1 h2 => treeBlockF_at nb_18_4 h1 h2)
theorem nj_18_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_4 (fun _ h1 h2 => treeBlockF_at nb_18_5 h1 h2)
theorem nj_18_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_5 (fun _ h1 h2 => treeBlockF_at nb_18_6 h1 h2)
theorem nj_18_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_6 (fun _ h1 h2 => treeBlockF_at nb_18_7 h1 h2)
theorem nj_18_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_7 (fun _ h1 h2 => treeBlockF_at nb_18_8 h1 h2)
theorem nj_18_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_8 (fun _ h1 h2 => treeBlockF_at nb_18_9 h1 h2)
theorem nj_18_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_9 (fun _ h1 h2 => treeBlockF_at nb_18_10 h1 h2)
theorem nj_18_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_10 (fun _ h1 h2 => treeBlockF_at nb_18_11 h1 h2)
theorem nj_18_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_11 (fun _ h1 h2 => treeBlockF_at nb_18_12 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 416 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := nj_18_12
theorem lb_18 : LowerBin m_18 s_18 g_18 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x5555aaaa5555aaaa
def s_19 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_19 : Nat := 0x15150002155522aa
def ep_19 : Nat := 0x4022a800000000000000000000000200400088040400020400000010100002100022000000000000000000
theorem epk_19 : ep_19 = edgePack 0x5555aaaa5555aaaa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_1, s_1, 4, g_1)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_1
theorem sub_19 : ∀ b ∈ bds_19, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc906307181881c406202f87781bc05c0ae01700b805c02e015c5aa151128814409e14e067013809c04e0248b2408e129780d0001 0x1e25a006560064e00e421d23a006361b15e1915a189561815200d4e00d4a00d4600d421793e1593a15136149320052e0112d1405a1305600c4a00c461283e0f8320042a0042900426010210041600415004140e2500c95400d4400414004480b04c00c440984c00c440903c088340802c00c440182c0043a00c360181d004150584c00c44004300405c038540304c00c440282c0184c004240e95a0d95600d4a00d460d13e0c1320112d0052a00526005250b85e0a85a0a0560785200c4e0704d0684c00c4a00c4600c4500c4400c420603e0503a04836020320042e0102d0041e0041d00f4fdf34b00f47db343d724fd224bc7a47c0243b8a3f00e3b00e37b0a330054fad14b00547a79430053f00d3b0053700d330052f9d12b00527969239204f8d84b86047718436b03f00c3b00c37650335c02f5102b470271f0230f01f0041b00417008130001f 13 8191 6 63 10 1023 20 1048575
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x92a9008828417837807807806066006006005045005004c14c04c04c03c43813803803803022c1242183180141101004 0x22daf453528969d0ed0a151cc2231812bcfe549309e9f93a7d26cf64d47c970c1227a0bcf2175e02e3a05a700acde155842a2e0525b09cb01355c2600c4a0188ca81140622278424e07c980f52c172302d45058010a80213208250084808089000f1f81d3d2982049090101d94c05248460c0e5a400f44384906e91040a4004443529803510d09e19934052505c570b4aa1614c01a88010f09d280045c00848440d006121213c21088030d08816109282347040150062200424 12 4095 6 63 10 1023 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441cce0703817ab85c2e12a9048241206d341a0b4582c160b0581a8c06030180341001 0x302e5f4c038978f2e9600a4b4b965500e2482c84495972aaa514c8e5806929ae5254a29940b00524d54016929724aa484c8e88029222e4354849807102960094 9 511 3 7 7 127 15 32767
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8291a42729c2258822088220755d0741d0615264811144110441013c4d2340d0340c13000c00000 0xfc0f31054f80f3b854b4132b044940b22024ee153b04c03113a82c010939a50da9339240e2143284cc0172c84caa112683c920b21824dc8e3502444073413c420b3201cda93b6242d68fb4a32ce4a73121ca13b18429a0b7102540078c812 10 1023 4 15 10 1023 18 262143
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03c1761ec1d8391720e41c0780700d85b0350e817ace85c0b04584a0930a03346414518a010210820002 0x2792e4e85c9446934d7265aa4b23c944a126140029e0043ca06bd3ed6a71ab4db529869c03d2807a34bb42954b52495a3d1f2023d00a7a564e4029ac89319007c9c0f64017478297d044f6085b8224184c8d69104571b42a46044720a8e60d1ac2a00c446a089104d1a42a00c3424258d0110061a4324c23278ce150062200434660a803110021241834824b8ca152009638814 11 2047 5 31 10 1023 19 524287
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa029e19a29a09a096263a6205e25c15a15a05a05625605415215205014e14e04e044544044044044038605a040002000 0x2fca600d44832997a95274a25d834ba03992d6b1dab62a5ec44b58695b092960a4e01c940391b012151a3e4c47a014b6f89480525292437817ae4295783aae073200d93018c8026a504a4a07868095bb489e0892c0d0061a5924c00848fc091f01a3881c9e4b95413006224a034a905801091802e3b8545109803110141600424b66bd6ad4ad1a759b42b1473608c6bc9f5713d8f26a7e4cab42f5605aab0ad5014a9c2700c4a0188d4c10a941b47835a405c010a8021305022a303c7e07685a400f44 12 4095 5 31 10 1023 19 524287
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208207e27e07e07c17a17a047a4604604604604604604603c53a13a03a01341011000a30a0043021001000000000000 0xde238dd234513445124ce245a01c56df35edc35adb356da35201b4ecd34dd924d01a459823dd8239d7235c02310094d009450093d0193900935019310184a0184901846cd0410183601835d204cd103cd0034cf02c0082400844cd14d0194a0194601945d505ed405ad3056ce0520184ecd04dcc03ea603acb0364f0320182e0082a00826018220181e0181d5e2348c25cc8050bd04cc634801b445e2487323c9d05c 12 4095 5 31 11 2047 20 1048575
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x92044162010828404201e0cf007803c01c08e007003801c00e006433201882b445a02d01680a0550028013041220608300180003 0x7f84c7f0444a0347802c74824388305d82c7b85c7d04c7c8442f03c7782c740247b84d7b0455d82e7a8227904c788447803c77834004247281c769407284a760465d02e400227504c00c447483c740340802c7282c004148295d7215a84956839555c93e3f9328305e8285d8204e8184d8104c00c4a00c468084500c44670428003e7e83d7e03c5403a7d8367c0357a0342e0327982e7702d7582c0042a004267382500424078227301e7201d693446934870a4870244 13 8191 6 63 10 1023 20 1048575
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40b40a867d67c07a17a07a07627226666606416216206205e25c125c2212201c31c01821801421400a50a0005000000 0x1a4098018442f01e2500d02005800824918af4885761a2aae41521409707448a420ad0d055900270061280308cd40428f81f2b00ea3c06c740328e8170020a80104c150228e00f390074e66b89e25c8782e44cd70ee4a91324d36122c3c13a160842701e0e00944c940ee8a000b5c878a80021721a8bce645d00daeb70d64036ab1a3518c92f4609762e4b8c42594e12ac5894a2a4a31425089126c44914012ba32159004aac405461c0bd0605d8702743412612085070411300f06c049da0390b2508502e3b0072100b8f60340042a3dc0d003088ff03c7d01a3c80b1d4048d204c7f01e3e40d1e205801824 12 4095 5 31 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20e9234039c18f046063011418a0420e1010028004001f82fc07c0a4692008824402008f827813c01c082300c10408008000000 0x27e0814024a9f1230068e80146cb2029430108ec0740102a0502c0049c538d6a986ac01b4a00da30028f80147a00a359811952457a8a2b544156a10a900653a8229b3d14c00ca50065180328a0194400ca10024d80126a0092e98096ac40e50a0623a02d004128ac076780333b015050088024d2700a13634800da20029226829801944004920024c2726b53735600da5006d180147b3023a0051b0028d66a2bd3315a990ab4c45480329c0194a00ca30065080127c0093d004974c04b560072840311480ecbc0665c02a040113022a208082540a0bd02c3012e2741724c298019448e22f4151740369b2c34900da2b68d06564bb2925550126ca09264e48ac2241004a6c945240128a301419182d4881661c0ad05051870234841157805c81022850224201513c4b873250 13 8191 6 63 11 2047 21 2097151
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809809619605fc5e05e05e05a25a05625605605605222382011c21441401210e20e00e00e0064060060022001000000 0x8016007174038aa00a5e0052e802956a84a400956004aa80653ac029b5f14c00ca50065180328a0194400ca15784fa8a2755d136998990024baa825a3c02d004128c8076b80335b0150a808d600f2ae0615524c004925484e2a226001c5d00e2a802976a84b400a560052a802938034840095e004ae806538032940194600ca15644fa8427556136988990024baa825a3001da980cd400541e0234014ca58a64fc4f0012b94a14c9f09e534142960814a254005225205300328947018a300a50c5300328801944 12 4095 5 31 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0a82a80a61a60a41a40a219c39c096394161a5e15c15c05a15a05625605605605605604e44c14c048211c0c2006 0x2fc0717d034b61a65dc102ee49801a5cbc1265d8140a20997402c004120068f2fe6bd7c35abd9ab5e8d480369d6434dbc92d5d49580349401a4900d235909040346c01a350049e8064e40126a019316c8268061153007b73039b901aa980c56805289021b61220068d2dc0a16c34800d245a04a00124967028b30120029100346088030b822d00715ade6b56d356b21a6806d280368c01b45b592f5a896ad24ad6525200d275909340347c01a3d004a68025140125a0192900492806485660728703160016d8c0a6c404a4f02100ca25544b00369a00b45004a75545087a03a00815 12 4095 5 31 11 2047 21 2097151
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0df02f81742ba05d02a13500a60d302903480a01500211c8a044022010048003e09d08e027003801b04d80642320180412c002 0x38a2e6589713a0b92a15c6409e24c4d0ee0a99a04c00c222500d33205800824cb91c64c070c808993034cb12763490aec47d6e232a6894ce04865409a63045ca81ee500d59005af5025c900ee44057408bd8645d00daedf0d64036aba3351d092f6249774249da0249c6121628906ea47d6d232004aed14564012ab9f151a6094cdc4873c0bd9d05dce02e2b0165380ab9b052cc028e401425209b1104563816a480971c4b98d050c592e5b0d200368800a540051a6105300328873230c41aee14d6b186ad8a355c492f6209770e49c01a4a00d2359490b0c47d8523d00496e0c4a40124b311215a81ca280c58405b82029c0812970086f04a801a44 13 8191 6 63 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7ac41c40c40c40c40c40c029569029008848618608418214bc4a04624414024004004003e13e00ba0a0081023001000 0x1c5e00e2e8071577a8a401b5600daa806d3b7a69a01a49b8120df08f786473c2235b5118806524032820093d00c9c8024d403262e204d00c22b700f780073bf0356a018802d1372479b823000e2eef5168038ac01c5500daf006d740369dbd34dbd11eef08e77646b65231004a68025140127a019390049a8064c5b407bba039db81ab380c403689a2244d69256889196e0528d021b61ae1801713c499a845ec422e806d376a695b4349d99a46c8d180368a01b44bd1a0eb096b564b3a1256c4128e8491b5448a0094dd88a4802516842832b05d8902aa8013760093af04554020ad80a516043ad348c712262c9513a0b8710502f01e6b0d7b566bba0355c29a95e4d3ade685aa256d012aea49380349401a46b51216a08fb0a47b4e1399c8988024b74e2520092599890b240f52a06ac402dd3014e94094e804397040005ae6888e32c0a000a5c 12 4095 5 31 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x106b060 0xb63406904ce082c00424 5 31 2 3 10 1023 20 1048575
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_14 (Nat.sub p 448)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0xdfa39dfa35e082cdf839df83500b4bdbb4ddba39dba35db839dc23cdc230db83500b43d7b4ad7b49d7b48d7b46d7949d7849d784500a4fd6b48d2b5ed2b5dd2a56d2a4ed2a3ed2929d2829d282500a4bc8351d1238c824ec8249c8151c805ec805dc805cc8052cc84ccc82cc8051cba38c8a4ec883dc8835c9834c881dc8815c805000a47c6a5cc6850c0b56c5a5cc0b55c0a5ec0a5dc0a4ec0a3ec0a3dc214cc0929c0829c082500a43b935ebe838be834b935ab9356b9352b925abb24cbba4cbb050b9256ba02cb9039b903500a3fb145ab135ab7050b1356b6348b125eb125ab1256b3128b3028b3024b1252b124db1029b102500a33ad94dad94cad93ead936ad819ad8150094ba813eab83cab830a8136aaa4ca812da8019a8938a8930a8015009439db5aa68509db56a5840a52549d95ea314ca3018a30149d95a9d956a194c9d9529d94d9f24a9f8409f2469d94c9d8199d8150092b9735a9c050973569b3489715e9a14c9715a97156971529712d97019970150092392b4992a5d9505092a5592a4992a459314c929490084f8e15e8e15d8e0568e04e8e03e8e0368e02e8e01e0084b86b5186a5e86a5d86a5c86a5286a5186a5089a5086a4d86a4586951879508684e8684900847852508505c721568405c721557205e7205d7204e7204d7204c720457203e7f04c7f0447203d7203c720367c84c7c844720357a84d7a8457a822720347202e7784c778447783c778347202d76940760467202c7404c7403c74034720257201e7282c7201d008436bc5a70248702446bb5e6ea386ea346bb5a6bb566bb526ba4d6ba396ba350083f6585e6585a658566784c6783c678346782c658526584d6583e65836008335cb5a640505cb56633485ca5e5ca5a5ca565ca525ca4e5ca425f94c5c9295ea545c85e5d0345d01c5c8520082f5bb4851b5e51b5251b4e51b425924c51a3951a315193e5193d5185e5185a518565484c5482c518525184e51842518365182e5181e0082b50b4847b5e47b5a4ea5c4e85c47b5647b524cb5c4cb5447b4e47b424b23c47a5a49a504985047a56479314782e478290082746348460441fb5e1fb521fb4e441341fb424324c1fa391fa31418344125c1f95e4012c1f9523f03c1f9363e03c1f9351f85e1f85d1f85c3a8543a84c3a82c1f85a38a5038a40388501f8561f855372383124e312423123e35024312323413c31129311213104e3201c31042310251f8542e85c2e84c2e83c2e82c1f8521f84e2c85c2c8541f84d1f84c2a85c2a8541f8452805c280542804c2802c1f8421f83e268541f83d1f82e2385c238542384c238441f82d1f82c2105c210542104c1f8251f81e1f81d008231e94c0fa5a1d94c0fa3a1bb481ba481ba440f95e1994c1993c199340f95a0f9560f9520f93e1615c161541614c0f93a0f9360f9320f85a13a500f8560f83e1213c102381102c10928100540f8320081f0115a0e250011560113e0c954011320105e0b04c0105a010560804c0803c080340802c010520104d0104c0103e0584c0103a010360285c028540284c0282c010320184c0102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 452 bds_19 (dagTraceF m_19 s_19 7 f_19) (cur_19 0) s_19 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 452 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 452 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 452 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 452 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := nj_19_14
theorem lb_19 : LowerBin m_19 s_19 g_19 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xc3c3c3c3c3c3c3c3
def s_20 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_20 : Nat := 0x1010143014103c3
def ep_20 : Nat := 0x400280000000420000028200000042004000c0000000000000000000000000000000000101014001410000
theorem epk_20 : ep_20 = edgePack 0xc3c3c3c3c3c3c3c3 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_0, s_0, 4, g_0)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_0
theorem sub_20 : ∀ b ∈ bds_20, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006707381981c8164031838c0c40d632b01580ac0530e9814c0a215102881440a2051026893409a04b0a5812c092129800d0001 0xe0240e0100e9200d8340c9200b9201412e139221304e118421003a0f8360f02e0d0220301d0181a0c0160b0150a05c0982c0901c0805c078540585c050540044c048440305400424018540041423a3e232322215e209521f14a1e9461e13e1c1320292d0112a1a926191251885e1805d1785c1685a15056148550a854088520044e0704a06846004420603e00c3a00c36040320382e0282d0201e0101dcc34f0074bc93470074300e4fc6a4b00e47c2a430063f00e3b00e3700633c014fbb94bad947a31430053f9d13b94137005338b92f00d2b00d27839237f84f7b04b76847698430043f6383b5b037004335582f00c2b00c274b0234081f3681b24017008130001f 13 8191 6 63 10 1023 20 1048575
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x85c05f2ea70b4968a95424d1288399c0d26834184c059218ac5021100803211080240200 0xfc92401500828f854782a744d1d088e034e89036113b461c944682a030519089ba30602a6c0b17089a230582a660b2e0a97054900a5814260995840502e0c0b03038e82094084805220210814 9 511 3 7 10 1023 17 131071
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08637687607417407216c36c06c06826806616606415e35e05a25a05621fc1c11631601221010c2063041002 0x2f13c948f00d3c980f2ca4aac91aa04aa011a602e940a5b82268086ca309e0d2b950ac4827044a88c2982c9e4d27810a254281209c1126230010b25230010b35a5ed496b3256ca948064ec892b02460190afa3e038eaea39038e00e36b88cada31b48c2c15aaa55a492e084b6905a9a15a582e0e0b6581e92065a812640454054764c138540309130548a1112834864812044844915854580511034804810844 12 4095 5 31 10 1023 18 262143
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8740e61c83903205a5b41606c0580b01602a1502984760e0182300600c01801ca288500a014028012001 0x120144505c3601433024120480084c790447803c018342c01c570240084c7104401a385e2301405c2e0548023e7f2327e15a7d1567c12e7b12d49125021227a05e7705a76056750520084e7404a73046008427203e0183a01836700326f026490256e01e0201d6c24801a446935c00b5001a5c682506705c5712451014634586245001a4c612405e23c 11 2047 5 31 11 2047 20 1048575
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60da06d0138c9c04c0a60128255029054809c24c0a601282901480240120090048022091008024001f04f027803a08170002000 0x3a040030900694cf1219d09538118021f00c329a05a030a8061300c258303c7204a6822004345e46003080071cd5231a92b55055802a7005429927a034e8069b00d358225c7048a9c2f5285aa40ad40148022700c4d008980312806234f8459b08801108061f4c83d9805ce00aa5c13040220183c030744c924a0508a098265219c2e288148a2a8ce11220122981400898030920c224aa5a934ad2457a44ad481568f2a40153a38a54694600a85184f8069d00d368b264dc4b81496c485e870a50c12a14234203e82064f80a9ec14a58260504296059bc0a80c24 13 8191 6 63 10 1023 19 524287
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa84a61a60a60a60a419e39c165c6406405e35e05e05e05e05c15c05a123c1c31631411211200e20e00e00e00e0064003 0xc0138bf134b90540083400834ba02400b50b934000a500084cc645ec545ac1456be452b734e00b4d01a4d01a4901a4501a4100a3d01a35bd14d8e14960145bc141bb05ab80560084e0084d0083eb703900832008310182a018268501e3d012b5148b4144018440183c0195c01b4a01b46b325eb225ab1256b025200a4e01a4a01a4600a4201a3e9923d5f12daf129ae1258b121ad05aac0560084e008420183a01839018369903101826018258401e3c0123b1309e0445e024019349d044018149c034018480084ca60440084ca3044a202ca10240084c9a03c0181c 12 4095 5 31 11 2047 20 1048575
def cc_20_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009e19e09e09e09c198288888088084251a4e14e04c14c04c04c04c04824804613e40ba0a00a00a00a00a0024020001 0xd90404a0d3649012044de253ba4877026ea84adb08db4116200f6c012d5048010539caeea15aeb2add25561c9720922e80bdce17402276584ae608c0110b941f00c3a0186d400cb90177182de2058ea0ab80136f825d70482208b580f6a01d008280112334166602440040038e32518004203f021a456b44ab0054e00a9b6e51402a100d3a01a6d0c4b8f8916805ecf0b59c15b2c2900446b708a030f8061d00c3601865940b9d015640260e04401078020e80e5cc44a18657308a85d044 12 4095 5 31 10 1023 19 524287
def cc_20_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa019e19e09e09e09c19c098265a6406406406026005c25a158121c2001c21c0182180142140140140121120101065003 0xec044ea054120181302c57024fe15efd15dee155d4152d214abb146ad13ea91327e12a52126fc056ee0550084ecf04afb04600842fa03e0183a01836a5032f902e7702af80262d022f701ed401d2e154510142e4504e01400b5c0085cee45ed645df535d00b59c135500b5101a5db225901a55f4251f315d9115966155f2151f114df0145ef05ee805def04eee049eb042e9041d103ab8036ac02ea80227d01a4d016ec05cdb014ea05cda02400854dc024570244302001a38e12302c0208801c42010dc05c1302cd501c 12 4095 5 31 11 2047 20 1048575
def cc_20_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b03503a80cc266032832da940c9064811838a0c50228110188044022010047e0bf01e847603a01d00e027003411904c02018 0x4740d0016a00195c8e0a646c140032592525e9092d48095a3e4a400a4e00d250069180148401a3e8511ec7856a342ac0094e004a10064e80327201936850988064980324a5f02d8c814c60094e00428001923808c404d00324800b5000d2e4501400329110250004a64385121a0310c0140049a1784c00324001b5e8b1a9006d280368d1525a8992b002938014850a23d00d1d0068d80346b1215e888ad43c55a162a40094e00ca5006518012840193e8509e8064b80325a01839550189fc0a48c0428b01d8480cc20054100221445481828228070282b86705c7ba2f39d1758c69a00b49831a2802d040349b0524900d22ac0906082bb02155358a6c045260028a8f1417f02d3f4165de0ace7051778233f01151203c44012 13 8191 6 63 11 2047 21 2097151
def cc_20_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9008c28c08c05d85c05c05c05c05c05c05255205014844804804614224014004001561401210a40a00a00a0005000000 0x9f80c4f80528a8bc00c52a212d50c9580149c00a4d9592280290a842bd4115aa00ab4f45480128d2b14500c9f0064e80326c01932004970024b51c03b3c0199d80a8380466e6b801a5c9b1284d4172680a12e044968aa0024d2640713103497012002d425a6800094c9ca2f4e116a668ad30452959a7002d340349a01a4900d228069065e2b52c156004a70025340127d2b139004990024c65409a7404930022ca41063a0891c15400ca249c1224c08800a4c921224408f24605122024 12 4095 5 31 11 2047 21 2097151
def cc_20_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2db12a8cb685a02b09580a4252027093809c04e02509202900480210d08084042021010807440ac04041820810208100002000 0xb11ae584d42c04b95f2503382e40c571282582e0542b81246c4ba282450304d11822a50075b002b6a45ea922edd8d7aea6bb7435c005accccd56e66a400b51005a85c4978034ba01a5c9092c806956dc4a56d251b61285ac57aac2bb6b14eb50a4d6450aae2834313a9609b4684ba262456505eb202ed8c170ee0b266055af029574146b80a10204d78022a4c074aa02b5a15ca480a5605729002800954a580a0024929402851014a582e5280b0240394b14da50a552451a9028b5525da892d56495aae4ab5615eaa8ae80253a7a29554146004a154c4f80327401936858995484baa225a8f01da800d53c0669c0314d016a600ad1c050220233714400492002d40012913735c 13 8191 6 63 11 2047 21 2097151
def cc_20_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83c1b80700d85a875037a58ab0160225440614c01801ca380700c1142280500a01400140000000000000000 0x5605526e6b800b5000d2e440940ce0b82c0500900c144050260597f25ebf12eda8956a24a54424a979234788fa2a4657d156b50aa80253a822957c146004a15ec4f80327401936888995e84baa225a9502d2c012a44076f20337801516808802d72e44b970250b482e5881426e6b801a5cb79285a0172c20a11035cb912e006942ce0b960050b81ae5bcd40034b96605caf828002d70012b82c45cb492e5a0942ce2b966150 11 2047 5 31 11 2047 21 2097151
def cc_20_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f80f80ee5ee0ee0c36c01c00c00c00c009949809809809806986616606606606036006003183003002e12e0036001 0x9b9a60069333c4819d04cce020003178018ba00b5a005ace5cd58016a397346005a28069340349201a4500d20ce45373e2939b1459e8a0d144e401262c604dcd024e641159608200b5c0062f0031772e6bc00b5dcb9a7002d240168400b4100d2e806964034aa01a51cb0aed04566662ab95151ca02eb3c165820ab930510062c803144036bc01b5d00daae30d480369401b4600d2b0069540149c01a4a00d230029080347d8c23d90896e444a72024b1112159016e3c0a71c04aa50210051a4408c314059890200062c803144036bb8c35a00dab006d54034bc01a5d005270069280348c00a4200d1f6308f403273161318f896e2c4a71024b0b12158016e1c0a70c04aa00210a02e5e917aaa8bb3934d005a4e10d140168201a4dc19248069163e4837f15abf0acdac55aaa2a36b146be8a2c10175e20aa6b04dc1024e04114ea0835a144 12 4095 5 31 11 2047 21 2097151
def cc_20_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_13 (Nat.sub p 416)) (cc_20_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_20_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_20_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_20_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_20_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_20_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_20_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_20_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0xcc949ce240ce04cce040cc945cc849cc84500b4fc9b4ec995dc9951c985dc985100b47c7129c7125c7029c702500a4bc323dc3129c482cc4820c3125c3029c302500a43c0b45c0a49c0849c08450094fbc25ebc25dbc156bc146bc13ebc12ebc019bc0150094bae35eae35dae35cae352b925cae25eb7b5cb7b50ae252ae251ae250ae14eae149b325cb3250b315cb3150ae05eae05dae05cafb5cafb50afa5cafa50ae052ae051ae05000947ad15ca3a56ac15ca3a55a395ea395da3946a393ea392ea392da381aa3819a3818a3816a3815a414da414aa4146a4145a3814009439dc5e9da5a9da569d95e9d95a9d9569f0189f0149d9529d8199d8150093b94c5e94c5a9a35c9a2509a05c9a05094c56988389883494c529495a9702496b4094956949399484d948410093793048930448c25e9124491028910248c25a8c2568c2528c15a8e8348d94c8d8508c1568c0298c0250092f843528425a8a050842568415e8415a8825084156861448601886014841528413d84019840150092380345802498015d818508015580149801450084f7b95e7b95d7b8567b8467b83e7b82e7b8267b81e0084b7735d772517715d771517714d771457704e77049008477605c6a1567505c6a1556a05e6a05d6a0466a03e6a02e6a02d6a02c70a306a0266a0256c1296c1216c04d6c0466c0456c9206c0126a0246a01e6a8246a01d008436415a641566405e6405a640566602c66024640526402e64a30640260083b5bc5e5bc5a612506115c611505bc565f9385f9345bc525b94d5b9415b85a5d0245cb405b8565b839008375a1485a1445625e5625a562565625256129561255605a560560082f4ba314b95a4b9564b85e530444b85a4b856508445082c508244b8524b8454e1214e04a4e0464b8444d0444b83d4b82e4b826008234125a4a050412564115e4115a41156411524114a411464113e41132451544105e44024410524104a410464103e41844410320081f3723e372323715a371563712e3712d3705e3c0443c03c3705a37056370523704a370463703e3884437032370263701e0081b3624824a5e24a5a33b5c33a503385c24a5624a5224a4a30c5830c5030a4024a4624a3e2f13c24a3924a3224a3124a302ca302495a2b1502b1202495629a302982c2485a2715027120278102704424856262302481e2523024819008170123e01232228440115e219202112401152201201f9240114a011460113e1ca301d1201c944011321b2301b02c0112619a301982c011250105e0105d0105c170540105a158501584001056010550b12e0b1220b04e12810120140b04211010108140b03a0b0360b02e0d9200e0100d8340b0220c9200b0160b9200b015010540905c0902c0901c010520785c078540104a010460103e0485c0485404844010320102e030540102d0101e018540101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 416 bds_20 (dagTraceF m_20 s_20 7 f_20) (cur_20 0) s_20 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 128 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_4 : treeBlockF 128 160 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_5 : treeBlockF 160 192 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_6 : treeBlockF 192 224 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_7 : treeBlockF 224 256 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_8 : treeBlockF 256 288 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_9 : treeBlockF 288 320 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_10 : treeBlockF 320 352 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_11 : treeBlockF 352 384 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_12 : treeBlockF 384 416 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nj_20_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_3 (fun _ h1 h2 => treeBlockF_at nb_20_4 h1 h2)
theorem nj_20_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_4 (fun _ h1 h2 => treeBlockF_at nb_20_5 h1 h2)
theorem nj_20_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_5 (fun _ h1 h2 => treeBlockF_at nb_20_6 h1 h2)
theorem nj_20_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_6 (fun _ h1 h2 => treeBlockF_at nb_20_7 h1 h2)
theorem nj_20_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_7 (fun _ h1 h2 => treeBlockF_at nb_20_8 h1 h2)
theorem nj_20_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_8 (fun _ h1 h2 => treeBlockF_at nb_20_9 h1 h2)
theorem nj_20_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_9 (fun _ h1 h2 => treeBlockF_at nb_20_10 h1 h2)
theorem nj_20_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_10 (fun _ h1 h2 => treeBlockF_at nb_20_11 h1 h2)
theorem nj_20_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_11 (fun _ h1 h2 => treeBlockF_at nb_20_12 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 416 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := nj_20_12
theorem lb_20 : LowerBin m_20 s_20 g_20 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc3333cccc3333
def s_21 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_21 : Nat := 0x404111304443333
def ep_21 : Nat := 0x40222000000000000000000000000200400000040400020400000000000000000000000404111004440000
theorem epk_21 : ep_21 = edgePack 0xcccc3333cccc3333 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20690320b900c416203101880c405d16e81740b80dc02e016c1ae25702b815c0ae0570290b480a20d1028814409e129980d0001 0x1085c0401500f84c03c1100e8340360c00882c0321700c05402e1300b0440120f0099300200d00a03a0240d80882e01e0880685c0181500584c0141100483c006090020540060503715e0da5483614a0d45183493e0ce4c80312d0044a8321260c44943085e0c01742f85c0b21682b0560aa154248540841482004e07a1341d04c06812819846060114178440521081403e0460f41103c0380e80d03602a0d4070340100c80382e00c0b40281e0040767634f9bad2e67b47948d0e4aa4f90e92e382478bc90e2723f86c8ee10a377e68cdf214f7a252dd794770850db013f67e4ed8e9375fa4cd7212f5704ad409274ac48d2404f45a12d0d84741010cf703f3b00ecd303730a0ccb582f2960ac910271be08c5d81f13806c3881700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8b5b0b0a2a0a0a0a0a07d787878555050505050502d28282828280500000000 0x3f5cf95374494f1734f0ebb36e573854dd1363cd4d325cc552c4c90f1634b972d54b132b3ca8d275c995254c9111d34 8 255 3 7 7 127 14 16383
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8822088220881d5741d068d46501314c1304c1214812044510404882008020080200800982000800 0x2f0a9744cb8225b0f2d0696050a6265710240b8f84c6222260f0c068101ca89c504c268692d20a6275210a88753c369c174c08820352816902e471323089143c881a43071d8890438 10 1023 4 15 9 511 17 131071
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08828048008007c27c07c07827807427213fa3c13c03633222c32822041c21a11431211200c30c00a10a0005000 0x1f49e3a03c7a094ec119d017330227a460f20b1dca83b12074460060b00c164ca5e984b52495a452946a4e8c4950e91a192142a3e84475048e6051c3fa367e464f88c5ed183912e0525af0169d42b3982e0705ae6079c80cb201262022a8111c124298546f088ae151600a2885414068820514022098246b4809e150ec1e090244e0a8220d13422341444c0a8360512c22332304a0a8ca0b18c162f0543f098641109c1e0c834 12 4095 5 31 10 1023 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc54993b2604c0889102204408811022030a584b01602c040c80100200400800841001843006008210020002 0x7d238832304805c5e0542c04c370440903c1d034ba15ab9156b812eb712d7212502122b405eaf05aae056ad052ac04eab04aa8046a5042a403ea303aa20369f0329e026720259d01e0201d9b2489a2449735c963509525c942509305c77014902388f2348e0348b4588a4508924c882408323c8313c7d23c8003c 11 2047 5 31 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc3782e0a9a4c290510a01400800d19a0340680d010520040080100200400610c018018c3004108010020002 0x800497a11378af6e95ad82ada654b40a76694acc28d9650b289f6393ac626d8a4ca74970312dc30bd8414b04255f846be07d780cae0155b8297304c0c085cc0b4f01543028de171940a31824b64916a9110c245984cb2089620f2c01a2c01caa499529029c1e530344103836072842650044 11 2047 5 31 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8b8b8b8b8b895909090906d6868535050424040404040322928281a11101002 0x1b8d736da86d25cd94a1261735ca66b144d5279a84d1dc0a69238d14691c0d33c9e67134c929990512001e6224893088f205301204704c 8 255 3 7 10 1023 19 524287
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x860c302102fc3781bc01e00ec17603b01d02e80720b901c80e40720390159cac05602b01406a0050026093009024802401104022 0x7f8447a8247ea407b23c7e2307584c7303c7081c7c2407a8247993c7ca4a7ba467b23e7a23279129789217804a778467302d7082a77026768255e81e340127584c7503c7481c730440183441a300d820708440181490b5a8f3568e34e8d3428ba398b2318a95a8a1567293d7013a89136881355e12e339228685e8485a84056818528104e8084d8004c7f04a7d8467d04576044740427383e7283d7202e4f82a71826040227101e7001d 13 8191 6 63 10 1023 20 1048575
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8dad1bbb1b09b8a7a71706260525050424040402b28282828280c08010000 0x903508f85c7b8347b0448e8347a8348d9347e0447e834798348ca4c790448c0247884441824780448701477834770448983c768448883c87a48870488604c858448503c8384c830448282c820247f844 8 255 3 7 10 1023 20 1048575
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590320621bc5782f05c1b05602b0d60a83502815009c338260cc094318a304608c108a00be10f808800800 0xa01389f9349e24c98a34938249c0349ca489b8489aa3c99a3c98a40930340e93496a3c958340ea309503093a40931340193c0183ca435ea3b5aa1356a0b529f34e9eb4a9db469d3429b25e9a2529924a9824691a3e7123d9793d639393f935971319612d949259404a928469203e7383d9202e9182989022880217c844878347c034 11 2047 5 31 10 1023 20 1048575
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8588700de1bc1782c1d80ac3506a0540a0538660cc0981286310fc1c0380510811002004008000800000000 0xb0240afa3c8982488834a5244ad04cac8449c8348701c74838aa05ca98549e24c988343ea387584c7f844b535ab4356b3b4eb2b42b1a39b1231b094aaf146ae93eae13d9193570132ad85eac05aab856ab052aa84ea904aa8846a8042a783691835a702e5182aa68260e022a601e7001da5244a48449ca34a335ca2b50a215ca1950 11 2047 5 31 10 1023 20 1048575
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c83906c3d43a0730e60c83887105e2bc1782c1d61ac15069097e282500810c21802084004204200400000 0xbeb5cbe3508525087a3c752387ea3c9382404a348c23cba030b914cb89440493c4003cb7034a495cc1b5ec1352c0b4ac0346bfa5ebf25abda56bd252bca4ebc24abba46bb242a623e72a3dba93db99354292db8129b792562921b685ab6056ae83aae039920367283192026a78255f01e348129a834b4b50a505caf9449e034b313499834b224c3e8249682474814 11 2047 5 31 10 1023 20 1048575
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8178ef05e0bc1782f05e0a8b502815009c3382704839012024040480100200400784360600820c210410801 0xd004ccf83ccf034cd83ccd034cc82ccc024cb81c01844c703498834c704c7503cc381cc703dc383ac6836c6035c383401814ca14dc314ad2146d1145d085ece85ace056cb052ca84eca04dc983ec903dc883ca803ac8036c7835c583474032c502e5282ac482614822c401ec301d8fa44c204885234752348ea4ca4844 11 2047 5 31 10 1023 20 1048575
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8264101f84f42780ba09c82e01700350da80d40641b105880c40600ad0d680b405a02a0d482a0109204001040800010000000000 0x1c234ee01a16f48f5e846bb813dda09aec412b5408d6002adf813300078d6025bd240af8143fcd024c0488e034d99220dc511e6468f3230dc1206dc8d36c07037340da1186cc4c35e049af130d89206c00f35c049ac350d59a06a84c0064980304ceaa2f75116b9e8adce452e61af720d4b4e69d8834de39277189378a499782499d922f1090b86483be240de11eeec8d77429acd149438a2ee45076a27bb2135d682d6a415b5009d9504dd401f69c0e748065a2031af0154940997e03c6a012d2826634093460998c034 13 8191 6 63 11 2047 21 2097151
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8390720d87a09ad340680c0970ae05c0b8170264444880f11c134268092101200400708640c018011001 0xee238eda30208207503c98834f615af5956f514ef494dd3945c3142b093a941366092e36122f305ef185af1056f0852f0046d3845ef83ea903aef0367f032ee82e5582aed0261a022ec81ec301deba48eb244e6b44e9a5ce9250e895ce8150d5854d6034e6b48e12307c230e0930e0240e5a34e5134e48387ea4c9e24cdeb4c7fa44b0038938247c234e09347a934 11 2047 5 31 10 1023 20 1048575
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198330660b8b686d0581b01602a1540a8150271ce0374680b116028248490120186300600630c018011001 0x1fe2387f48d1fc1387ec4d1ac0343acd10eb24c0b0d11f52340b0531f213c7c44d20745e81114a0335e808d69ff3567e8d49d934e650d35f924d7e09153e23d7dc8e5f62355d88c5f414d7cc5148d13d7c04e5ef13532c4c5ea04a7a4125a8046650105a80367800d5ed03465c051a503468c111e824879c91197048734111e503c7900d13c24c3f4900e9028 11 2047 5 31 11 2047 22 4194303
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409028e157c5605415405214e24c14c04c04c04824804804804804804233a43810d60c00c00c0063060060060060003 0xcd721e13800c1721c45e8291762c35d808d65cf3558a4d462825d5f89654225589c9462615d374564921558845462014d87c5161d05e8581761d04e8701261904285c105eb03a6a40d96c02e450088b901a1d405a1a05c8601710f2485289100305484c932122408348e20c230160081a004c7341110a03c4e40d0030148545760915a86455a171553084b86d12285817a1505d850139e104a844119960428400f95603a83c0d9030328380b8ad02a82c0984202282807a0901d680d12062348144d1a035080497200250 12 4095 5 31 11 2047 22 4194303
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3ec0ec0ec0ec0e03e00d82d80d80cc3cc0c81b84b41b40b402e22c02c02c02031c11c01c01c01c01c01c0046040001 0x6801323a03c8d40d23b04c8e8111390344380c16e02c8d8132350444280f2330347b40e9ae0365b80ba3202210c0624615e9145761c155824549ec14a6b45196d13e4544c8ba12a1e049a440568701564304e9081364004c78c12a3f0468f81163d04467410a3c03e8e40f63803c5600ea370368d00d6310344240ca3002e2bc0aa2f02616408a2e01e8240762b2388a88d1ac0345241105e1548945322414488c4f2221341dc0505e450 12 4095 6 63 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009e19e09e09a298198096163a6206205e25e05645415405405215205014e14c115c1401020e10e00a2043040002000 0xc4d25c14c96c5100312420c4c27e35e9f4d4a7c34a9e8d1a5d23d9648ea782369d48d67415e9cc56a6f1569a454a6714e99452a6414697c50a5e13e9744f65a12e9644b5620394580c4c501d960066570150200454a2448781124704a878118c401e1c00490f35c1211524c0501205709305c8b917a1545d754d3655349950d15fa3415209365324a9489265124894091a4f2459389117a2419345764b1552645364a149924514d314191816a4505987415a1505187411a4404530c0786e01291c9221a044860151b004465c0e1cd0448ec0f2360349040e9b0036 12 4095 5 31 11 2047 22 4194303
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa299919089888180807270707070705b58585858583530292821202020202004 0x2802893f8489c09a4d04d27b2993c93c9dc9e4ec0c2726b938b509c1284dc5326d2893613c9ac0c4d4052684713313c98cae4c45526103130014 8 255 3 7 10 1023 21 2097151
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08438408028007e17837617416e36c16c06c06826806615c55c05c05a15815805615605415215205013ca01e000000 0x14fb50a79285140829c4714482004c905348f2880614c82400c9e50c082962980193ca14180368f2854784003c4ac122e84f12a2694804ca3c2203a0d28c04945a4004c1250e0928627808024a352551491a8947d44232a1494cec4868407b418355d01681e096b56bd5a35aab9ab55ad4aa969d5434aa8da3544d0aa04b54ea56a6d2753090a9547d2d23da5c9f4bc4f69725d4a9299e0914ea4869407d4983da481e1460e47f06b48832a3818d040c17305a94825 12 4095 5 31 10 1023 21 2097151
def cc_21_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0721640c818853f2604c0889102204408811022030a584b01602c040c708e01c0380700640c018011001 0x25c14c2000f01b0301f44e2e235eb84d4ae034ab7cd1ade23eb748f6952359648cadc15eb6456ad8156b4c54ace14eb34536c214cb0452ac0146afc516be144af450abc136a544d6bb12e9644b56303945c0c4c701dae8066b9015070046b7048ad8112b335cac8d42b125cac0172af050a788d2ac234aac0e2aa034a708d2a7458a99142a504ca90102a123ca340c28b020 11 2047 5 31 11 2047 22 4194303
def cc_21_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9062288220882027c5f07c1f07c1a564590641814d512441013c4f03c0e1380e0380d10e81204001 0x13c924b18a64ee4d2db2996d144ac52e5ae532d62894f134b540c5a8052d004968134b21245a4912ac46968838b3c1a4b65129626966024b2c1c588092c42496524eb25215908eac746d6312da5892d8a0eac306cb202946410cb65129c2692e14c 10 1023 4 15 10 1023 21 2097151
def cc_21_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a26f66c16c06826616606226206205c35c05c05c05c05255205205205205015005004a348148015a1210c3082042002 0x300138bfc4c31b45ec6514b0624dc0892b17246c549171415ec4c56b0f156c2054b0714ec185370513eaf44eb0413697c4cb0312ec084b4cb01dc04066fe0150a40466c234becd428025c9ec8d266234be00926c248bd8122f5044bcc932f22449c08f2f1028bc0092662409a08f2e9028ba00900903cbf0d6afa356be4d3af7342bd097aef25abb895aed252bb093aeb24aba891ae7242aec8fa5d23db784eadd139a5c4da5d131a5c49abc1255d40f52c0352140b6e6029b940949f021b2c4f2b1144b284f2e3048b24532a1134b205329a134ab0532d213c 12 4095 5 31 11 2047 22 4194303
def cc_21_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc86b71602a15409893024148088510220440881101c3380700e01c0380700830840c21803002200200000000 0x37044c800f31f034cf917b3d45acdd15b32452cc0d6b2d356c88d3b0334dcb0936eb249a8c9172b241ca88e728231c9c56b25156c9053b0714dc904fb22139c5c4cb15131c84134ab04921c1171e0417cc0f5b2035c705131a244c485131814cc5853312350c4497310250c385330d13cc304d30b12cc28063090149a08e2ac2341040e08e03400c5126613ca704d003124 11 2047 5 31 11 2047 22 4194303
def cc_21_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8a8a8a8a8a8a8858080808056504948483a3130292821202019111002000000 0x19e35cced2e674943390b99c050cbda266c8e33546993134cd01c6660d33169997b50cb9284b6d125b49994824c99a8006930032999193c 8 255 3 7 10 1023 21 2097151
def cc_21_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4390f10e20c03786d1581b01602a1521a414829052090b2024044288110210c20748e81c0b80700e01c001c 0xd244b35e244cc45134813cc2c4935b350c604d316144d1c4f30b148d584f355134cf0d732f144d484f351134d400634f014c8c5129c134d244d34a34ed20d0b4713dc8c4d66613cd7d17b5d452d7096b5a256d6493b5824dc8891702242d5c57b5415ad4c55b4e152d3451b22145d304fb4b13dd184f2c113ad144db44135d0c4d265132d084bb0212d33407741019d0005434011 11 2047 5 31 11 2047 22 4194303
def cc_21_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0470238108584042021010808403d15e02f00741370db80dc0681b209900b845c02e01586a424e127013809034802400144002 0x31234cdfc8e37e234df40e37c034de48e378234c984d377038dd80d36c34497091373024ab08d36a038d940d26824cda40a364024970d036c238db08fac72327d40b5b7025da88e3692342380d1b61440b01303c03d6d80d44123cd944a364124e0d16b81456e00d7b7b35ade8d5b75352d08d3b0634ddd092772241aa48f77123adc08e76f238db88db6d235dac8d2e7231d6452b58149c9051b06141c904db4d1357d0135b50452340f76803ad9c0e766038d8c0db62035d840d0a5031cf05134a13c 13 8191 6 63 11 2047 22 4194303
def cc_21_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05e00e00e00e00cc5cc0cc0cc0c42c40c40c40c40b05b00b00b00b00b00b009869809809809021200c10c0042001000 0x1d014ce7ca253c4d392031c5814e6ca67345126c279c8818e280a72c51003249ca14ce4ca27244f3912683b814e1c2e71a1338c089c583ce281a0860738729bc3145ea52ef2a96bad4add5a55ea8af752577a829dd394de98a669c52ba528dd2145e88a261050ba127dcf13de749e5a64eb9c26dcc935e609a4d24cb9725dca92d34c0ef2006b8f033c7018e240b7100578502821011c39a2638d73824a187348 12 4095 6 63 10 1023 21 2097151
def cc_21_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0c5022811408a040160010008004002001000762b909b844e426011088803c21e00d08680205100080010c0800010000000000 0xc5705845cef4973bc250eec573ba150ed8d73b5350ed0973b325024c1724c15c1781524c04d148117be45ee5d177d035ef3cd77ce35cdecd6737355f34d4bcc351f28d43c725ef18977c525cbbc966ae255f0894bc1251f00943bf15eea8577bf14eef8527ad142eac5075a13ac944dbb905eee0177b705c2bc16492055ec814bb1051ec01424b04d87c117ae15ce8c4d3ac15ce1805003154e1c0532f144e804f39b134e500638d014c385339f13ce684d39612ce4c0638c014e5852ba3146 13 8191 6 63 11 2047 22 4194303
def cc_21_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f0392f20e41c83906e2c4d88310620bc4cd942a80500794d11a02c4580b00c5180300600c004a08010001 0x3e0471efa34c2c9c7bc0e3dd069ec83cf601861c5332f2893613ca789a08606077029ea138f4c987c697be24bbdf255e55296b892b2748df0956ef8aafb853b54295ed946c4ca17b44fad9275eb9369cc997ac4bb9525a6e81df540cfa4054590238935cf252e788943bd0b9db050cf1ae790973c34a1de05ced4286b652326269ad93af2c9b4e0d73c94b9e4250eec2e768143c46b9e1b50ac52e774173b30a001b5c 11 2047 5 31 10 1023 21 2097151
def cc_21_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21d902c81601ae0d702b815c0ae0570249c9e24e027013809424a025012808c246023011808c03c29e0042c1c10c08018000000 0x1fa4605980e08d8183fc03435e270ff4d39fd9a13fa24e7f2484fe08f5fb91d3f62367ea46a5984a4df890b7303d65206abe00b54c812c2045e83c8a506cd7a0d1a940734d80a695060d1a0b1a2c1525e8244b503c95a0492940824e80e49b0188fa0291eb7214d65028abdc4f54c09aae712d80825300c4952f8909650392340625d80b601015401029800050ffc099ff012bf40241d0042fc4971f81283ed35c7d86a0120171f50263e90447d0078f9c0d1eb22f3a945d67c69afc8d25f79a2b7534156a49afb8925f5922aed2417c62b4f88565df8ab3a915177e28cf845152682ea2005513209af98125f28228ad04175c288eb05519e1ae3123505624b89c09404982e058050 13 8191 6 63 11 2047 23 8388607
def cc_21_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8e1cbbab8aaa89a9898988a88887a78787878785550424032222019181803 0x8229120f9447f6090d782483a9120e0487f4092082347f20920ca4c7ec0920ba4c7ea0920a02882609208b508209420723c81a4a2061248160a205024006911fc0240068d1fb8244b85313313c24e091fc14c7ee4f07492c 8 255 3 7 10 1023 22 4194303
def cc_21_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209e29c19c09c096394194059e5805805425405405405024e14e04c14c04c04a14624414214014004003c205c021001 0xe902824e04896c5113411843b02c8740403a80f226a2f44a4528926b511cd5a231a744534d84c68b014d0a2112f44125a8804ad0fc94a1f12342624587a47d0148f5ba0a6b2a1455c02729f04c575896c3c12987224a994484c081e9320352f005b0e00a61b8128fe02186a0910d0112189ae43025c8564690b49321501242b3508524a000c930019262ac2441fe0884c40d219a2f43245a85e8ad0b914a131a740634d8584b50a095a1392740824d84e47d0988e60c11941623184a29ab04525518a2c241415be2529e84861182695204927608b088104fc01e9bb03530005a4c0095fe8123fc014 12 4095 5 31 11 2047 23 8388607
def cc_21_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb5b0350e81d01a0340680bcb782d1581ac3582a0d21378604c0180284484900e2182284500a008608400800 0x8d2d7632b5a8dad5a35b558a6d3a0d3428d497a34a5d8d093a1fa4a8ce91a04a428cc8fa32a3d5c24e53e9315da4b6321298c2495349213040f49a0352f40b6300298be09481821822d321825c8568d22d1388b24d22c0388ae0d2182448aa12216a345384d07584c2788f22eb5e8b8d6a2db568acd4a1eb4e80ed362a25e8a694a2324a88a92613a4680e90613a3687c8d55493d8a44e62893557a4c57c92d536494fc84d3781149f03d8a00e6278352a00c4b382923808618a44898d122594481c8d22435083a9720ca3482e91207248888122218448208f218b5c 11 2047 5 31 10 1023 22 4194303
def cc_21_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03d0e6ac8390310e01b47606c0561a83500cf180300508a01211c4304600a11402044008010008c00800 0x23e89247a24e8de4851208ea3f91b2fb12d53e24b1f80ea3e01b1690292400431e00e23c8124782400066b91e89423b81c00325c53c2685289523aa2f46645d90c6bd214d76421ae45c35985e6ab20cd4a401a8c7b3508ec4bd1a89763b1274752498da4851ac9062391d4282368e82bab64565570aac731515f425aa744963902e9580592840ab1c4144b401491e0218de6a11b89723612e10e04829208800c952081200032344e046118c0b23101010a03c 11 2047 5 31 11 2047 23 8388607
def cc_21_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0ba1b05b00ae19aa9819809805de5c05825615225015005005005004a34a04a048115a1211201200e20e00c1025001 0x9c01218413c26e2692781324e82213903446604925092a3b92345523e838464b8c4a53f890c9b03d93406a6100b51901290e34c91c8bd1a5176199a6ca334994468b158d064992d4922598ec4ad1a49463b1234912458a847d06c8c95a8a6ca114994028ab4c50571094a7e12129009b27c12a4e024c9904893008d25c1164b02215604130605a4d8096371224940488d84a90c4d72089a840e23891a2992305113609e10f2309266bd248d763a9aac653528926950b0d1a4892b47525592049d10492a4792341224291c47d1948f57e09eaa01355de25b22c4a645092a731212d40724840c4bf016c8902991004a424086089ae43135c8f44b90a84d2241244292448564692080e24081a47d024 12 4095 5 31 11 2047 23 8388607
def cc_21_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04a165012809404a0220d0438204102002e087003801c00e00662b109784bc05e02f01780a855402a0024c1000608300102002 0x12fc8e25f11a3261349600712a40d25b12630b23c9742512e4492578144a8024624680d785218d0a04b514096c6952d0d19af11cbcb23189627307c4c50281e9ca0359644712c48d25809c4af134358068724510d002624103d39206a65c8f2558944aa1249520512a00926422ecc645a9988ad329156649af4c835d98e69d318d3625124c1e2418ac47b3148ea6211ccc323898446d3048d66011a4092316ba292c64505ba89ecbd13a9782732ec4e25c09b4b7135966268c204c5020269c80453f407b2b80ea5681ccac03894e06d2980d65281a1960318604b8ac49323b922149044 13 8191 6 63 11 2047 23 8388607
def cc_21_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa627b67627417217207206e26e06e066466064164064031a3002e12832802612602412402021651601600c5082004000 0x4e023c9be4613ad17a7522ecdb45598c8a53a4d5a6d9aace834e98c69b1708f67391cce6235824462e0c535980a2b7b13d9c62733884d589898a0203d9c20733780d4ce81880335c9aa4a000cd720822e4d535c8604b9354d3a669a138213d65c26acbc5126da2f4c745d9b86bd324d766e1a74db349998685328d066d12f4d925d9b04b91049661792acd72529ac4a3350942698aeb5415966e2ab348545c089eb2d1359a20ba78c164e782acd005196a269338d72669284b41349966b800cd50019a24b61348564692fc4e25d09a4b20389560690388f25f0944b91249620512a8092089a044c2488984731fc8c50301e9cb035 12 4095 5 31 11 2047 23 8388607
def cc_21_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x3005e1bc1782f05e0bc1516a05409c7380dd1812c2488330600c01803000300000000000 0x862698cf0d327a9264f42409e60993c8100e68224f003c9de0693a117a6422eceb35a9d46b3370d5a641a8cdc3469d268b0cc9367c124cf724587e4831348e610118b3e14d9ec2933c4515a70a0b5f13963626275413677024ced0453c208281c0f4e601acce3449966a90c09720812840e238856468c2c4e19309a197038358068c385327289e4e4134 11 2047 5 31 11 2047 23 8388607
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_39 (Nat.sub p 1248)) (cc_21_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_21_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_21_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_21_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_21_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_21_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_21_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_21_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_21_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_21_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_21_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_21_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_21_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_21_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_21_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_21_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_21_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_21_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_21_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x276a499da916769499e4932792409e4132790409da5167783c9de0d2768499da11400b4f9bd17a6f45d9bcd5a6f34e9bc8e66f2359c84f2721349bc4e66f1359bc0e66fa3c9be8c26f035002d2e6834e9a0d266825e9a09766825c9a094a682519aad3a682509a0576681519a017668051002d1e66b5c99a94252c56996d7252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34a96a5025a34694a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b4392cd264b34592c5264b14592c12a4e84c93a1124b0499340f64d03592c1224b04692c1164b04400293e4a048910d7a4435d91095a4424e91091a4423e918532461449104a6441259100a64402500292e38b5e8e2d7638b5c8e2d4a408389020d238b518f88da3e03a8fa4923e0368e2d423ba508f20923c2408ee0e238a4e8e29263895d8e25463885d8e214400a478dcd423725c8bed5a3625c8bed562fa5e8be9762fa4e8be91a2fa3e8be8f62f9298c40b2310208be4962f8298be09400a4389ed7a27b5a89ed5a2b9388ae4d22b8388ae0d227b528aa12227a5e89e94a2793989e4d62783989e0d400a3f86f17a25b448965121bc5286ed6a2435086ed5a1bb4e86ed36218488861121ba5e86e96a1ba5686e94a1ba4686e8fa1b9298740b21d02086e4961b82986e09400a3b8681221a04484517a1145a860d721825c84515a1145285a9321125a852d4215024852942112568448fa1123984453611141844136110410028ddfa45e83e511fa4528389120e0487e8d79fa352832931fa34682e931fa3457e897a09828826091fa25a820d42082507e895a0523c8144a2051248140a2050247e8949fa24e7e8935fa23e7e88f5fa1297e8495fa02a7e80a5fa0287e8099fa0257ead39fe0347ead09faa4e7ea909faa3d7ea8e9faa367ea8d5fa0240028cdf2b497e0971f82507cad15f2a497d8d71f63507ca915f384c7ce111f383c7ce0d1f28497ca1140094f7a4979e925d7a4559eea387ba8d1ee8387ba0d1e914e7a4519e913e7b00f1ec0307a44d9e912e7a4065e99387a64c1e901500252dd835e760d75d835c760d49d83517964d9d8350790971e4250760979d825d760971e1b5c786d41d8252760945d8250760539d8149774971dd250774571dd150760179d805d760171d9b5c766d41d9a5c766941d8052760145d805000251dd715c70a959d615c70a955c295e70a575c294e70a535c294c70a519c2945746519c294470a4f9cf94c73e511c293d70a4f1c2936734531cd14470a4d5c293470a4b9cb14470a4b5c894c722511c893c7224d1c281a70a065c2818714131c50447140f1c503470a059c281570c535c314570a050009436c3169c12506c3159b0b5e6f88e1be2346f80e1be0346c2d69b0b566ec8e1bb2346ec0e1bb0346c2d49b0a496e6091b0a416c28e9b0a396c28e1b0a366c28d5b623e6c28d1b4a386d28d1b083a6c20e5b08386c84a1b21246c20d9b08356c20d00093f681179af244681149a025a6b6d41a0256680939a024d680579aa93c6aa4d1a015a680559a793c69e4d1a781869e051a0152680519a013e6804f5a3b4e6924d1a3b4268e4f5a013c6804d9a01356804d1a012e680065a00150024ed8f45e63d1699c35c6709719c2506701719c05063d15999a386668d1998386660d18f452662d318f35a65cd419725063cd598f24d63c9058f2396520918f23163c5699335063c5598f13e6464f18f13963c1358f83c63e0d18f0410024dd8e1445fd1798d2445fd1498c14c5fc9198b14c5fc9157f15e5fc56988350620971882505fc5598494c6124f1849346124b1848186120517f1525fc5397f14d5fc4f97f1365fc4b97f12d5fc0657f9385fe4c17f0150024cd72b5a5f6d4172b565cad397c0245cad097a8485ea11172a5e5e0931782445e00a1780245ca96972a565ca94972a4e5ca92972a465d00a1740245ca909728295ca0940092f5c61215cb5e572d495cb4a572d195ca3e5728f55c95e5b45316d1445725695c9565a85316a1445a80616a01457254967a4459e0e16813459e0d15c94e572535660245960e161a4e58690961a3a5868d96192d5860e9621245860d95c94c5725295c9465725155c9445725095c9365724b95c8195720540092b56c1215b044504d794135a55ed7157b5055e9715785c55e14141356504d49552345540e155034504d394134a5491615245054813152040504d19413425428f14125a53cd414f2505049594e2385049394ca3c532091412425044b94b14c5044a54103e5040f54103c5040c94784c51e111410315069294602451690141a465068f941a3250e0914313c5064a54183d5060d54103000249d3f9444fe1212bb5e4aed492bb4a4f65312bb464f24f12ba364ec4f13b0304ae8d52b95e4ae5693835c4e0d41382504ae5593514c4d45113513c4d4061350144ae549342384ae5393313c4ae5292b9464c0571301544c0061300144ae5092b93e4ae4f52d94c4b65112b92e4ae4b52b8194ae05400923492d2524b4549292924a4949292124a4649291524a4449257526050492555249494925140084f48e9211715e45c5751705645c1391704d4820e91704c45c1191704545c1111703e4741311d04445c0f51703c45c0d91a84c46a111170354660d11902245c0d11702e45c0991701e00212d0e35d4548e115234438d450e25d4389450e15d444531111444444f1111344385450e14d4385150f1384381390e04900211d0d05c4125590c05c4125550485e4121750484e424931092404121190483e4120d90482e4188e1062304120990481e412074008433df17902a3440a4d0f7c523ded78f7b5a400971002503ded58fda383f68d0fd9383f64d0f7b523de934f7a453de8e4f7a353ea8d0f794d3de514f893c3e24d0f79393de4d40083f3da0d0ec95a3b2558ec94e3b2534f3a483ce910ec85e3c80f0f20343b2168ec8563b2148ec8463b20f8ec8363b20b8eda383b68c0ec8263b20780083b3ac920eb24434f178d3c5a3a0970e82503a0570e815034f158d3c5239ad20d3b5e3928d0e49343920e0d3b5234e938d3a4d34e930d3a4234e904dfb4e3824d0dfb4237e098d3a4037a900d3a3d34e8d4d394d34e504db24036c8d0db03834e4f4d9a303664c0d393535c900d703c35e4c0d702434e168d5350354d00d513034e158d383e34e0e40083734a130c3146346130c314530c178cf04c33c0f0cf03430c168c305632e0f0cb83432e0b0cb82432e070c305230c138c304d30c0f8c303d30c0f0c303630c0d4c603d3180d8c603530c0d0c302e30c098c301e30e0d0c301d0020ccc20482d8d78b63522d8d28b63462d8978b625a2f8d70be3502d8958b62522d8938b624a2d8918b62422d84f4ba0302d84d4b894c2e2510b61292d8494b70342d8168b60560020bca635a2d2d40a6356298d38b3134298d08b224c2988e4a6231298528afa402be8f0a61462984f8a613d298178ac84c2b2110a605a298158a6052298138a985c2a6150a604a298118a60422980d8a602e298098a601e0020aca4a4429211091b5e246d68a1b5c286d40a195c28654091b56246d489f93827e4d091b4e246d289e24c246d1891b4226e9209c03426e12091a5e26a8f091a522668f091a4a26290091a462464f49193125a8f09192d2560d0950302464949184a24c900931342461189182e2460a4008271c0d688fb5023e1707035623a0d07034e2364d0703422309308c0241c08e4702311c0568701562260f0701362220f07013521c920870481c01788504c2141108503c1c016870056208130820442080b0820241c01487004e1c01347004c1fe1107004a1f89007e2301c0118700451da9287c2401da91876a3e1ea09076a321e64f0769291da4847684a1da118768261da094700441d21307483c1d2070700421c00f8730441c00f47002e1c00987001e1c21107001d00208c5e15e1785686cb5c1b2d406ca5c1b29405e1561a85306a1441a84f06a13417854868a381a28d05e14e19c4f0671341785285e1461785085e13e190530641441784e85e1361784c8622481781785e052178128602401781185e03e17a1105e03200207c4e95a13a5584e92e13a4b45aa4816a9104e85e160130580441600f05803413a1684e85613a1484e84e13a12854a4c1529004e84614c0f05303413a1084e83e13a0e84e8361401305004413a0c84e82613a0780081b1349204d2440e49783925a126d7049b5012697049a50126170392560e49484723811c8d0470340e49383924a11116044450110930442400e4918392420e48f83923a1064f0392390e48e04003c0e48d8392320fa4f0392310e48c03ca300f20b03905a0ec5403b1200e41583a2300e40783901900205c37a480de1100115e0045480114a0d6900011460044f8341440044c832a300ca0b0011260c60b0011250041780105d0041702d0540b41302d0440b40f02d0340041682b8500ae100010560041542a138094138250420940e8281300940d82502e09a0d025022096480250160041502185c086130218440860f021834086070010520820e00104e07c1701f0540041341d83a0760d80104c06a1701a85406a1101a83c06a0d00104a0041181885c062150010450041101505c0541501504c0540f0150340041080103e04817012054048130120440040f40103c03a1700e85403a1300e84403a0d00103a0360c00103602c1700b05402c1300b0440040d40783a0264c00783601e0b80803401e0880103401217004854012130048440120f0010320040b80102d004078018540060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 1273 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 672 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_21 : treeBlockF 672 704 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_22 : treeBlockF 704 736 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_23 : treeBlockF 736 768 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_24 : treeBlockF 768 800 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_25 : treeBlockF 800 832 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_26 : treeBlockF 832 864 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_27 : treeBlockF 864 896 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_28 : treeBlockF 896 928 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_29 : treeBlockF 928 960 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_30 : treeBlockF 960 992 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nj_21_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_20 (fun _ h1 h2 => treeBlockF_at nb_21_21 h1 h2)
theorem nj_21_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_21 (fun _ h1 h2 => treeBlockF_at nb_21_22 h1 h2)
theorem nj_21_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_22 (fun _ h1 h2 => treeBlockF_at nb_21_23 h1 h2)
theorem nj_21_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_23 (fun _ h1 h2 => treeBlockF_at nb_21_24 h1 h2)
theorem nj_21_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_24 (fun _ h1 h2 => treeBlockF_at nb_21_25 h1 h2)
theorem nj_21_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_25 (fun _ h1 h2 => treeBlockF_at nb_21_26 h1 h2)
theorem nj_21_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_26 (fun _ h1 h2 => treeBlockF_at nb_21_27 h1 h2)
theorem nj_21_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_27 (fun _ h1 h2 => treeBlockF_at nb_21_28 h1 h2)
theorem nj_21_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_28 (fun _ h1 h2 => treeBlockF_at nb_21_29 h1 h2)
theorem nj_21_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_29 (fun _ h1 h2 => treeBlockF_at nb_21_30 h1 h2)
theorem nj_21_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_30 (fun _ h1 h2 => treeBlockF_at nb_21_31 h1 h2)
theorem nj_21_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_31 (fun _ h1 h2 => treeBlockF_at nb_21_32 h1 h2)
theorem nj_21_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_32 (fun _ h1 h2 => treeBlockF_at nb_21_33 h1 h2)
theorem nj_21_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_33 (fun _ h1 h2 => treeBlockF_at nb_21_34 h1 h2)
theorem nj_21_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_34 (fun _ h1 h2 => treeBlockF_at nb_21_35 h1 h2)
theorem nj_21_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_35 (fun _ h1 h2 => treeBlockF_at nb_21_36 h1 h2)
theorem nj_21_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_36 (fun _ h1 h2 => treeBlockF_at nb_21_37 h1 h2)
theorem nj_21_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_37 (fun _ h1 h2 => treeBlockF_at nb_21_38 h1 h2)
theorem nj_21_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_38 (fun _ h1 h2 => treeBlockF_at nb_21_39 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_39
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x33333333cccccccc
def s_22 : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def g_22 : Nat := 0x11111113044404cc
def ep_22 : Nat := 0x20000008800000002004000c8000000020400040000000000000000001111111004440400
theorem epk_22 : ep_22 = edgePack 0x33333333cccccccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0x33333333cccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004f067813818074001f82fc07e03f01f80f037803c01e00f007023705b80dc06c0b30d980cc06603301980cc05e22f000dc001 0x1e07838490c527172422d47c328f4b09f151322825a4e4949825118462207c3e0c8740f0d812190382c8c054160a0241269022d00409e079300b0681648035180604c0a0880c920152002238034618ad3f09a5e0b47ba6876e93ed925d7a47a8487468fe891dcfa379c4673653e68a5cb94a9028f02519fca1bd13f79276f04ddd499b812f6825ccc4ad9493b2123562449e13d3025a5847470868c0fd141d9b83a3206e340d860198b82f130561c09c24118401f070360405c04098001f 13 8191 6 63 10 1023 19 524287
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8060080200801f17c13c4c12148111314c0300c0288821c470184601444110040100220802008002 0x1f940748e2234a86d1a1239828c6014a7c519e939784c5d92e72489c0365a0d55838420e1b24c6a901a14c665016838608f17924568c10930400c15a3c528f0e0104a9012040428f1013c 10 1023 4 15 10 1023 18 262143
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8fc3e1e1f0783c1c28640201008040200a650281048040200e252208c44220088040000 0x38092e140b28d2c028c693b0242be8eaf236ba52ad946b44bab92d720e8d8362c0a46821aad22a344a69229244a252281449c132684492482502c90091c0345a5118034744c14824 9 511 4 15 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x94250942508520180200801d3741c16c5b059551541414c530449101e87018451104401004004c01 0x3f238fa8d3e038f60d1e84878123b818ec052c920b0483a24ce6912b930e40a38824b84b35818b24b3593cb04b3794adc51b693dd84d7392eae4b5d83a3a0db501ad205b392cb44f2ba3cc48d2e124c20a1d038 10 1023 4 15 10 1023 18 262143
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0acea1a4681a02268822088220882206ddb0685825c5705c1344c11244101401003881d04001 0x104244f0289d049325123d2a2e1409928d1e51660972e922400744c0da59ae4ab50944b9269423ca44905c910a11650228a0420405c4991693229204304c830807e0a890134304084481065023da74034d8e49d1a90a30a73794989285105061ca04284e820847c0a88c134012c 10 1023 4 15 10 1023 19 524287
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e2713883c0200eb6d361b0d86c361b0ae54285409948a40be582c160b035110804004 0x1808e2fd1a5f138bd2685c112f01c5d834b9291705118c903792c5d2416ad72d1a85995cb22a162172c028311205c240c2482b92656a4460261584a2ac9255028a90494e4e2989a14044a5071480d17c9821048a129940501789013834 9 511 3 7 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9248575142c5101 0x31d30c85231944310d11048c40e30c34430e0bc34 6 63 2 3 9 511 18 262143
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_6 (Nat.sub p 192)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x31948c74c3194401d3f0c38c30d0074b01d1eee38bb8d2ed38bb4d2ec38bb0d00743b8522e1440193c064bb0d72c350b0572c150b0172c0500191ea64ca9912a528a9492a428a90900643a44e29134a40e29034018fc063ba05328140018de74289d09006330153c054b9851a612e0152a475c91d42465c91942445c91140054782d3a0a4e8290a094e8a9322a408250a09418250218408213a0e408350208420151a012c0150dee387b8d1ec387b0d0053f014ec053776061d814014cdc64c71911c42871090052f69529a546694f5a5356b4f1a41a69058052e674b0052b0149c0523579398634610a15e42578e95e36575297140575195d2e588d16028574b4052250d2143445092142445052141440113d344c4d110044b0111d202c4948120240110c043f010ece34a38d18e239388c4e14a3f500e146384e4e131384b8ea3838488e036010e8ce4c33900cd4c3350004371b938be3c2f4906e421b8f86d3e2b8f06d32298f06d2d1b4946c4a2490090401b1186c3e208f0813c1b0c8783c1b07871241b0480436190700433010bc5230140b05024010ac3f480fd003d3c0f4c004270a8c0284c0b48028440108c041f0106c0e48039000e38038c004170104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 201 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 201 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 201 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 201 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 201 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := nj_22_6
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f00f0ff0f00f0f
def s_23 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_23 : Nat := 0x101005071050070f
def ep_23 : Nat := 0x40020800000000000000000000000200400008000000000000000010100002100002001010050410500400
theorem epk_23 : ep_23 = edgePack 0xf0f00f0ff0f00f0f g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe817403983c81e01566aa83540a80d4029834039e0cf027813c09e04f025892c09604b025032029004802401104860a9680d0001 0xf93c0e0340e82c0e0280f1380d84400d5e00d5a00d5600d521914e1794a17146169421613e1493a14136139320052e0112d00c5e00c521304a108461003e0d0320042a0042900426010210041600415004140ba40048240a14404034004140043800c5c078540703c0683404834004300402000c5c030540284c020440042400d5e00d520c14a0b1460a93e099320112d0052a005260052500c5e00c5a00c5600c520904e0884a08046060420583e0503a03836018320042e0102d0041e0041d00f4fd934bd634700f4300e4fd3a4bcfa4700e43cca3fc6a3bbb237aea330054f00d4b0054700d430053fac13b00537a71330052f9e92b005279792300c4f9504b9104700c438c83f8683b790376c0336382f5802b4a8271a8230c81f0041b00417008130001f 13 8191 6 63 10 1023 20 1048575
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x88043060070008003f05f80f817619694b0054122211008803c21e00f007803811c00b0c50228014009044021c10a1020c082001 0x38048724d0f422004343806870090e49a1b8440082926d6a49ab4834e8e6851a8e62d18c495a882ad0653a04a11e13d36274fe4d9f49ab91341a25c26488062f3785a6e0ac03149b4273584d6a098ce12980232f045430887e108f81f1e03d3b05c010a80213018223a03c6c0748c121a2383346844110021a1893c302683e080aca6151441e060010f0901e0e9241d240484c08c9212a4000898440f002120e824 13 8191 6 63 10 1023 19 524287
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c938260ca190320230c41881086104017c2f05e03a1740e81d03a0740d89b0341680d01430710c018030003 0x2f93484131e83c6e072e82492112382cb2090e01cac052a02492512392ca00925930940c24018984ea49368e4ba3122380662811b892ada46b48fac232ae4a6a921a612a9046a20fa78327a0b5b82a9c09a682588090d81e2804a104c820f2001c 11 2047 5 31 10 1023 18 262143
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82c2ac6a1a4663946328861184210535405012248120444f23c0e1344b22c0a1280912407201c00 0x9a113f03c980d2582494093da40f4502482490093c1288e0d310248a0d3e24af291bba3eec8c8f129ea487603dd20eb0836be0d62034e80bb982de21338044700d36134d0111c034700934934d0112c824a009311308e4b33240b48f32a30c8102883cc60c30824 10 1023 4 15 10 1023 18 262143
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9819809429409219018a38628225194e14834424213a43813232e22c12632411e31a21a01621601410c40a1043040002 0x3a8309d078d2080e09a1c2309b48134502649a0053c39258010f0e40e00f5eaf6b556d5807a954b4ea86954ad1a91a15124a9f48d2c8f8e91e8053d29272014d67898ce04a9808d2e0f8f81ecb82e96052fe089f410b90205d069284d1702200c34792a8b60d21c1e4314c77278b4112441a2c8348f268ca111981a0f12c57088ac0d230922a84400848a80d2289a2984401828f2951481a42834870490a4f219263ba3c51089080d1401a4113463088c805138224003c 12 4095 5 31 10 1023 19 524287
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208017a37817617607607417217016e16c16c06632fc2c12c02a12811e51c11631601601601220c30c0082080061003 0x4283cbe4817a8f21026400247e068800e1900e53a4ca106872080e49a2104c680898cd6b15ab6234ec2685828e70118df94abc28d764fae89ecb135362640317ae42d5c056018a56e13ad8255a846b4085660da581ad902e008540109828115881e3603af80c1ec103d020ae6b95ad4002ae5615079040f0082a89c00534770414e932982650a3476061360928d1e34820380694290280204c834 12 4095 5 31 10 1023 19 524287
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa619a69a09a09a096263a6016005a35a05a05815615415215205205014e14a24a04620fc0e00c1082080042021020001 0x50069c20f7681d70036df06b920bb78116d03400829ce53764a577946ed28b904fa049900c5eea0b5d215806297404ee709bcc0fb941ef203cb4075c60db881aee8343f065b80b80215004260c045b607b640ea0a3491499ac1032c1e20a38664794c1326c1200d5c8727996912989a648349d049aed2b55a300e5ed44b5a695807296924ed1495a091b3d2158a3e3c47a014b7389480525272439a16b302b6504ec8085760eae81ccb8363c0632e09acc129001e1502403172f4a253834c3269460d0021220014 12 4095 5 31 10 1023 19 524287
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf82f80f80f41f01e82e41e01d43d40cc2c814a04414403833803023003002822802802022001c11c0103043040001000 0x341a0264091f84804b1207c0983e849096248f824000da83e4941ee26000a4c7a8a0002130038bd0c45a8422b007149e669cdb34d839274189360a498d124952922c1090a06483012407f91ebf88d40129a2f149004a2bf4505f60b4f60567a0273a0135e807cf3039778193b40c578054980261080f058048c4048f124078026380091dc098df0347601e3ac0d001088e10345081a1900c19205882020708261040f1b403862130 12 4095 6 63 11 2047 21 2097151
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0aa2a81a61a607787417407217017007006c26a16a06a066233a3203203203202a42812802802421a518104a040002 0x8f0406582c2124c5304c00f5e90b5a9035600f528734e73b4d8fa4d8ea4554a3d8e2398da3567a310053d8d13900535169318b04a8a8497a046738417a036890356502e4182200c14780347704453a4c33240200282083c508348c15a8b9568b14e8a94d799456c9425f93a4e1361312e0c12200c5e8a05a8985600c5289046798458883e5b03a88036338328782e0042a00426088228701e6c81d85a5c852500055c849503324c53a4c7a84c8034c342445f0384d0344d8242c9348023d2c2357e04a7b8467a83e788325f02a810261281e0b812802405e828 12 4095 5 31 10 1023 20 1048575
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1c9ac61c60c41c21c20c20c20c20c20ba4b81b80b4281a7e17e07e07a247a4604604413c43a13a038105a040040002 0x24e0036bc01b52a69a552cd180147c00a3d0051acc88c8032bc0195a00cab00654a8a29d4214aa08a35005080126c00935004974c84b5820728d0311480ecfc0667c02a0a0110049a4ec100014700195c9b0aa4d40626802800924004982300c0036bc01b529e1a54e8d180147b3223a0051b0028d4032bc0195a00cab00654a7229d3814a9b8a34cc5080127c0093d004974c84b5800728b0311380ecc40666002a0301100c1c0060c1140400195e00caec8c554032a51814a7d8a33344f9122640092a0049300615a460ab2e04e8a0254b4119d40852c03e5c81d4ac0d8de0640182e00415002098030440181e00c0ebe80d250471272347c8220060d0030880085c91a2f007176526bb21359841aac98d464a4bad42595592ac90944012ba01959004aa806544030bc0185d00c2748c12403084018418b81d3d80d99805c880220040d0020588468886020 12 4095 5 31 11 2047 21 2097151
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8685a8408408408405585405405405024e14e04e04e04a21f61e01c11631411021000e10c1044040040002000000000 0x2c447b6123ab011b57c8d58625302121b59a6da4d2ae668d7134500d2f5b896ada4ac01a52b61275ac936d447d6923d00496da04a40124b331216101ca380c59e05b6702ab3014d940a2c804d63025af0120fc084038bc01c5200d2d0029580149c00a4d00522d4c908032bc0195a00cab0065480128c00945ae09f5084eab626d381320049754c4b45e03b5a019ac80a844046ac07955030004925444e2a026001c5e00e29002936a649400a4600522806578032b40195600ca90025380129b5713ea009d5504da662640092ea98968b4076a40334f01506008d284f0012994913ca602007409294061470240e89051c4d29248800a34a401c5180d28803143014 12 4095 5 31 11 2047 21 2097151
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0450a00b0007e0be05f00d0a29014009824032000e087003801810c0060028214008084001c10e007002060430200100002000 0x5e09314c0991e14c6b09e2804d0d0088a1034258125e8902f649579246bc11f5d08ca982533b1218f01e93c0d5ac05ade02500e2f63116b108ac01c52c11a75a8d370e4b584256c19275b09370647d82239b99195c48c40129b42149004a2e04506962533a121c00275fc136fc098b604952822df410af8083770408e81ebf80d5aa05a9f025310125d4932e808160024b912657c092e00516f0240052258809001469610244d812588532c22784012c3311830c0e11e06062130 13 8191 6 63 11 2047 21 2097151
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609609609419216386016005e15c15c05c05825425405215201fa1e01e01e01e01641411210e2083042021020001000 0x2104c53a3c00f5ecf35aceb5600f52c8b4eb5b4dcb24acaa49c1a46b5a41c1a36c92350053dce13900535a01318f84d7f8455483dcd839cd0355a031620294802100e34baa34b92445304c32040200284d8242083ccc35acbb56cb34ecab4dc1345b4b4200e5eca25ac9a5600e52c9246c1245c8a3eb4a3da69399e1310052dc8129005259c1216b83d510356882dc7829c7025338210055cc5950c505cc4850bd84025920bd030c302400f50c2a50bc8300064cbc0400064c3234c 12 4095 5 31 10 1023 20 1048575
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0de0de0da2da0da0da0d62ab6a81a80a80a80a807d67a17a07a076243a42042040138436134134001a 0x6e40f370061b523cda118007178038bbb145500e29006d5b626aa01b4e00da6e788f774473b7235b71188025340128a0093d00c9c8024d4032632103ddb01cecc0d5d406200b5cd8a2f007174036bc01b5d00da76c4d240368401b41d812ee50967104abaf251004ae806564012aa019510049e8024d75c0bb140598402aeb41440347001a304a018006d78036bba235500da9660d2b0e68c01a56d112aeac93b28495aa246b71210068f80347a0093d0049a8024b4032520092500c90b180e526062d402dd4814ea0094de04386134c29220068d34a071a40340052e006953448bc01c5dd31aee78d67106aba335100d2f0069740349da224900d210069072e47584236004ae806564012aa0195100496802497420bab90595582ae801458a05292021 12 4095 5 31 11 2047 21 2097151
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_13 (Nat.sub p 416)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xd9a39dc03cdc030d9a35d9839da23cda230d983500b4bd6b49d6a5dd6a51d685dd685100b47d424ed4246d4029d402500a4bd035dd2038d2034d0351d0249d005dd005100a47cd35acd356cd139cd039cd03500a3fc735ac7356c734ec734dc725ac7256c7246c723ec7129c7029c702500a3bbbc5ac4950c485cc4850bbc56bba5ac3024c2a50bba56bba3ebba39bb941bb84ebb84dbb84cbb842bb841bc24abd240bc246bc23ebb84000a37ba24cba040af346b924caf345b7828b7824af25aaf256af24eaf24daf23eaf23daf129af02aaf029af028af026af025afa3dafa3aafa36afa35af02400a33ac93eac936ac819ac8150093ba793eaa83caa830a7936a792da7819a8138a8130a7815009339f34aa60409f346a5030a3244a3038a3934a30349f14ea1818a18149f14a9f1469f1429f0199f0150092b9834a9d840983469814e9814a981469a1549a0189a014981429812d9801998015009239584e958469583e958360084b91b5d93a3893a3491b5191a5d91a5191849008478d35a8d3568d24d8f0408d2458d2398d2358d1390083f8715a871568714e8714d8705a87056870468703e870368702e8701e0083b79c5a84a5c84a508495079c5679a4e79a4d79a4c79a4279a418102679a408024079a3d79a35799417e2407985a7d1247ba507c2407b930798567a9407983e7983900837782407804c6c9467704c6c9457583c758346c85a6c8566c84e6c84d6c83e6c83d6c83c6c8366c8356f03d6f0366f0356f0226c8346c82e6c81e6d0346c81d008336434a6b040643466425a642566424e6424a6424664242641296405a6405665a446404e64834640420082f58b5a58b5658b4e6193458b4258a3958a315894a5ea405ea3c589465893e5893d5885a588565884e5884a5884658842588365882e5881e0082b4b35a5635c56350561504b356551384b34e4b34a5324c5304c4b3464b34251a3c4b24a50240500404b2464b1314e83c4b04a4ca404c9404c9344b0464b02e4b029008274a1341b35a1b356488341b34e479341b3421b239461241b231451341b15a1b156438244224c4293c420341b14e411341b1424003c1b1363f03c1b13539a4a3d2403d14039a463c12839a3e39a32399213982e3982d1b1343804c380441b05a1b0561b04e361341b04d1b04c34134340441b04a30a4030a30308403083031130308241b0462f9341b0452e8242224a222462223e2c82422232221292b014221212a0242204a220462203e280242203222026220252293a251302503022936240182292e2292222811220241b0442004c2003c2001c1b0421b03e1e8441b03d1b02e1b01e1b9341c0241b8441b01d0082319a3819a340d14e1813c181340d14a0d1460d1420d13e1514c151440d13a0d1360d1320d04a1124011930119241103c0d0460d03e0f93c0d9380e82c0e0280d8440d0320081f0114a0ba40011460113e0a144011320104e0104a01046068540683c06834010420103e0103a048340402001036020540204c02044010320102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 443 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 443 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 443 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 443 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 443 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_13
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def g_24 : Nat := 0x15151557155537ff
def ep_24 : Nat := 0x4022a800000042000022aa00000042004000c8040404020400040010101002100032001515155415550400
theorem epk_24 : ep_24 = edgePack fullMask g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 8, g_14), (m_16, s_16, 7, g_16), (m_15, s_15, 7, g_15), (m_18, s_18, 8, g_18), (m_11, s_11, 7, g_11), (m_20, s_20, 8, g_20), (m_17, s_17, 8, g_17), (m_23, s_23, 8, g_23), (m_10, s_10, 6, g_10), (m_19, s_19, 8, g_19), (m_9, s_9, 6, g_9), (m_12, s_12, 6, g_12), (m_21, s_21, 8, g_21), (m_22, s_22, 7, g_22), (m_13, s_13, 6, g_13), (m_2, s_2, 5, g_2), (m_3, s_3, 5, g_3), (m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_16
  · exact lb_15
  · exact lb_18
  · exact lb_11
  · exact lb_20
  · exact lb_17
  · exact lb_23
  · exact lb_10
  · exact lb_19
  · exact lb_9
  · exact lb_12
  · exact lb_21
  · exact lb_22
  · exact lb_13
  · exact lb_2
  · exact lb_3
  · exact lb_6
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9882b2e7a7c9e8f20963b625677b3c5b66d607a571a04f99d3b064ea0538054d418feed3fa00fe013e820ec9b2ddacad1426e8c666b158801eef002f00001 0x26b7075a83acc1d620e2e8716498aa1c515daebad6576aaeb51052e8296414aa0a5114aeaa56452aaa95144370618910bc185d0c25121183074f8360417020883034281626b7935b89ada4c6b2635131a498ce6c6626319318498ae6c56262aa2dbd16d63b671db1a2d7d16ba8b5b1daca2d5d76aa3b531da892d3c96964b4725a1829bc14d60a6705318297c14ba0a5b052c8295c14aa0a5305288293c14960a470521828fc14760a3705198a5bd12d6296744b18a57c52ba895b4cac8a55c52aa895344a88a53c9296c94914a39250c9282293f3c9d8a4ddf266092f04958249c1246886f0c35a219c30c6885f442e8616c30b28857d02a8614c30a2484f0c259211c3086f83f0c1dbe0dc3066082f04158209c1046a81f0c0d8a05c30264d6d1eb48f5947ac28c6e2636a317898a43b6e1db68edb076d23b6525b112d8476b43b5625a712d35768a4b420536829a414ca0a61051c828c452dac96914b2b2584f27309316c36861a5b0ca1861841eae0d47adc1d6a0eb307589b8ba4c596e2a9314436ba1b591daa86d4414ba0a59052a8294452baa95914aaaa54510dc1862442f06174309490460c1d2e0d8105c08220c0d0a0587ade3d6e1eb6a31bc98d66c672631a317d18ba4c5b262ca315f08aa4c5326288edac76d43b691db38ed9876c63b611dab8ed5876aa4b4f25a716d2d768e4b4325a1029bc14d60a6705318297c14ba0a5b052c8295c14aa0a5305288293c14960a470521828fc14760a39051b828cc1462296f44b58a59d12c6295f14aea256cf2b2295714aa9e54cf2a2294f64a58a51c9286293f3c9d9e4e4526eb9338c98824bc125609270491a21bc30d688670c31a217d10ba185b0c2ca215ee0aa18530c289213c309680470c21ae0fca07a183b5c1bae0d43066082f04158209c1046a81f0c0d8a05c30268d6f26b59b59c9ac63c6f1e370f1b478ce3c651e318f18898be5c5b2e2d2f15df8ac4c531db38ed9876ca4b5f25af16d6cb6b4eb572dab12d4c96a43b4f1da70ed3414de0a6b05338298c14be0a5b052b8294c149e0a4b05238290c147e0a3d051d828e4146e0a350519828c452def96b14b3a258c52bec95b14ab9254c529e794b14a3ba50c527e293d749dbe4e4526e29357499ba4c4125e092b04938248d10de186b7c338618c90be185b842b8614dd09e184b5c238610dd07ee83d0c1d860e5d06ef8350c19860c4105e082b04138208d503e181b140b8604d7ade8d6e5eb58f5a87ace3d665eb1a358898de4c6b26351319cd8cc4c63262f9717898babb6f5db5beda876ce3b661db192d7c96bc4b5d25a792d3896965b4925a192d0896820a6f05358299c14c60a5f052e8296c14b20a57052a8294c14a20a4f05258291c14860a3f051d828e4146e0a3305188a5bdf2d629674cb18a57c52ba795b3cac8a55c52aab9533ca88a53c9296c94914a39250c9282293f3c9d9e4e4526eb9338498824bc125609270491be1bc30d6f8670c31ae17e10ba185b0c2cae15d70aa18530c289213c309648470c21ae0fe107a183b5c1bae0d43066082f04158209c1046a81f0c0d8a05c30268d6f26b59b59c9ac68c6f7e358f19c78c64c5f2e2dbf15c98a60b6f05b582d9c16c60b5f05ad82d5c16a60b4f05a582d1c16862a6f15370a9b454ce2a651531a298854be2a5b652d0a95c54ac2a5315278a92cf4942a4715230a90c147e0a3e051d828dc14660a3214b38a59852ca495f24af1a56cd2b5195734ab1254c92a5194f74a70e52c7294f9471ca34650dd284093f049f024ec12740937049b024cc1264292f1497224b510de186b54338618c90be185b542b8614d509e184b54238610c107e083b041b820cc505ea82d0c158a09c504a1823540faa07430361819540baa054302618117eb7935acdace4d635e37c71b9d8d63c671e318f18898be5c5b2e2d2f15e18ac4c5305b782dac16ce0b6305af82d6c16ae0b5305a782d2c168e0b4315378a9ac54ce2a63152f8a96c54ae2a5315278a93454967a4a15238a918548a0a3f051d828dc1466e96f1cb73a5add2d4e96794b30e58c72c4495f24af1656cb2b4e9572cab1254c92a4294f14a70a534127e093e049d824e8126e09360499824c8525e292e3c96aa1bc30d6a8670c319217c30b6a8570c29aa13c3096a8470c21820fc1076083704198a0bc305628270c11aa07d503a181b0c0caa05d502a18130c08935b43ad21d650eb0a31b898da8c5e26292edb4b6d2bb652db092d35f68a0a6d05348299414c2296d54b48a59552c2186d0c348619430c2185a442b06134308aa81e0c09075bc3adc1d6d4637931acd8ce4c63462fa317498b64c59462bc515498a64c5145b7a2dac76ce3b6345afa2d7516b63b5945abaed5476a63b5125a796d2df68e4b430537829ac14ce0a63052f8297414b60a59052b8295414a60a5105278292c148e0a43051f828ec146e0a3314b7a25ac52ce896314af8a57512b6995914ab8a55512a6895114a7aa52c528e4943149f9e4ec526ea9330497824ac124e09230c35861a830d2186744330618c30c21857442b06154309e184b0c238610c307e183b0c1b860cc105e082b04138208c303ea81e0c0d8605c3026181226be131e0d8e8885c0c28361101ac03c7c76380edd1c6c8f834763c0f1d076f8f8440c1c0e0d03ade1d6e0eb6bd1bcd8da4c6b26349b19cd8ca4c632630a317c98b66c572629bedbc76dad36b75b48ed9c76cac36375b0a2d7df6b63b571da992d3cb696fb4725a1829bc14da0a6b05348299c14ca0a6305308297c14b60a5705298293c14960a470521828fc14760a3705198a5bc52daa96b54b48a59c52caa96354b08a57d52b6295744a98a53d5296294724a18a4fcf27629375499824bc125609270491861bd10dc186d0c2fa217830b618590c298614830a2184f0c2586128308e70460c21860fc3076183a0c1bbe0d83066082f0417020ac104e082304110607c3036181a0c0b8a05830264c5046b6295a1bac88d605dae16d4030d090640eb7075b518dc4c6926311318498c08c5e6e2ca3149b8a2db6e25b492d8896c21b4e0da6ae935748a094904a0824f4126aa86954308a134508add6f46b7375acdad46d6736b33758d1ac44c6f26359319c98c61c5f0e2f0717506df0b6b1db38ed8db6bebb5d2dad96d65b6aebb556da996d44969e4b4b25a392d0c14de0a6b05338298c14be0a5d052d8296414ae0a55052982944149e0a4d05258291c148a0a43051f828ec146e0a3314b7aa5ac52ce996314af8a57552b6a95914ab8a55552a6a95114a79252c528e4943149f9e4ec526ea9330497824ac124e09230c37861ac30d4186738330618c30be485e0c2e8613c909c184b0c248610c308418410c1f860ec306e18330417820ac104e08230c0faa078303618170c09860487adc3d6d462ec315476d48b6645ab3ad54969c4b42052e8295414720a31549caa4c430b218515c1b060d5dadced6d3636931a4d8ca4c6145b70edb436d21b650db106d8436c08b5e75ac8ed4876a25b4a7da3029b414d20a6505308a5b552d2296554b0861b430d218650c308617430aa183a5c1b3f5bc9ad66d6726b1af1bca8dcec6b1e338f18c78c44c5f2e2d9716978af0c562629badbc76dceb6b75b53ad9c86cc3b631db112d7c96bc5b5b2dad3ad5cb6ac4b5325a906d3c369c1b4d0537829ac14ce0a63052f8296c14ae0a5305278293414960a4705228290c147e0a3d051d828e4146e0a350519828c452dea96b14b3a658c52bea95b14ab9254c529e794b14a3aa50c527e293d549daa4e4526e29355499aa4c4125e092b04938248c30de186b0c338618c30be185b0c2b8614c3096184a0c248611d708c18430c20860dd706c18350417820ac104e08230c0f8606c302e18137eb71358898babc5545b71ada8d6cc8b6225ab2ed54969c1b4a0da306d08147a0a39051a828c4527aa939149aaa4c430d4f8660c2e86154307a18390c1a860c5503c18127eb7935acdace4d635e37a31b978d63c6a1e338f19978c68c62262f9317978b6245a5e2baf15898a64c525db7aedb976d63b671db18ed8896be5b5b2dad2ed5d76ac4b530da786d38369a0a6f05358299c14c60a5f052d8295c14a60a4f05268292c14920a4705228290c14820a3f051e828ec146e0a3505198a5bd52d629674cb18a57d52b6295724a98a53c529a794b3ca48a51c528aa9433ca08a4fcf27629375499824bc125609270491861bc30d6186a0c33be19830c6185f0c2d8615c30a6184f5c2706134307eb83e0c1d860e4306618320c18820bc1056082704118607d503c181b0c0b8604c3025945f262d9b15c98a7635fa9ad8ed5c76a64b4f2da5d0d1c96860a5f052d8295c14a60a4f05258291c14860a3f051d828dc1466295f98ad8a55d32a6294f64a58a51c9286293f3c9d8a4de4266092f04958249c1247005f0c2dac15c30a6484f0c259811c3086303f0c1d840dc3066082f04158209c1046a81f0c0d8a05c3026003f 18 262143 7 127 11 2047 17 131071
def f_24 : Nat → Nat × Nat := unpackForestF 0xd0550c5fbc55b8550b5f0b5b0b47095b09338c55085f646f7364636b636308574d6848643b6f38660847246e2366083f145a0837003f 5 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 fullMask g_24 ep_24 27 bds_24 (dagTraceF fullMask rootStock 9 f_24) (cur_24 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 27 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 27 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 27 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 27 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin fullMask rootStock g_24 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def wg : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [13, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937060864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264040 * 2 ^ 32 + 3937060864)) (11 - 1) := by
  rw [show canon fullMask (3941264040 * 2 ^ 32 + 3937060864) = g_24 by decide]
  exact lb_24

end PEqualNP.Outside.L_meta_123201

theorem PEqualNP.Outside.L_meta_123201 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3937060864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3937060864) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123201.table2_from_lowerBin (3941264040 * 2 ^ 32 + 3937060864) 11 PEqualNP.Outside.L_meta_123201.root_lb PEqualNP.Outside.L_meta_123201.wg 16 rfl PEqualNP.Outside.L_meta_123201.wfits PEqualNP.Outside.L_meta_123201.weval
