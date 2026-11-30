import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87763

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

def m_0 : Nat := 0xcc000000cc00
def s_0 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_0 : Nat := 0x40000004c00
def ep_0 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_0 : ep_0 = edgePack 0xcc000000cc00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xcc00cc00
def s_2 : List Nat := [0x44004400, 0xc000c00, 0xcc00]
def g_2 : Nat := 0x4004c00
def ep_2 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000
theorem epk_2 : ep_2 = edgePack 0xcc00cc00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc00cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f0
def s_3 : List Nat := [0x500050, 0x300030, 0xf0]
def g_3 : Nat := 0x100070
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_3 : ep_3 = edgePack 0xf000f0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000000000
def s_4 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_4 : Nat := 0x10007000000000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_4 : ep_4 = edgePack 0xf000f000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_7 : Nat := 0x2222222222222222
def s_7 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_7 : Nat := 0x2002200020222
def ep_7 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x2222222222222222 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcc00cc00cc00cc00
def s_8 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_8 : Nat := 0x400040004004c00
def ep_8 : Nat := 0x480000000000000048000000000000000000040004000400080000000000000000000400040004004000
theorem epk_8 : ep_8 = edgePack 0xcc00cc00cc00cc00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xcccc0000cccc
def s_9 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_9 : Nat := 0x44400004c4c
def ep_9 : Nat := 0x480800000000000000000000004000000000000004000000080800000000000000000000044400004040
theorem epk_9 : ep_9 = edgePack 0xcccc0000cccc g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f00000f0f0
def s_10 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_10 : Nat := 0x107000005070
def ep_10 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040
theorem epk_10 : ep_10 = edgePack 0xf0f00000f0f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff000000ff00
def s_11 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_11 : Nat := 0x150000005f00
def ep_11 : Nat := 0x4a00000000000000000000000000000000000000040000000a0000001000000000000000150000005000
theorem epk_11 : ep_11 = edgePack 0xff000000ff00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xff000000ff0000
def s_12 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_12 : Nat := 0x170000001f0000
def ep_12 : Nat := 0x800000000000000000000000000000000000000060000000e000000120000001000000014000000100000
theorem epk_12 : ep_12 = edgePack 0xff000000ff0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaaaaaa
def s_13 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_13 : Nat := 0xa0a2a
def ep_13 : Nat := 0xa2000000000000a002000000000000a0a0800000000000000200000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaaaaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x33333333
def s_14 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_14 : Nat := 0x11131333
def ep_14 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_14 : ep_14 = edgePack 0x33333333 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccccccc
def s_15 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_15 : Nat := 0x40c4c4c
def ep_15 : Nat := 0x4840000000000008000000000000040c080800000000000000000000000004004040
theorem epk_15 : ep_15 = edgePack 0xcccccccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f0f0f0
def s_16 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_16 : Nat := 0x10105070
def ep_16 : Nat := 0x40600000000000000020000000000000000000000000101000200000000010105040
theorem epk_16 : ep_16 = edgePack 0xf0f0f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f000000000
def s_17 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_17 : Nat := 0x1010107000000000
def ep_17 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff
def s_18 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_18 : Nat := 0x1f007f
def ep_18 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_18 : ep_18 = edgePack 0xff00ff g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00
def s_19 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_19 : Nat := 0x15005f00
def ep_19 : Nat := 0x4a0000000000000000000000000004000a0000000000100000000000000015005000
theorem epk_19 : ep_19 = edgePack 0xff00ff00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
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
def g_20 : Nat := 0x17007700000000
def ep_20 : Nat := 0x60000000000000000000000000000600000000000000120022000000000014004400000000
theorem epk_20 : ep_20 = edgePack 0xff00ff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff00000000
def s_21 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_21 : Nat := 0x157700000000
def ep_21 : Nat := 0x6200000000000004000000000000001022000000000000154400000000
theorem epk_21 : ep_21 = edgePack 0xffff00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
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
def g_23 : Nat := 0x20022000a0a2a
def ep_23 : Nat := 0x80a080000002000000a2000020022000a002000020000000a0a0800020022000000200000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x3333333333333333
def s_24 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_24 : Nat := 0x1113113311131333
def ep_24 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_24 : ep_24 = edgePack 0x3333333333333333 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_14
  · exact lb_1
theorem sub_24 : ∀ b ∈ bds_24, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xcccccccccccccccc
def s_25 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_25 : Nat := 0x4040444040c4c4c
def ep_25 : Nat := 0x848080000004000004840000000400008000004040400040c080800000000000000000404044404004040
theorem epk_25 : ep_25 = edgePack 0xcccccccccccccccc g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_15
  · exact lb_2
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5fb8b60ea1cc598330641c8188710620c4170ee05c0b43682c0d80b0160291d20a4148290520948a4419801 0x2f45e2e4522c1521f14a0393a1a1222b05e2a05a26056220520383a038362102e080221f01d160540603405034040340d0440303418034161401404c13044120340f0340d0300b05c0a05409034061420513a0404a030321d2521c24a1b15a1a1421905e1705a15056110521004e0e04a0c046080420383d0383a038360703502034df34fd634bbb3479a3439624f912478823f7c2377414b6a1435e13b4d1330492b4704b3f0433003b1e0330382b010130001f 11 2047 5 31 11 2047 20 1048575
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c118211401801001d1ba0740e05b0b60644c8098120240480710e01c0380700e01062004008004608010001 0x331348c0523048e80d3902c9c073603480073304a800cbe45ef514bc15a7c50bb05ee016b7056d4148383d0e0e83836d00d72034c40b8e0227c076d1349c052925ca05427050940d2402c8c0720134 11 2047 5 31 11 2047 18 262143
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf37a2e83a0e4790e0780e0380d4f41d0322c8311c423e8c23080e008013d4c121444f23c0f03840e 0x3425a9e908263aca57b115ac255b0152094e825369e4b4e021be0647011a44d2c924b64d2c950ae4d2b12caa062812ca450a813aa04d2ea529e92ae15eb456ac156a8548253d094e82536a64d689349e4b67019100466234964e1183880549e14a074e8d92294139c04a921195042070e81c36900b8b82280075384082072084a5a0ca08348056961428c139a84a8a1191042070f41c3a070da2035860d2102e2208a001d 10 1023 4 15 10 1023 18 262143
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d82f65e0bc1706e05a1ac5581b83606c0d81b0360606c0170ae021e400610c018018c3006000600000000 0x7f3508745e8645a82456804527e2567d24e7d23e0494904941038490384103829561386d12c6d1426913a7b4597a4516c2526824a7914e6214a781465a1420493d0493a0493677135761346c12d75019170117024c591406f0406d23473459724516c25a5d24204a3a7114e6014a6e146541420493a049366c12d1d0216b019110116913456124672445614866048641345912c63018 11 2047 5 31 11 2047 20 1048575
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a609c567b6606606224ac4a04a04624602ec2e02e02e02a22a02a02432210ac0a00a00a00a00a0043040002000 0x2323c039289e1249d0289c024b345db145ab8456b5455b435eb335db234eb134d8a23db023aaf236ae235ad2347a15972151aa13aa9139a8138a6136541313d0492e041a103aa00399f0389b036220318525c980508734d99349973458a34192256922468923e04949049410384903841038297f234941389535d8f35982355933519225e9224e7e23604959049510492903859038518525c8e1507f2348c1388b038852449035e8f35a8d3568a3528925e7d2467d23604939049310492903839038318525c84150830507f23481038 12 4095 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198311357680d0181300600b09602c0580b01129a4340680d01a02484809012010a2004008010001000000 0xbd34eb9342d445eb245dd535eb435dd534ed4349b8342b5341d325ed225dd125c82255d0252ce15e62159cb152ca151c8150c405e38059bf052be051bc050ba35cb9050b735cb61507f234ac13804934a503803834ab128a7124a40289e024ac238ab234a30389d0345623c04928a7124a20289c024a5238a4234a3138a2134 11 2047 5 31 11 2047 20 1048575
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c0751e43c8190320621861005f0b646c0d8162ac044a88110185300600a1140280500528a014028050005 0xba344b73548525c59150270507f2345613823038d8034de45edd45dd4455b1452dc356d4355db34eb134d8f23dda2357b15973151d91395a131d70392a031bd050c9150cf15ccd150c705cc30508525c0495ccc1500385cc20505945ccf15c04950c605cc1050c945ccd25ccc250c505cc0050c9349b63412745cc715c03950c605cc5050bd35cc325cc2250c115cc0150 11 2047 5 31 11 2047 20 1048575
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208820180010 0xe2134db45eb345dde35add359d5356b3351d5346dc3458724de3245e114960141e0049350413e0392f031 10 1023 5 31 11 2047 20 1048575
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_7 (Nat.sub p 224)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0xe048bc44d380a4f00490169faf17b5e2eebb56d769dae8d75c9cec034d707202d2ef1a75e349bc4bd78976f12e5e252cf2b97857b312e66250bc2a57854725a4de150c52b98a17314285e05ec04b98094300ae60150bc0a578146f5a75e0500168f72d72e4284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b46d368d66d1a55a38ab469364ea6c9ccd938a7249364da891c51234a2271444d26c1d4d8399b0713849270144e0249b06c02d0e5da4cc0509768a0293e49aeca138926a3249380523c4b5e896b51c54225ab459388b07112d4a252f00a3f7d8bcfb16a0d2e41950830a0fb15a041c3ec527f6a0fa959f51f00a37758b2eb145d4a73a9467526aea4d1d40c8094b6b8b2d7145aca737a4c6f080d6519b51a3592d6b0320250da49a2fa5a66488cc1217caf3193463030be5697cab2f9525f032024ed39292715e5b2689c56964a82715655268aa4b1540c271524e26aa4509389a281344e25a9c0640499a5a344b2709013920232402e010968013900232003540068800b9041a2001d0108663178c6291895a310bc720d0e4161885a310ac6c0d0c4291883533094620d0c4170083b1f8bc3f148b49a0f9521f0bc3e1689d2e13950270a03e1588c1a1182c230383e1487c17101341f03a020cc09290124a022b404508082f0c034020b42c500082b0904c12088240d008290104e0f06804128341801046090b812150241a010420206a065080c9d0184a03064040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 228 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 228 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_7
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f0f0f0f0f0
def s_26 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_26 : Nat := 0x1010107010105070
def ep_26 : Nat := 0x400000000060000040600000006000000020000000000000000010101020101000201010104010105040
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_16, s_16, 5, g_16), (m_3, s_3, 4, g_3), (m_17, s_17, 5, g_17)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_16
  · exact lb_3
  · exact lb_17
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_26 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 9 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 9 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 9 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 9 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff
def s_27 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_27 : Nat := 0x170077001f007f
def ep_27 : Nat := 0x800080000006000000060000000000000000000060000000e000800120022001000200014004400100040
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18), (m_3, s_3, 4, g_3), (m_20, s_20, 5, g_20)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_18
  · exact lb_3
  · exact lb_20
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x384838386340815c385852343134534433446454423421343838a34f934b73471343384a383a001f 8 255 3 7 11 2047 16 65535
def f_27 : Nat → Nat × Nat := unpackForestF 0x2d3c5a5c15c168e51515a21234368844d05a1801f 4 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 11 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 11 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 11 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 11 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff00
def s_28 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_28 : Nat := 0x1500150015005f00
def ep_28 : Nat := 0x4a000000000000004a0000000000000000000400040004000a0010001000100000001500150015005000
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_19, s_19, 5, g_19)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_11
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
def g_29 : Nat := 0x157700005f7f
def ep_29 : Nat := 0x4a08000000000000000000000062000000200000040000000a0800001022000000200000154400005040
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_21, s_21, 5, g_21), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_11
  · exact lb_21
  · exact lb_0
  · exact lb_5
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21b30b20b20b20b20b208198008008008007c27c07c07637417405505405405405405025005004a3481480290033001 0xf9ae03c5e078ba58d3501a285a5d0b4aa169342d228b14d3c28a0e1681c2c98056070a2601181c2283c5e078ba70d7491aa9b25e0b4ba689702d2a85a520b49a16914c8ae87155300bc0e174c02703849070840e1041c1d0d03607054160981c0d02016284b84c5701da211234202680ed40b22f1545a248ac3d14871ab03b4e0b49a169142d1a8494d0928a0e168682b03839070341205849ae0825c0c288144d01c9203950164bc28968392b0425209494129182d1d05a36062ac164d81c970385a040ac0e128242303819a869f38d1e4927c32477046ecc53d68a3849374424e7413c1c2597047070860e0ec601b8382b0b04e0e06c080b8001f 12 4095 5 31 11 2047 19 524287
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9639609609039008e170f7006c26c06a152c5205205205205202f22e02e02e02e028328028022320120002f020001000 0x200ae3f05c070a0f44d01c1c3c034070a10917a0a2d3e456768a4e8d59c92b0494d0928a124942c26838490b08a0e1042c1a838296e0b80e141a92604b5d096aa12d3425a2ac24d6c48abc55978a30b04d07092d01141c20b235e096bac4d7025aa84b520969a12d15812ea82555e2bcbc538249b231265c0ba0e164382a838510602aa8d71482e038504e4880e0a1301203850586bcacd6941ab253520969412d19212b04a46462ac160f41c1c85835070620e0a42c0aa115c 12 4095 5 31 11 2047 19 524287
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08628608416cc6c06c06c06c06c04924804614604412ad2a0281280261260013000000000000 0x5804c070815893299ab533468449b5c91424ae849550929a12514b02683849aa08a0e10699af5334ea44baf8955d11ad115e092bb4057024aa849520929a12514249acf05d070b2481541c288e0359a2b92cd3211a6cc3458e4ad1c91960a6ca1450b0ba161542c26838490b08a0e1041c1483850078b920d75f1aac725e8e49ce48da30aea81554824b141782c2ec405c070b2161542c2903851070a0161342c2285825 12 4095 5 31 11 2047 19 524287
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_29_2 (Nat.sub p 64)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x2c04caa916b24caa1140b4f9ed3a7a5d9e57a795c9e1740b479a572534596d3251450293e235d8893a215d8817a205c0291dcc5e73169f95c7e171cc56784d1e03473149cb56729580a376e171a2456a931a0450253d735e5cd71725d5c539705d0251d1b5e46d694b5c521711b564c911302446d491a5646558092742570f3453ed70f1450213cc35d30978c25c30574c04e0211c6c5e1b1689a5c265706c56208d081341b1486b561a158083704978125a10d70425c0495829440a4d012520455810560205c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 89 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 89 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 89 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_2
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x15170000151f0000
def ep_30 : Nat := 0x80000000000000000000000020000000a000004060000040e000010120000101000001514000015100000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_22, s_22, 5, g_22), (m_6, s_6, 4, g_6)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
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
def g_31 : Nat := 0x151f5f7f
def ep_31 : Nat := 0x4a6000000000000a002000000000040e0a0800000000101000200000000015105040
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_16
  · exact lb_14
  · exact lb_15
  · exact lb_18
  · exact lb_19
  · exact lb_1
  · exact lb_3
  · exact lb_2
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x935c1c1c26e006e13039800be15d12e816c4b6049924812409204902404e206c23319888c405e22e09700b805a12d00c5406e001 0x1a918594b1a52849471a518684b1a11c581f1206c48171604c3a3f228f46a3512514393f0e4cc592b1649c383f0e0cd102b1c09c581f1606c58171604c4b4e129383a4b0e90c4a421253c49471e4d4392f1e4b469251213c484b1211c48430e0bc38231e06c7817124f059306cd346b454c555013a144d930550e1383842380e9a036160b8482a1209858220ed006a3410091535c0ed41345e1ad783b5960d483b510ed41725d289556245508f46a351257459591255459514c124f02a0c0983b50449687a5640568f156084d4492a12498e05a34158384e0e1082035160b8482a120985822124b059200ed40495c16540794410110813c164c0493c10510b35a28d583b4e0ed089256088f8715a1e558793e124f4493c164e44935184c85931164c0505a0c15820291206848160ed2e02470e8fdf23d788d4594b74528494770518393f0e4cc592b1249d904b4811c383f0e0ccc02b0409c581f1206c48171604c001f 13 8191 5 31 11 2047 18 262143
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x98118d47814 0x38982c2c121207d643ea2363412ae8b5644aaa2d5112a28f51220ba7059282ac2145608a48250fa587d1c5a96454a12a38f5183a7e1d3b0e9b874cdb096a0470e1f870ec386e1c33160f8906c482e2c13 11 2047 5 31 10 1023 17 131071
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_31_1 (Nat.sub p 32)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x845d84510647063d0635054a05466b4d6836044b4f524e5d4e45575c4e3d4c490447365a355a3556345a3456042b0b5a0b560a56213c095a0932085a1144085608290427001f 6 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 35 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 35 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 35 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 35 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 35 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 35 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_1
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1517157700000000
def ep_32 : Nat := 0x60000000000002006200000000040604000000000010121022000000001514154400000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_20
  · exact lb_21
  · exact lb_22
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x2c58b1621c080ac601 0xc9714a81c50346844e0e1c434f76968d1c5a1801f 7 127 3 7 10 1023 15 32767
def f_32 : Nat → Nat × Nat := unpackForestF 0x74f3a5d972aa074751a24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 9 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 9 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x15171577151f5f7f
def ep_33 : Nat := 0x84a080000006000004a6000020062000a002004060400040e0a0810121022101000201514154415105040
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 8, g_25), (m_29, s_29, 8, g_29), (m_31, s_31, 8, g_31), (m_26, s_26, 7, g_26), (m_27, s_27, 7, g_27), (m_23, s_23, 6, g_23), (m_32, s_32, 7, g_32), (m_24, s_24, 6, g_24), (m_28, s_28, 6, g_28), (m_30, s_30, 6, g_30), (m_7, s_7, 5, g_7), (m_22, s_22, 5, g_22), (m_17, s_17, 5, g_17), (m_12, s_12, 5, g_12), (m_20, s_20, 5, g_20), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_18, s_18, 5, g_18), (m_9, s_9, 5, g_9), (m_16, s_16, 5, g_16), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_21, s_21, 5, g_21), (m_15, s_15, 5, g_15), (m_6, s_6, 4, g_6)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_29
  · exact lb_31
  · exact lb_26
  · exact lb_27
  · exact lb_23
  · exact lb_32
  · exact lb_24
  · exact lb_28
  · exact lb_30
  · exact lb_7
  · exact lb_22
  · exact lb_17
  · exact lb_12
  · exact lb_20
  · exact lb_19
  · exact lb_3
  · exact lb_8
  · exact lb_11
  · exact lb_13
  · exact lb_4
  · exact lb_10
  · exact lb_14
  · exact lb_1
  · exact lb_0
  · exact lb_18
  · exact lb_9
  · exact lb_16
  · exact lb_2
  · exact lb_5
  · exact lb_21
  · exact lb_15
  · exact lb_6
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf275d737889e5edc88d8142fa25d48ba816c26d805710ac0954129c3508c8adb063db9537006d04d221a20b2c66580c12962820ee2b5a22d00308001 0xe6b781cd670298de0331ac0a63380cc630198b605315c025b7808b6b01f6d4012d9c06db3008b630116b6012d5c025a780cb4e011696012d1c045a180cb420134de0229ac04d33808a630114b602695c04d27808a4b01349402691c0a523008a4300d2d401a568034a100693200d25401a1bc0343580686700d0c601a16c0342b80684f00d09601a11c0342180683f00d07a0120ec0241d00483700906c01a0d40241580482a019adc0175b402db7005b6d00b6bc00ed6402da9003b5101569402ad180343100686000706400f5b402eb4803d6500bac201f1b403e32805b6e00b6da016d7802da900ab4a01568c0129b404534804a650114c201a18802c2d00383200bade0175b802eb6805c6f00b8ce01717c02e2e805c5700f8aa016dbc02db6805b6b00b6ce074d9402db1805b5f00b6ba016d6c01dac805b570386aa016d4c01da880ab4b01568e0169bc02d35805a6700b4c601697c0252e805a5b0114b201695c0252a805a5300b4a202a92c0552380ca3f0294760368dc0651980586a00d06400f5f0036b4006d600196f0018dd00a1b2003d6e00dad401b59801eb1007c5d00f8aa032da80b1b30063560196aa0129740452c804a550114a20528e406518803e7c019af8018db0065b000cd6e019ada00eda401db0813b560196aa0324e803425003e7c00dcf001b9d001f3801636c0076c004ed70065a8006870007adc01b5a401eb1006d61007ac004edb8065b681435e0076b2032d4801da880cb4a02f68c0324e80343100684a01b6f8022dc00253a00da640116f0036dd00253e0068280096f8022dc00253e006a780094e801a9c0036b7006d6d0076d200ed84065ae80cb550094da01299404cb68099590132a201a128036b7806d6e00dada05f1bc03e36817c6700f8ca04f17c0be2b81a36f0326da032dac01db481836700a6ca032d8c01db0813b5f02e6ba032d6c0a9ab8133550196a6032d2c0bda380da6f0094da0489ac0453480da670094ca04498c0453080da5f0204b603695c09d29817a4b01b48e0328fc0a51d80da3701946603c4e803425007d6600b8dc02b1a805633005c6200f68c01ed1403d2c804a4d0114920129140452080686a00d09400e0c803eb7805d6e00fad602b5a803eb3807d6600fac601758803e33006c5e0156de02adac055b380ab6300f6be034d7403dad803b5900f6ae01ed5403da9803b5100f68a02a9bc0553580aa670154c601e97c0252e807a5b00f4b201e95c0252a807a530114a201e9240651f814a3b01b46e0328cc0343500683200b6a001a14002e3600cc680168c801718001db400a36400d0d001a0c00341800847c00f8f001f1d006638007c5400d0600335b8066b6807c6d00f8ca018db8065b6804a6d0114d201299404530803d6e007ada016db8035b4805b6200d6c2016d8002daf00cb5900b6a4032d4403da5007b4600d0c401a1800342d00956f00eace0331bc02e3700cc6b0198d403319c02a3300cc6300b8c403316c03e2d00cc5700f8ac032dbc01db580cb6a0196ce010d9801db1803b5b0196ae01ad3c035a7006b4d01b4de0529ac06d33814a630294b603695c06527804a4d01949602292406523804a4501948602290401d1f80ca3b01946e00e8cc0343500383200d0600475bc08eb3814c6f0198d605319c0663180cc5b0238ae012dbc045b5808b6a0096ce036d98045b1808b5b0096ae012d3c045a5808b4a00968e036d18045a1808a6f00b4dc0229ac04535008a6701b4cc02298c02d31008a5b00f4b402295c03d2b008a4f00749c02292c04525008a4701b48c02290c01d21006a3f00d47c01a8f41b2b783156705e8de0331ac15a3380cc630198b60a515c06db782736b01b6ce094d8c119ad80db5701969e052d2c06da380cb4303e4940788c8034b500695a00d28401a4c80343781b06e00d0d601a1a80343380e06600d0c601a1880342d80685a00d0ae0301580342780384e00d09601a1280342380304600d08600e1080341f80203e00d0760120e80341b80483600d06601a0cb1222fdf0457bca6bf728d6e8c1abcee3539bc6972a0d1e4f12fc5825b8644af04494df2925bd324776a47ede08ed9011bb0223354e2b6a1c54d368a5a2413b3fa2667444ac540918a005b1280a622812c3b81d85e0330940560ec08c0080980003f 15 32767 6 63 11 2047 23 8388607
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf04b36fa9299c349c009a479a40974c8cea8cc08ac88ac087cc7c6e77d26af469466454634454fa514e45af3fd731b92c1620301bd1102f10000f430e83003a 0x218f81f1e03e3a0cc707eadef959c663785c6e198d6331a8663390c66198c617188662d87c5a198ae1f15865b783b6b196ce0ed8c1dad8cb570d69e1ad3835a684a6f114d61299c453188a5b094ae0e93c1d2683a3f11476228e41d1988a31172d62e58c5cad8b94b132922e50c4ca08b93b07266124ac449198d6f31ace431bc663590c67198c63316c862b84b6f116d612d9c45b188b5b096ae12d3c45a584b47116862692845190996f0b2dc265ac4cb509967252cc2658c2cb10995b0f2b42655c3cab0994f0729c2652c4ca5099472128c2650c1ca10692d90adf1959e2a378cc6b888ce3318c662dc3457096de22dac25b388b63116b612d5c25a788b4b0968e22d0c5d358ba63174b62e92c5d2184a3b11466124e834910686f840dc1a1ac343506867820cc1a18c34310685b0d0b41a15e002b0684f0709c1a12c3425068477a08c1a10c1c210682f7805c1a08c34110481d0d2c0e81b034340b0640d0c00e130502206d6a278cce0d741dac8b355076a212974452c84a55114a25a925109d13d7627acc4f1b41e34b9465078c212db47db484b651f6c25ad6509251ca320d2f41a5a834b4069420d264161f8343d138760b0e4161b834368586c0d0d41a1a43434138660d0cadc1902c31068610b0c00e13834250904607084460f8241d048360d064269c034bc06940100f81a1e1a83a068700f0a8175a441b683b69666ca0ed84b5a284a6d114d21299445308685a0d0644f5f89eb73447d078f25b1d41e3896c55096fa3ede425ba8fb712d4e4269c101251ca320d2f41a5e034b5069420d2645a1f8343eb207c0d0f41a1e4343c078760d0ea1e1d03439068710d0e0161b83435178660b0c41a1543c2a0384e0d0941c1181c211183e09074120d8341903d6e0dad41b5981eb107c5d0f8aa32da89db306b5d076b232d541da884a5d114b21295445288c93a0d0940f9f81f3e93d6d2daca331e81e3c93c76078e24f198663284b6d1f6d212d947db08ca4a294641a5e834b5069680d2b40e50834990587e0d0fa161f0343d138760d0ea5c1d02c390586e0d0da161b03435068690d0d04e1983432b00640b0c41a1842c300685a150ac0e13834250c84607084520f8241d048360d0641b9f01eb605d600b6d80ed80343803d6d0bad20f5942eb087c6d0f8ca16db41db485b65076c2129b4453484a65114c2324e8a4910685a0d0940e0c8341106e7c19af858df0343003e7e07cfa5b5f4b6ba93c7e198fa4f1b81e348cc62078c233168be2b04b7d1f6f212dd47db88ca4a294641a5c834b80696a0d2b40e50834992e07e0d0fab41f0343d068790d0f0b01d8343a850740d0e41a1c434380586e0d0da741b03435150660d0ca4c1902c310685a150ac0e13834268384c0d0943211834228404407084520f8241d048360d064175b8beb517d660bac45b19865b517b66076b212974452c84a55114a252924649d13e7e2fcf45b9d89f3916d7607adc331e8be3b03c59096da3eda425b28fb61296b232928a5190697a0d2c41a5801ca106932150fc1a1e8bc3b068722d0dc1a1b550360686a0d0d21a1a03c33068650f0c81a1883430868600d0aa1e1501c270684a1908c0e1088c1f0483a0906c1a0c87da50db460b4dc129a8253305a620f4b41e9581d2714a4a2948c0e9082d1f04a3a0946c168c86ca5089321f2601a1a8342d068420d064371f8263e84c751f8e43f1a86e330fc5a1b8ac12dd825ba8fb6a2d6cc0ed787dad14b56076a436d387da68da5a114843e90034bd0696a0d2a41a5083499069300b0fc1a1e8803b058720d0d42a1981c2f0685a290ac0e14844270684d1109812128242306845090881a108441f0683d110781a0e8341c868381f06c1a0d5401a068320d0621a0c07db50db66094dc1a9a8353304a620f4b41e9581d2714a4a2948c0e908451f04a3a0946c1a8c86ca5089320d0d41a168342106832098fa3f1e86e3b04c75096fc12df47db516b66076bc3ed68a5ab03b521b69c3ed346d2d08a420d2f41a5a834a9069420d2741a4e02c3f0687a270ec161c834350a866070bc1a168a42b038521109c121282423068420b07c1a0f42c1e0683a0d0721a0e07c1b068354c068160c8341885830298aa3eda86db305a6e2f4d45e9982d3103a4e29494529181d2104a3a1b294224c83435068420d0645b9f8a6b28fc7a1b8ec131949dbf0fb7a2f6ec3edc825b283b5e1f6b452d581da90da5a114841a5e834a9069420d2641a4c0543f0687a2f0ec1a1c8343287864070bc1a168a42b038521109c121282423068420f07c1a0f43c1e0683a0d0721a0e07c1b06835480681a0c83418868300d2d01a1a1103215a7c134e01a5e10ab7a0567198de0f1ac663383c63078b63315c6db78db6b1b6ce36d8c6dad8db570769e32d2c65a383b43134de269ac4d3389a63134b62695c4d1f8da3e13476268dc4d1989a320d2d41a5681ca1069320d2541a1bc34358686a0d0ce3c19834318685b0d0ae0e13c1c270684d0d08e1a1141c21838420d07e1a0ec241d068370906c1a0cc1c158382a 16 65535 6 63 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43af286e7ebe646db2dcf6fcec2cd85c171b5eeb095a3f39f529f409d8791b08e8c83ac76f36bec5e765d0553a65284482a3c6f2fb324eb18b10bf3012b0004 0x3aab7f2567078de0f1ac1e3383c63078b60f15c75b7f036b1d6cfb8d8f61ad8eb570769e0ed2c1da383b43174d62e98c5d2d83a4b074862e8ec5d19869620d2b40e528349d06922070dfac1b81c358386a070cf9c1981c3183862070ba0e16c1c2d03857cc0ac0e157182a0383fc407c0e0ec1c1d038370906c0e0cc1c190382fbe05c0e08c1c110381d0d2c03e1b024340f864090c01e1509ebb13d66278da0f1a6ea3283c61096da12da425b284b61096b22e9a45d308697a0d2d41a5a034a1049320b0fc121e89c3b048720b0dc121b42c360486a090d2121a09c33048651f0c812188243084860090aa1e1501c270484a3908c0e108e417048220903a1a5e034a00f87c090f03e1d0243813d7e27add6d1f41e3c96c75078e25b15425bf04b7d096f812de425ba96b72096e23edc05d3c8ba710d2f41a5e034b506942092645a1f8243e8f87c090f4121e4243c07876090ea1e1d0243904871090e0161b8243517866090c40e13824251c84607084720b824110481d07cfc0f9f49eb696d65198f40f1e49e3b03c71278cc3319425b684b69096ca12d845d348ba610d2f41a5a834b40695a07284124c82c3f0487a270ec121c82c370486d0b0d8121a8243484868270cc121947c3204862090c212180242d0a8560709c121286423038423b05c12088240e84e7c0d0e0139f066be5137c0d0e01a1801f3f03e7d2dafa5b5d49e3f0cc7d278dc0f1a4663103c61198b45f15825be84b79096ea12dc45d3c8ba710d2e41a5c034b50695a07284124cac03f0487d1f0f8121e8243c84878ae0ec121d47c3a04872090e2121c02c370486aa00cc12188242d0a8560709c121286423038423b05c12088240e93e7e2fcf45b9d89f3916d7607adc331e8be3b03c59096da12da425b284b61096b22e9a45d308697a0d2c41a5801ca104932150fc121e8bc3b048722d0dc121b47c360486a090d2121a03c33048650f0c812188243084860090aa1e1501c270484a1908c0e108e417048220903a0f5b426b483d6509ac21f1b43e3285b6e0b6da16d782da90ab4a1568c129b4253484a65094c2265a44cb0868620b0b40e0c826b784d6e09ada171bc2e3385c5f0b8ba1715c3e2a85b6f0b6d616d9c2db185b5f0b6ba16d6c1dac85b57a86aa16d4c1da88ab4b1568e129bc253684a6b094ce12994252d84a59094961291c251f84a3b0946e128cc2cb5859630b2b6265642ca985951152962e4ec5c998492b09246161a82c2d068580d0640f5b826b504d6607ac41f1743e2a8cb6aa26cc3ed5865aa84a5d094b212954252884a3909462265644ca883e7c09cf0139d01f385136c076c01a1c026b784d6e09ada3f1bc3e368fc670f8ca4f17cbe2b8fb6fa46da32dac1db48fb671f6ca32d8c1db093b5f196b740d5c65a98cb4b2f68e1298c253084a5f094ba1295c252a84a53094961291c251f84a3b0946e128cc5cb589969172c6265845cad8b953172962e4ec5c998492b092461a1282e370ac6a158cc171883da307b450948a265244ca08686a0d0940e0c83eb785d6e0fad62b5a83eb387d660fac6175883e3704c5e156de2adac55b38ab630f6bf38d743dad83b590f6ae1ed543da983b510f68a129bc253584a67094c612914251f84a3b0946e128cc54b58a9630f2b61e5643ca989951172762e4cc2495849230d0d41a0c8e6b79cd67198de171b866358cc6a198ce3f198663185c62198b61f168662b87c56196de0edac65b383b63076b632d5c25a784b4e0969a129bc253584a67094c61296c252b83a43074820e8fc251e84a370946a0e8cc5cb58b963172b62e52c4ca48b943132822e4ec1c998492b092461a1a834210684007064735bce6b39dc6f198d67719c66318cc5b398ae12dbc25b584b67096c612d6c25ab84b4f0969612d1c25a184a3a132de165b84cb58996a132ce765984cb185962132b61e5684cab879561329e0e5384ca58994a1328e765184ca1839420925a1a1a8342d0684209065715bed2b3d946f198d75919c66318cc5baa8ae12dbc25b584b67096c612d6c25ab84b4f0969612d1c25a18ba6b174c62e96c5d258ba4309476128cc34b50695a0d284124c82437d306e090d6121a82433cf066090c612188242d8485a090af3415824278384e09096121282423cc046090860e1082417cb02e0904612088240e86960210d81a1a084320686027aec4f5989e3683c69928ca0f18425b688b69096ca22d8445ac8ba69174c2124e834910587e0d0f44e1d82c390586e0d0da161b03435068690d0d04e1983432908640b0c41a1842c300384e0d094fc1181c211882e0d04412074843e06878210e81a1c09ebf13d6e8e8fa0f1e4b63a83c712d8aa5adf825be84b7c116f212dd48db908b71116e02e9e45d388493a0d2445a1f8343e9087c0d0f41a1e4343c078760d0ea1e1d03439068710d0e0161b83435178660b0c40e13834253e04607084620b834110481d07cfc0f9f49eb696d65198f40f1e49e3b03c71278cc3319425b688b69096ca22d845d348ba61092741a4882c3f0687d0b0f81a1e8843b06875210e8161c82c370686d0b0d81a1a8343486868210cc1a1948432058620d0c216180342d0a8560709c1a1286423038422105c1a088240e83e7e07cfa5b5f4b6ba93c7e198fa4f1b81e348cc62078c233168be2b04b7d116f212dd445b88ba79174e21a5c834b80493a0d244421f8343e9087c0d0f41a1e4343c108760d0ea421d03439068710d0e0161b834369086c0d0d4421983432908640b0c41a168542b0384e0d094321181c211082e0d044120749f3f17e7a2dcec4f9c8b6bb03d6e198f45f1d81e2c84b6d116d212d9445b088b59174d22e984249d06922150fc1a1e8843b06872210dc1a1b484360686a0d0d21a1a03c33068650f0c81a1883430868600d0aa1e1501c270684a1908c0e1088417068220903a175bc2eb705d6d0b8de1719c2e2f85c5d0b8ae1f1542db785b6d0b6d616d9c85b285b630b6be16d742dad83b590b6ae42d542da983b51156962ad1c2d3588a69094ce1698c2d3084a57094aa2292c252384a3f11476128dc45198596b0b2c61656c4cac859530b2a22a52c5c9d8b933092562248c36b786d6e0dada431bc3e3690c670f8ca4f17cbe2b90b6f216da32dac1db490b67216ca32d8c1db090b5f216ba32d6c85ab90b55196a632d2c85a384a6f094da1297c452d88a59114a622944452584a470947e228ec251b88a33172d6265a45cb189961172b62e54c5ca58b93b17266124ac44918482a0d0241f5bc2eb707d6b15ad41f59c3eb307d630bac41b17855b78ab6b156ce2ad8c3daf90b5d0f6b60ed643dab87b550f6a60ed443da284a6f114d61299c453187a490947e228ec251b88a33152d62a58c3cad879590f2a6265445c9d8b933092562248c2415068120b8d8331a0863205c60 16 65535 6 63 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xee73e2afd82acb73ca05c8c5be6ab174ad11a22c9f4b9c8b90b08c907d7d77976af3674e5baf4f714dc64bc849893bb82fef28dc21dc1a5e0d350bc50ac4002b 0x5d6f05d6e05d6d05c6f05c6705c5f05c5d05c5707c5505b6f05b6d03b6b05b6710b6503b5b03b5903b4b0ab4705a6f05a6b05a6705a6305a5f04a5d05a5b08a5905a5704a5505a5305a510aa4b0aa4703a3f10a3b0ea3703a330596b059630595b0995905953059510a94b0b93b039330b92b0b9230586a0585a038580383206d6f06d6e06d6d10c6f07c6d10c6707c6513c5f17c5703b6303b6110b5f10b5d10b5710b5503b5303b4b10b470ea6f04a6d10a6b08a690ea6704a6510a6308a610ea5f10a5b0ea5710a5310a4b0ea4703a3f10a3b0ea3703a330b96b099690b963099610b95b0b9530b94b0b93b039330b92b0b92307d6f05d6e07d6b0ad6a07d6707d6607d6305d6206c5e0ab6f03b6b0ab6703b6307b450aa6f0aa6b0aa670aa6307a5f04a5d07a5b07a5907a5704a5507a5308a5103a3f10a3b0ea3703a330a96b0a9630795b0795907953099510b93b039330b92b0b9230686a0383211d6f11d6710c6f03c6b10c6703c6303c5b10c5704b6f08b6b08b6a04b670eb6608b6308b5b04b5703b4f08b4b08b4a04b470eb4608a6f05a6e08a6b08a6a08a670ea6608a6305a6208a5b07a5a08a5707a5603a4f03a4e06a3f06a3e06a3d0b96b0b9630b95b0b94b039430493b0b93908933089310892b0992908923089210596c099681d964059600686809a701d97c0797807974099707a56f7956710c6f03c6b10c6703c6303c5b10c570db6f0db6b0db670db630db5b0db5703b4f0db4b0db4703b4309a4a0996f0596e0996b0996a099671d96609963059620995b0795a09957079560993f0893e0993b0493a099370493609933089320692d0686a038428856f855678446f03c6b8346703c6303c5b824570eb6f8136b0eb67803637f35b0eb5703b4f10b4b0eb4703b430ba6b0ba630ba5b0ba4b03a430ba3b0ba330696a039420686f7e06e0686b0686a068677d06606863068620685b0685a068577c0560683f7b03e0683b0483a068370483606833068320682f7802e06823068220381d03d6a13c6616c5603b5d04a5d08a5904a5508a5116a4909959099510586206852068500383a0682a0681213d7613d6603c6d03c6903c6503c6104b6d0fb6904b650fb6116b590ba690ba610597205962069600394a0693a069220587e0387a13876038720586e0386d0586c0386a038690386813866038657606403862038610386003855078541183e0383a04836038326102e038220381d06962069520693a0692216866038650385a1785603845078440381d03d6913c6e13c5e03b6503b4504a6d08a6904a6508a61099690996113d7e13d6e16c7e03c7d7447c03c7903c7503c7203c7103c7003c5504b7d0fb7904b750fb710ba790ba710697206970069620394a0693a069221687e0387d7307c0387a03879038780787603875078740387203871038700586e0386a178660386203855078541183e0383a04836038326002e038220381d04b6d04b6503a6e03a6a04a6603a6207a5a07a5603a4a05a3e03a3a03a3603a3209929099210685a0ec7e04c7d04c750fc720fc6a0ec6603c5a03c5604b7604b750fb6a16b6603b5e03b5a03b5603b520eb4e0fb4d0ba490ba410ba390ba31069720696a0395a0494a0693a06938069220587e0387a68076038720386d0386a0a86603865650640884e0384d0884c0384a048460384504844038420883e0383d0883c0383a03839038380f83603835710340383203831038300d82e038220381d04b6d0fb6a0eb6604b6504a6e03a6a03a6603a6207a5a07a5603a4a08a3e03a3a03a3603a320992909921058620685a0384a0483a0682a0681204c7d0fc7a0ec7604c7504b7e04b7d0fb6a16b6603b5e03b5a03b5603b520eb4e0fb4d0ba390ba31059720696a0395a0494a0693a06938069220587e0387a13876038720386d0386a0a866038650a8640884e0384a04846038420583e0383d0583c0383a03839038380f836038356f0340383203831038300d82e038220381d16d6e03c550fb6a0eb6604b5505a6e17a6a17a6605a6204a5503a4a03a3a099290992116e7e03d650fc7a0ec7604c6513b7e0fb7a17b760fb7204b6503b5e03b5a03b5603b520ba390ba31069720395a0494a0693a06938069220a87e0387a178760387203865078640884e0384a04846038420783e0383d0783c0383a03839038380f836038356d0340383203831038300d82e038220381d03d6f03d6e03d6d05c6f05c6705c5f05c5d05c5707c5503b6b03b6903b6703b6303b6103b5703b5503b4b03b4705a6f05a6d05a6b05a670ea6505a6305a5f04a5d05a5b08a5905a5704a5505a5305a510aa4b0aa4703a3f03a3b03a3703a330596b059630595b0995905953059510a94b0393b039330b92b0b9230eb7c08b7004a740ea64068700682808b780eb740eb6404a7c04a6c03a64068700682804b7c08b7003a7c03a7804a7403a7004a64068700682803d6f03d6e03d6d17c6f07c6d17c6707c6513c5f17c5703b6f03b6d03b5f03b5b03b5903b5303b5103b4b03b470ea6f04a6d6a26b08a690ea6704a656926308a610ea5f0ea5d6825b0ea570ea5513a5317a4b0ea4703a3f03a3b03a3703a330b96b099690b963099610b95b0b9530b94b0393b039330b92b0b9230686206860068520684a0383a0682a0681207d6f05d6e07d6b0ad6a07d6707d6607d6305d6207c6e07c6603c5e03b6f03b6b03b6703b6303b490aa6f0aa6b0aa670aa6307a5f04a5d07a5b07a5907a5704a5507a5308a5107a4907a4503a3f03a3b03a3703a330a96b0a9630795b079590795309951079490393b039330b92b0b9230682a068120ab6e04b6d04b650ab6207b5a07b5603b4a03b4604a6604a650aa5e07a5a07a560aa5203a4e03a4a03a4603a420aa3e0aa3d0b9390b9310b9290b9210483a0682a068280681207d6e0ad620ab6e0ab6204b5d07b5a07b5604b5503b4a03b460aa6e0aa6a0aa660aa6204a5e04a5d03a4e03a4207a3e07a3d0b9390b9310b9290b9210483a0682a068280681207c5f0ac5b07c570ac5303b5f03b5b03b5703b530aa5f6525b0ea570aa530ea4f07a4b07a476424303a3f03a3b03a3703a330b95b0a9530794b0b9430393b039330b92b0b9230682a0681211d6f11d6703c6f03c6b03c6703c6303c5b03c5704b6f08b6b08b6a04b670eb6608b6308b5b04b5703b4f03b4e03b4703b4303b4208a6f05a6e08a6b08a6a08a670ea6608a6305a6208a5b07a5a08a5707a5603a4703a4603a3f03a3e03a3d0b96b0b9630b95b0394b039430493b089330892b0992908923089210483a0682a068280681209a680596c0996815964059601597c0797807974099706156f6056703c6f03c6b03c6703c6303c5b03c570db6f0db6b0db670db630db5b0db5703b4f03b4b03b4703b4309a6a03a4209a3a0996f0596e0996b0996a099671596609963059620995b0795a09957079560993f0893e0993b0493a099370493609933089320392d0685a 16 65535 6 63 11 2047 20 1048575
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8174bff31ea56e7f56cfc353519eacc9d661ec2e3b155f0aa4254a2277b933228eeb42159e5acdb5e63e72bb915b0899d04c032543100a86bd22ba91171856d414da0029 0x5c7e04c7d04c7505c720ac6a0ac660fc5a0ec5604b7604b750ab6a0ab6603b5e0fb5a14b5603b5205b4e05b4d0ba490ba410ba390ba310597a069520586a0a8660385e0585a14856038520484a048460584504844058420f83605835108340d82e058220581d05c6e07b4607b4504a4d08a4904a4508a4109949099410686a0684a0383205c6e05c5e05b6f0ab6b0ab6705b6307b5f9d35d07b5b03b5907b5707b5507b5303b5107b4505a6f0aa6b0aa6705a6307a5f04a5d07a5b07a5907a5704a5507a5308a510ca3f14a3b0ea370ca330a96b059630795b0795907953099510b93b0b9330b92b0b9230686a0683205d6f0ad6703c6b03c6a0ac5b07c5a0ac5707c5605b6f05b6e03b6b03b6305b6203b5b0ab5a0ab570ab5605b4f05b4e05b4d05a6f14a6b0ea6705a630aa5b0aa570ca4f04a4d0ca4b08a490ca4704a450ca4308a4103a3f0ca3b0ca3703a330b96b059630a95b0b94b099490b943099410b93b039330b92b0b9230686a06842068400383205d6f0ad6705c6f0cc6b14c6705c630ac5b0ac5704b6f05b6e04b670eb6605b6305b6208b5b08b5a04b570ab5604b4f0cb4e08b4b08b4a04b470eb4608b4308b4204a6704a6608a5b07a5a08a5707a5608a4f03a4e08a4b08a4a08a470ea4608a4303a4205a3f05a3e05a3d0b96b059630a95b0b94b0b9430493b0b93908933089310892b09929089230892103d6e03d6d0ac6d0ac6505b6e05b6d05b5e03b5905b5203b510ab4a0ab460ea6d08a6904a6508a610b9690b961068620686005c5f0ac5705b5f0cb5b9935705b530ab4b0ab470ea5708a4b0aa470ca3f08a3b0ea3708a330b95b059530a94b0b93b0b9330b92b0892303d6e03d6d0ac6d0ac6505b6e05b6d05b5e03b5905b5203b510ab4a0ab4604a6d04a6904a6504a610b9690b96106862068600585a0383205c5f0ac5705b5f0cb5b9735705b530ab4b0ab4704a5b04a4b04a4704a3f04a3b04a3704a330b95b059530a94b0b93b0b9330492b049230685a0683205d6f0ad6705c6f0cc6b1dc6705c630ac5b0ac5705b6f0db6b0db6705b630ab5b0ab570cb4f0db4b0db470cb4305a6209a5a09a4a0995b0795a09957079560994f0394e0994b0994a099471d94609943039420993f0893e0993b0493a099370493609933089320592d0686a0684205d6f0ad6705c6f0cc6b9f46705c630ac5b0ac5705b6f9e36b0eb6705b630ab5b0ab570cb4f14b4b0eb470cb430ba6b05a630aa5b0ba4b0ba430ba3b0ba330696a069420585b0685a068579c0560684f0384e0584b0684a068479b04605843038420683f9a03e0683d9803c0583b0483a0683704836068359603405833068320682f9502e05823068220681d06e7c0687006e7c0cd7c0ab7c0686003e7e03e7d0ac7e0ac7d0ac6e03c690ac6203c6104b7d0fb7904b750fb710ba790ba7106972069700696a039420693a069229307e0687d1c87c0687a068790687892076068751c8740687206871068700586e0686a0a866058620384e0684a0c846038421483e0483a04836068321d82e0682203d6d05d6903d6505d6105b6e05b6d05b5e05b5204a6d08a6904a6508a610996909961068620585a0383205d6f05d6e05d6d05b6f05b6b05b6705b6305b5f05b5d05b5b03b5905b579035505b5303b5105a6f05a6b05a6705a6305a5f04a5d05a5b08a5905a5704a5505a5305a510ca3f14a3b0ea370ca330596b059630595b0995905953059510b93b0b9330b92b0b9230586a0683206d6f06d6e06d6d0ab6f0ab6d0ab6b03b690ab671cb650ab6303b610ab5f0ab5b0ab570ab530aa6f04a6d0aa6b08a690aa6704a650aa6308a610aa5f0aa5b0aa570aa530ca3f14a3b0ea370ca330a96b099690a963099610a95b0a9530b93b0b9330b92b0b9230682a068120ac6f05c6e0cc6b0cc6a0cc671cc660ac6305c620ab6f03b6b0cb6703b6306b4f06b4e06b4d0aa6f14a6b0ea670aa630ca4f04a4d0ca4b08a490ca4704a450ca4308a4103a3f0ca3b0ca3703a330b96b0a9630b94b099490b943099410b93b039330b92b0b9230686a038320ac6f0cc6b14c670ac6304b6f08b6b08b6a04b670eb6608b6304b4f0cb4e08b4b04b4708b4308b4208a6f05a6e08a6b08a6a08a670ea6608a6305a6208a4f03a4e08a4b08a4a08a470ea4608a4303a4206a3f06a3e06a3d0b96b0a9630b94b0b9430493b089330892b0992908923089210483a068120ac6f0cc6b1dc670ac630ab6f0db6b0db670ab630cb4f0db4b0db470cb430996f0596e0996b0996a099671d96609963059620994f0394e0994b0994a099471d94609943039420993f0893e0993b0493a099370493609933089320692d0686a068420ac6f0cc6b914670ac630ab6f1cb6b0eb670ab630cb4f14b4b0eb470cb430ba6b0aa630ba4b0ba430ba3b0ba330696a069420693a069220686f8f06e0686b0686a068678e06606863068620684f0384e0684b0684a068478d04606843038420683f8c03e0683b0483a068370483606833068320682f8b02e0682306822069600586013d7613d6613c6d03c698946503c6104b6d0fb6904b650fb6116b590ba690ba610697a0696a06968039420587e0687a13876058720586e0686d0586c0686a06869068681386606865108640586206861058601183e0483a04836068327a02e068220381d0697803940068780696a0695a0686a0685a178560381d13d7e13d6e16c7e8747d8647c03c7916c7516c7203c7103c7016c5504b7d0fb7904b750fb710ba790ba710696a039421687e0687d1087c0687a06879068780787606875078740687206871068700586e0686a17866058621183e0483a04836068327902e068220381d03e7e03e7d13d6d16d6503c7a03c7913c7603c7113c6603c6504b6d0fb6904b650fb6110b4903b410ba690ba610697a0696a06968039420587e0687d0587c0687a1087606875108740686a06869068680685a0a8561083e0483a04836068321082e068220381d03e7e03e7d16d7d16d7513c7e03c7d13c6e03c6903c6203c6103c5a17c5604b7d0fb7904b750fb710ba790ba7106972069700696a039420587206871058700586e0686d1086c108660686510864058620685a0a8561083e0483a04836068321082e068220381d13e7e17e7a16e7613e7216d7603d6e03c7a17c7603c5904b6d0fb6904b650fb6110b5910b4903b410ba690ba610697a0696206960039420a87e0687a108760687206855078541083e0483a04836068321082e068220381d0ec7e04c7d04c750fc720fc6a0ec660fc5a0ec5604b7604b750fb6a16b6603b5e0fb5a10b5603b520eb4e0fb4d0ba490ba410ba390ba310697a039520587e0687a10876058720686a0a8660884e0684d0884c0484a048460684504844068420883e0683d0883c0683a06839068380f83606835108340683206831068300d82e068220381d04c7d0fc7a0ec7604c7504b7e04b7d0fb6a16b6603b5e0fb5a10b5603b520eb4e0fb4d0ba390ba310697a039520693a069380587e0687a10876058720686a0a8660884e0484a04846068420583e0683d0583c0683a06839068380f83606835108340583206831058300d82e068220381d16e7e10d650fc7a0ec7604c6513b7e0fb7a17b760fb7204b6503b5e0fb5a10b5603b520ba390ba310697a039520a87e0687a10876068720884e0484a04846068420783e0683d0783c0683a06839068380f83606835108340683206831068300d82e068220381d 17 131071 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x961e9600960096009210908690809002900090009000900090008b148b008a828a808516844384407dda6efc60f855ec49f0460f3aed2f2f227318290a770029 0x7adc03d6d63236add1940b6dc08b6902db1022d840b6c005b5e629ac816d49886a207b4a03da330c9b8114d2c226204530abc969584ac03a3e608b10124a9800dc068695f83101a184170c0148115ea352f1198076d4bb36601daa846d380769a11a6a0853300e9381147203a310249501a0e4070620c81103e3401f160076b004a6c0453000e8f0116c0068605c2b52dd5996c8cc03c5e5a9b52d0d98116b2b334908d352ac999644bc08a5908d290229441149203a3e0249501a1640d0a21481102db002e1800b8dc05c6203e2d01f159606d4af36608dad046d581169c08b4d025330129955c49c08a4d01d1f0228e40746408a310449502e0e4170620f81102d30056940170c004d6e046b68131b8098c404b6e01db4812d882b6c215b6002daf016d480f69407b460253700e9a4094c403a610852d2b095821494ab2460451f0228f4170520b82106c08bc55bddcaceec46f02e373a91add28d4e64676ba3334918c0b8c4d145b03e2d34115c0f8acce36f01db5b28da98e6cebe36601db180ed6d746b4b9357589ab022d3c1169c08b4d025378229ad5a4d404a675513302298c114b604a5701d2780e9380749a03a3f01d1f0228ec1147203a3301d190228c4092540b86b05c3182e16c170960684905c2181a104170760b83901c1982e0c409056088230a408f295bf84acfb946fd8a35e6119f168c78245bb722b812dbc116d76536a025b3d6cd98116c608b5b025ab812d3eaa69c08b4b025a3822d0ea668404a3aa88b7d385b8112d74416aa08b3c7c598112c71b162044adc64568232af18156868a780e538112970614a7a8a3aa451811286039420249682e1ac170c60b85b05c2582e10c09076088330f01082e06c0d032088130340880f9f807cfa0ad7d056ba8171f80b8fa05c6e01e34817188078c20ac5a0562b012df41f6f204b7507db882e9e4174e206972034b80165880d2b40694a0349d01a488070e40387101c3801a168150ac0384e0342680e1301908c0684509c2200e1082707c0483a0241b01a0c82705c0682202c0e8171f8098fa04c7502e3902b1a8158cc0fc5a0762b012dd8096ea0ab6a055b300ed781f6b414b5601da9016d380b69a0ba4905d2082e8e41746205972034b501a568092940693a0349c01a4880d0d40a86601c2f01a168270ac038520442701a134110980484a0242301a114090880483a0241c8120e01b05c0682202c0e81f598158cc0ab6e055b101ed180f68a07a59025268229240948a08a4104ca48265040d0940684803e3301b178156de0ab6b055b382ad8c0f6bea535d03dad80ed640f6ae07b5503da980ed440f68a0aa6f0553582a99c154c607a5f0252e81e96c0f4b207a570252a81e94c114a207a490651f8528ec1d46e0ca33054b582a58c0f2b60795903ca98265440f2920b93b05c9982e4ac172460682a0340904f5bc27ace03c6301e3103316c0f8b40cc5703e2b00edac196d40cb6709db300ed8c076b60cb57035a781ad380d69a0ea6f09d3583a99c274c614a5b0752b83293c0949a0ca4b0452483291c0948a0ca430452080e8fc194760ca3701d1982e5ac172c60b95b05ca5826524172860994105c9d80e4cc172560b92308eb784759c278de0cc6b09e3383318c198b611c57025b7822dac116d404b67075b3022d6c096ae04b4f045a5812d1c1168604a6f0253702296c0f4b408a5703d2b02293c0749c08a4b0452502291c1d48c08a4301d2101a8fc0d47c06a3d05cb582e58c172b60b94b05ca18124ec112660892b04c9482248c112420483a0341501a0a00d02413d6f09eb384f1bc198d613c670663183316c2f8ae0db6f06db5836d9c1b6c60db5b06dab832d3c1b6960db47065a18269a8132b60795a04cab81e5581329e0394e04ca58265281328e1d94604ca180e5081327e0893e04c9d8124e81326e0493604c998224c80d25a0685a09eb785f59c278de0cc6b53a3383318c198b617c57075b7a98dac1d6ce13b630bdad83ad5c1969e14b4b075a3832d0c174d60ba6305d2d82e92c174860ba3b05d1981a5880d2b40694a0349d01a4880d0b60685a0342ba901580d09e0384e0342581a1280d08ea30460342180e1080d07ea203e0341d8120e80d06e048360341981a0c80d05ea102e0341181a0880d03a03e7e01f3e82b5f415aea05c7e02e3e8171b8078d205c6201e3082b168158ac04b7d07dbc812dd41f6e20ba7905d3881a5c80d2e00596a01ca10421f80b0fa1087c02c2d02a1580709c0584a01c210520f80b07a9903c0241d0120d80b06a9703402c190760b80b0440581d 16 65535 6 63 11 2047 21 2097151
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40ca5c24c20c20bc39549409219209207cb7637037005e95a25a05812f52832800ed0e00e00e00c10c00a1062003 0xde46cdd46004a6c1086c0b86006d6c16b6c1cb6010860da46cd94600b960e556ed356de446e07c6d07c6c07c65e3462e236ee136dbc34ab4346df26e04a6ddc16204960db06e06869d80620686106860d636c05d7cd5574c4474d4364d335c03b4c08b4408a3803a34099380b83807d64b346408b4807c5811b6c04a6ccf47805c7005c6c08c68c946405c60cd36408a6804a6405b60068600683805c6e05c6207c5a07c56cd36603b6503b5acc356cb34e03b4db026a10a6603a4e03a3e08a3903a3203a310492a06839038310c81107c6c049600686005c7c08c78c947405c70c846805c6003b6804a7c08a7003a3c03a30099700b8700e8600b86006d6c05a6005b600ea6c0b960 12 4095 5 31 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c325c58f223c0862618086021417b292f04b012034608f493d00ec23320c812d14b01242049212004800a20280070c08502000800200002 0x7fa320231501169003b4404d240165f1ee2e80394c044a40425100b2800684801da000e5701129003940024960231c0116e009a70044bc0225c0072980492c05c383ed1e00b8e005c6c08634325190078c003b68769b2012991f06a805c7c01e3c3251d0218e0f94687ba3039cdf0076e008a68045184115fa06af5005767f2b90475a823accfd47a7e23b0471a8238cc08c5e0462e822de81b6ec03b5e01dae80ed700769c08b4901da1022d041168004a3a7d0bf0225e9ec2ec08972044b5046598072bc0395d01cae00e5381129408949044a400e5081128208940024968124b00d0b20685105c2482e104130420b8190440881f170092a00685002da801a1400b8d8f446879a320171800f8b003b68791b20229a0094c805b54045a23c11f00f8f007c7477a3801f150076f0b73745b1aa01a181d68f005c7064a323b4d90094c8d636475abe3955d18a8e805b5c045a400ed000747808a3067a36b211957a8b4b5456649b3394d940f6b407b5601da7022d281168c03b4201d1e8228e40746a08a310341c81a0c5d0af805c7c72a34355181ce6f804a7c024b802e1c1bc2c01686c6d03001f1b1c04d8dd1600e436364181c06c004960 14 16383 6 63 11 2047 21 2097151
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xde3fa0730cd52fb9ba90ab5bf5b6466812c7258c0b1805f10be017c02f805b108ab10249d4c3a807404c0a125708f011001e101c8038007000428002 0x1717c0b8ae05c5302daf816d6c0b6ae05b5303da781ed2c0f68e07b430252f81696c0b4b404a5702d2b01e92c0948e07a430251f8228ec0946e08a3302c2d81614c0f0960784305c1d82e0cc090560882302e3700f1a8078cc05c6203e2d01f1580b6dc05b6a02db3016d88156b40ab5602da7016d340b4d405a6601d268229240748a08a410251e8228e40946a08a310342481a104170720b83102e2f81715c0b6be05b5b02dab816d4c156960ab470252f81696c0b4b404a5702d2b02292c0948e04a3f0451d8128dc114660585b02c2982a12c170760b8330241582208c0bade05d6702e378171ac0b8ce05c630562d82b15c096de05b6b02db5012d9c0b6cc08b5b025ab812d3c1169604b47045a18165bc0b2dc0596d02cae81656c0b2b40595703cab0165563c2a80594f01ca7016534072980594b02ca501651e3a28c059458e0a201650c072840593f0449f0164f40b25a0586b02c3182a16c170960b8430241d8220cc0b0360581a0340c81a0600b02c0581302c088171b8158d40ac6602e3102ada8156cc07b4e03da68229a8154cc03a4d0452480e9141148208a390451881a1240d0820b83905c1882b1bc158d60ac6705631812dbc116d608b6a025b382ad98116c604b4f045a5812d1c116860796f02cb701e5ac0f2d407967054b301e58c0b2c40795503ca780e5380f2960794a03ca3c685180f2860394203c9f8224f80f27a0792d0543582a18c170960b8430241d8220cc0f0360681903c0981a0440fade05d6e03eb582b5a80face07d6603eb18175880f8cc07c5e055b782adac156ce0ab6303daf846d740f6b603b5903dab81ed540f6a603b51025378229ac154d404a670553302298c0f49204a3f0451d8128dc114660a86b0543181e16c0d0b2078530342882e0ec170660482b04411822dc0134e008978044b8334510170e003c68045b4012d900b2f91017402cb60225a20a2c805960025be022dc0134e10117c044bc3245d00b2e11316c878b201a180078d11446402dbe44cdd00b6d803b68809b200ed82228f803c70829be00ede1926e803b70881b643cd9007af51757601eb504759a2c8fc03c7a8aa3b00f1c8078d411c6601e2f00f174116f40db76045ac80ed48076a203b50025a28128ea242fc0897a870bb0225c8112d41196601cad022564112b00395601ca900e544072a003946044a2c1c5100925a0b85901c2881a124070820982105c0c822044116d004b6402cbe4285d00b2d808968708b20165800d03004b7c045b80269c00b2f808978648ba0165c00b2d909164668a202e1c00d03009960046b70235b40f8da07c6508e2e847155c26da03b69649b280ed86146bb09355025368229a4094ca08a610452c8229440d0d20686102e3734d1a9928cc05c6203e2d01f158076d4cd36601dad046d58114d40da6601d2700e9340747c03a3201d188124a80d0920684105c1c80e0c41302211d6f08eb3c311bc078d70b46701e3180f16c238ae04b6f045b5822da8096ce0db66045b1822d6c096ae03b4f01da7012d1c0768603b420251d0225bc0b2dc0896b044b502259e102cc0896302cb102256c0f2b40895703cab02251e0e28c089450449f8224f81127a0892d05c3582e18c170b60b84b01c218120ec11066098210440d8220680d032068180440b02204c0d02204b64828b200ed3011680fb17c7c8ba00e5300b29010944044a04095f0096f804a70808be01a1c00b2d8f8164 15 32767 6 63 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0a246860e18086020067d0db506c05a04680180860017c1591960157055c0511944047291c047010464101001391ce403804e00311c031 0x11d7c9da320475b823adb3b4560452c8229441149207e7803e364ed17011ad33b46e9d22f484d14114d208a6101ebe4d8de1c46e803d6e046b502359807ac407c5d03e2acb4daa566cce2356649aa812974114b204a550452881a1640d0a3323549b23e00f1c1926e90f36401f3e3e55f2688f8e236c989b00129f0092e00b870991b600f1e2628e8e137c0451c0128d01327003a3497abe4b51f0078e008b7c01dbc324dd0076e003e7c0473c3259d007ce12b36c01db00129f0114e00997005c384a4df2506a808a380251a0264e01707007c6c03ebe00f1e1788e92637c01dbc494dd0076e004a4403ebe48d5e00fae92257090a3200ede1686e808d6f046b70235b6808de07c6d9fa3381f1967c8bf3d45d9e22bce5156706df3736d9a9b580eda6666ced7365981b180ed865c6bf2c35b951abc9cd4e4869720347025378129b4094be08a5b0452c82294c114a208a4b025238128fc1147604a370451982e1ac0d0d20b8630343082e16c170a60b84b05c1d82e0cc0905608823 14 16383 6 63 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xec11d707a42e832d0019e0b3c06702c69f5fba9e8486e8b94ecadd80355750e8a005343240a48008a18fc61f803e8267587178c08168605a00418002 0x1f3e00f9c0076c009a70af8be0225c1582680b870054a20135e2baae00795803caa2ac4d009ade04d6e046b68131bc098dc04c670263159117ec48ae04b6f025b580eda4096ce04b6301db0d80d7c216b75e357085a9842d2eb868e0496f024b70365b41b2be0595e044ad82254c0b2a40894b054a503651c1528c0d93f0449d8364e81b26eaa136044998124b4090d60486305c2d82e14c170960b83b05c19836084170360881301db4568d92b02f80897001eb700f5b4076d203b6101dac80ed441b4c40d96d06cb28365741b2aa0393a01c9b0124b4190435956fabab380f1bc078d603c6701e3180f16c078ae03b6f01db580eda8076cf5636601db180ed74076b603b5701daa80ed3c0769c03b4d06cb78225ac1b2ce08963044ad83655c072960394a01ca380e518072860393701c9b0364d40925a0b86b05c3182e16c070960384301c1d80e0cc190420b81b0440980f5b807ada11c5d08e2a80eda4076c203b5901da88225b4112ca0393d01c9d00e4d81126a0492d064108475bc23ace03c6f01e3580f19c078c603c5b01e2b80edbc076d603b6a01db3d50d98076c603b5b01dab80ed3c0769c03b4d01d1d0225bc112d608967044b182256c112ae0394f01ca680e52c072940394701ca3022514072760393a0249682e1ac170c60b85b01c2580e10c07076038330641082206c1102604b7c045b80269c2022f808978648ba00e5c228298ed144034380239f811cfa11d7d08eba8475b423acb0446d01e34d49194078c208b7a045bc822de01b6ec08b7106db3012d94096c80db4e045a10128e8112f408979044bc5085d80b2e40897102cb8508598112cb48164044ad02a55a2429c0894a7d0a30225080925a0686903430826084170320881101eb68175a407aca05d6103e3681f1940b6dc05b6d02daf016d48156940ab46025368229a4094ca08a6102d2d016958270dc06869a803101a1840d0c005d6f02eb70175b40b8de05c6d02e3382b1940b8be05c5d02e2b81f1540b6de05b6b02db3816d8c0b6be05b5d02dad80ed640b6af4f35502da980ed44156960ab4702d358169a8114d204a6702d3301698c0b4c204a5702d2b0129541149604a470251f8228ec0946e08a3302c3581618c0b0b60685902c29816144150960b83b05c198120ac110472916401cae51c5500729808948698a200e500096f808b7004d3800e5f0112f0c917401cb800e5328c2880b870a5232022d200968809a48978a202e1200f8da07c6508e2e847155c26da03b69649b280ed84094da08a510343481a184170c003c6e69a35325198078c407c5a03e2b51cdaa8c6cc11b5a08dab022d381169a03a4d0452480e9141148208a390451881a1240d0820b83905c188475bc23acf4d46fa6235d2d19e928c611c5b08e2b812dbc096ce08b63045ad812d5c0969e08b4b025a3822d0c112cf48166044b282256c0f2b40895703cab02253c0729c0894b044a502251e8a28c0894301ca10224fc1127c0893d0449682e1ac170c60b85b05c2582e10c09076088330440d81a0641102606811045b4012d900b2d803968828b202258222298e71440473e0235b0114d008e7e0473e8475f423aea11d6d08eb2d0d1f4078f30047501e38812df4116d408b69045b4022d841b69c08b420251d5085f8112fa0597ca10b70225a8112d208968044b1022584112c00895a08cab43853811294f6146044a10124b40d0f20687104c1082e0641102208d6803e3a4e919023af807c6c 15 32767 6 63 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe02d0ab402ac9a41e900a0128009c1260497065819602580960228c55d548352013064c0110844011003e18332081020004100c1000c000 0x96f808b7004d385f85f00f2f007974044b800e5316e2880687001eb2022d60096a809a5802cae022562f82a8059500342c00f5c0152d921164b90ae01e55007298b6144b88b601e5900729979144bb8be2d05d2e02b807954046b601e5a00f2c8b2134046b60129b00badd2356ab9ab301758ae48cd7136ab81b300ed64094aa08a490342c81a14700cfd7f67abeb3b5ed9caf4aec03d6ebc23d5d91d8078b211b7aae1bb5d4db8096da04b6c045b4812d94236c408b61045b0022d640769c03b420251d02a5f8232f520176054b95d05b8232db6f16c03cb50225a40f2d00796608cb281e590232c408961044b000e5382329a0394c08ca52e45182328ab114401ca10124b40d0d2068610a41081a0640d02210b6402cb6016580076b803b4c01da02c0550112916c14401dbe00edc00769809a70b50be0225c15e2880b870b4232584d101349008948b38a202e12023ade11d67b6a37dad1aed28cf6646308e2d84715c096ce04b66025b2822d6c116ae08b4f01da7022d2c1168e08b4301da10228e8112de0596e044b682259c112ca0896302cb102256c112b408957054ab02253c112960894a044a3ab4518112860893b02c9d0124b4170d60b86305c2d82e12c170860883b0441983e084110360881308ebe0165b00b2b805950b18be0225c00b2b80794402c9a5855f00b2b805950 14 16383 6 63 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9887272a4e0498191871a25b9f37006c08d219a20b2c66580cb01901ac575706ae0130b177b2e805910b2014c6268c4d009a00f50075e0e001030008 0x5eb602adb0090c006e7c0853e03e9c3402e19f07c07c3c6781d01f0e00383c6001a00ed80158d80496007c3603adf3386e00ba70cd8be02e5e3342e80b97001ca62fc51007cfc03e7dd7abedf55d75a8fd9547dd6a3700f1a72c8c403c61c4a2d5d915b586fc04b7d025be022de4096ebab372045b8822dc2d26d55e36601da700ed0b524e409a700251d6a05fb4e2fba617cd28bd0225e4112f1a2176800bab5c5d3422e408971044b80165ba962d52a16602cb102a568152ac0394e8b8a680e53216294c71467e0a2af8510072840492dce83f01a1e7320e40687105c380520840d03206811cba3e649150072998d144045b4012d900b2d808968828b2016580078a99416c03cb401e590112c00795803caa0165b0072980681801e3564919ad06d410b6601da700ed08094740596ea50b54a05980b2c59115e03cad01e55b202a40394e01ca500e518072840492d0641081a0640d02204a4801ca60124b0078d58d46602db7022da8116cc05b6203dad01ed580769c03b4a01da300ed0ace4d410a6601d2700e9080747a0493a0249501a0e40d0620c81101ebe80f5eb2caec03d75caa3f00f1f4078da03c6ac9a3300f1971e8c803c5e01e2ed98de8216ec03b5e01da900ed340769408b49045a400ed180968a04b4401da080e9281349004a3a02cbf5245ea4e2ec05972054b502a598072bc0395a01cab00e5480729c0394d01ca600e528112920894801ca3638517182880394201ca080e5000925a0384a0342482e1200708c038410641081a0640d0238a17c5e0ba00e5330a28808b68025b20165b0112d18816402cb002a5f0112f125174044b800e5317628803c6ac2a33016dbb086d52536602db100ed28234d410a6601d2700e9080747a0492a0341c81a0c41902203d7ac4abb00f5970e8fc03c7ac323b00f1c8078ca11b7a085bb00ed78076a403b4d045a4812d140768204a3a054bf0465ea482ec0a97201caf00e574072b80395a01cab046555742a80395201ca700e534072980394a044a48225200728c11945c18a200e50807282039400249681a124070820c8210340c81a044116d004b6402cb60225a3022c805960025ae022d42462b808958054aa02254007298b8144 15 32767 6 63 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x818702060013fc1781ebdcd7a02e835814b001504294347ac56e4aa0938727004c088a38f871e8235206028b820ea214242410441031601140008000 0x11ad80595c02ca841459011ad9ae35402cb600f5b811ad408d6601eb101f1740f8abb836ad71b3384d74076b2c935501da88129740d0b20685101f3f00f9f700adbc0565dba3d00f1e75a8ec03c71d6a336d9196da6f560376025b6efcda8116d208b68df1b3012d94096c808b6101da700ed08094740597ea68bd4b85d80b2e40596e820b68165b37a2d408969044b46f059b762cbba16402cb10225840b2c00a95a054ab00e53a18294ce14601ca10124b40d0d2068610a41081a0640d0239746402cb66e0590096f808b7004d384045f0112f0c9174044b800e5319a28806870025b6022d836a2d80796803cb202258007298cc14401da600e5300925803c5abca2b016db9a66d4c936602db101ed680f6ac03b4e01da500ed18076856c26a0853300e9380748403a3e01d1e8124a80d0720683106408edd5f807afa03d7501eb900f5aaf0acdb647601e3a80f1ab688cc03c5e01e2edacde8216ec03b5e01da900ed380769a03b4c045a4812d140768403b4101da00128e80b2fd4c17a960bb0165c8152d40a96601caf00e574072b80395a01cab3f4555942a80395201ca700e534072980394a044a48225200728db3145d90a200e50807282039400249681a124070820c8210340c81a0440f8b80796c044b46c05900f2c00795801ca63185100b2b9ae1540473e0369c01b2f0df1746189a0421f01d0e004b7cd51380225e3482e8c214407c3e6701c0092480db7cd51b80265e3462e8c1144024926801f0170e008e7c02db600ed833e0f99b070025383245d007ada05d6901eb28175840f8da07c6502db680eda40b6ca03b61c51a55dcd18094cb6a25aaf92b01a1a40d0c20db7c045b80269c1922e909164a30a203e1f0170e00681806d36012580252d808e7c642be02b1f2566f8df26cd21300125c3462c006870cf036668182022f80394c02ca203e1f0170e004814 15 32767 6 63 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bc63cb29d128ce356289312058900c0095d8528cc13b1687ac361b940e0a0004b0a2482120089000430a15190a8005008280012830900846041c0e021801000030a0003 0x12d98096ca03b4e01da10129340948a12a360251a8264f41326a0492a024937815bfbeace10c6f01e3584319c078c603c5b0862b812dbc096d7de36a025b3812d98096c604b5b025ab80ed3c0769c04b4b025a380ed0c0768404a6f025358129a8094cfd62660253181296c094ae03a4f01d270129340949604a470252280e90c074840996f04cb582659c132c60995b04cab8124fc0927c0993d0249d8124dc0926a049330249900e4bc0725a0492b0249501249c0924c0392501c9201248c170d60b86305c2d82e12c070860483b024198120ac0d052048230241082606c1302603d6d026b480f59409ac207c6d03e32816db80b6da05b5e02da902ad281568c04a6d02534812994094c205a5a0252b01a1a40d0c204d6f026b70135b40b8de05c6702e2f8171740b8ae07c5502db7816dac0b6ce05b6302daf816d740b6b603b5902dabf70d540b6a603b51055a582ad1c094de04a6d025358169a8094ce04a660253281296c0b4b404a590252581291c0947e04a3b0251b8128cc0b0d60586302c2d8161680d0b20685802c2b01614c0b0a20a84b05c1d82e0cc090560482301eb70135a809acc03d6203e2e81f154216d5d8366095ab042d54094ba04a590252a8129440947204a310342c81a14421af803e7c0273c0139d007ce1d836c01db00129f0254e00b870026b70135b4076d203b610252e812954132da099650343481a18409ade04d6e026b684b1bc0f8da12c6703e3286317c318ae12b6fed1b6842dac076d212b67095b2842d8c076c3d935f085adf5cd5c216a610b4b0c5a381298c094c204a5f0252e81295c094aa04a530252581291c0947e04a3b0251b8128cfac2740b86b0343482e18c0d0c20b85b05c2982e12c170760b8330241581208c0b8dc0ac6a056330171880f68c07b45055350129980948a068490342081f5bc0badc07d6b056b501f59c0facc07d6302eb101f1b8098bc0ab6f055b582ad9c156c607b5fea1ae81ed6c076b207b5703daa81ed4c076a207b45025378129ac154d404a670253301298c0948a04a3f0251d8128dc094660a86b0543181e16c0d0b2078530342882e0ec170660482b024118635bc31ace10c6f02e370431ac218d410c670963304318c0b8c410c5b03e2d04315c0f8ac10b6f01db5842d9c076c603b5b085ab812d3c0969c04b4d025378129ac254d404a670253301298c094b604a5701d2180e9080748203a3f01d1f0128f40946e04a3501d1980e8c8170d60b86305c2d842138170960684905c218421080d0820684005c1d80e0cc0905604823fdab7fdd59fe68de10c6bf6a3384318c218b7e6457025b7812dafc66d404b67025b3012d8c096b604b57025a7812d380969604b47025a1f84d0bba49404a32024b7f6c5b8092d60496a024b3f54598092c604962024ad812568092afd3156024a780e538092960494a024a3f4851809286039420249682e1ac170c60b85b05c2582e10c09076048330240d81a0640902604811025b6022d80134c1d016c044b43cc590112c00394c790a201a18011ad80597c02cae01654011ad9c9454046b572519b986ba03b59799aa80ed44094ba08a490342c81a14790aedc8566c023680f1a79e8ca03c6108dbd590dd8096da11b6a045b4822da39c6cc04b65025b2022d84116b35934e08da10128e80b2fc1197d02cbe0465ea7c2ec119759e8ba0165c80b2dc1196d02cb60465a8112d208968e68b3046597962c805962044b08165800729c1194a788a300e5080925a06869034308720840d0320681102cb64ec5900b2b9c9154045bc012dd1e02f808978e38ba0225c011cf805c6c0253601a1800bad2f036d01db4f10d94076c204a6508d2d58c95ab047c11a320249501a1a40d0c21c811e42bf7215bb8c8fa03c79bea3a80f1c6f48aa04b7d045bc812dd4116e211b6ab11b355cd382368404a3ae28bf0465f7862f80797a044bc81e5e00f2ec1197503cba0465c8112e20897002cb70465b4152d81196a9e0b3046596722c80596208caa81e5500729c1194a770a300e5080925a06879034388720840d03206811e08be01e5e00f2e80897003caa012d900b2d805960 17 131071 7 127 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x803173737148657064c263076243576c56055543550148734705470045c5450343083538334731c62fc82d4a2c832c411fb31ec31d4611700d50022d00c50003 0x11d6f04759c03c6f00f1ac03c6700f18c03c5b00f15c04b6f022dac08b6a012d9c0db66022d8c08b5b012d5c03b4f00ed3803b4700ed0c03b420229bc05a6e0229ac08a6a02299c0da6602298c05a6202296c07a5a02295c07a5600e91c03a4600e8fc03a3e00e8f40b86b02e18c0b85b00e12c038430120ec088330220ac0682902208c068218855be1b56700f1bc03c6b00f19c03c6300f16c03c57036dbe1936b036d9e1736383cd6c0db5700ed3c03b4b00ed1c03b4300e9280396f8385b80396b00e5a8039678005980396300e5880395b00e568039577fc5580393f7f84f80393b00e4e8039370124d80393300e4c80392d02e1ac0b86302e16c0384b00e10c0b83b02e0cc0381b01a0640381300e04404b6c022d801296c0125a0129640125800795401a181fa5767e9599ec46d00f1a5fc46500f18418b7a012dd804b6d062da804b6904ada004b66012d9404b64012d8404b59012d3818b4278092804a320165f80497a0625d8049720165b80496d0165b00496a0125a4049680625980496504a59004962012584049600125540795400e5380494a062518039420124b40686901a184068190120441297c01e5d008b78012dd009a7004a5f00497804a5d0049700129e007a7401e491fa57e7e95b9f947d00f1e5ea47500f1c5e8455012df404b79012dd404b71062da804b66012d3818b427e09c809a7077c92804a320625f80497d04a5f00497a0125e40497801e5d80497501e5d0049720125c4049700165b80496a0625980496200e5380494a062518039420124b40687901a1c40681901204409a7004a5f00497801e5d004970012d900596c01258004d6c00f9f803e7d7b15b5f65650431e803c797c51d803c717c519810c65794de804b76012db5f536a012da412b68012d9804b65012d9004b6100ed3803b4204292804a320165f80497a7645d8049720165b80496d0165b00496a0125a4049687d05980496504a59004962012584049600125680a95600e5380494a042518039420124b40686901a184068190120440796c0125a01296401258007954012df00497804a5d00f87c0521c004e7c0421f0148700139f010d7c760df004a6c04a980068700421b01486000f9f803e7d7c95f5ea5757c51f810c7d7c51b803c6904318803c61043169e7456012df804b7d012df004b79012dd5f0372012dc412b70790da804b6600ed3803b4204292804a327bc5f80497d04a5f00497a0125e4049787b85d80497504a5d0049720125c4049700165b80496a75c598049620125680a95600e5380494a042518039420124b41087e01a1e41487201a1c40b87001a06404811022da004b640165b00496804a5900496001e55004b5c022d401295c0125600a95401254004b7c022dc009a7004a5f00497801e5d00497001a1c003d64022d6004b54026960079640165700495804a5500495001a16003d7004a5f00797401e511ec67e7ad9e9ea6767a59c9e857600f5b810c7a79d1d803c59062de804b76012db804b6d012db004b69012d9418b62012d8412b60012d6403b4e00ed0810a4a0128c80a97e0125e8189760125c81896e0125b41296c0125a8049690125a00796601259407964012588049610125800495501e5500394e0125281094600e5080492d01a1a40686101a06404811042d900596c01258003b7c00edc003b4c04a5f00497002e1c018d6f06359de546f0431ade446704318c10c5b06315c04b67012d9804b65022d6c11b57042d3c03b4e022d2c12b47022d0c03b427789280496f0165b80496b01258c0496201256c0495a01255c0a95601253c0494b0125280494704a518049430124dc129360124d40492d02e1ac0b86302e16c0b84b02e10c0b83b0220cc0481b01204c03d6e00f5b418c5d06315403b6900ed8403b5900ed4403a3a0125b4049650125740495500e4e8039360124b418d6f06359c03c6f00f1ac03c6700f18c03c5b00f15c03b6f00edac03b6a00ed9de236600ed8c03b5b00ed5c03b4f00ed3803b4d00e92803a3a0125bc0496b01259c0496301256c0495700e52c0394a00e51c0394600e50c0393700e4d8049350124b40b86b02e18c0b85b00e12c0384300e0ec0383301206c0481304ada004b640129a012a6400e4901597c0265c003924 16 65535 6 63 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc89970b1e459a9ac1d26ca2c83a6d7480e60dcc038846e0cdc01a25a9ea3c5e7704ee01d033a007304e019b0434866318c2118402f845a14558002a 0x397801e5d00795401e49003e7c0171b003d6900ed9404a6d0229a404a650229840686901a1861f57e87d5b803c7d00f1e403c7500f1c403c55012df412b79012dd412b718789c809a7000e92a1d17e00e5f61c17c00e5e80397900e5e00797600e5d40797400e5c80397100e5c00596e00e5aa0816600e5880395501e5501193e00e4e80493600e4c80392d01a1e40687101a0640381100e9b803a6a01299803a6201e96807a5600e92805a3e00e8e803a3600e8c80394a01a0a4068210371f804c7d0131d412c7204b1a80dc6600f16803c56012dd804b7504ada818b6600ed7803b5a00ed5803b52036d3812b4d00e9680597e00e5ea0517600e5c80396a02a5980894e00e5340894c00e5280494600e5140494400e5080893e00e4f40893c00e4e80393900e4e01293600e4d61a13400e4c80393100e4c00392d01a0e40683101a0640381104ada80db660129b803a6a00e99803a6201e96807a5600e92808a3e00e8e803a3600e8c80394a01a0a4068210131f412c7a0371d804c75012df804b7d04ada818b6600ed7803b5a00ed5803b52036d3812b4d00e9680597e00e5ea0417600e5c80396a02a5980894e00e5280494600e5080593e00e4f40593c00e4e80393900e4e01293600e4d61813400e4c80393100e4c00392d04a0e80683902e0e01083601a0c40681900e04404b640165b2161640165b003968850590039600135f00a97c00e5e20217400e5c00795404ada80db660169ba1126a80899805a6200e92803a3a00e5280682901a0861567e00f59412c7a0371d804c6584cdf812b7a848dd812b72012d9403b5e00ed6803b5600ed4803a5a02a5f80397a8045d80397200e594079640225380394a0125180394201e4f80393d01e4f00393a00e4e40393804a4d8039358404d00393200e4c40393000e4b40683901a0c40681900e04403d6f00f5b803d6d0171bc05c6701717c05c5d01715c07c5500edac03b6900ed9c03b6300ed8403b5700ed5403b4b00ed1c05a6f0169ac05a6701698c05a5f01297405a5b02296405a5701295405a530169440aa4b02a91c03a3f00e8ec03a3700e8cc0586b01618c0585b01a164058530161440a84b00e0ec0383302e0ac0b82301f1d20c57c01f1b0099708295f003e7801f1b009970036df008b700129d00da64022de00db740129f004b7c022dc003a7c00e9e004a7400e9c00da7c02e0a004c6c01a18007d7c80c9f007a788089d007a7000f5bc03d6e00f5b60d46f01f1b60b46701f1960945f82115c03b6f00edb403b5f00ed6c03b5900ed4c03b5100ed2c03b470369bc04a6d81c9ac08a6903699c04a6581898c08a6103697e0525b03695e0425380492c0da4700e8fc03a3b00e8dc03a3300e4e80b86b01a1a40b86301a1840b85b02e14c0b84b00e0ec0383302e0ac0b82301f5bc05d6e01f5ac0ad6a01f59c07d6601f58c05d6201f19803c5e00edbc03b6b00ed9c03b6300ed240aa6f02a9ac0aa6702a98c07a5f01297407a5b01e96407a5701295407a5302294407a4900e8fc03a3b00e8dc03a3302a1ac0a86301e16c0685901e14c0685100e0ec0383302e0ac0b823 15 32767 6 63 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x960342121f830dfb96fc037a09ba06dc026e0037001b30ad38c5d592e8057302b8825a83ad0096800b1854d17a4448f260632c27548d4cc346c190209c58049402000002 0x9059e24067001e9523f16c026580039249155be4456790d1bc03c6b90919c03c6300f16e3e457036dbc0db6b036d9c0db63036d6c0db5700ed3c0db4b036d1c03b430269bc05a6e0269b409a6b02699c09a6502698c05a6202696c09a5a02695c0aa560268fc09a3b0268dc09a3302656c0995700e53c0394e0265340994b02651c0994500e50c039420264fc0993b0124e8099370124d8099330264bc0592d00e4ac0392a02649c039260264940392402648c0b86b02e18c0b85b02e12c0384302e0ec0b8330260ac0982302606c0681902604c0681101717c05c57016d7c03b5b016d5c03b4b02ad1c05a5f01696c05a5701694c08a4b02291c03a3f0228ec08a3700e8cc0585b01614c0a84b02e0ec038330220ac088230175bc05d6e0175b405c6f01719c05c5f01717405c5701f15405b6f016db403b6b016d9c15b6500ed6c03b5900ed2c0ab470169bc05a6b01699c05a6301697c04a5d01696c05a5a0229663c25801695c05a5601295404a5401694c05a5102a92c0aa4700e8fc15a3b0368dc03a330165a80595a00e5600586b01618c0585b0161680685901a1600585601614c0585102a12c0b83b00e0cc0b82b02e08e3a16401a0600797401e550068180565d0068188d99e23567001e5900795401a06003c6201f16807c5600eda804a4d02292404a450229040684901a1040b83900e0c63956f8e159e3746f00f1ac03c6300f16e34457036dbc0db6b036d9c0db63036d6c0db5700ed3c0db4b036d1c03b4302659c159660265940995b01e5680995701e558099478cc518099450264fc0893e0264ec0493a0264dc049360264cc089320264b40b86b02e18c0b85b02e12c0384302e0ec0b83302606c0981a01a064068180260580981301a044068488c55f007e7801f1b004b7c022dc004a7c0229e004a740229c0099280369f00b82801f5f22c27c01e9e015a7401e9c009d6f0275b809d6d0571bc07c6d05719c07c658c117e2f45700ed8c03b61056d7c15b5d056d5c15b5500ed4c03b4b056d1c0da6f0129b415a6b0229a40da6701299415a630229840da5f8b896c0da578b494e2b24b03691c03a3f0568ec0da3700e8cc0b86b01a1a40b86301a1840b85b02e14c0b84b02e0ec0383302e0ac0b82300f1a807c5a01f15803b6200ed680ab5601293408a4901291408a4100e8f40da350165a81384e01a1240b84201a104068400175bc05d6700f1ac05c6700f18c03c5b02b15c05b6f016dac05b67016d8c0ab5b02ad5c03b4f036d2c0db4700ed0c05a6a0165bc0596e0165b40595b0165680595701e558059478a4518059450164fc0893e0164ec0493a0164dc049360164cc059320164b40586b01618c0a85b02e12c0384302e0ec0b83301606c0681901604c0581102b1bc03c6b02b19c03c6302adbc0ab6b02ad9c0ab6300ed3c0db4b036d1c03b430269a80796f0165b80796b01e5a80796702a598079630165880795501e51c1894601e5140793f0224f80793b0124e8079370124d80793301e4c80792d02a1ac0a86302e12c0384302e0ec0b83301e06c0681901e04c0681101f5bc05d6e01f5ac0ad6a01f59c07d6601f58c05d6201f1780ab6f00edac0ab6700ed8c07b4502a9bc0aa6b02a99c0aa6301e97c04a5d01e96c07a5901e95c04a5501e94c08a5100e8fc15a3b0368dc03a3302a5a80a86b02a18c0785b01a1640785301a1440b83b00e0cc0b82b02e08c11d6f04759c15c6f00f1ac15c6700f18c03c5b04715c04b6f022dac04b67022d8c08b5b012d5c03b4f022d2c08b4a012d1c0db460229bc05a6e0229ac08a6a02299c0da6602298c05a6202296c07a5a02295c07a5600e93c03a4e0228fc08a3e0228f40493a0224a80392802e1ac0b86302e16c0b84b00e10c0483b0220cc0882b01a0a40882301a0840d8119a15be635679811bc03c6b96919c03c6300f16e52457036dbe5036b036d9e4e363920d6c0db5700ed3e4634b036d1c03b438f49a803a427748e81596f8ec5b80996b8c85a8159678a8598099638a05880995b89c568159578985580d93f8944f80993b0124e80d9370124d8099334184c80392d02e1ac0b86302e16c0b84b00e10c0b83b02e0cc1f02102e06c0681902604c0681100f5b22045400f5aa2046600ed7404a5d02296404a550229461624900e4e80685901a1461f57687d59803c6d00f1a403c6500f18404b6d04ada404b6504ad861535900e9280597e00e5ea0917600e5c80596e00e5b40596c00e5a80396900e5a22316600e5962216400e5880396100e5801193e00e4e80493600e4c80392d01a1a40686101a0640381101657220154 17 131071 7 127 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb305630ec605785985d2e0a522c9058d93180e2c14541784aee096dc2d0241648104fc19e45398c710889690c108e40d1014181c3008c01000008000 0x165b0159640569925c07c02e1c006e7c9705c00587004e1701585400f9f803e7d97d5f6575759791f803c7d9791b803c6900f18803c6100f16a54456012df412b79012dd412b719749c809a709089a803a420428e8059720265c4059700165b81596d0565b015966056594159640165880a95a02a5581593e0124e80493642c4c80392d96c1f8068790761c80687102e1c00c82101a064068110269a0099689049e009a508d85e00a97002a55004b7c04adc009a700265c00687000f59012b58012d5240278026962351780165c01595401a16003d700565f0079740565900794401e9525967e9619ea576769599ca5557600f5b803c7a9511d803c59012db412b69012d9412b61930d6418b4900ed063e27a94c98809a6000e90810a3a02a5fa3417a0565d80a972056554079540464f80493a0124d81193200e4b40686901a1840c82101a06406811026940089500371f804c7d0131d412c7204b1a80dc6604b1680dc56012dd804b7504ada818b6600ed7812b5a944d5803b52036d3812b4d0369e803a52012929de2480368e809a380165f80d97a8b85d80597202a5a80a9660225380494a0265240494801251808942026504089400224f80d93d0224f00d93a0264e40993804a4d80d9350564d0089320264c40893000e4b40683901a0c40d82101a06406811026940059500131f412c7a0371d804c75012df804b7d04ada818b6600ed7812b5a93cd5803b52036d3812b4d0369e803a520129280da3a0268e00597e0365ea2d1760165c80a96a02a5980894e012528049460225080593e0364f40593c0364e8099390264e0129360364d4159340164c8099310164c00392d04a0e80683902e0e01283601a0c40d82101a06406811012d9003b6c01e4f0159340269a00596c0265a01596401658004d7c0269e00a97c0265e0159740265c009a5001e5424d67e93159412c7a0371d804c6592cdf812b7a928dd812b72012d9403b5e04ad6a4935600ed480da7a00e94804a4a0368e809a3802a5f80d97a8ac5d80a9720225380494a0125180894201e4f80d93d01e4f00d93a0264e40993804a4d80d9350564d0079320264c40793000e4b40683901a0c40d82101a06406811012d924757e00f5c803d6a06359812c7a0371d803c5e00f17404c5500f14810b7e04ade810b7604adc812b6a042d9803b56012d5403b4e00ed340da7a00e94804a4a0368e809a380565f80d97a0565d80d9720365a8159660225380d94d0225300494a0125180d9450125100493a0124e40493800e4b41083a01a0e40b8380420d8068310320840681901a04405a6c0169801896400e49015a7c0269c0039240169f01596400e49005a700169b00397000e5300392402e1c015a54 15 32767 6 63 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x918f8d1280f17cd078526caf62695d54526c4ece4ec04c894ac73fad3e063c0830ed252f24432383230222c1186a184017c2178117410d680c440c01016b0005 0x3d6d0175a403d6501758405b6e016db405b5e016d4804a6d0229a404a650229840595a01a1a406861016d7c05b5b016d5c05b5301697c05a5b01695c05a530228fc08a3b0228dc08a3301616c0585302e0ec0b8330220ac088230175bc05d6e0175b405b6f016dac05b67016d8c05b5f016d7405b5b00ed6405b579f8d5405b5300ed4405a6f0169ac05a6701698c05a5f01297405a5b01696808a599f496005a5701695804a5501295005a530169440da3f0628ec0da370628cc0596a0161ac0586301616c0585a01a16406858016158058530161440b83b02e0cc0b82b02e08c03c6e02b1a80ac6600f1880ab6a02ad9807b4e01ed3404a4d02292404a450229040684901a1040b83902e0c40ab5f02ad6c0ab5702ad4c08a5f02296c08a5702294c08a3f0228ec08a370228cc0a85b02a14c0b83b02e0cc0882b02208c0ac6f02b1ac0ac6702b18c0ab6f02adac0ab6702ad8c0db4f036d2c0db47036d0c0796702a5980796501e5540794f00e5380794b01e528079479ec5180794300e5080793f0224f80793d9e84f00793b0124e8079370124d8079350124d00793301e4c80792d02a1ac0a86302e12c0b84302e0ec0b83301e06c0681901e04c0681101f5bc07d6e01f5b40ab6f02adb40ab6b00eda40ab67062d940ab6300ed840ab5f02ad6c0ab5702ad4c0aa6f0129b40aa6b0229a40aa670129940aa630229840aa5f02a96c0aa5702a94c0da3f0628ec0da370628cc0a86b01a1a40a86301a1840a85b02a14c0b83b02e0cc0b82b02e08c05c6e00f1a803c6601718805b6e016d8805b4e016d3404a4d02292404a450229040da3d0368d40596a04e1380684902e1080684101a10005c6f0171ac05c6701718c05b6f016dac05b67016d8c0db4f036d2c0db47036d0c05a6a0165bc0596e0165b40595501653c0394e01652c0594a01651e7714601650c039420164fc0893e0164ec0493a0164dc049360164cc059320164b40586b01618c0b84b02e10c0b83b02e0cc0581b01a064058130160440ac6d9d11940ab66062d9403b4e01ed2807b4600ed0804a3d0228e404a350228c40683901a0c407d7c0171f007c7802b1d005c709d11a005c6002e1c0068400171b805c6201ed3807b4d0265341784e02e1080ac6f0171b818c6b9d51a818c670631980ac630171880ab6f00edae7336700ed8c07b4f01ed3807b4d02a9bc18a6b03699c0aa6303693c04a4d06292c08a4903691c04a4506290c08a4100e8fc18a3b0368dc03a339c85a80b86b02a18c1884e02e12c0684902e10c1884201a1040684002e0ec0383302e0ac0b823022d2004b4400e93008a4803691003a4001f5f004b7c022dc00da7c0229e00da740229c00b87002b1be7046b9bd19c0ac63012dbc0ab6e022dac04b67022d8c08b62012d3c08b4b022d2804b47036d1808b430229bc05a6e0229ac08a6a02299c0da6602298c05a6202293c03a4e02292c08a4a02291c0da4602290c03a4201e8fc07a3e01e8f40b86b02a18c0b84b02e10c0483b0220cc0882b01a0a40882301a0840ac6fa191ae8046702b18c0ab6f062dac0db6702ad8c0db4f062d2c0db47062d0e7f26a02a5be7c16e01e5ae7916a02a59e7816601e58e7616206253c0394e01e52e2714a06251e7114601e50c039420364fe6e13e01e4ec0493a0364dc0493601e4cd1913202e1ac0a86302e12c0b84302e0ec0b83302e06c0681901e04c068110269800596001a18005a6c01698003924056590068180275b26757699d59a5946d00f1a66c46500f18404b6d04ada404b6504ad864d3599149ea6b26a0269a003a427808e80597e8e45ea301760165c80596e0565b40596c9a85a8099690265a26916605659415964016588099610165801193e0124e8049360464c80392d01a1a4068610840840681901a04409a7801e5e009e7c0565f26757e99d5ba6647d00f1e65747500f1c655455012df412b79012dd412b719109a803a4277c8ea6517e0565f41597c01e5e80997901e5e0079760565d4079749905c8099710265c00596e8e05aa2f1660165881193e0124e8049360464c80392d01a1e4068710800840681901a0441597c01e5e0079740265c005a7c00f9f803e7d9655b66256500f1e803c799791d803c7197919803c65012db412b69012d9412b6191cd2403b4190c9ea6126a0269a003a420428e80597e0565f40597c8dc5e8159760565d4159748dc5a8099690265a00a95a02a5581593e0124e8049364304c80392d01a1a4068610320840681901a0440796c0265a01596401658007958 16 65535 6 63 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1c1a533a4829fd394ec924a87ab7e65742973827380710a6f476d096ac96652619353f75246508743f3404e333526731c291b4319871980194118050cae0032 0x4a5f012c7a0371d803c5e01317404c5500f14805b7e04adea9e376016dc80ab6a02ad9804b56012d5403b4e00ed340da7a0365a81896600e5780d95aa40558039520225380d94d0225300494a0125180d945012510089420224f80d93d0224f00d93a0164e4059380424d80d9350424d0089320164c4059300364b41283a01a0e40b83804a0d80683101a064068110269e01297c00ed3403b4a00ed1804b4500e9a807a5a01e95803a4e00e92803a4600e90808a3e0128e804a360228c80d96a0364a80682901a08403c5d00f16803c5601315405b7e00edea9c37600edc803b6a02ad9803b5e00ed740db4e00ed340da7a00e8e809a380365a81896600e5780395a00e558039520225380494a0125180894200e4f80393d00e4f00393a0164e40593800e4d80d935a6c4d00393200e4c4039300364b40683900e0c40681901a04405c6e01ed1807b4501293408a4901291408a4102a5a80684901a10405c6e01717805b6f02adac0ab67016d8c07b5fa64d7407b5b00ed6407b5701ed5407b5300ed4407b450169bc0aa6b02a99c05a6301e97c04a5d01e96c07a5901e95c04a5501e94c08a5101e9140da3f0628ec0da370628cc0a96a02a1ac0586301e16c0685901e14c0685102e0ec0b83302e0ac0b8230175f803d7200f5a80ad660171d803c6a02b19803c5e00f17403b5d036d5403b4d036d2404b4500ed0405a7a0165a80a96600e568059590165600395600e5480395100e54003946016516291440364f80593a0364d8059320164b40684900e1040b81901604403d7a02b5a80ad660171f805c7202b1a80ac6601717805c5d012d740db59012d540db51036d340db450169e80596a02a5980395e00e5740395c00e5380594a0165240594800e508059410165000d93e0164e80d9360164c80592da244b01385e01a1640b85201a1440b85002e0640581101250006840012d7008b50036d1015a5c0229629525400e94003a4ca5091006850036d7008b500129500da4403e1702085002e0a008b58036d500db4401297003a4c0169100992803e17020850012d7008b5001297008a5801295005a500129100685002e0a003c6a02b1680ac5602ed3806b4c0169b805a6202a9680aa5601693805a4d0365340f9490365140f9410364b40d92504e1a803c6a02b1680ac56016db805b6202ad680ab56016d3805b4d03693420a4903691420a410368f40da3502e5a80b85d02e1540b8350175bc0ad6700f1ac03c6a02b16c07c5a02b15c07c56016dbc05b6e00edac03b63016d8803b5b02ad680ab5702ad5805b4f016d3805b4d0169be9326b03699c05a6302a96c0aa5703693c04a4da4892c08a4903691c04a45a4490c08a4100e8fc0da3da408ec0da370368d403a33a245a80b86b01618c0a85ba3c1380b84b01a1240b843a381080684101a1000b83b00e0cc0b82b02e08c08b48012d1003a4c0229200da4400e90004b7c022dc00da7c0229e004a740229c00b8700175bc0ad670171be8c46ba2d19c05c6302b16c0ac57012dbc05b6e012d9c05b63016d8808b5b022d6804b5702ad5804b4f022d2c08b4a012d1c0db46022d0c04a6701299808a5b01e96808a5701e95808a4f00e93808a4b02292808a4703691808a4300e90805a3f0168f805a3d02e1ac0586302a16c0b84b02e10c0483b0220cc0882b01a0a40882301a0840ac5a02b15805b6e016d880ab5a02ad5805b4e016d340da3d0368d40993d0264d41384e02e10805d6f01759c05c6f0171ac05c6701718c0ac5b02b15c05b6f016dac05b67016d8c0ab5b02ad5c0db4f036d2c0db47036d0c09a5b02695c09a4f02692c09a4702690c09a3f0268ec09a370268cc0595b0165680595702a5580594f01652c0594a01651e8914601650c0593f0164ec059370164cc0586b01618c0a85b02e12c0b84302e0ec0b8330260ac0982301606c058130175bc0ad670171bea546ba8d19c05c6302b16c0ac57016dbe9f36b036d9c05b6302ad6c0ab57036d3e9d34b036d1e9a343a209a80595b9d85680a957a6055a9714f00e5380594b8a052a96147a345180594300e5080d93fa284f80593b0124e80d9370124d80593346c4ca8812d02e1ac0586302a16c0b84b02e10c0b83b02e0cc0b81b01a0640581301a0440ad7e00f5f403d7500f5c80ac7600f1d403c5e00f17403b4d046d2404b4500ed040aa7a0165f80a97a02a5d80597200e5780395a00e5580395200e5380394d00e5300394a01e5240794800e5180a9450625100394200e504039409c04f80493a0124d80a93201a1240384101a0640681101f9f01787ca0c1c007e7c9d15f00ac6c02adf00687005e1b28206005a1b00ad7ca0c5f00a978a085d00a97000f9f803e7d02b5f807d7c02b1f80ac7d02b1b803c6902b18803c61012df411b79012dd411b7102a9aa8517e02a5f41897c02a5e80797901e5e28417602a5d41897402a5c80797101e5c00596e02a5a80a9660165880394e02a52a7314600e50a6f13e0124e80493602a4c81787e01a1e68107201a1c40b87001a0640681102b1bc0ac6b02b19c0ac6302adbc0ab6b02ad9c0ab63036d3c0db4b036d1c0db430269bc05a6e0269b409a6702699407a6301698809a4f01e92c09a4a02691e7224601e90c09a3f01e8ec09a3701e8cc0995502653c0994b02651c099430264fc0993b0264dc0993301e4bc0592d02a1ac0a86302e12c0b84302e0ec0b8330260ac0782302606c09813 16 65535 6 63 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb837606d465a80b5016612c425880b1015926b00d600a88f4c16902504788630a1a120c1838300fd259d7a67544226688ca090251c8e39005088028 0x1b5b00b96000f5b803d6d00ed4803b5101ed2807b46afc58abe06e01a1a6bd06201a1840b860aed9e2ba67001f1a007c58022d6004b5404297009928012d7008b5005697005a58adc95003a5000e932b624402e0a004b5401f59004b5c022d42b425c01e962b325401e9400db5c022d4004a540369100b828022d600db5401297009928012d7008b5001297008a5801295008a5002e0a2c956fb1d59c03c6300f18ac645b01f16ac445701f15803b6bb04daac0367af0d9803b6300ed6eb9357026d3c09b4e026d340da6fae09ac0da67ad498eb225b03695c0da4f012936b124b0229240da47012916b024302290403a3fabc8ec0da3700e8cc0b86b02e18c0b85b02e12c0684902e10c0684102e0ec0b83900e0cc0b83102e0ac0b823022da004b640129b008a6803699005a600369100da7c0265c00b870aa919008b48012d1003a4c0229200da4400e9000994802e12011d6f04759ead46fab11aeab467aa518c11c5b04715c04b6f022dac08b6a012d9c0db66022d6c04b57012d3c08b4b012d1c08b430129bc04a6e02296c07a5a02295c07a5602293c03a4e02292c08a4a02291c0da4602290c03a420228fc08a3e0228f40b86b02e18c0b85b02e12c0b8430120ec088330220ac0682902208c06821c015befe567bf51befb46bbd919ef1463bb916ee8457036dbee636b036d9ee2363b74d6c0db57036d3edb34b036d1ed8343a2098a7f25a8f49280995b9e456ad6157b4c55acf14f00e5380994b8c852acb147ab85180994300e5080d93faa04f80993b0124e80d9370124d8099335104ca8812d02e1ac0b86302e16c0b84b02e10c0b83b02e0cc0b81b01a0640981301a04405c6e00f18803c5a02b15807b5a01ed5803b4a0128f408a390128d408a310165a81383e01a0e41d83201a0c4068300175f803d7d00f5d403d7200f5a80ad660171d803c7500f1a80ac6600f17803c5d00ed3412b49012d1403b410169e80596a02a5980395a00e5580395200e51805945a985128c13e0124e8049360164c80592d01a1240384101a064058110565f003e7e00f9f40ad7d02b5d405c7e0171f405c6e00f1a405c6200f1840ac5a02b15804b7d04ade404b7504adc405a6a0565f80597d0565f00595a02a5580394e01652803942a2c4f80493a0124d8059320164b41387e01a1e6a407201a1c40b87001a064058110269401095c0165629515400e5400394ca5051005b6e016d880ab5a02ad5812b4a036d1807a5a01e95803a4ea8492a9524600e90804a3a0168e40596a01a0a4068210171f804c7d0131d405c7202b1a80ac6604b1680dc56012dd804b7502ada80ab6600ed7812b5aa88d5803b52016d3805b4d0169e80596a02a5980395e01656a9315600e5480494a01652404948012518059420165040594004a4d805935a804d00592d01a0e40683101a06405811 15 32767 6 63 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01955aea6148b190050f45c3737055ebebd015e721a941088104f82952828864d1092208681002191c30085820a8214042218401078206240228001 0x2ada80ab6601698803a4eb7c92ab324600e90804a3a02a5880d94a01a0a40682102b9f80ad6502b1e80ac7601319405b7e02ade80ab76016dc804b6500ed780ab5ab80d5803b5202a9c80da5a02a5940796400e5780d95aac8558039520225380494a0125180894201e4f80a93d01e4f00a93a0264e40993802a4d80d935b784d0079320264c40793002a4b40683901a0c40681901a04409a700225c012c7a0371d803c5e01317404c5500f14805b7e04adeadc376016dc80ab6a02ad9804b56012d5403b4e00ed340da720369a80da5a0365a81896600e5780d95aabc558039520225380494a012518089420224f80d93d0224f00d93a0264e4099380424d80d9350424d0089320264c4089300364b41283a01a0e40b83804a0d80683101a064068110269c00397000e98807a5a01e95803a4e00e92803a4600e90808a3e0128e804a360228c80d9620365680394a0364a80682901a08403c5d00f16803c5601315405b7e00edeada37600edc803b6a02ad9803b5e00ed740db4e00ed340da720369a803a5a00e8e809a380365a81896600e5780395a00e558039520225380494a0125180894200e4f80393d00e4f00393a0264e40993800e4d80d935b644d00393200e4c4039300364b40683900e0c40681901a04409a5800e562d114cb145100685802b5d809d6eb5d1b403c6902b19403c61012db40ab69012d940db6102ad6409a7201e9a805a6802696009a4a02656407958b405380994ab30518099420364f80993a0364d8099320264b40686901a1840b81902604407d6602b19807b4601ed1407a5901293408a4901291408a41b541280684901a1201684601a10407c6601f1780ab6f02adac0ab6702ad8c07b5fb50d7407b5b00ed6407b5701ed5407b5300ed440aa6f02a9ac0aa6702a98c07a5f01297407a5b01e96407a5701295407a5302294407a490368fc18a3b0368dc18a3302a1ac0a86301e16c0685901e14c0685102e0ec0b83302e0ac0b8230269c003970b0c5100b87001a122d146c00f18007b6401ed500993800f5ead25760171f803c6a02b19803c5e00f17403b4d036d2404b4500ed0409a720269a803a5a02696003a4a0269200996ab405980395a0265640995800e5580395200e5440395000e518099458cc5100d93e0264e80d9360264c80992d02e1640385101a1240384102e064098110269200395c02652009a7000e5c00394c02e1c003c6801f162c536c00ed8003d7202b5a80ad66b391eacd47602717809c5d012d740db59012d540db510269c809a6a02696805a5802692809a480265aacc16600e5780395d00e5700394e0265280994902652003942026504099400364f80993a0364d8099320264b40685901a1440b84902e1040b819026044068500171b015c6806319003c6001f16003b68b28d9003b54b211c007c5401f59006848ae99c007c58b14db00686001a0e003c6201f16807c56b0cd9803b65b08d3803b4d01a0e40383100f18003b6800ed800997002e1c00b860 15 32767 6 63 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3bdc3937e2656ac90792031a2e244ae5b494e747ce02949efbb9f213bca6352c0198002c8e57869f40e179ac51fd839187008a8e02ca05000220001 0x5d7e0175baff47d00f1e40ac7500f1c40ac55012df40ab79012dd412b7102a9c809a7001698a4424a02a5540795400e53a3814ab1c518039420464f80493a0124d8119320164b40687901a1c40681901a04403e7e00f9f405d6d02b59405c7a00f1e405c7600f1c405c66bf119404b6d04ada404b65016d8405a7201698805a6002a96a4324a016598159650565900a95a02a5580394e8dc52803942ab44f80493a0124d94d1320164b4068690161840681901a04409a7000e532c314401a1c005d7e00f5f403d7500f5c803d6a02b59afc47600f1d403c6a02b19803c5e00f17403b4d04ad2404b4500ed0405a7202a9a803a5a00e92809a4802a5a80a96600e5780395d00e5700395a00e55ace155b045500394a02652409948ab04f80493a0124d94c1320164b40684900e1040681901a046bf244be41f00b87001b9f2f917000e1c00383caf80d00ba7000e5c00394caf451003e7e00f9f40ad7d02b5d405c7e0171f405c6e00f1a405c6200f1840ac5a02b15804b7d04ade404b7504adc6fa2720269c005a6202a96a4224a00e5c80397100e5c00a95a02a5580394eb485340394cb0051acd145af051003942aac4f80493a0124d94b1320164b6f807e01a1e6f707201a1c40b87001a0640681101758403c6a01719805a6201e96803a4a02a5780795a01e5580394a00e51803942aa84f80493a0124d94a1320164b40681901a04405a6202a96803a4a02a5680a95600e5280394600e5080893e0124e8109360224c80592d01a064068110169200592c00f1a805c6601ed6807b5600ed2804a3d0228e404a350228c40596202a5680394a0164e80683901a0c403d7d00f5e805d7600f5d405c7e00f1f403c6d00f1a80ac6600f196f546400f17803c5d00ed3403b4a04ad26f434800ed1804b45036d1003b410169c80aa6a00e96803a4a0269200a96a02a5980395a00e5580395200e51af3145bc8512a913e0124e8049365244c80592d00e1280684902e1200384600e1040681901a04405a4800e53003c6a02b19803b6200ed2804a3d0228e404a350228c40683901a0c403d7a02b5d803d650171f803c7a02b1d803c7200f19403b4d04ad2404b4500ed040aa7200e96803a4a0269200395e00e5680395600e5480394e00e5340394c00e5280994902652003946bc0516ef14400e5080394100e5001193e0124e8049360464c80a92d01a1240384101a0640681102a96a4124a01e56a3614aaec5180a92d01759405c5a02ada405b5a016d5805a5a90092805956bb05563514aae85180592d016168058560169a00796402a4b005d6e02b1980ab6a02ad9803b5901297408a5901295408a5102a9240a96202a568059588fc4e80685901a14405e7e02b9e80ae79bb59e00ae760179c80ae71bad9c00ad7600f5b80ac7a02b1d803c59012db40ab69012d9412b6102ad640aa7201e9a809a688f89280a96eba85b6e916c01e5a80996901e5a00796602a5940796402a588099610265800394e8d052ab914600e5081193e0124e8049360464c80a92d01a1a40686101a064068110269601595c0125601095402654005c7e0131f404c750171c80ac6a02b19812c5a03715804b76012dd40ab6a02ad9803b5e04ad6ae735600ed4805b4e016d3405a7202a9a80da5a0368e809a3802a5a80a96600e5780d95aae0558039520225380d94d0225300494a0125180d9450125100493a0124e4049380164b40683901a0c40681901a0441095c026562b715400e5400394cad851006828016da805b6601e96807a5600e93ae424aadc91803a420128e80596202a5680d94a01a0a4068210131f405c7a0171d804c75012df804b7d016da80ab6600ed7805b5ab94d5803b52036d3805b4d0169c80aa6a0369680a96a02a5980395e03656ab515600e5480494a012518089420164d80d935b8c4d00592d0160e80683902e0e0058360160c40681901a046e115c026562b315402654006828 15 32767 6 63 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa849cdad26c0333069842cbe0a521b0c3a74a339e0dcb08e4826f4637015b800dc006e0035439a804d381576525ac0ea865ab5290894800932236270a6184220023e0002 0xf5ab1c46600ed7403b5900ed5403b5101297408a5901295408a5102292403a3a00e8d809959026544189290464840685901a1471b576c6d59803c6d00f1a403c6500f18404b6d022da404b65022d8408b5900ed3403b4a00ed1804b450169f803a7d0169f003a7ac4c9d803a75c489d003a720169b803a6d0169b003a6a00e9a403a68c7c99803a65c7899003a6200e98403a6000e93803a4d0468f803a3d0365a40d9610624e41193100e4a818929c184a00392600e4840686901a1840682900e08408a60022dc005a6cc4099005a5cc70953051280239f003a7801e9d30e25401e91003e7c0171b003d6900edb403b6900ed9403b610129b408a6901299408a610265a40996101a1a406861c6d5fb1b56e00f1f403c7900f1d403c7100f1571a37e012df404b7c022de404b75046dc808b71022dc003b4d00ed2803b46012d171927e00e9f71827c00e9e803a7900e9e007a7600e9d407a7400e9c803a7100e9c005a6e00e9b40aa6c00e9ab1126600e9970d26400e98803a5501e95003a4e00e93411a3e00e8f40d9790365c4189390464c40392a0624a70412800e4980392101a1e40687101a0a40382100f5bc03d6e00f5b405c6f0171b405c6702b19405c5f01717405c5701f15403b6f00edac03b6900ed9c03b6300ed8403b5f00ed7403b5b00ed6403b5700ed5403b5300ed4403b4b00ed1c04a6f0169ac08a6901299c05a6301698404a5f01297405a5b02296404a5701295405a5301694408a4b01291c03a3f00e8ec03a3700e8cc0596b01658c0595b026564059530165440a94b00e4ec039330124ac089230161ac0586301616c0685901614c0585102a12c0383b00e0cc0482b02208c0c81300f5a007c74c3d19011d7c01f1b004a7c0229c011d7cc4119011d6e0475b71045600ed6403b5102296408a5102292403a3a00e8d81892904648403e7801f1b31045c0129f008a7000f5a71046ec3d17803b6900ed8403b45c389b808a6904698808a6100e8e803a360624a4119210269c0129640269e003d6f00f5b803d6dc551bc07c6dc5119c07c65c4d17f1245dc4515f0d45500edbc03b6d00edac03b6900ed9c03b6500ed8c03b6100ed7c03b5b00ed6403b5700ed4c03b5100ed2c03b470129bc04a6d0229ac08a6901299c04a6502298c08a6101297c08a5b02296404a5702294c08a5102292c04a4700e8fc03a3b00e8e803a3700e8d803a33c305ac09969c2c58c09961b6856e9c15306252c0393b00e4cc0492b7884a4089235504840c86b01a1a40c86301a1840c85b03214c0c84b00e0ec038330120ac0882303204c07d6f0175b807d6b02b5a807d6701f59807d6301758807c6600f17803b6f00edac03b6700ed8c03b5b00ed6403b490129bc08a6b01299c08a6301e96c07a5901e92403a3f00e8ec03a3702a5ac0a96301e56c0795901e54c0995100e4ec039330124ac0892302a1ac0a86301e16c0685901e14c0685100e0ec038330120ac0882303204c11d6f04759c03c6f00f1ac03c6700f18c03c5b00f15c04b6f012dac08b6a012d9c04b66012d8c04b5b012d5c03b4f00ed3803b4d00ed1c04b4500ed0c03b420229bc05a6e0229ac08a6a02299c10a6602298c05a6202296c07a5a02295c07a5600e91c03a4601291403a3f00e8f803a3d0365ac0d96303656c0394b00e50c0493b0124cc0892b0264a4089230224840c86b03218c0c85b00e12c038430120ec048330220ac0882a01a0a4068280220980882301a0840c8130635bc18d6700f1bc03c6b00f19c03c6300f16c03c57012dbc08b6b012d9c08b63022d6c04b5700ed3c03b4b00ed1c09a6a02698809a5a00e92803a420128e808a320265bc0596e0265ac0996a02659c1296602658c0596202656c0795a02655c0795600e50c039420224cc0893200e4b40b86b02e18c0b85b00e12c038430120ec088330260840981b01a0640981301a04705466c1515803b5d00ed6403b5500ed4404a5d02296404a5502294408a4904a5740995904a5540995101a16406851c151bb0545e00edb403b6900ed9403b6100ed1404a6d0229a404a650229841296d0265a4129650265840686901a1870645fc1115c03b5f00ed6c03b5700ed4c03b4b00ed1c04a5f02296c04a5702294c08a4b01291c03a3f00e8ec03a3700e8cc1295f02656c1295702654c0994b04a51c0393f00e4ec039330224bc0492b02248c0b85b02e14c0b84b00e0ec038330120ac0882302e06c09813c755bf1756700f1bc03c6b00f19c03c6300f16c03c57012dbc08b6b012d9c08b63022d6c04b5700ed3c03b4d00ed2c03b4a00ed1c03b46012d1403a6fc589b803a6b00e9a803a67c2899803a6300e98803a5b00e96803a57c2495803a4f00e93803a4d00e8ff0823e00e8f6d816ba6858c1895b00e52c039430124ede11390224cd5313100e4ac0392ac1c4a70312800e4980392300e4840c86b03218c0c85b00e12c038430120ec0883300e0ac0682900e08c0382103204c09a600625b0099680625900396000e532ca14401a18005d7601759805c6d00f1a70146500f18404b6d04ada404b65016d840ab590169c805a620169824524a016598189650625900394e8e452ac914600e5081193e0124e8049360464c80592d01a1a40586101a064068110269c015974 17 131071 7 127 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xae80ad03ab83ab01a58b8fac8e828c848c808b8289058587850183047b107b0079045d385c815907590056065581520752004e084a8742903c0d213601400002 0xab70cf8da007b4801f1a007c580129b00ab600131b80ac62012d3803b4d0229ab3b26601293808a4d00e8f80494904a5074867ed1d9eb46676d119cb4257600f5b804c7ecfd1e804c7602b1c807c6a0131a407c6801316407c5800edeb3d37600ed6404b4e00ed373127a0129d804a6e0129b404a6c0129a73c2620129873a26001296403a4e00e93403a3e0128e403a3200e8c40d96903658404949c905040686901a1840484901a10405b5001ed2004c6c01718007c58ce099004c7ccd91c005c700131b005c6000ede010a640131f005c7001718003a7c00e9c003a3c03a1c005b5801f1a007c58cc89b008a600131b804c6201f16807c56016d3405b4501299804a6501291803a450228eb2f236026524099410364a40892101717008b5ccbc97003a4ccdd5bf355670131bc04c6e0131ac04c6701318c05c6201316c0ac5a01315c04c56cd0dbc03b6bcccd9c03b6300ed6f31357012d3c04b4e022d3404a6701299804a6502296c11a5701293c04a4ecc093403a3f00e8f808a3bcb88dc03a3300e8c80d96b03658c0d95b01252c0494901250f231410364ec039330364ac0892303a1ac0e86303a16c0484b01210c0e83b00e0cc0e82b02208c0d81301254012b68012d9009a600165b009968cb0590059600269c32a17c01e5e0079740265c00795401254012b68012d9009a600165b009968ca059005960012df012b700269c32617c0225e0c91740265c00b870012db012b600269a01896c01e5a00796402658004b66012d9403b4e00ed0809a6202696809a4a0268e80596e0165880795a01e5580894a0264e80492d02608409d6e0275b407c6d01f194e136d0129b404962012580099520265280993a01a1a406861cad5bf29567c9d1bc03c6bc9519c03c6300f16f24457012dbc04b6bc8cda804b67012d9804b63012d6c04b5700ed3c03b4e012d2c03b4300ed0809a6202696809a4a0128e80996f0165b80996b0265a809967c88598099630165880995b01e5680995701e5580994b0225280393b00e4e80492d02e1ac0b86302e16c0b84b00e10c0483b0120cc0982102606c0681902604c06811dc95bf6c5670131bc04c6e0131af6346a01319c04c6601318f6246201316f6145a01315c04c56d64dbc03b6bd24d9c03b6300ed6f39357012d3c04b4ec20d3404a6f0129af2d26a01299c04a6601298c04a5b01295c03a4f00e93803a4d00e8fc03a3e0128ec04a3900e8cc03a320128c40d96b03658c0d95b01252c0494901250f211410364ec039330124ac0492303a1ac0e86303a16c0484b0121240484301a1040e83b00e0cc0482b01208c0d81300f5b31c454 16 65535 7 127 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a11301238a4604851cd0e9962b0c85e8ca56136526c045a07d38fa01f403c887900e631cc0339828fc42387830b1015041c38380058607100e00007 0xd4119803c65042d9810b6500ed3803b420129b404a6500f1e003c700131934f36400f1b803c6a01319803c6201f16807c5600edab4f366022d3803b4d00e93404a4900e91403a410128e403a310265240994101a124068410171c004c6c01718004a640131b805c6202b16804c56012d3803b4d00e9a804a6601293808a4d00e8f803a320125241294100f9f803e7dd215b7605650131fb5f47a0131e75e4780131d805c720131c405c700131b804c6d0131b35d46a0131a75c46801319804c6501319005c6201318405c6002b16804c5600ede803b79d38dd803b71d38d9803b65012d3803b4dcd09e804a760129b75b26a0129a75a26801299804a6501299004a6100e93803a4d00e8f804a3900e8c803a310365a40d9610125272714101a1a406861012124068410131b011c6801319007c6001f16004b7c022dc004a740429934f24403e1f01487001a0a004c7c00f1a003c60016df00f87c0521c004c6e00f1a803c6600f18807c5a01f15805b6e00ed8803b5a02ad5805b4e00ed3405a6a01299803a4d01292403a4500e90404a3900e8c4099490265040684901a1075046c00f18003b78012dd003b7000ed334f3440129f34b27003a1c35046e00f1b403c5acf915804b6500ed8803b4e00ed375334500ed0804a6e0129b404a65d349881086e05218805c6e00f1b410b6e016db403b4e00ed0804a6d01299405a3a00e8d81086e0521880583a0160d805b70d40da005b60d3cd6008c780131d34d4680129f00f87c0521c34b46a01319804b4e00ed3403a6a00e99804a4e02293403a3e00e8c80494904a50403e7e00f9f75857dd195d404c7e0131f404c7cd5d1e804c790231e004c760131d404c74d591c804c71d551c004c6ed511a804c69d491a004c6601718804c61d451800ac5a01315b4e37e00edf74e36e00eda403b6200ed8403b5acf4d5804b4e00ed3404a7e0129f404a7c0129e404a75d309c804a71d289c33326a01299803a4e00e93403a3e0128e403a3200e8c40d9790365c404949c945041087e01a1e41487201a1c40e870012124068410131b008c6801319005c6001f16008a680129900ac5801297008a500131f007c780131d008c700129f008a700365c00687000e8c003d6401f1a34545802296004a540365600685800f5c007c78d0d1c003c540169600995801a1633e474d04db007b6801ed934036001ed6003b40 15 32767 6 63 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d8346a06350110947e93b88d98186bf825c86ad4216608ad8b4a19a4c09240492004449a1618de5a6d8336411ae08d7006a82350099e14c90c42c40e6600ec803080003 0xf15008a480129100b94801a1200f84400f1838156ee015ab7f566df958b7d46600f17803b6adf0d9803b4901297404a5502294408a4902e5640b95101a1740485901a1540685101a1178a45fe1d15f8535f00ed6f8235700ed4c03b4bdecd1c04a5f02296c04a5702294c08a4b01291c03a3f0228ec04a3700e8cc0b95b02e54c0b94b02e4ec039330124ac0892301a17c0685b01a15c0685301a12c068470120ec0683700e0cc0682f0120ac0382301a07c068130475bc11d670431bc03c6b04319c03c6300f16c10c57012dbc08b6b022da804b67042d9808b63022d6c04b5700ed3c03b4e012d3404b47012d1403b4300ed080896f0425b80896b0225a808967042598089630225880895b02256808957042558049470125180494500e4fc0393e00e4f40892d01a4b01286b04a18c1185b04212c038430120ec0883302206c1081902204c08811ec55bfad567ea91bc03c6be9919c03c6300f16f9e457012dbc08b6be6cda804b67e60d9808b63022d6c04b5700ed3c03b4e012d3404b47012d1403b4300ed0810a6fe5c9b808a6be549a810a67e4899808a63e4498808a5be3c96810a57e3895804a4701291804a4500e8fc03a3e00e8f6db16ba7458c1895b91852c039430124ec089330424af8d12902248d061210521ac1486305216c1084b00e10c0483b0220cc0f82be300a806829de80a37902602208c0682105204c04b6401ed6004b6600ed3808b4a022d1803b4200e8f404a3900e8d404a310264e40993101a0e4068310131b008c6801319005c6001f16004a6c022980068600131b005c6001f16004a640131b805c62012d3808b4d01299804a4e02293403a3e00e8c80494904a50771576dc559804c7eda91e804c760171c804c6e0131b404c6cddd1a804c69dd91a004c6601319404c6401718804c6101718004c5901f1634836d00eda77536500ed8404b4e046d373727a0129d804a6ddd09a804a69dcc9a004a6601299404a6401298404a5900e93803a4d00e8f804a3900e8c804a310365a40d9610125272b14101a1a4068610121240684101f1e36f470dbd5f004b7cdbd5bb43455012db803b4e022d2808b4600ed0b3626a01299803a4e00e90803a3d0128e403a350128c4099390264c40683901a0c404c7c01f1e004c740231c008a780129d37157edc55b804c7e0131f404c7c01f1e804c7901f1e004c760131d404c74dc11c804c71db91c004c6eda51a804c6601718b6d37d00ede74637500edc742355012d3811b4d0129f404a790129d404a71cd49a804a6600e93803a4d00e8f804a3900e8c804a310365e40d9710125272914101a1e406871012124068410131700995001a1436b36401ed6004b7401ed5007c64da0dd007b5802315010a7400e9334b23c03a0a003d7c0135d35347400ed7008b4800ed036a56fda559f5f46fd791b403c6bd5119f5246500f18c03c5bcfd15c04b67012d9804b65d9cd6c07b5ad98d5c07b5600ed3c03b4ed94d2c08b4ad90d1f5c34600ed0c03b420129bc04a6d0129ac04a6701299404a6301296c04a5700e93c04a4b01291c03a4300e8fc03a3d0128ec04a390128dc03a350128cc04a310365ac0d96303656c0d94b00e50c0d93b0264e40d9330264c40492b01248c0e86b03a18c0e85b03a12c0384303a0ec0683903a0cc068310120ac0482303604c05d6f01759c05c6f0171b403c6b01719f5146500f18c03c5b02b15c04b6f012db804b6d016d6c05b5a016d5c07b5600ed3c03b4e016d2c05b4a016d1f5534600ed0c03b420129bc04a6d0129ac05a6a01299c04a6601299404a6301296c04a5700e93c04a4b01291c03a4300e8fc03a3d0128ec05a3a0128e404a370128d803a3500e8d004a330128c40596b01658c0a95b03652c039430164ec099390164cc059310124ac049230161ac0586302a16c0e84b00e10c0583b0160e80683901a0e0058360160cc058310120ac0482303604c07d6e02b1bc03c6b02b19c03c6301f15407b6f016db807b6b01eda807b6702ad9807b63016d8804b5501ed2c07b4a0129bc04a6b02a9a804a6701299804a6301295403a4f01292c03a4300e8fc03a3d02a5ac0a96303652c0394301e4ec0993901e4cc079310124ac0492302a1ac0a86303a12c0384301e0ec0683901e0cc068310120ac0482303604c04c7c01f1e004c740471c350474042d9003b40 17 131071 7 127 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5d9da416ca114344a0c1d020a4578fe497e41b80e5bf02de825e6227ced32187f343358934cc58842b02110908800440019910cc003e501f000f80014d00a0005000005 0xe959fba467ae8d9dba2672e855d803d6e00f1eb9f47600f16411b7a042dd810b6e012db404b6c012d9411b62022d8408b60022d6403b4e00ed3404b4500ed080aa7e0469e810a7602a9c804a6601299404a6404295407a5400e91804a4500e8f803a3d0365a40d961062524039410424a41192101a1a406861042124038410420a806829dec0a01082601a08405b7c012db005b6004299003a34012df005b70016db003a7c00e9c003a4c00e8d0148700475bc11d67e751bc03c6be7119c03c6300f16c11c57022dbc05b6e022db408b6b022d9c08b65022d8c05b62022d6c08b5a022d5c0ab56012d1c04b46012d1404a6701299804a6502296c08a5700e93c03a4e02293408a4b02291c08a4500e90c03a420228fc05a3d00e8ec03a3a0228dc03a360228d403a340228cc1296b04a58c1195b04a52c039430224ec129390224cc089310224ac0892303e1ac0f86303e16c0f84b00e10c0883b0220e8088360220cc0882b02208c0f8130475f005a5c01694010a7c0229c004d6f0135b808d6d0131bc04c6e01319c04c62e6917f99457012dbc03b6b00eda404b6700ed8c03b61042d7c03b5b042d5c03b5300ed2c10b470129bc04a6e0429b410a5f01697808a5b04295c08a5301694808a4b02a92810a4702a91804a370128d804a350125ac0496303656c0d95303652c0d93b00e4cc0d92b0364a4089230364840486b01218c0e85b03a14c0e84b03a0ec0383303a0ac1082a0420980882303604c05d6f0175b805d6d0171bc05c6701717c05c5d01715c07c55016dbc05b6d00edac05b67042d9403b63012d7c04b5d00ed6c03b59016d5c04b5500ed4c03b5100ed2c0ab470129bc05a6b0169a808a6901299c05a6601698c05a6101297c04a5d01696c05a5a00e96403a5801295c05a5601295403a5300e94408a4b01291c03a3f0228ec04a3700e8cc0596b01658c0595b026564059530165440a94b0424ec039330124ac089230161ac0586301616c0685901614c0585102a12c1083b00e0cc0482b02208c108130429d004a6401a0a011d6f04759f9646f00f1af5746700f18c03c5b04715c04b6f022dac04b67022d8c08b5b012d5c03b4f022d2c04b4700ed0c08a6704299808a6502296c07a5a02295c07a5602291f5c24602291408a3f0228f808a3d04a5ac1296304656c1294b00e50c0493b0224cc0892b0264a4089230224840f86b03e18c0f85b03e12c038430120ec088330220ac0882a01a0a4068280220980882301a0840f8130475f007e7801f1b008d6f0235b808d6d0431bc07c6d04319c07c65e5117f93457042dbc04b6d00edac03b69012d9c04b6500ed8c03b61042d7c10b5d00ed6c10b57042d5403b5300ed2c10b470129bc04a6d00e9ac03a6901299c04a6502298c03a6101297c08a5b02296404a5702294c08a5102292c04a4700e8fc08a3b0128dc03a330425ac0996904258c09961b7056e9e15306252c1093b00e4cc0492b02248c1086b01a1a41086301a1841085b04214c1084b0420ec038330120ac0882304204c05d6f01759c05c6f00f1ac05c6700f18c03c5b02b15c04b6f016dac05b6a012d9c05b66016d8c08b5b012d5c03b4f022d2c04b4700ed0c05a6f0169b805a6d01696c05a5a01695c07a5601691f5524601691405a3f0228f805a3d0165ac0596302a56c1294b00e50c0493b0224cc0592b0264a4059230164840586b01618c0a85b03e12c038430120ec088330160ac0582a01a0a406828016098058230160840f8130171b80ac6a02b19805c620229a80aa6600e93403a310265240994101a1240684102b1bc03c6b02b19c03c63012dbc08b6b022da804b6702ad9808b6300ed3c04b4700ed0c07a6f0169b807a6b01e9a807a6702a99807a6301698807a5501e91f9024601e91407a3f0228f807a3d02a5ac0a96304a52c039430124ec0893301e4ac0992901e48c0792102a1ac0a86303e12c038430120ec0883301e0ac0782a01a0a40682801e0980782301a0840f81301f5bc05d6e01f5ac0ad6a01f59c07d6601f58c05d6201f1780ab6f00edac0ab6700ed8c04b57012d5407b450129bc08a6b02a9a804a6702a99808a6300e96c03a5901e92403a3f0128dc03a3302a5ac0a96301e56c0795901e54c099510424ec039330124ac0892302a1ac0a86301e16c0685901e14c068510420ec038330120ac0882304204c18d6f06359c10c6f00f1ac10c6700f18c03c5b04315c04b6f022dac12b6a012d9c0db66022d8c08b5b012d5c03b4f00ed3804b4700ed0c03b4202692808a320265bc0596e0265ac0996a02659c1296602658c0596202656c0795a02655c0795601252c0494a00e4cc039320224b40b86b02e18c0b85b02e12c038430120ec0883302606c0681902604c068110475bc11d670431bc03c6b04319c03c6300f16c10c57012dbc08b6b022da804b67042d9808b63022d6c04b5700ed3c03b4e012d3404b47012d1403b4300ed0808a6f0429b808a6b0229a808a6704299808a6302298808a5b02296808a5704295804a4701291804a4500e8fc03a3e00e8f41296b04a58c1195b04252c039430124ec089330224ac0b92902248c0892103e1bc0686b03e19c0686301a16c0f85701212c0c84700e10c0883f0120ec0383303e07c0681303e17006850e2519b89456e04d7403b59e2cd5403b5101297408a5901295408a510229240b95902e5440685d01a1640685501a14406845e251bb8945ee20db403b69dfcd9403b61df4d1404a6d0229a404a650229840b96902e5840686d01a1a40686501a18403d6e00f5b78145de1915403b6a00eda78336600ed878335600ed5404a5d02296404a550229440b95902e5440685d01a1640685501214403d6e00f5b78446ddfd1978336e00edb78335e00ed6403b5200ed4403b4adf0d1804a6d0229a404a650229840b96902e5841386e01a1b40f86c0121a40686501a1880686101a18004a6c0229800b96003e1b006860 17 131071 7 127 11 2047 22 4194303
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x98c14c6025f090bc8789ab769db60ad9046058a7d0d361099834c809fcd0fd027b073d4098ac0c00a5e041ee08ea186f0c348609e10401c1c08098902c400e1007000007 0x3bf57c01f1d003e7801f1b004a7cef49c003d6f00f5b803d6df091bc07c6df0119c07c65ef917fbc45700edbc03b6d00edac03b6900ed9c03b6500ed8c03b6100ed7c03b5b00ed6403b5700ed4c03b5100ed2c03b470129bc04a6d0129ac04a6901299c04a6501298c04a6101297c04a5d01296c04a5701295404a5301292c04a4700e8fc03a3b00e8e803a3700e8d803a330365ac0996903658c0996103656c0d95303652c0393b00e4cc0492b0124a4049235584840c86b01a1a40c86301a1840c85b03214c0c84b00e0ec038330120ac0482303204c07d6f0175b807d6b02b5a807d6701f59807d6301758807c6e01f19803c5e00edbc03b6b00ed9c03b6300ed6c03b5900ed2403b450129bc04a6b01299c04a6301295c04a5501292404a4500e8ec03a3700e8cc0a96b02a58c0795b01e564079530265440794900e4ec039330124ac0492302a1ac0a86301e16c0685901e14c0685101e1240383b00e0cc0482b01208c0c81301f17c0ac5b01f15c0ac5300ed7c03b5b00ed5c03b5300ed2c03b4700ed0c04a5f01296c04a5701294c04a4f01292c04a4700e8fc03a3b00e8dc03a3303656c0a95301e52c0d94300e4ec039330124ac0492303216c0a85301e12c0c84300e0ec038330120ac0482303204c09a680165b009968056590059600565f00797801e5d009970ee15bfb756700f1bc03c6b00f19c03c6300f16c03c57012dbc04b6b012d9c04b63012d6c04b5700ed2c03b4700ed0c09a6a00e90804a3a0265bc0596e0265ac0996a02659c1596602658c0596202656c0795a02655c0795600e50c039420124ec0493a00e4b40b86b02e18c0b85b00e12c038430120ec048330260840981b01a0640981301a047cf56ff1159c03c6f00f1ac03c6700f18c03c5b00f15c03b6ff0cdb803b6b00eda803b67eecd9803b6300ed8803b5d00ed6c03b5a00ed5fba35600ed57b935400ed3c03b4e00ed3404a6f0129ac04a6701298c04a5b01295c03a4b00e92804a4900e91c03a4600e90c03a4100e8dc03a360128d40d96b03658c0d95b00e52c0394300e4efb613900e4cc039310124ac0492901248d551210321ac0c86303216c0384b00e10c0383b01a0e40383300e0c40482b01208c0c813012db008b600129b008a6801299005a6001a1838b0280235b005a5c01694008d6cec15dbb0566e951b403c69ed119403c61046deb9a376012db411b6a022da408b68eccd9804b65012d9008b61022d6403b4e012d3404b4500ed0805a7e0469eb942760169c805a6e0429b405a6c0469a808a690229a3b226604299410a6401698808a6101698004a4601291403a3e00e8f40d969036584189290464840686901a1841182a01a0a78a02804609806821e240a008b78012dd004a7c01e9e004a740229c3880280239f3b057eec15bbaf47d00f1e7a347500f1c7a1455012df408b79012dd408b71046dab9936600ed3804b4d012d1403b42eb89f810a7d0429f007a7a0229e407a7801e9d810a7501e9d011a720229c408a700169b811a6ae4c99805a6201291804a4500e8f803a3d0365e40d9710624a41192101a1e4068710460a806829e1c0a01182601a08410a7c01e9e007a740229c386028016df004b6c016d8004a6400f9f803e7de955b7ac56500f1e803c79ea11d803c71ea119803c65e74de810b76012db7ab36a022da408b68042d9804b65012d9008b6100ed3803b4d012d1403b420169f810a7d0169f39627a0429d810a750429d005a720129b804a6d0129b39626a0229a408a6804299804a6501299005a6202298405a6002a9680aa5600e91804a4500e8f803a3d0365a40d96191c524039410424a50c12101a1a406861042124038410420a806829e140a01082601a08407a6c0229a010a6401698007a58e100a004a7c0169b010a6401295014870e0c0a008b78012dd010b640129f00f87c0521c003e7e00f9f7a957de8d5d7a847e00f1f7a846e00f1a403c6200f18403c5ae7d15810b7e012df404b7c022de404b75e9cdc808b71022dc39c36a042d9803b4e00ed3404b4500ed0810a7e0129f404a7cd5c9e808a790229e004a760129d404a740169c808a710169c005a6e0429b410a6cd5c9a810a6604299410a640169880aa5a02a95803a4601291403a3e00e8f40d9790365c41092942c4841087e01a1e41487201a1c4148700420a806829e080a01082601a08408b68012d9004a6c0229a004a6401698381028012d7008b5002a95380028012df008b700129f007a780129d008a700365c006870dfc0a003d64e811d008b58012d5010a5403656006858df80a003d700429f007a74df40a3a05600129f00aa6c04299007a440521c37c028 17 131071 7 127 11 2047 22 4194303
def cc_33_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xd635bfadbf80bb88bb80b709b700b504b402ab1295ab7b35798379016f1457af570154855303530053004b104885488048013f1225b303c40301030000850001 0xac6f0171b810c6b0471a810c670431980ac630171880ab6f00edac10b6700ed8c04b47012d1804b450129bc04a6b0469a804a6701299804a6301296403a4b00e92403a3f0128f404a370128d403a330365ac0a96303652c0994903650c099410364ec039330124ac0492303a1ac0a86303a12c1084a01a124068480421180e84301a1040e83b00e0cc0482b01208c0d8130135bc04d6e01359c04d6301758804c5e02adbc0ab6b02ad9c0ab63012d7c11b5d012d6c04b57012d5404b5301299c04a6601299404a5f01297811a5d0428fc08a3b0468dc08a3302a5ac0a96301256c0495901254c119510364ec0d9330364ac0892302a1ac0a86301216c0485303a0ec0e83303a0ac0882303604c09a70f705f009978f5c5d00997000e533d614402e1c009d6e0275b7da36d00eda7d736500ed8404a6d01a1a40686101f1b004a6c01258006860016d800b8600171bbd846af5d19805c62042dabd6366026d3809b4d0469a804a6601293804a4d0124a80684901a1040b83902e0c40981102b1bc10c6bf6d19c0ac63012dbc04b6b046da804b67012d9804b63012d3c04b4b012d1c04b430128e80996f0165b80996b0265a809967f64598099630165880994f00e5380994b02652809947f545180994300e5080492d02e1ac0a86302e12c0b8430120ec048330260840981b01a0640981301a04404d6f0135b804d6bf915a804d6701359804d63f8958804c5e02adbc10b6bf7cd9c0ab63012d7fde35d012d6c03b59012d5c04b55012d4c03b510129bc04a6bf749a804a6701299804a6301292404a3f0128ec04a370128cc0d96b02a58c0495b01256404953f505440d93b0364cc0492b01248c0e86b02a18c0485b0121640485301a1440e83b03a0cc0482b01208c0d81300f5b007c64f39153c726000f5abce466f4515803b5d00ed6403b5500ed4404a5d01296404a5501294404a4900e8e803a36026564099510124a55a12101a16406851f355dbcd56600f1b403c6900f19403c61016df803b7aef8dd803b72016db803b6d016db003b6a00eda403b68f48d9803b65f40d9003b6200ed8403b6000ed5407b5400ed3803b4d0129b404a6901299404a6101296403a4a01292403a4600e90403a360128d40d969036587b813900e4c4049295644840686901a1840683900e0c7c7260f28df007b74016d73ce354f189c003e7cf291f005c6c00f5a7cb46ef2917803b6d00eda403b6500ed8403b450129b404a6901299404a610265a40996101a1a406861f195f003b7801edd007b540129f3c7354f195b803c5500edabbd36600ed5407b5400ed3803b4d00e92803a4600e8d808a350264a40892101a0e4038310220a808826f355fbcd56e00f1f403c7900f1d403c7100f157cc37e00edf7c937c00ede803b7900ede007b7600edd407b7400edc803b7100edc005b6e00edabbc36600ed8803b5501ed5003b4e00ed3404a7e0129f404a7c0129e404a75f209c804a71f149c003a4a01292403a4600e90403a360128d40d9790365c7b713900e4c40492955c4840687901a1c40683900e0c403d6f00f5b803d6d0171bc05c6701717c05c5d01715c07c5500edbc03b6b00eda403b6700ed8c03b6100ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed2c03b470129bc04a6d0129ac04a6701299404a6301297c04a5d01296c04a5901295c04a5501294c04a5101292c04a4700e8fc03a3b00e8dc03a330165ac0596301656c0995901654c0595102a52c0393b00e4cc0492b01248c0586b01618c0585b01a164058530161440a84b00e0ec038330120ac0482303204c07c74f055f007c6c0129f3bd2700365c003c54 16 65535 7 127 11 2047 22 4194303
def cc_33_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2f2add4a69d99b48cf387d47af470e866e8660362106086608060415cce5cc05ac85889554d54c254814871470545473a6c2cb720ef1b950e360c860bc3002f 0x5d6f00badc0175b402db7805b6b00b6ce016d8c02daf805b5d00b6b600ed6402dabbff35500b6a600ed4402d35805a6a0114d201299c02d33005a6300b4c201295c02d2b004a5500947e0228ec0251b808a3300b2d601658c02cad80995900b2a60165452589da1313300925602248c02c3580586300b0b601a16402c2980585102707604e0cc0241580882302702600f1b80563500ac660078c402ada8055b3007b4e00f69a00e93404524803a450114820228e40451880994901328201a1240342080f83901f06202ad7c055ad80ab570156a601297c0252b808a5300947e0228ec0251b808a330132b602655c04ca980993f0132760264dc04c9980892f00925602248c0542d80a85301707602e0cc0241580882301303602604c03eb700ac6f0158d602b19c05631807c550096de012d9c045b1804b4f011696012d1c045a1807a670154cc01e99403d2a807a4f00749c01e92c03d25007a477fa48c01e90c01d21007a3f01147c01e8f4054b580a96302529604a50c0249d80893300f25601e4a804c94bfc12800f24c01e48c03c9080a86b0150c603e12c07c2180483b01106601e0ac0341480782300d04203e04c03eb7807d6e00fada02b1b80263600ac5e0156de02adb4055b5803b690156cefc0d94055b1803b610156be02ad6c055ab80ab5301568a0129bc02536804a5f0114b602296404529808a5100947e0228ec0251b808a330152d60265a4054b18099610152b602a54d2509da1213300925602248c054358068690150c601a1840542d80a85302f07605e0cc0241580882302f0260171b801e35003c6600b8c4016db802db1005b4e00b69a0169a802d33003a4d01149200e91404520808a3901146202652404ca080684900d0820171bc02e35805c6700b8c6012dbc02db5805b6a0096ce016d98025a7808b4b00968e022d0c02d37805a6e00b4da01695402d27803a4e00b49601692802d23bf924600b48600e90802d1f808a3e00b47a0165ac02cb181294b0252860124ec0449980592b01325201648c02c9080586b00b0c603e12c07c2180483b0110660160ac02c1500682900d05001609802c1180582101f02601f9f801eb2807d640158fc00f1e80563b003c720078ca01319001e2f003c5d0116f402add8025b2808b590076a2012d140553f007a7a0154ec01e9c802532803a5a00f4b201e96001d2b003a520074a200e94001d23007a4572048803652401ca081292900f24201a12401c2080c82900f04201f9f8056bf00ad7a015aec02b5c8026b2804d6400f8ca01f19003e2f007c5d0116f402add8025b2803b5d011692022d040553f007a7a0154ec01e9c802532803a5e0074ba00e97001d27007a4a00f49201e92001d21007a4100f48003656406ca881292900f24201a1640342880f82900f04202b5f1f92ba005b5c0158dafbd194055b33f236500769c01ed2803da3003b4200747a0228e401d1a808a310132720264c40341c806831009af80171f1f923400ac600156f80521c0056363f256e015ada02b1b80263600ab6e0156da0129b404cb480996102f0dc01a1a5f883100686100d0c001f5f002e3e007c780158e80171c1f7a34005c600290e00171b802e31007b4e00f69a01299802532808a4d013292026504026b7008d6d0098dc012db8025b1005b5e00b6a40129b802531007a3e00f47a0264e404c98809a5002528802696005637805c6e7ea8d6fd11a9f9a33bf04660158c6017188055b7803b6b7dc6ce00ed8c03da7807b4e00f69a0129bc04535bed26a0094cefb099804531803a4f00749a00e8fc0451d808a390074660228c5700b580a9637d6296026525f50a180994149227600e4cc024958089230290d602a18c0a42580684902908601a1040841d80383300905602208c0a409809a48007298026520094a200394000faf80269c0094be0099780252e80265c005c3800ac6f7d08d6f9d19c05631804b6f0116d604ada8025b380db660116c6012d3c045a5804b4701168602698804d25008a320132de0165b804cb580996a0132ce04a59804cb180596201329e00e53804ca580994a01328e04a51804ca180394200f25a02e1ac0543180b84b0170860120ec0441980981b00d03202604c03408c0e56e0158df0311ae0223380ac638068aa012dbc045b5c0236a0096cf004d98045b1804b5500969e022d2c025a3808b430154deff89b803d35bfb26a0154cefe899803d31bf82620094aafdc93c01d27007a4b71e494fd891df4923007a43007484b745ac054b1a4814b41e2860124ec0449981292b7cc25201e48c8c89081786b0150c61fc12c3602180483b01106603e0ac0341480782300d04208c04c02633804c660098ca02adbc055b580ab670156c602ad3c08da680ab4b00769202ad1c055a280ab430076820129bc02536804a670094ca01298c02525804a4900947e0128ec0251b804a330152d602a58c054a580994901528602650406c9d80d93300925601248c0543580a86301509601a1240542180684101d07603a0cc0241580482301b0260131b801e35003c660098c4016db802db1005b4e00b69a0169a802533004a5900949a01292402522804a410094720128c404ca480994100d09201a10402637804c6e0098da016dbc02db5805b6700b6c6016d3c02da6805b4b007692016d1df19a2805b430076820129bc02536804a6b00b4d401299c02533004a650094b201292c02d25004a4900947e0128ec0251b804a3300b2d601658c02ca580994900b28601650406c9d80d93300925601248c02c3580586300b0960161280342480684800b08c01610c02c2080e83b01d0660120ac0241180d8130098e8043190055a201087c0290e001a1200263e01087c0290e000f9f801f3e804d7e009afa0135f1f0abd004d79023af00135d8026ba804d747c0ae40135c408eb8004d6e015ad401359802eb1004c5e0156fc02adf4055b7003b690156c400ed84085ae803b590096aa00ed440253e804a790094ea0129c405535004a660094920365e406cb88049597b62a20421f80343c81487200d0e203a1c00242c806851 16 65535 6 63 11 2047 23 8388607
def cc_33_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1626e64b3b719c82cd81e06cee8375440a3cccd09e50311c1880dab8505c200da0e5ba32be3d2e6295044688224211200880242831ec50c2683c4a11d882ec017000017 0x5d6f015ace0171bc08635c1f46700b8c602b16c0562b804b6f0096dc012db4025b3804b650096c6016d88025ad808b5a0096ae012d58025a7804b4b011694012d1c025a3004b430094ce01299802532808a5b00f4b402295c03d2b008a4f00749c02292c04525008a476b848c02290c01d21004a3f00947c0168f406cb58059630152b603652c06ca180493b0092720124cc0449880892b01325202248c0449080e86b00b0c602a16c0742580e8430090760120cc0441580682901104601a08406c09804c6e0098c402b1680562b005b6e00b6c402ad68055ab005b4e00b69a01299802532804a4d00948a0228f40451a80d94901b2820175bc02eb3805c6f00b8d601719c02e3180ac5b0158ae012d9c025b3004b650116b6022d5c045a7808b4b01168e022d0c02537804a6e0094da01696c02d2d005a570154ac01693c02d25805a4a00b48f07491802d21804a3700946c0165ac02cb180a95b02529604a50c0449d80893300b25604a4a402c9180592100b0d601618c0542d80f84b01f0860220ec0441980582b00b05401609a0981200582301f02602692004ca4009a700132e002e1c002eb780ad6700b8df06d1ae0d233805c630158b602b15c025b7808b6b0256d4012d9c06db3008b5b0096ae012d3c045a5804b4701168601698804d2d009a4a01146401258c024b100995b00f2b402655c03cab00994f00729c02652c04ca500994702528c02650c01ca10089330112640164b405c358058630150b602e12c05c2180483b01106602606c0340c80981300d0220131b801e35005c660098c402b1680562b005b6e00b6c402ad68055ab005b4e00b69a0169a802d33003a4d01149201291404520808a3901146202e52405ca080f84d00d09200e10407c1e80f83500bade01759c02e37805c6b00b8ce01718c0562d80ac570096de012db402db5805b6a0096ce016d98025b2808b5b0096ae012d3c045a5804b470116860129bc02537004a6d00b4b601696802d2b80aa5600b49e03293802d25805a4a00b48f06091802d21805a4200b47e0228f802d1e80596b00b2c602a56c094a58129430092760224cc02c9580b92900b24601648402c3780586b0090c601a16c0542b80f84f00d09603e11c0342180883f00907601a0cc07c0f806813007adc00f5b40563680ac6500b6dc016db402daf003b5900b6a400ed44055a500ab460094da0229a402532808a610172d202e58409c3700686d01f0d801a1a40343100686100d0c001717c0562b805b5f0196b7058d5c02da980ab4b01568e01297c0452d804a5700b4a602292c02523804a3f0114760128dc0451980b95b00b2a602a52c05c9d80b93300925602248c02c2f80685b0090a601a12c0342380683f00d07601a0dc0341980682f00905601a08c0340f8068130098dc00f1a802e33004c620158b402b15802db7005b620156b402ad5802da7005b4d0094da0169a802d33004a6500749a02292402522808a410114720228c406c2480d84100b8be01715c02daf805b5b00b6ae016d4c055a580ab470094ae0129580252a808a4b01148e0228fc0451d808a3701146601616c02c2980a84b0250760420cc0441580882300bade01759c02e37805c6b00b8ce01718c0562d80ac570096de012db402db5805b6a0096ce016d98025b2808b5b0096ae012d3c045a5804b470116860125bc024b700496d00b2b601656802cab80a95600b29e04253802ca580594a00b28f05051802ca180594200b27e0224f802c9ec1313c00b25a01a4b002c358058630150b604a12c0842180483b01106601606c0940c80581300b0220175bc056b3805c6f8608d70ad19c02e3180ac5b0158ae012dbc025b6808b6b8386d4012d9e139b3004b650116b6012d5c025a7808b4b00968e022d0c02537804a6e0094da01696dfc12d00aa5784c4ad09493c01d27005a4b72249509091e10123005a430074840228fe0f11f41c23d5c42d601658c054ada4e14b42e2860124ec0449981292b83225201648c8d89081386b00b0c602a16c4002586e0430090760220cc07c15c1702a00d0530540a20901300582300d04209404c02e37005c6200b8bc017174055b500ab660096ba012d5403d3500aa6600f4ba01e9540b42f41005200b8de02b1ac05633805c6300b8be01f17403e2d807c5781e8aa01714c025b7808b6b0156d4012d9c055b3005b630096be012d7403dad807b5a0096ae01ed58025aa805b5300969e022d2c025a3808b4300b4de01e9b403d35807a6a00f4ce02a99803d32805a630094be01297403d2d807a5a00f4ae01e9580252a804a5400b4a601e93c03d25807a4700f48602a5ac02cb180795b00b2a693452d0a8a180493b01126601e4ac03c9180a86b00b0c601e16c02c2981684b02d0860120ec0441980782b00f04605a04c02db700ab6a0156cc016d8801da7003b4a00768c00ed080553500aa6600747a0264e404c9880683900d06202b9f8056bf003d7d007aea00f5c801eb280ad640158ec00f1d401e32807c640078bc00f174055bd00ab760096ca00ed34045a4804b450076820169f80553d00aa7600b4e401299401d2f003a5a0074ac00e94801d27003a4d00749800e92803d24807a4800748c02a91606922003a4200748200e90006ca48039417d025202a4840342480384100d05201a08403f3e00ab4402f0f90201c001eb6805d69007aca01758402db6803b6900b6ca00ed84055a2804a650154b402a95804cb480996100d0d201a18403f3e3ef57c0098f802b1b0055be00687002f0d901c1800263600f86c015af802b1520413e00aa7880e4e802a9c0056b700ac550156d402ad98025aa805a6e0154d402a99802d31004a5500749c02a9280a523003a4201725202a4840341680682900d04a01a08401f3f003e7d015afc01f5f0056b700ac7e0158fa02b1b801e3480ac620078c202b1540562a004b7d0116f2012dd4045b880ab6a0156cc012d560593f00aa7d8144f802a9e803d3c807a788124ec02a9d5f813a00aa7200f4e201e9c002d3700aa6a0154cc0169880252a803a4e015494fb891801d2100d97901b2e2f9c4a40549081787e00d0f30181c803438c0507000d05201a08403eb7807d6e00fad601f59c03eb180ad620158de00f1ac0563500ac670158cc00f18c025b7808b6b0156d4012d9c055b3008b630096be01ed78025ae807b5b0096ae012d5403da9807b5200769e022d2c025a3803b4300f4de01e9ac03d35007a670154cc01e98c03d2f803a5e0094ba00e97003d2d804a570094aa00e94c01d29003a4f00749c01e93403d25807a4700f48a00e90c01d2100a96b0152c601e56c03ca9a4c14b0072860124ec0449980792b00f24602a1ac0543180785b00f0a604212c01c2180483b01106601e0ac03c11814813015adc02b1bc0563580ac670158c602b154045b7805b6e0116da022d9c045b2807b6300b6c4012d54045a7807b4b011694022d1df69a3007b430094ce01299802532808a5501149e02292c04523808a4300f47e0168f4054b580a96302529604a50c0449d81293900f2660224c4044958089230150d602a18c07c2580f84301107601e0cc0441580882301f0260135bc026b7008d6d0098dc02b178025b7804b6b0096ce012d8c055af80ab5b0156ae02ad4c055a2804a6f0094dc02a9b40552f805a5e00f4b601e94c02d29004a4501547e01e8ec0551d00aa377d846c01e8cc024b58049630152b602a54c06c9d80d9330152560364a403c9180a9210090d601218c0542d80a85301d07603a0cc0541580782301b02600f5b402eb4803d6500bac2016db802db6805b5e00b6a40129b404534804a650114c201696802d2b004a3d00946a0265a404cb081386e00d0d300018803430806860 17 131071 7 127 11 2047 23 8388607
def cc_33_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9a45927690734702a2825100a801140009e43cf20265291a317b63baa61a958d4806981b44118b2eae2f57002b6053a427fbb3359136c868662a1414810a20409900009 0x1f3f003e7d007cf8d5d9e80273c808e78009cec0139d40273a003e72009ce200f9c001ebf003d7d009add07d5b40563e80ac750098dc02b1b622a36004c650098c511117621a2a805b7e00b6fa012db8085b6c4236c0076d2012d94025b1003b610076c0016d7801dac805b520076a202ad28055a3004a7e0094fa0129f00253c804a758804e40129c61f938004a6e0094da0129780252c805a520094a202a92802523010a3a00946c0365e406cb88049698702c20124a4af09081087e00d0f20521c80343880e8700090d201a184056b3005c6e0118d402319802e31003c590156d402ad9801dac803b490094dc02a9880252c80aa5800949a01e92802524804a4600948a01291002520810a3a00946c02652404ca08049292ba24201a12403420804e7e015cfa0135f803ebe807d7c009af40135e4026bc004d76009aea0135d0026b900ad7187aae00175b8056b500ad6600bac40131f803e3e00ac660078bc042df401dbc804b750076e202ada8055b3003b490094fc0129f402537004a690154c40129840252e807a5a0094b202a9600252b004a550094a80129440252480aa480214740128d8024bcc361710152b20365440249495c1210090f201a1c40342c8068510134d00265a00c4be00797800f2e80265c004d340099680096f804adc004d3801597c0112f03245d004cb800b8700134c10dc5b003cb40079640132c000e5321a8a20d346a00f8b401f158085ad43535601369c026d3402527004a4d0132d4012508024a00039320092540421380342480b84200d08201a10004c08c3b56f874acf0e51bc08635c384670218c604316e1b22b804b6f0096d6012d8c025ad804b5700969e012d2c025a3804b430134d40269080251d00996b0112d402656c03cad00995700f2ac02653c01ca700994b01329402651e1a0a30099430072840124ec0249d00492d0170d602e18c05c2d80b84b0170860120ec0241980982101303601a06404c09806811009ade0135ba0f2b6804c6f0098dd1591b62a236004c670098ca01318a2922fc4d4570096df120db4025b5803b690096ce012d94025b1803b6188c6be042d6e1f1ab810b530216970f0d1c02537804a6e0094da01297c0252f004a5b0094b201294e13929004a5100949700492802523804a4600947e0128edcc11d004a3700946c0128cc024b58049690092c70cc58406cad80d95301b2960364ec06c9980492b00925201248cad89080486b0090d201218c0343080e85b01d0a603a12c0741d80e83300905601208c06c09805c6e0078c400f1680562b004b6e0076d400ed9801db1007b5a00f6ac00ed3801da5003b460076840169a802d33003a3d01147200e8d401d1880993901326201a0e403418805d7e007afa00f5d401eb9003d6a015acc0171d801e3a803c6a0158cc00f17801e2e804b7d00b6f4016dd8025ba803b4d011692012d1401da0804a7e0094fa0169a805533003a5e0074b400e95801d29003a4600b48b0c49100851f005a3d01b29200e5060d89480592100d09200e10402c1500682901905001609802c10810a7c00d0510bc0900252e805a5a00b4ac012954025b6805b6a00b6cc012d9402537004a6d00b4b402a95801d27005a4a02948c00e9080751f005a3d01725201648402c1500682900d05001609803412c2d02400b04200f9f801f3e80ad7d015aea0171f802e3e805c6e0078d201718801e3080ac5a0158ac012df4045bc804b750116e2012db402db5005b660096ca0429f802d3e810a7c0094dc0129b402d2d00aa5600749c016929ab123003a4283e47c0168f406cbc80d97183425201648409c3f00687985c0e401a1c61603800582a00d0530580a002c1300582101d0c001317c0262d804c570098a602ad7c055ab805b4f00b68f0a897c0852dc292570214a601693c02d25805a4700b48602a8ec0551b80d95b01b2a601652c02ca180a93b01b25603648c0742d80e85300b09601610c0541d80e82b01d04603604c026b7804d6e00bada0131bc02637004c670098c401717c02e2b804b6f0096d6012d9c025b1805b5f00b6b6016d5c02da980ab4b01568e0129bc02537005a6d8504d801297c0252f004a5d00b49601692802d2380aa4600b47e0168ec02d1d005a3784646c0168cc024b580496300b2b601654c054a580d93b01b2660164ac06c9480592300b2420121ac0243180585b00b0a602a12c0741d80e83300b0560160a802c1300582301b0260135bc026b7005c6e00b8bc016dbc055b580ab6700b6c601ed7c08dae807b5b0076b201ed5c03daa807b530076a201ed1402537808a6b0154d401299c05533007a5b00f4b201e9240251f808a3b00946e0228cc054b580596300f2b601e56403ca98099510312760624cc024958089230150d601618c03c2d80685900f0a601a1440b41d81683300905602208c0b409805d7e007ae400f5a8056b3004c7e0078f40171d801e39003c6a0158cc00f17801e2e804b7d00b6f4016dd8025ba808b590076a200ed34045a4804b450076820129f80253e805a6a0154cc00e96802d2c805a580074ac00e94801d28803a5000748c016915aa922008a3e00b47a03652401ca081292900b24201a12401c2080582a0190520320a002c1301082400b0420135f801ebd005d76009ae402b5a8056b3005c7e00b8e402b1a805633005c5e00b8ba012df402dbd005b760096ea00ed74045ac804b550116a2022d24045a0804a7e0094fa0169a805533003a5e0074ba00e97001d27005a4a00b49201692001d21005a4100b4800228f802d1ec1d23c01b2b20365440949480592100d0b201a14402c1500f82983005001609a0a012005821009adc0175b402637004c620096dc012d88025af004b5200f69401ed1802537004a6200b4bc0169480552500aa4600b47c0168f404c9c8099310134a004a51004d2c005d6f015ace0131bc02637003c6b0078d4d5919c01e33005c630098c402b16c03e2d00ac5700f8ac016dbc02db7003b6b6ac6ce00ed8c02db1003b5b0156b402ad5c055ab005b4f00b69c016d3402537808a6b83a4d401299e11933005a630114b601295c01d27803a4d01149602292402523803a4501148602290401d1f808a3b0114720128dc01d19808a315ca2d601658c054adc2214b01329308450c04ca0a4f13b0072660124ac0449181386b00b0c602a16c0a42580684902908601a1040841d80383300905602208c0a409804b7c0116e000e9f00253c004a740074e000e931a792200e870 17 131071 7 127 11 2047 23 8388607
def cc_33_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f414f016701138009a83474c1f688f3106c5ab3659744eb48b4ed72720935089a0148499e8b4f30276863b401d014a090409f12db0646430041702064a83004120c0012 0x269a004cb4009a48007298026520094a20039400096f8022dc004d3c01297c0092f00425d004cb800b8708b68c8022d20025a2009a4801329002e1200c6b7818d678bc8df1751ae2e233c5a4630318b606315c025b7804b670116c6022d6c025ab804b4f011696012d1c045a1809a6a0134940228c8024b580496a0132b601e56804cab80795601329e00e53804ca580994a01328e04a51804ca18039420112660164c80449680b86b0170c602e16c05c2580b8430090760220cc04c0d80681901302601a0464cab7c9756792c8df2551ae47233c8946390e8b721515c025b7c7e36e0096da012d9c025b2808b638386c4022d6e011ad004b577ba6ac012d3c045a5b9b34a00968ecb4d18045a1804a670094cc0129940452dbfb25a0234af1f495a3d127803a4e011496e5492a39923c6024601148600e9080451fc5f23e83847ab985ad4f8b181895b4a029686450c0249d9e31390112665944c409495c591290112465104845303589e0630390b620412c3802180483b01106603e0ac0341480882300d04209c04c056b5007c660098bc01317003daf007b5d007692012974025248099590132a20421780342c81485200d0a201a14003eb5807d6a00f8dc01f1980262b00ab6f0156d602ad9c055b1807b5f00f6ba01ed6c01dac807b578ae6aa01ed4c01da8807b4900f68a0129bc02535804a630094be01297402524804a4500947e0128ec0251b804a330152d602a58c03cad80995900f2a601e54403ca480d93b01b2660124ac0249180a86b0150c601e16c0342c80785300d0a201e1240741d80e83300905601208c06c0980ad6a015acc01f1a805633003c5e0078ba01ed7803dae807b4e00769201ed0801da0804a5d0094aa01290406cac80d9510210bc01a1640a42900685101d0a001f16c0562b807c530156be042d6e229ab80ab5300f69e042d2e2a9a3807b430094be01296c0252b804a5300949e01291c02521804a3f0094760128dc0251980d95b0152a603652c03ca180d93b01b2660124ac0249180e85b0150a603a12c03c2180e83b01d0660120ac0241180d813023af800f5e0026ba011d7000f8f9130df001db8004a5c0114a002a92003428004e7e00bcfa0135f802ebe811d7c0098fc01f1f002e33005c568966fa00ede4025ba803b7100b6db110d9402dae803b598a66aa00ed440253f004a7d0094dc0129a402d31004a610094bc0129740252e004a5900b4a401294402d28004a49015490e688e80251b0049798762e203656402ca88049292c82420121e40343880685900b0a200e8d004c9c45167800f8d80129f00453800ab60009adc0235b402637007c6c00b8bc00eda401db080ab450094dc0229b40252f008a3a89e46c0264a40449080486900d0c20220a804413007e7a009cf201f9e0026b700ad6d00b8fc0131b803e36005c5e8a06fa00ede4055ba803b718926da00eda4025b2803b610156bb10cd54055a2804a7e0094fa0129f00253c80aa720094e31389c002537004a6d0094bc01296402d29004a517324740128d8054bc80d9710092d30e85840249496212100d0f201a1c40243480686100d0800475b001eb4010d6400bac000ed62261aa010d7c00faf001f5d2252b8007c5c007ade00f5b8086b5808d6a021ace043598086b1803d628968df12519c0862f807c5d0218ae01f154085b7803b6b0216d4042d9e211b3003b630096ae012d58025aa803b4b02168e0129bc02535804a670094c601297c0252e803a5b0074b201295c0252a804a530074a201292c02523803a3f00947a0128ec0251b804a350074660365ac06cb180d95b0132b203654c04ca880d94b01b2760364e401c9980d93100925601248c0743580e86301d0b601a1640742980685101d09603a0ec0741c80383301d0620120ac0241180d81300b8d401719801db7004b6a0096cc00ed8803dad007b5600769c022d28025a3003b420094dc0169880552d004a5602149401291801d1e805a3a0094720128d801d1a803a340094620264e404c988049292c224201a0e403418804e7e00bcfa0135f802ebec4757c007adc00f5b40263f00ac7d0158f80131d402639005c6d0158ca0171740562a810b7d0076f2012dd401db8805b6a0076d2016d9801db0805b560216aa0129f80253e804a6e0094d201698802530804a5e0094ba0129700252c804a5500b4a401294402d2800aa4a00948c0428e80251b0049798722e203656402ca88049292c02420121e40343880685900b0a200f5b801eb680ac6d00f8d202b19403e30805b6e00b6da016d7801dac805b520076a201ed3803da1004a6d0094d20129940253080d96901b2c20421b80343481486200d0c203a18001f3800aa48007ac002ad1001eb7003d6d0098ca00f18801e2f003c5d0218aa00f14803da6807b450094dc0129b402532c4126201b2d2036584084370068690290c401a18407430014860011cf00139d2209b6004a7c01f0f80521c0026b7008d6d0098dc013188085b6804b650094dc0229b40252f004a5200f49401e91802d1d004a360092d204a58404c94808921 17 131071 7 127 11 2047 23 8388607
def cc_33_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6b7af2fac859f1b823a80047e047e007e007e007c0460b75f035f005b875b015885580157025700520a4d0a4d004d004d004d00451044024302428120c40041 0x9ade0175b8026b6805c6f00b8ce01317c0262e804c570158aa016dbc02db5805b6700b6c6012d7c025ae804b5b0096af210d54025a980ab4b01568e01299c02533004a650094ae01295a4112ac2825401149602a91c0851f808a3b8e846e0228cc02cb58059630092b71fc564024a98049510152960364ec06c9980d92b0112460161ac02c3180485b0090a602a12c0741d80e83301d05602208c06c09804d67009acc01f19803e2f00ab6f0156d602ad9c055b1807b5f0236ba01ed6c01dac807b5700f6aa01ed4c01da8804a6f0094ce02298c03d2d805a5900f4920128fc0451d804a3701146602a5ac054b180795b00f2b201e54c04ca881893b0312660124ac0449180a86b0150c601e16c0342c80785300d0a205a0ec0b41980482b01104605a04c0562a008b700074f000e9c1a7922003c6a0158cc02adb8025b6804b650116c401ed6803dab003b4a00768c0129980253280aa5e00f4b401e95801d27003a4a00748c00e9080451f008a3d0212720224c40949480892101905202208401ebd47c57600b8fc00f1e80263b003c720078da00f1a805633003c658f68c800f17801e2e810b7e0096fa012dd4045b9008b6a0216cc00ed68045ac808b580076ac00ed4401da6803b4a011692022d2001da3004b4500968800ed040253b004a750114d404699801d2d008a590114b000e95801d29003a510074a000e91804522b5c24401147c0228f406ca48039410212720224c40949480892100d09200e1040641480882101169000e97004524003a400116e00229e001d38003a4c0098d91dd1923b1b247526400bafc0135e8026bb003d72015ad402b59a3ca3d4784760118bc0231763a1bf004b7d0096ea022dc8045b5011b660076ba022d6802dac805b5865c6ac012d54025aa008b51011694022d24045a432e3460116820129d80253a808a6a0234cc00e97801d2e803a5c00749c02292804524808a4800748402290404520008a3e01147a03656406ca881293901126204a4a40449080685900d0a203e0a404410804c5c0132a001a14002e36010c688e48c800f18003e2c003b688e26c800ed500863e007c780098e91bd1c003e2a007d6400f8b0046db001e37003c6200f8b401f159a79b3003b658d669c00ed340451c803a310078f800f1e00263a003c680078c000eda001db0004a7c0114e00521c001eb7003d6d0076dc022da401daf3533590076a400ed4403da5007b468d04dc0229a633931008a618cc0dd19418803e34007c580134a004a51004d2c47056f8dcaced751bc01e3736446b0098d401319c02633003c630078c51b516c03e2d46c45700f8acd74dbc01db5c6a36a8d26cf190d9801db1803b5b8c66ae022d3c045a7008b4d0094de0229ac02533808a630114b601295c01d27803a4d01149601692402523803a4501148602290401d1f808a3b0114720128dc01d19808a315ce2d6a8858c0c4adc6214b01329318450c04ca0a5113b0072660124ac0449181486b0290c605216c0a42580684902908601a1040841d80383300905602208c0a409805d6f00bace0171bc02e35805c6700b8c602b16c0562b804b6f0096da012dac02db5004b670096cc012d94025ad804b5700969e012d2c025a3804b430094de0129b802536805a5b00b4b401695c03d2b005a4f00749c01692c02d25005a476aa48c01690c01d21004a3f00947c0168f402cb58059630152b603652c06ca180493b0092660164ac04c9480592300b2420161ac02c3180a85b01d09603a10c0241d80483300b0560160a80341480682800b04c01608c02c1080d813 16 65535 7 127 11 2047 23 8388607
def cc_33_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb25f59202be175f00aa4acfab27a0727ab8798bbd01d80ce9067244b9201c110d29c58a1a8e6d420a9499438d9a8e8c51e48b41d4e078e42828138103cc01e000e02000e 0x135be2fab7004d6d00b8de02b19c0262f804c5d0098af29915402db7810b6b9486ce016d8c025af804b5d0096b600ed64025abca33550096a600ed44055a580ab470094d71f89a802534804a670094cc01298c02530804a570094ac01295402525804a4700947e0128ec0251b804a3301b2d601658c024adc9f1590092a6012544054a580d93b01b2660124ac0249180e86b00b0c601216c0342c8048530090a202a12c0741d80e83300905601208c06c09804b6c0116c002ad624e936008a688e44c800e98003d2c003a4c8e248801a18002e3300ac5e0098b926cd7401dacc723550076a20169b802d31005a5e0094ba02292405524011a3a67046c02656404ca881892902324201a16403428805d7600bacc0171b401e34c9c4650078c2016df8025be804b7500b6e4016db8025b6804b6c0096ca016d8802db0805b600116b202ad6008da53373460094ec0129d402d33011a659344c802296403d2c003a4e0234951c091801d21005a3e00b47a0365a402cb08189390232620624a408c9080686900b0c201a0a403410804b7c0116e00429d002ebf005d6e9308fa00f1e40563a803c710158aa02adf8025be804b7c0096ea02adc8045b8808b7000b6dc012db4025b2805b62023694cd4d180253b004a750094e80129980253280aa5500f4a800e93808d2546e2460074840168f802d1e80a97901b2e20624e408c9881892902324201a1e40343880682900d04200f9f801f3e805d6d015aca0171e801e3c805c760078e201719a0fa32805b7e0096fa012dd402db9005b6e0096da012db0045b4804b6500b6c4016d8402db000ab5a0156ace74d299a1a3004a760094ea01699808532810a640154b402a95801d2739624a6ba48c00e90802d1f005a3d01b2d2016584f289c96d1318bc2525344840343480586100d05201a08402ebf003d7d007aea00f5c801eb500ad6683e8ec00f1d401e3500ac660078bc00f17402dbf004b7d0096ea016dc8055b500ab660076b400ed5801da6803b4a011692022d2001da3004b4500968800ed040253b004a750154d402a99801d2f003a5d0074b800e96801d2b4792558d44a800e94801d27003a4d00749800e92804524808a4800748c01291402522003a4200748200e90002d1f005a3d01b29200e5040849c96b1318ba2525304840342480384100d05201a0840473e004a780094e91a08d00843e00e8700116f0012dd2339a2004a7c01f0f92441c00373e010a7c01f4e000e5f007cbc0049740072e000e4f23309a00eb7c9226e000e9f00a53c004a740074e000e93232922005b6e0096da012d9402db100ab5a0156ac052d28075a3004a660094ca02a9680552b003a4e02949405291801d21005a3e00b47a02e4e405c9880b92901724201a0f40341a80682d00d05201a09401c10803e7e007cfa02b5f4056ba805c7e00b8fa0171b801e34805c620078c202b1680562b49437e0096fa012df0045bc804b759266e4022dc4045b8005b6e0096da012d9402db100ab5a0156ace70d29999a3003a7e0094fa00e9f1ab93d008a790114f00129d80253a804a740074e400e9c401d38004a660094ca02a9680552b003a4e8f849a00e931ab9254692468f048b19091001d21005a3e00b47a0365e406cb89e41392d22631704a4a5890c9207e00d0f32401c803438c8f07000d05201a08401e35005c6600b6dc012db4025b2805b6200f6b401ed5801da5003b460094cc0129940552f007a5a00f4ac00e93801d25003a460074840168f802d1e8109392d026316c4a4a509080682900d0420131d002da4003b440074980168f002db7004b6d0096ca016d88055ad00ab5600769400ed1802533004a650154b402a95801d27003a4a00748c00e90802d1f005a3d0132720264c404c9480d92501324201a0a403410805b6e0096da012d9402db100ab5a0156ac00ed2801da3004a660094ca02a9680552b003a4e00749400e91801d21005a3e00b47a02e4e405c9880b92901724201a0f40341a80682900d04a01a08401ebe803d7a00baec00f5d402e3f003c7d0078da00f1a805633003c6591a8c800f17801e2e805b7e0096fa012dd402db900ab6a0156cc00ed6801dab003b4d007694022d24045a4003b4600968a012d1001da0804a760094ea02a9a805533003a5e0074b400e95801d29003a4691848b11c91002d1f005a3d007294036526458a40039460072820424e4b3098c5a12929224200e12803424c8a04800708c00e104034148068210078d402b19801db7003b6a0096cc00ed8801da5003a3d00b47200e8d401d1880993901326201a0e403418803d7a015aec00f59402e3f003c7a0158ec00f1c801e3280ab7e0096fa012dd4055b9003b5a0076ac00ed3401da5008b4901169000ed18025a2804b440076820129d80253a803a5e0074b400e95801d29003a4e00749a00e93001d25008a4901149000e91808d22c8824400748400e90401d2000aa3e01547a03652401ca08109390232620624a408c9080684900708201a0a403410805d6e009ad401359802eb100ac660158ac00f150055b500ab660076b202a9b805531004a5d0154b401696402d2c007a560094aa01694404524811a3a66446c02656404ca881892902324201a16403428805e7e015cf402b9d802f3900ad76007adc02b1e80563b003c590156fc012df4025ba80ab720096da01eda8045b4808b6800f6cc012d94025b2008b610116b202ad6008da53313460094ec0129d405537011a6d90c4d801e9a804534807a6800f4cc02a99403d3200aa620114c20229800452c807a5800749c04692a31923003a4201547c02a8f4054b480d9610312720464c40c49481192100d0d201a1840341480682100bad201758403e36807c650096dc012db402daf005b5201569402ad1808536c772650094ac0129540851ec762350132d2026584084370108620094a80135a8026b4804d66009ac201f1b403e32c8336d8ee6ca0129b802536804a560094aa02292805523010a3e0114751d48d8045190099690132c20364a40449080e829011043204930025b3004b6500b4c402696804d25009a3a00b2c401e56803cab00994a90028c0264e802496809821 17 131071 7 127 11 2047 23 8388607
def cc_33_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2015100284094200a10050802761d23af90c242eb1eb58f5807982bc60dc934cb335dcfaee017308b9805986a7aa5066e7e0a329918a14975c264b11c288a0834220034 0x3d244b907002b2c801e55003ca24bd018007adc00f5b402e37005c5e0158b20171480562880ab6e0156ac00ed3a5d134cb926101547202a0d401eb7803d6e007ada01f1bc02e37007c5f00b8bc02b16c0562c80ac5300b8a402b144055b700ab5600769d3109be61135cbf26797c4c602a97c0552d80aa570154a602a93c03d25807a4701548602a8e65e0b5cbb1630152b602a54c03ca580a9433ce2565d848c0bc3701786b02f0c72e01880542d80a85300f09602a10c0bc1581782302f026026980044b000394c03128801f9f80573d007e76015ce402b5f8026bd00ad76009ae401f5b8026b6808d6c00f8ec00f1b80262b003c540156f402add801dac803b490094fc02a9c803d35004a6900f4d001299802532804a640094c20129580252a804a4900f4900428e80251b00796901b2c32d8564024a88049292ea24201e1a4074308068590090a201f9f80573d007e76015ce401f5d801eb700ac7a0158ec00f164055bf00ab720096da01eda803db4807b6800f6cc012d9403db2007b5900f6b0046d299e1a300aa7e0154f402a9d805539004a6e0094da0129b001d2c803a5800749c01e8f803d1e8079690312c20624e408c9881892902324201e1a40a43080682900d04201f5f0025be008b709664f80521c003d3000996000d0c00235b8046b680ac6e8946da00eda6589b2803b610154dc0129b403d34804a650114c401e98403d3000aa5e0114b202294804528808a3a67646c0265a404cb081292901124201a1a40343080ac6f0078d72c919c01e31804b6f0156dc022dac025b3808b630116c400ed3c045a5808b4a00968ece8d1804537805a6e0114d60229a804533cb02660114c601698801d27803a4e00f47e01e8f803d1e81296b0152c604a52c01ca180493b0252720224cc0449880892b01325202248c0449080f86b0150c603e12c01c2180483b0110660220ac0341480882300d04203e04c03f3f00ae7a00fcec02b9c803ebb003d6e0158f402b1d801e2c80db6d00f6d201ed940c5b0807b590154e401e9a803d3425324a0152fc02a5e8054bb00a97202327c0124e80249b01193200f25a01e1a405c3080681900d02201f5f004d384ad17c0170e00275b804eb6cab36d0094da0229a402532808a610132c401e58004ca900993a00d0d201a18405637803c6b9588ce00f18c055b780db6b01b6ce02ad8c01da780db4b01b68e00ed0c04d31009a4a0132de0165b804cb580996a0132cf2a859804cb180596201327e0224f804c9d80493a01326e0124d804c9980893200f25a02e1ac0543180b84b00708602e0ec05c1980981b00d03202604c03408807d6f9b6adc02b5ae6d2b5007d679acacc02b58e69ab14d14660078bc02adbc01db5cd036a98a6cf2dcd9801db1803b490154df2149ae1e13380aa6396a4be01297403d2db8f25900f4ae0129565a129caf25180649200e8fdcf11db39237007466ba05ac054b180795b44e2b32b854e548a8a5213b0072667984acb709181786b0150c601e16c0342c81685300d0a22080ec01c1985502b0860460a404c02eb4807b6600f6ca0129940552d004a560132d20265840343480686100bad60175a402637005c5e00f6df29cdb403db5803b6900f6ce01ed9403db1803b6100b6be02ad6c055ab805b5300f68a01299c02532804a5b0154b401295c0252b004a5300948a0128fc0251d804a3700946601e5ac03cb48079630132c202a56c02ca980d93b01b2660124ac0249180786b00d0d201e18c0343080a85b00b0a603a0ec0741980482b00904603604c02e3e004b7c0076d00421f00a438003e7e007cfb2955f8026bec3157c00badc0135b40563e80ac7500b8da02b1940262e80ac5500b6fc016df402db7003b6900b6c400ed84025ae803b590216aa00ed44055a500ab460094fa0129e40253a804a7100b4d40129a402533004a610094ac01295406cbc80d9719442b20125440843f0068790290e401a1c4074380068590090a200f5bc01eb6805d6b00bad204359c01eb2805d6300bac202b1bc03e3680ac6700f8ca01717c0562b804b6f0096dc012db402daf805b5e0076b6042d5c01da9805b5200769602ad28055a380ab460094de0129b402535803a690094ce01299401d31803a610094be01296e4212d004a570094ac01294c02525804a4700747e0128f40251d804a3700946a00e8cc06cb580996901b2c602658406cad8059530152960364ec01c9980492b0092460421b80743580686901d0c60421880343080686001d0b601614c0542580e83b0070660120ac0241180d8130134e00265c001ca64a11440170e0016d8005c30005c6200f8b401f158085b54a136601369c026d3640135004a6600949c0129340249500684900d08202e0e405c1880981100bade02b59c02e37810c6b9448ce01718c0562d80ac570096d71fcda8025b3804b660096c6012d6c025ab804b4f009696012d1c025a1805a620134b40269280251d00596300b2c402656c03cad00995700f2ac02653c01ca700994b01329402651e500a30099430072840124ec0249d00492d0170d601618c0542d80b84b0170860120ec0241980982101303601a06404c09806811 17 131071 7 127 11 2047 23 8388607
def cc_33_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b1acd8025d1f15337e58bda31d530dc1d5fdcace61493c83c23cca15b1881583c091e000c8506400320017438ba005d002b86104b016d80a020500014280a0005000005 0x3c6f0078d600f1a801e33ce34660078c600f15401db7ce236e0076d600eda801db3ce13660076c600ed8801daa80aa6f90e4d604299c05531803a4f00749600e91c01d21803a3f00747a00e8ee7011c803a3700946a00e8cc01d18aee16b0152c600e52c01ca180393b9be27200e4cc01c9881092b3042460321ac0543180384b00708600e0ec0341c8038330070620320ac0641180c813007ad401719801db1004a5d0114b201295404528807a490132b202654409c2f0068599ba0a401a14403428005d6f00badc0175b402e33005c560076d6016da802db3805b660076c6016d5c02dab4dc35500b4de0169ac02d33805a6300b4be01297402d2d808a5900b4ae01295402d29805a5100f49200e8fdd291db482370074660165ac02cb180595b0132b201654c02ca8a5913b0072667b04acc009180586b00b0c601616c0342c80585300b0a204e0ec01c1981382b02704604e04c03e33807c6600f8ca02adbc055b680ab6799e6ca00ed8c01da5803b490154de02a9ac0553380aa6301549e01293405525808a4901548e01291405521808a4100747ee908eda391b803a330152d6bb45a4054b180a961015296026524054a18099414b027600e4ccf589597f1230150d602a18c0542580684901508601a1040bc1d80383302f05605e08c0bc09803d690076b40129b404534804a650114c20265a404cb080686900d0c205a0e401c1880ab5f0076b600ed4c0452f808a5b0114ae02294c01d1f808a3b01146e00e8cc054ad80a95302527600e4cc044958089230150b602a14c07c1d80383301105602208c07c0980ab5f0076b600ed4c0552f80aa5b0154ae02a94c01d1f80da3b01b46e00e8cc04cad8099570132a60264ec04c9b80393301325e0264ac04c938099230150b602a14c05c1d80383301705602e08c04c0d80981300fade01f5b8056b6807c6e00f6de01edba6c9b680ab5f0076b600ed4c03d37807a6e0094da0129b003d35807a6900f4ce01299403d31807a620114c33609800552f80aa5b0154ae02a94c01d1fba323b68c46e00e8cc03cb700796b00f2d201e58c03cb10099619ae2c002a56c054a9a5713b0072667a84acbe89180786e00f0d601a1a403c3180786200d0c201a1800542d80a85302d07600e0cc0b41581682302d026016d7c01dad805b5700b4be01696c02d2b805a5300747e0228ec0451b803a3300b2b601654c0949d80393301125602248c02c2d80585301f07600e0cc0441580882301f026016d7c01dad805b5700b4be01696c02d2b805a5300747e0368ec06d1b803a3300b2be01656c02ca980393f0132760264dc01c9980992f01325602649c04c9180585b00b0a602e0ec01c1980b82b01704602606c04c09805d6600b8de0171b802e36805c550078a8016dbc02db6803b6b00b6d4016d9c02db34cd365007696016d2801da4805a6f00b4d601699c02d3180aa5900b49e01293402d25805a4a01149335492002d23805a4600948a01291002d21805a4100747ee888eda211b803a3300b2d6bac5a402cb180596100b29601652804ca4cd414800b28c01650c02ca0a5613b0072667a44acbd89180586b00b0c601612c02c2500684900d09001611802c2180584102707600e0cc09c158138230270260175b802eb100ac6a0158cc022da8055b3007b5e00f6a400ed3801da1007a5e00f4a400e93801d21007a3e00f47a03e0e40441880882a01104c01f1bc02e37003c6b0078d201f19c03e31807c620078c200f18003e2f805c5e00f8b601f16403e2b807c5300b8a401f14403db7807b6e0076d600eda403db3803b6300f6c400ed84055af803b5b0156b402ad5c055ab003b5300f4de01e9ac03d34807a6700f4c73489840552f80aa5b0154ae02a94c03d27807a4b00f48e01e90c01d1fba123b68446e00e8cc03cb58079630152b602a54c03ca58079434aa27600e4ccf409597a12300f0d601e18c0542d80a85300f09601e10c0b41d80383302d05605a08c0b409807d6f00badc01f59c056b1805d620158cc00f17801db380ab660076ca00ed7c055af003b5d00769202a9bc0553580aa670154c602a97c03d2d807a570154a602a92401d1f803a3b00746e00e8cc054b580a96300f2b602a54c01c9d8039330212565e048c0543580a86300f0b602a14c01c1d80383301905603208c0640980ad6e0156dc00edb401da5003b4946c2d33305840bc374c906299c8dc0171b401e2a805b6e0076da00ed2801da480aa5900b494016919d011c803a3146a2d332c58402ca50059460270dd32018802c25005846998cf132d9c004d3001896c00b2d001e59004cb0005d7c992ad13215800563e003b680076900175b8056b5005d620158cc00f17801db5003b490094ba02a9640252a814a510154920528e401d1880a9590172a201a17402c2c80685500d0a201a1140341a803e7e007cfa0175f803ebe805d7c00badc02b5a8056b4ccf56800bac402b58666ab000ac7e00f8f802b19801e2f00ab7e0076fa02adb801db5003b690076d000ed8801db0803b490076900129f408d3c804a750234e20129740552c804a559644a202a92401d1eb9f23967a46a00e8c51a0bccca1710152b32b05452a09c80393102f0fc01a1e66383900687198c0e001a1640342881783900706201ed9008532007a5400f4892e81c26181433e57c00f8f801edf2608b84c0070 17 131071 7 127 11 2047 23 8388607
def cc_33_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xb980dc80ae4016f85add456e029f314f80a4474d0a61a9cfca17610b46d57c4eaaa742a5a042101027e843f009f800f9067c803e401f200ef14622b24990c4c02b6e002b 0x521800acaa00c8180078bc00f174055a8814a590294a200f17c01e2f003c5d00f6be01ed5c055a9805b4f00b68e016d0c0852fcff25b0214af3f894c02d27805a4b00b48e01690c0551f807a3b00f46e02a8ce7e8adcfc15300b29601650c03c9d80a93302125664848c09c2f00c85b0190a73ec14802c2580584300f07602a0cc0641580c8230190260175b802eb1003c6a0158cc00f154025ae807b5a00f6ac012d5402d37005a620094bc01297401d27003a4200f47c01e8f67c89499012102905401a0a40641401082600d04200f1a805633007a5a00b2dc01658801ca70039429ee27c0124e80249b19013200f25a01a06403408805c5f00f8ae01714c01daf803b5b0076b400ed5e7d1ab003b5300769600ed1c01da1805a5f91a4b604295c02d29810a4f00f49601e91e7c121803a3f00747600e8dc01d19af515b00b2a601e52e7b0a180393b0072660424acc789180c85b00b0a601e12c0642180383b0070660320ac0641180c81300bade02b59c01e37803c6b0078ce00f18c01e2d803c570096de016db8045b5808b6a0096ce042d9802db1805b620116b6022d68025ab80ab5600769e00ed3801da5803b4a00768e00ed1801da1803b4200b4de0169b804535804a6a0094ce01299802d31805a620114b601e9680452b807a5600749e00e93801d25803a4a00748e00e91801d21803a4200747e00e8f801d1e81296b00b2c602a56c01ca58039430092760424e4044998089310112560264a4044918089210190d601618c0542d80384b0070860120ec0641c8088330110620220ac0341480882300d04203204c02e2f80ac570076be00ed6c01dab803b5300769600ed1c02d2f808a5b0214ae01694c0452580aa4700747e00e8ec01d1b803a335e82b601654c054a580393b0072660424ac0449180c85b00b0a602a12c01c1d80383301905602208c06409805c5f0158ae00ed7c01dad803b570076a600ed2c01da3804a5f0094b601295c02529804a4b00948e00e8fc01d1d803a3700746603656c02ca980a94b00727600e4cc024958049230190b601614c0542580383b0070660120ac0241180c81300bade02b59c01e37803c6b0078ce00f16c01e2b805b6f01b6d6036d9c02db180ab5b0156ae00ed3c01da5803b470076860269a802d31009a5a00749400e90804d1d009a3200b2c601658804cad80795a0132ae01e55801ca180394201327e0224f804c9d80493a01326e0124d804c9980893200725a02e1ac02c3180a85b00709600e10c05c1d80b83301304202606c0340c80981300d02201717c0562b803b5f0076b600ed5c01da9803b4b00768e01697e4592d80da5700b4a602a92c05523803a3f00747600e8dc01d1980595f0132b601654c04ca580a94700727e00e4ec01c9980d92f01325603649c04c9180b85b00b0a602a12c01c1d80383301705602e08c05c0d80981300b8be02b15c01daf803b5b0076ae00ed4c01da5803b4700b4bf22896c0752b805a5301549602a91c01d1f803a3b00746e00e8cc05cad80595301529600e4ec01c9980b92b01724601617c0342d80585300d09601a11c01c1f80383b00706601a0bc0341580682700d04601a07c03409805d6f015ace00f1bc01e36803c6b0078d400f19e81233003c650078b600f15c01db7d0136e0076da00ed7401dad803b5a0076af400d5801daacf535400769e00ed3801da6805a6f9124d604299c02d3180aa5b0154ae00e93c01d25803a4700748600e8fc01d1e803a3b0074753d08e67991c003a3700746c0128d67911a003a33007462bc45ac02cb180a95b00729600e50c01c9d80393a9e22733c04e001c9b0039330072620424acc589180c86b00b0c602a16c01c2580384300707600e0e80341ccef03800706c00e0cc01c1880c82b01904603204c01eb7003d6d0078bc05e1b806434ce60620190c33941800a430010a649d84880521c00641401487002b2c93a45100640c003d6e007adb398db801db6ce536c00b6bc00ed4801da2814a690294c200f5bc01eb7003d6d0076df3b4db801db6803b5f00b6bc00ed6c01da9803b5200768a0429be75935810a679d44c602a97c0552d80aa570154a600e8fc01d1d803a370074673a05ae738b180a95b0152a600e4ec01c9981092b31224605e1b80643580c8639c80c402a16c0542980383b0070660320ac0641180c813007ade00f5b801eb6803b6b0076d400eda401db3805b660076c600ed8401dab805b560076aa0169bc02d35805a6700b4c601697c0252e805a5b0114b201695c0252a805a5300b4a200e8fc01d1d803a370074660165ac02cb180595b0132b201654c02ca880393b0072660424acc389180586b00b0c601616c0342c80585300b0a200e0ec01c1980c82b01904603204c01eb7803d6e007ada00edbc01db6803b5f0076b600ed6401da9803b5100768a02a9bc0253680aa6b0114d202a99c0253280aa630114c202a97c0552d80aa570154a600e8fc01d1d803a3700746602a5ac04cb480a9630132c202a56c054a980393b0072660424acc309180a86b00d0d202a18c0343080a85b0150a600e0ec01c1980c82b01904603204c01e37803c6b0078ce00f18c01e2a804b6f0116d6022da8025b3810b660116c600ed3c01da7003b4700768600ed0804537805a6e0114d60229a804533810a660114c601698801d23803a4600747e00e8f801d1e81296b0152c600e52c01ca180493b0112660224ac04c948089230112420321ac0543180384b0070860120ec0641c8088330110620220ac0441500682900d0500220980441180682101902600f1bc01e35803c670078c602adbc06db580db670156c600ed3c01da5803b470076860269a801d21009a3a0132de0165b804cb580996a0132ce05659804cb180596201327e0224f804c9d80493a01326e0124d804c9980893200725a02e1ac0543180384b00708602e0ec05c1980982101303601a06404c09806811 17 131071 7 127 11 2047 23 8388607
def cc_33_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xe000df02d514ca95c48cb1278fc38f01821a818181808101810081006fa36f016e026b066b00698369016900668566806582658065015b143c3e1d3e01b70003 0xd05147809002e37005c5e0156dd480db68f9b6003b690156c400ed8401db000ab450094da02a9a402532d1d2610152d202e5840343680386900d0ca01a18401eb7003d6d00b8ba02b15401db5003b6900b6cc00ed8402dab003b550094ba0529640252a805a5102947200e8c405cac8059510070aa00e14402c1a803d6e007ada016db801db6805b5e0076b200ed4801da8804a6d0294d20129940a530d2145fa388af46cd7c01dadd1a3570076a600ed2e631a380ea5f91e4b603a95e16129c0524b01d48e00e8fc0a51d80ea3700746602e56c05ca980b94b01727600e4cc05c9580b9230070b601a15c0342980684b00d08e01a0ec0341b80383300d05e01a0ac0341380682300d03e01a04c01eb7803d6e007adb71d1bee3236dbf4679ac8cb6dd17ed922bdaf36fb5c6dd404db6d79afdae35e0076b600ed6401da9d023520076a200ed2e719a54c534796e68d69c9bc02536d9326b72a4d360899c02532d72263ade4c329097e4712dc3e2578564a701092def923803a3f74c476d248dc01d19d5c16b4642d354858ea70b0af615b5462a6a0052d2d09d8039333da25666048ea203754306b00d0d350818e91831006861a320c029c16c4f82989104b10607600e0cc2b0158440230560260421b001eb7003d6d0078dc00f1b401e2f003c590078a400f144055b680ab6500f6ba01ed5408536d0f2690214cb430986850b4d071610270dc04e1b006434d050620190c341018009c2f51705201905003206001e2f803c5b0078ae00f14c055af80ab5700b69e016d1c0852fd1525b0214af45094c02d27805a4b00b48e01690c0551d80aa37a262b744854c02ca58059430152760424accb89181385e0190b603214e8882900584b00b08602a0ec0641580c8230190260320a001db6014860a1e8f93fd1500853250e2440290e00320a28623e4fe4540290e00320628523e4fd45402b2c94245100640c50747c9f88a800e14801eb7003d6da0a6dc00edb6821b6005b5e0076ba00ed3401da500ab4600768b3ecd100a534814a6100747400e8d801c9d00393600707400e0d801eb7803d6e007ada02b1bc05633805c5f00b8ae00edbe8b1b7003b6da206d800ed7c02daf003b5d00769a00ed2c01da5003b4701568c00ed167d1a2010a6fa1a4d604299e85931805a5f00b4b601695c02d2980aa4b01548e00e8fc01d1d803a3a00746e00e8d801d19d0816ba0c2c601656c02ca980a94b00727600e4e801c9b00393302125665848c09c3700c86b0190c740c18802c2d80585301509600e0ec01c1d0038360070660320ac0641180c813007ade00f5b801eb6805c6f00b8ce01717c02e2e805c5700f8aa00edac01db5003b690076ce016d9801db1803b610076ae016d5801daa803b4b00768e0169bc02d35805a6700b4c601697c0252e805a5b0114b201695c0252a805a5300b4a202a92c05523803a3f00747600e8dc01d1980596b00b2c601656c04cac80595300b2a202a52c01c9d80393302125665448c02c3580586300b0b601a16402c2980585101509600e0ec01c1980c82b01904603204c02eb7805d6e00b8dc01f19801e2f003b6f0076d600eda801db380ab660076b600ed6401da4803b4500b4de02a9ac05533805a6300f4be01297403d2d807a5900f4ae01295403d29808a5100f49201e91401d1f803a3b00746e00e8cc054b580596300f2b601e56403ca980995100f29200e4ec01c9981092b32624602a1ac02c3180785b00d0b201e14c0342880784900707600e0cc0641580c8230190260429500a43000c828 16 65535 7 127 11 2047 23 8388607
def cc_33_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb039407240e107c20184030805616ac01520ea405205a0092e26403c7818f00fc45e823d007902b8756c0ab845602a8094810842100000400000000 0x158d802b1b0055ae4c957c0158d94d0df00a53e53e270a7a2e14f01f0056b700ad6d0158dc02adba901b6d1f36c0154dc0129b40753600aa690094ca02a98a9d130d392600152dc02a5a4054b100b9610172c002a1ba9c03681c86ca6caf8016d7001da8003e780158d94d0df001db800ab44007cf800f5b001db4003b60007adc00f5b401e36803c5e0078ba016d34055a2d2f269a564c34bd1f00a5be52a3700094e8042992329220108240094a94bd1b80a631014c5a9748ac0429980853280aa5a0154ac05291a97122814a3ea5447a02e4a405c9081082602104a04209295a3e52a3780296e80129f00841a52b46e0298c405316a5ca2b49136a0296cc052d280a5a3004a6e0074d400e99802d3100aa5a0154ac00e93802d25014a460074840528fa9511e81493933826202e4a405c9081483d02906a0120a40a4128068210172c002e9c00acb22bd144a5002802e9e001ebe005b6c0158f802ad1001eb7803d6e007adb5051be9fa36d3b467a6e8cb4d517e99a2bd3236fa626dd46cdb6991afd3135e0076b600ed6401da9d033520076a200ed2e721a54c734797068c0529bc07536d3026ba5a4d205299c07532d2c263a524c205297e4812d814a5785c4a701892c0a523803a3f0294760528dc01d19d2716b0172d349858c05cb0af715b5482a6a0452c0ec9d80393302925666448c01c2dd2505700d0a601a12e9202380683b01906e00e0cc0a41780682b02904e01a08c0ec0f80681300b8cc01715802dae803b590076a20129769112c804a5500b4a202a92405cac80595100d0b201a15402c28806845 15 32767 7 127 11 2047 23 8388607
def cc_33_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb30361166f54d429a8130166004bc196072716442c7847c4cf609e22bc016060b91d6a22c055800af05446a8024f829330bbb0e64094e0f0c1c0800e 0x2e18004d3800b97002b0c95781100340e003e7e007cfb5b95f6b62bad6b47e46e8fb5ad1b801e34d084620078c33a116a5e22b00db7dad46f2036dd6b41b8d532720134e00565980acb28159640152b402a559600a35671455782895984f80249d00493634a26554c4b6a583f54807c0170f349c1c805c3880b870ac803401a066af80c55d01600d0220269a003caa4cc67c01b6f9568dc00c4be00b8700092400268c2ab89a00b8383544800268e0044a6004944009270036df0045b8004a7401f0f802e1c00ad322bf244a8c0f802e1c001f3f003e7dab6afb5655d6ac23f54f47dab08dc00f1a683231003c619ce8b52ed15806dbed5637901b6eb554dc6a993d009a785f44d4974928d491900396a0152b402a55802ca555413e0092740124d8d089955312da8e0fd5141f005c3cd260720170e202e1c00340c8068110134d00265a004d3801897c0072f001e5d004cb8009a68aa2adf54159ea7a37803c6b0078c600f16e6522b80db6f01b6d6036d9c06db180db5b01b6ae00ed3c06da580db470076860269a804d25009a320072d600e5a804cad80795a0132ae01e55804ca580594a01327e0224f804c9d80493a01326e0124d804c9980893201325a02e1ac05c3180b85b01709600e10c05c1d80b83301303601a06404c09806811029cf80429f007d380049740292c80425523309a014e7c01f4f00429d0024be00be7ca8c2e00761900ac2a2be03403b0c80761940ec3201585602b0aa02a1280542354a036a9206a03e0b80241500482601f04551807405f3e54617803b2c8be45692e09d1a01220070b402a1280542300583a01f05c0120a80241300f822a8c03b4695b8036b6003c6f0078dc00f1b40bdb7816b6d02f6ce05ad9409da7817b470274de04e9b809d36813a4f02749c00e92c01d24803a4302748400e90401d1d817a3a02f46e05e8d8084b781096da9a2d603e5a4084b3810965a982c603e584084a7c9214b02128e04e50c0bc9d81093700725e0424ac08493803923a960d75201a6a3831d450615f009604e10c0bc1da5b02b00704604206cce809803e7e007cfa05f5f40beba813c7e0198fa04f1b801e3480cc620078c20331680be2b00eb7d0296f203add40a5b880ba790174e201a5c8034b801086600d0ca0421900342d00a85601908c01a11409c2201483e0090740120d80341901d82e00d04401a0768d00e003e7e007cfa05f5f40beba813c7e0198fa04f1b801e3480cc620078c20331680be2b00eb7d0296f203add40a5b880ba790174e201a5e8034bc00696a00d2c401a568034a500394200d27401a4c80349100386a00d0b402a15802c2501483e0090740120d80341901d82e00d04401a0740563a005b5c01568804209001eb500ac660158ac016d74055a2804a5da804b20129540552880aa490172b202a544054a480a845 15 32767 6 63 11 2047 23 8388607
def cc_33_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xea09d2079c17203dc11b8037006e00dc01984318361048e690e1e0c21ec63a067008c439782290c52009420f07180c2e045018a00140020104000010 0x25be58027cafe2e00521c29583801085c0290a00129b008436014860011cf8d355f2209be57c27c0094d95ec5c008436014860009adcd2d5b402637004c620096dc042db40253757926daf04d80125b8024b4804962aee2c35d8580024370048620096e8042d92339a2004a7c01f0f94a81c004d3800497001f0f802e1c001f3f003e7db02afb5f95d6bea3f57147dafa8dc00f1a685a31003c619d48b52f9158025bed7437a0116f2022de2bd1bb004b75aea6e924cdaa201b33a734a69868c0129f80253e804a7c0094dc00e9a801d33005a620154b402a95801d27005a4a6ac48c00e909ab91f57423dad02f35545c4f809c9ab131ae6252684486a603f00f87c0290f34b01c80a438d2907000d05201a084045b4004b640094d800e9a001d32003a6000b488022de0025ba004a7c0290e00475bc08eb3d7146f0078d75c119c01e31803c5b0238ae012dbc045b5808b6a0096cf0fcd98045b1808b5b0096ae00ed3c045a5808b4a00968ed28d1801da1804a6f0094dc00e9ac01d35008a670074cc02298c02531008a5b00f4b402295c03d2b003a4f00749c02292c02d25008a476aa48c00e90c01d21008a3f01147c0228f4094b58129630232b604a52c01ca180493b0252720224cc0449880892b01325202248c0449080f86b01f0c603e16c07c258038430090760220cc0441580682901104601a08407c0981896400f2b158c06003caa56201846ccf8036df2b69b8009a7000f2a802e1c2b080c015964ac00300268e0044a600494400927002e0e00a40c0049480112815a44d00a40c009a7002b2c8afc4b2a483e00b870aca031578050045bc00db740094f80265c007c3e00b8700132c00269c00acb256514401b4d958898004cb001c86c007adc00f5b6b1a36d61465ac06dc032db6b01af003b590196a400ed44065a54bd34601b4da0529a406d32814a61 15 32767 7 127 11 2047 23 8388607
def cc_33_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8881092206340c07e8cfd01f02be0070aee101b43aaef49328e11161a0c83f0a771cee01dc0390a7200aae95402a805014a000e57026a00100000000 0x59e37c0116e00429923391e00f87ca5c0e166c0a2ca81200db7c0116e00269e0024bc00f87c0170e0052df0045b8004a740214c966c9100a438004a6c0114c002e58007c36006860007adc00f5b6cca36d98465b2e6dc032db6cb9af003b590196a400ed44065a54c33460094da0229a402532808a610172d202e5840243480686500d0c401a18403430010b7c0116e00529c0024ba010964b2a28801a4b001f3f003e7db4aafb68d5d6d123f39647db448dc00f1a686a31003c619d68b530915ad09bf004b7db3e6f8012dd6ba1b9008b710116e00129d80253a804a740214cc0429940853200aa5a0154ad1a491ace922c64244ae047d5d08f6b50bcd56171b38252694486a683f00f87c0290f34c01c80a438d2d070b3405401a0a6cb01459402600d04200f5b801eb6807c690158ca01f184055b700ab6d0156bc00ed64055a9003b5100f69c01ed0802536804a690094ca01298406cb480d9610210dc0421b00743481486201d0c203a18008ebe007c7cb182e161c1c003e3658b160b0c0c001f9e003e36004a7cb204e00365c2c50b000e870b0a0c0d415f1a7a3e00ab7cb122e16101c0025be5773700134f00269c0044bc01087c0170e00129b2c593001896c0132c002e18001eb7003d6db188db629196c49b7010b6db126bc00ed64085a9003b51021695304d1802537004a6d0094d80129a402532d7b2620094c35d898004cb48dc1650132c20421b80843600b8690290c402e18405c30004a6cb0c4c002e58008436006860007adc00f5b6c3a36d85465b086dc032db6c21af003b590196a400ed44065a54c03460094da0129a402532804a610172d202e5840343480686500d0c401a18403430004e7e6aecfa0239f0026bf35457d6a4af800f5b801eb6804c7e0158fb6491f00263a804c72b228db63d194025bf010b7d8846f9638db8085b6d8e35e0076b2042d4801da8810b4a97e68c0129f80253e804a6e0094da0129b002534d7a2620094c35d4980024bf0049790092e56345c6c40b800d96901b2c20121f80243c80487200d0e360c1c00843701086c01d0d20521880743080e8600116d0012d9002536007a54 15 32767 6 63 11 2047 23 8388607
def cc_33_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf09503aa005400a3934606822c5ea890b082a023bf44685ac8218c1266d33e46700c6218c02f885f00b2309741202210c3e106070a080d1c161000b 0x2dbe003b480270f94d81c002eb3005b6e00b6c4016d2801da480aa5900949a02292402522808a41013292026504034248068410096f8022dc2de13e008a780094e80229c001d265bb244a440e002e18004d380099700072996e451005c38003e7e007cfb6f95f802ebedbd57c00b8cc01715802dbf005b7d00b6dc00eda402db1003b6100b6bc016d7402dae003b5900b6a400ed4401da8004a7d0234f20129d408d38805a6d8884ca012976dd12c804a5500b4a202a9251c8bcd51171b702b201654409c3f006879a6a0e401a1c69083800685900b0a200f5e003e36003b580076a148018001e35003c690078bc00f174055af01785e00d0b34d014803428d1f05000faf802b150025be008b700214f94741c003414007d7c0134e00565f005c38003e7a007cf200f9e001eb7003d6d00b8fc02b1b803e36005c5e0156fd6d8df6da9be003b790156e400edc401db8005b6e00b6da016d7801dac805b520076a202ad14055a2004a7d0154f20129d6da138804a6d0234d201299408d3080aa5d8864aa02a5e6d98b8a38169aa02c201a1e40343881786e00d0d34cc18803430d1c0600096f8022dc001d3e003a780094e800e9c1a79220148700134e002e1c001f3f003e7d007cf800f5b801eb6803d6c0158fa02b1d402e2e80ac550076d400eda401db4003b620076c200ed8001da500ab460094fae589e40253ad712710094bb6c49640252a805a5100747aea08e5a711a803a3146e2f353c5c6d80ac8059514bc27200e4c409c3f006879a640e401a1c68d83800685900b0a204e0e401c18803d6f007adc00f5b401e37803c5f0078bc00f174055b780ab6700b6be016d5c02da7805b4d00b68e02ad16d4937da226bb1c4cf5f498c02d2f805a5b00b4ae01694c02d27805a4b00b48e01690c0551d80aa37ad62d756058c02cad80595300b29601650c0549d9f112b35a24604e1b809c35813863a620c401616c02c2980584b00b08602a0ec09c1581382302702601f5e003e3a5ad2580094a80479f2d593800d97001d0e00269c0044b800394c9422880421f005c3857067e009cfa0239f001ebf003d7d007ada0175a401eb2804d61b588fb6a91d40263680ac65b526fc042df4025b6803b690216ca00ed86d49af003b590216a400ed44085a54c4346b424f40129e6cf93c004a760094ea0129d002538804a660094cb2509680252b010a3a00946c0365e406cb8da81690092c20124a4d609081087e0210f803a1e40a43900e87101d0e001a1a402430804c5cb4c4c801e962cc814007a54017050012df0045b8004a7400f4a96905c00a4385980280214c801295297838597028011cf80129d2be132010a548d04680421f00a43801482802104801299ad0132d782640214ac0429540851b59e23501b2520364840a415010826 15 32767 6 63 11 2047 23 8388607
def cc_33_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xb14254096990f4c01a48351c128c0532288c59c5816290714018a0042e45d486d2305763ab6095708933139a01ba24d90858a820188de44680e2a93144207a502f1c002f 0x9a480072b977c55004ca4005d7600bacc0171f801e3e803c750078e40171b801e36805c6c0078ca00f18801e30803c6000b6ec00edd402db3003b65bc66c800ed3801da6804a6dbc04d201299402d3080aa5900747a0468e40251a803a31bbc2d2016586e689c80393100d0d20161840341c803831007ad202ad9801db280ab560076aa01a0e401c18803a30015ac801f19001da6003b40bb648801a0a00251e008a3000726001a0c001d205d914400bafc0175b80563f003c7dbb88f800f1d401e39003c710078e00171b801e36803c650078c400f1540562a007b760076ea01edd0055b3003b650076aa01ed5001da7003b4d0094fa02a9e40253adda27100747a0468e40251a803a310152f37605c6e609c80393100d0f201a1c40341c803831007ade00f5b801eb6805c6f00b8ce01717c02e2e805c570158aa00ed9c02db3003b650076ae016d5801daad1035400769600ed1c02d37805a6b00b4ce01698c02d2f805a5b00b4ae01694c0552580aa4700747e00e8ec01d1b803a3300b2d601658c02cad80595301529600e4ec01c9981092b36e2460161ac02c3180585b00b0a602a12c01c1d80383301905603208c06409809a7058628974c1f005c3800c8180134f17481f005c3801d864019adc01b5b0055b680ab6500b4dc00e9b402d27003a4200748200e8e80551b01096d01f2d204259407cb0dd3069ba40c200f5bc01eb7003d6d0158de01f1b405633807c6500b8be02b15c01db7805b6e0076da00ed7c02daf003b5b0076b200ed4c01da9003b5100769600ed2801da380ab460214de0129b5ab935808a690214ce012996b8131808a6100b4bf07c96c0852b805a5301549602a91c01d1f803a3b00746e00e8ceea8b5809969ba82c60265857e0ad80595301529600e4ec01c9981092b36c2477441b8064358068690190c7468188034308068600190b601614c0542580383b0070660320ac0641180c81300face01f59803e33003c5e0076de00ed9c01db1803b5b0076b200ed240553780aa6b0154ce02a98c03d2f804a5d00f4b601e96403d2b804a5500f4a602294403d24803a3f00747600e8dc01d1980a96b0152c601e56c03cac8079530132a200e4ec01c9981092b36824602a1ac0543180785b00d0b201e14c0342880383b0070660320ac0641180c813023ade04759c01e37803c6b0078ce00f18c01e2d803c570096de022dac045b5004b670216cc022d8c045ad804b5700769e00ed3801da5803b4700768600ed0802537804a6e0114d60229a804533810a660114c60129880452d807a5a0114ae01e95801d27803a4e00749600e92801d23803a4600748600e90801d1f803a3e00747a04a5ac094b181195b00729600e50c0249d8089330112560264a4044918089210190d603218c0642d80384b0070860120ec0441980882b01105401a0a40341400882601104601a08406409809a680132d00565f003cbc0079740132e17355bee62b3803c6f0078ce00f18c01e2d803c5701b6de036dac06db380db6301b6b6036d5c01da7803b4b00768e00ed0c04d35003a420134740265ac04cb500995b00f2b402655c03cab0039430072840264fc0449f00993b0092740264dc0249b00993301126400e4b405c3580b8630170b600e12c01c2180b83b01706602608404c0d80681901302601a046eeab7dd75670078df7591b801e36803c670078ca00f18c01e31003c5b0078b400f15e6822b003b67ba06cc00ed9401dad803b5a0076af73cd5801da7803b4e00769a0429be4a935810a678604c703096c0852b803a4f00749600e91c01d21803a3f00747a00e8eee711c803a3700946a00e8cc01d18afb16b54a2c6a1856c01ca580394300727772c4e401c998039310212566c448c0643580c8630190b600e12c01c2180383b00d07200e0cc01c1880c82b01904603204c0562a5ad37c0116e00129d0085325bb24401f0f95001c003414009a70b7228805a1f005c38003e7e007cfa00f5a80563b007c740158cc02b158055bf00ab7d0156dc00eda4055b1003b6100f6bc016d7402dae00ab450156896b09f6d293cd91275b024e2012976e492c804a550154a202a926b70bcd5b171b902b202a544054a481787e02d0f805e1e6a0839017871a7e0e001a16403428803d6b007ad401f19803e2b00ab6f0076d600ed8c03daf805b5d00f68a02a9bc0553580aa670154c601e97c0252e807a5b0114b201e95c0252a807a5300f4a201e92401d1fba923b6b046e00e8cc054b580a96300f2b602656403ca980795100f29297c4ec01c999f212b35e24602a1ac0543180785b00d0b201e14c0342881683b00706605a0ac0b411816813009ad400f17801e2e80aa5e0154ba02a93801d2480aa4200748203656406ca881085e0210b803a1640a42900e85101d0a001f5f2d59be008b78b206e80129f007c3e53a070007adc00f5b405637007c6c0156dc02adb4055af003b590156a400ed46d5936d6d169ab42c205e1b807c36017869a7c0c405e1869c830007d7c0134f005a1f005c38003d6e007ada02b1b803e3600ab6e0156da02ad7801dac80ab520076a20369b6d213480da65afe4c205e1b80b43600b869a7a0c402e18405c30003d6e007ada02adb8055b680ab5e0076b202ad4801da880ea6d0294d203a9940a53080b9690172c202b5f8056beccf57c007adc00f5b40563f00ac6e00f8d802adfadb1bedb537c0156dc02adb4055af003b590156a400ed440553f004a7db8a4f802a9e40253a80aa72b884e370c9c2d5136da3269b1e4cb5f8984054bf00a9790152e57085c6e08b856c169ab22c202a1f80343c80a87200d0e37001c00bc3701686c02f0d34ec1880bc30d37060 17 131071 7 127 11 2047 23 8388607
def cc_33_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3074ea5e3d711c848d02c660632031587834f41a02090902847b4c384ad8e68aeb156c1256c0e39070822b9995410a70643a015d8032f81900041102000100000100000 0x2e2edff45500b6d4016d9802dad005b5678c69c022d0803d1f007a3d01f0720220c4044150088260098dcd011aa58a33004c6201169c022d340453544f26600749c00e93403d24803a4501148401e90403d20003a3e01147200e8c80451880994901328201a12403420dfe56e0158df7691aeda23380ac639a48aa012dbc045b5808b6a0096cf138d98025a7bc534e011696012d1c045a1808b420094de0129b804527803a4e01149602292804523dfd24601148600e90803d1f807a3e00f47a04a5ac054b181294b0252860124ec0449980892b01325202248c0449080f86b0150c603e12c07c2180483b01f0720220cc0441880882b01105401a0a40341400882601104601a08407c09809a780072f000e532fc8a2007c6401349000e572fc0aa00994800d06001a10001e3c5f937cbf06e001293008d2000794000d08001f5f803eb75fb47d00f8f201f1d6fd238807c5501b6fa01ede403dba818b7100f4f401e9e00553521e2423f047400e539320a55f71460072840464f80249d00493602326401e4b403c3c80b87102d04201a06403408804a4c01328003e13005c20006b4c01b29803e50004c205f546a01369c026d3406d27004a4d00949802292402522df424201148202290006d1e80da350132d402650803ca00039320132557cc1380342480b84200d08201a10004c0880ac6fbb08d76cd19c0563180ab6f01b6d6036d9c055b180db4f01b696036d1c06da1809a6a0134840268e804ca780394e01329602652804ca3df214601328600e50804c9f80893e0132760124e804c9b8049360132660224c803c9680b86b0150c602e12c05c2180b83b01706602608404c0d80681901302601a04710a3762145ec3e6df844db403db5803b6900f6cf358d97079b1803b610156bf75cd6ed91ab80ab539a268b8289bc02536807a6b7f64d201e99c02532e00263bf84c202a97e4b92dc4d2570154a6f108fdd691db6c23762e46601e5ad3c8b4df6163be22c2bf856c054a9a6313b4362667dc4ace109180786b00d0d205a18c0343081785b0150a62140ec3901985a02b08c0460c404c01eb5803d6900b8dc01717803db3807b650076b602ad68055ab80ab560076a601ed1403d37804a6d00f4d601e9a403d33804a6500f4c602298402d2f80aa5b0154ae01694c01d1fbac23b6c046e00e8cc03cb580796900f2c6026584054ad8059534c427600e4ccfb0959c012300f0d601a1a403c318068610150b601614c0b41d80383302d05605a08c0b409809a680092d000f9f801f3e805d6d015aca0171e801e3c805c760078e201719ad8a32805b7e00b6e4016db8025b6805b6c0096ca016d8802db0805b600156b402ad59d59a535b3460074fc0169e80253b003a720094cc0129940253200aa5a0154ac00e939cb12535d2460074840168f802d1ede916900b2c27d44e4df898dee12937a24204e1a402c3080682900d0420175bc056b3805c6f0078d76c519c01e31803c5b0158ae012dbc02db7008b6b0096ce016d8c02db1008b5b0116b4012d5c055ab003b4f011696022d28025a3b5a3460076860169bc01d37008a6b0094d401299c02533003a630074c402296c03d2d008a5700f4ac00e93c01d27008a4b01149402291dae123003a430074840168fc02d1f005a3d0252d601658c054ad81294b0072860124ec0949c8089330112620224ac04c9480892301124203e1ac02c3180a85b01f09600e10c0241d80883301105601a0a40441180682101f0260269a0044b4003e7e00bcf40139d801f39003d7e007afa0135b802eb6808d6c0098dc02b1b405636004c650098c40171740562a805b7a0076f2016dd801db8810b6d0076d2012d9401db0805b560216aa0129f802d39004a6e0094da0129780252e804a5c0094b201694802528805a500154940129180851d004a360092d37ac58406cac8059510092526f84840243480686101d0b201614404d1c00894c0092880124e0045b400db640094d800f9f801f3e805d6d015aca0171e801e3c805c760078e201719ad8232805b6dbd26d2036d9402db0805a7200b4c40169800552d26124a0072e402a568054ab23714abd027c0124e80249b1bd13200b25a02e1a402c3080681900d0220175bc056b3803c6bb608ce00f18c01e2d80ac5700b6de036dac06db3805b630156b602ad5c01da780db4b01b68e00ed0c02d31009a5a01349400e58c01cb100995b00f2b402655c03cab00994b0132940264fc0449f00993b0092740264dc0249b0099330112640164b405c358058630150b602e12c01c2180b83b01706602606c0340c80981300d02200f5bc01eb7003d6d00b8de02b19c02e2fcdb45d0158af7bd15401db5dd636a0076d36bcd9ed71b3003b630076c36bcd5ed71ab5d035500769602ad1c02d37c9626b88c4ce01698c02d2f804a5dbda4b77b0966f512b804a5500b4a6e449440552580aa4700747eea88edac91b803a335fa2d601658ef38adde615900b2a68a0544054a5a6013b0072667cc4acdc89181386b00b0c604e16c0342c80585300d0a202a12c4201d8038330b205611408c17809805c6600b6dc00ed8802daf003b5d0094ba0229640252a808a5101549202656404ca881385e00d0b379014803428806850011690012d1001d2e5e2254007498022922f0922003a40 17 131071 7 127 11 2047 23 8388607
def cc_33_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x820903060603fc47d88fb01f40be807a8af405e413b847586bac57012467449088050041ec52acc5500945900a200040008000e471c802a3c0150000 0x11cf9834d930e93c004a74c324c9874df0045b8004a74c382500239f003e3e004a6cc304c18649b0045bc6183740094f98149130b814009a700134f17e4510034b800694800f0a801a120034bc00694002d08800f5ac01eb4807b6700f6cc01ed9401dadddc35ab6c6af6d4d5801da9e1e26f0094db86c9ac04534e1a2670094cb85898c0453080aa5f9304b714095c05529803a3f75e476db48dc01d19e1516b0132d385058c04cb0aff15b0152a69984ec01c999f912b38c24784c1ac03434e1206300d0c205e16c0542988703b10c07200e0cc3a01885b02b08e0460d004c04d3800997000fafc01f5b801e3e803c7a0078f200f1e003e3b003c7500f8e800f1a805633003c5500f8a801edf801dbecd937c00b6dc00ed5403daa003b4e00769a0429f403d3c807a75c0e4e200e8f408d1c804a3500746201e5e6fd0b8e1013900726201e1e40643881684900708201a0e401c18803e7c011cf00479d002738003b78c1a6e80469a002532006860007cf80239e003f3a010e70c1a6d8042d800253e0068700134e00225c002cb601896400f2a801f9f80273e808e7c00bad201f1f803e2f60e37d00f6f201edd4085b8804b6d0076d3830d9401db0807b4500f4f40129e403d3c004a760094ea0129d002538804a660094ca02a9680252b004a3e63446401e5e406cb8e0b1690092c201e1e4074388068690090c20120a40b410805d7c00f8a8022de0025ba004a7c0074f18249d004538003a4cc0a4898080a003e32008b4800968800e9730212a003a4c01149181891001d2000c8280098f800f1e003e3a606470c0a6f9810dc003d20007c6e00f8bd808db403db4807b650196c201ed1402536807a690094ca01e5a405cb080686d00d0d201218403ebf5fe57c00fadd8211f403e3c807c75c0e8e201f154025be807b7a00f6f201ede003dbb004b7500f6e802ada8055b33c834e0236840129f80253e804a7c0094dc00e93808d2560324600748401e8f803d1e8079790312e20624a408c9080787902d0e205a0e408c1881182a00d0538040a008c13006821 15 32767 6 63 11 2047 23 8388607
def cc_33_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1dc4d37846f00de01b12f6206c40d881aa1f034dbd29e67361a6a0ca8b9308fda5f223d057a00f305de234dc631a9da4d3a1a402f942ad44e18027 0x1eb562346600b6dc016d8802daf005b5d01d4bb9049640752ae4025182049202e56405ca8e3f045007ad600f5ab11233005b6f00b6dc00edac01db1805b6200b6be016d7802dae805a6f9384d714c99c02d31e5425f0094bb94496c0452ce4e2570094ab92894c04528c0f24900747eed08edba91b803a336022d601658f240ad809959c8e2a60265453609d8039333f825673c48c09c35805863c880bd90c16c0342ce42053c7c0a401a1440342808903b0070661740ac24811839013011690012d1001d2e6372540074980229231c122003a400096d8022d8003dac63b26c0114d001299001d30007a580074998d89131d030005c6cc708d001319001e30007c58c6e6d18d8d9002ebb005d6600b8db8f11a71ca32805c6100b6fc016dc802db7004b6d00b6d8012d9402db1005b6100b6c001ed6403dac011b4a6e868c0129d802533004a650094c801e96403d2c003a4e0234958d491801d21005a3e00b47a0625a402cb08189390232620624a408c9081386900b0c201a0a403410805c6e0098d401319802e315e236ab766cc022d38045a6803a4d00b49200e91402d20808a3901146202652404ca080684900d0820171bef0235dba46700b8c6012dbc02db7004b6700b6c6016d88025a7808b4b011694012d1db99a3008b430094ce01299804527803a4e01149602292804523e3324601148600e90802d1f805a3e00b47a04a5ac02cb181294b0252860124ec0949c8089330112620224ac04c9480892301124203e1ac02c3180f84b01f0860120ec0441980882b00d05202208c0341080f813007ad80235a0086b2005d600216d18c0d9007428003d6c011ad001359008eb0007c5cc606b800ed4002536011a6000f49003a18004d3400597c0232e80225a002f3d004d6e00bada0235b002e3b004c6e00f8d801715b189b6803b690096ca00ed8402dae810b59c5e6aa016d440253f005a720094dc0129b40252f004a5d0094b801296402d29004a5100b4a001292403d243b323a00946c0125a7170b080d95900b2a20124a4e709080486900d0c203a16402c28809a480072b98a855004ca4009a600072c000e533148a200b8600170a000f18003e2c62a368c526c80175d802eb3005c6dc588d38ad19402e30805b6d0316d2036d9402db0807b5900b4e401698802d3026b24a00729c9a852b140a300394202327c0124e80249b01193200b25a02e1a402c3080681900d02201718aef9b55b936601369c026d3402526808a4900948a0229040342480684101707202e0c402e37dde46bb708ce01718c02db780db6b01b6ce016d8c06da780db4b01b68e036d0c02d31009a4a01329e00e53804ca580994a01328f89851804ca180394201327e0224f804c9d80493a01326e0124d804c9980893200b25a02e1ac02c3180b84b01708602e0ec05c1980981b00d03202604c03408e21466c428ac016dbeee9b5db736700b6c6016d7e6d9aee5935b0076b3954d5f1e9aa805b530076a20169be4c935c5226700b4c601697c0252ee3425bc644b38b495c0252a805a537f04a3038925e791fbb123b6e446ec748cd800b5805963c4e2b789456402ca9a761514d02768844ccfd8959ca1230270d601618c09c2d80685900b0a601a1444401d8750330b805612008c1b009807b6e00f6c4016d7802da9005b4e00b69a01e9a6ff93081384ec4608401edbc03db5807b6700f6c6016d7c02dad805b5700b6a6016d3c02da6805b4b00b68f888d1402da1807a6f00f4d601e9a403d33807a63bfc4c201697c02d2d805a5700b4a601693c02d25805a4700b486f348fdd811db7123763646601e5ac03cb180595b00b2a601652c02ca1a6713b43e2667e84ace409180786b00f0c601616c02c2980584b00b08604e0ec09c1981382b02704604e04c04d3800397000f2a800f9f801f3e803e7c007ad201f1f803e37005c6c00f8bc01ede801dbc807b7800f6ec01edd403dba003b7100f6cc01ed94055ad00ab5600f68a01ed130713e807a7900f4eb8209c402536811a690094ca04698403cbcdfb171c402d299058403c3c81687100d0d201a1840b41c816831 15 32767 6 63 11 2047 23 8388607
def cc_33_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009fa27c09e0468410a63c18ec13a04cc72f10b81252494025008c21e1478019145831504540063c0c301080010000000 0x4d3400996800baec01759802e3f003c7200b8dc00f1b402e36003c650078c400f18401e30005b7600b6cc00ed966e1b2003b4e00769a0169b71e134810a6500b4c201e96401d1e811a3900946a00e8c7160b4805961cb427200e4c40643480586100d07200e0c404d34003968007ad988d15002dae005b5000b8cc01715802dae803b590076a20169771d12c80ea5500b4a201e92405cac8059510070b201a15402c28806845007cf400f5b801eb6803d6c00b8ec01715b1122a005b7e00b6e4016db802db6805b5e00b6ba016d7001dac805b520076a2016d4002536811a690094ca04698402d2ee39259c5e4aa01694403d24a6a169cb02c38ac56402ca881386e00d0d395c18803430e560600270b2016144046b6007c54ca64d00129900843600e860c9a4a801a143299b6008b600094c98d891007c36641060ca40500129732612801085c0170a001a140046b6007c6cc606d801297325928650160c9e0c00421700742864d25cc982a0022da3259b2004a6c01f0d990018004d30629144c8c0d802e1832480c009a68c8a0d802e1800ec2a003d6a9ba8bc01b17009db3005a6e00b4c401697802d2e81095d01f2b204255407ca8816939c8c0b3914144034b00138449ba03801a5a003c2a010824 14 16383 6 63 11 2047 23 8388607
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_50 (Nat.sub p 1600)) (cc_33_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_33_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_33_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_33_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_33_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_33_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_33_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_33_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_33_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_33_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_33_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_33_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_33_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_33_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_33_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_33_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_33_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_33_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_33_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_33_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_33_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x32d139c4ad6f2b161cac18b2b060c4ad5f1f25fca4db329028c7c96f27960c9e1831f257c9897326150c96d931f253c920631f15bc7c54f22859c8a1471f05ec7c16f1f053c7e9671fa51c7e1171f052c4ad571ac69c749b31d060c6b1971b468c6cda31b364c6a91b12a5bc6691b12a59c5cdb71835cc5cd5717161c4a95f14469c5119714b68c52d9314146c4a56f13146c4a56400c5fc4610b11345be317b10169be2dbf0926fc38df30e128c249af09267c329b30bb74c2e0a309263c245af09163c241af09063be2db708139be2d8f05b7dc1adb305b65c165a6f8a6fc129d300c7dc031c702470c08df302370c0291b0136dc020a2f8a63bff156fed6ebfa91af8a61bef1f6fbc71bf0df2fc370bee51af8963be71aaf9a42be613af9146be258400c57bcd156f7129bcc96ef3259bd6586f3257bd0da6f413ebcc56ef3159002d7ef2052bbcd92f0a54bc2912ef269bbe552ef169b975beec47cbb6912ec271bb2512ec171b9759ee5c6eba25aee8963ba41a6e9061ba21bae5b66b96d5ae5a39b995bee6567b964e400b5bb90966e4159a331be8cc6db809f2e0271b809c2e0171b805c2e0070a3319edc57eb715f2dda7cb76912dc259b72512dc159a3317ed9b7db66df2d9a71b665c68cc57b60966d8159a32d7e8cb5eb5a962d447db569c2d4475b50d7ad4169a329bed3264b295f6d2170b295d6ca46eb28dfad0265b28df2cf37cb28916ca129b36912ca02ab2f1b6cbc65b2ed7aca028b2a512ca026a329aec1c7cb071b6c8270b07196c1b5eb065c6c4c6db16982c4c65b12d7ac1970b091b6c3260b09196c235eb061c28ca67ae75f6bfa7cafe5c2b9d75ae71babda7caf65c2b9b76aec9b6bb26caec586bb160ae6dd2b9a3dae64a68ca63ae11beb8467a32986aed7dadadc2aed75abb1baaeb79ad24d2aeb71aba516ae93eaca512ae81aac11b6b1260ac1196b035eaba062af044aba05a8c96baa75f6ad370aa75d6a9c6eaae4d2a9b79aa6dc6a993eaa64b68c963a9f5bea7d67a9f1be8c961a8a5aea2963a8a1aea4836a920d6a2869a8a18ea301da8a1868c86ea321ae8c863a491bea0259a491b69e270a785c29e07ca4919e9c261a709829c06da491969b57ca4917e9a37ca4915e9235fa48d7a9226ba5d1ba97245a489a692263a551ba9523da4898694014a485ae92163a4815e92047a3218a91259a3517e8eb6da3adb28f024a3a9868d457a34d7e8d357a3218000b57a2e14a81b6ea2296e88a53a2256e88953a2214a81b6ca1d1f287244a069ae8647ca0698e84c7ca125128196ba0f1f281963a08dba8236ca0618a77c669dedba77b569f696e7da539f656e7d9539f614a7b3569f24a67b2439ee4fa7b1439ded5277a399de8e277a349de4e6779389de0e000b539c8dba762449c89ae722639d25127216b9c858e72b6e9cadb2720629bf19a6fb6e9bed9a6fa399be4e400b4b9ba14a6e3559535ba54d6a9aedb66ba609ae58254d669a89226a14895358a6926195319a54b6a98d5a26746e98d58265e789979c2631719915a26456098c1ca63070952d9e5c26f9860a25c26b9805c26007097099e5c26397a0625c16b97058e5ca699729865c062952d9a5b15995297e54a539669f258467962d96582669529465495395a5f255467956db65516695254400b4794edb64fc5594b5fa4fb6793ed5650467942d9a5014693e56400a5f93a9b24d465936d764d2648b35be4c47d8b359e2cc6f8b31ae47b7e91edca4787e922dc24787291e1c22cc6791519245245914522450488b318e442448b316e4326c8b315e3fb55906db63fa55902932401468fe5662cb6e8b295a3dd768f71922ca4f8e91ea3a4768eb1923ab648ea9923a37e8b291e38c648e2d9230d6f8df1c230d678c316e30c578d6d3a30b6a8c2d9e32a6e8ca98a3286e8ca18a30b668c2d5e3094b8c250e2ca468b28fa2d46f8b51ae2d4678b71922d4638b24a400a5b8aed5619c6d8aad1e19c6c8a6d5619c5f8a39e22737d89e8da2727086715e263548931be2557089319e19b6d88f5f219b5f87f1b21fc5d87f1561fb6c882db21fa7287e9c219b5787b5c219b478695be1a5678691be1a46786e5b21a45786ad5a1a14686658400a578629120946b85e0921607285a0921607082519e14a5f85295e1426c824d9a0925682493e0924784299a1094b84250e0924683f19e0923e83a91a0923d8351ae0d4678244a60c2468240aa0b3578240a2099468264f20902600294e0805281f155f356e81a911f346b80a9fa02a7c80a9da03a7c80e9d20287280a1c1f34677cd155f336a7ccd9a000627fed55f326e7f8919fe1287cc9a9f32667f2919f32627cc93df32477d51adf546a7d519df8d6e7e2189f54667df1a1f53677d49a9f52667d452df51437cc919f3c6b7cf19df312900292dea56a7c6d15ea5627c15e9f05727a8d9dea35d7a89a9ee17c7ab19ded36d7aa599eb46a7ad199eb3667aa519ea15100291de83667a3159e836476d5bde735478b5b9e2b7e7951b9e545e78adf1e2a7278ed51e356e78a9c1db56776cdb9de46f7835f1de46777f5f1de45f77a9c1de45776cd99db35676cd51dbd6f76f59ddb1390028fdd9465764d99d92666f35bdd756e75d1f5d727e6f359dd5d65756da9bcc6f74f5f5d3c6e74edc9bcc6773f9f9cfe7a73f9d9cfe7273f5d9d056073f1d9bcc577391bdce4676f2da9ccc5f73315dbcb666f29b9cb46f6f29a9c9c5f72715dbca666f2989c82466f2969bca566f24a5bc82a716d55bdc5f711179c436d6f715dc34556f6d7dc1c6d706d79bdb576f95b9be56a6f9599be5626f9199be3666f6d1dbc8286f209800a3b6e71a9b9c686e6d95b9a6a6e69a190d6f6db5b9b6c726df5b9b6c706dadf590d676d6d91b256f6c959db43746c8d6db23576c8d2db23476431a990c62643169ad5656b51e9ad4786b51a9ad4686b49a9ad268642dbda557d6951e9a54726951c1a546a6a6d15a5468695181a7b6869ed61a536e69b1a1a52726971a9a5270642d9d9d67e6759e99d67668b1619d6726871c19d576680db1a03606751e99f368674dd99d2626769999d260642d5d9c26465d5bd9b47065d59d9736f65cd9d9926c65cd5d9724d65e971972376429a9961646455bd9517c64559d941646451bd9317c64519d91457644da99116664250400a3763c9998f2646075bd8e2546315b98c37e6309f98c27c60759d81a6e6171bd85c6761717d85c5d61715d8746e61d1798726e6171558596b61658d81a6660695981a3e6064a58245f60b179824576064a000a336031955456f5ff1f5545675511bd7e4765511ad7ba725f25c17b87e5ee1c9544675e5191793485e45157914455118d779455de5115445b5d39e1761555d39c17496d5d25b1544575ced595436b5c6d597224a5c64d1543635c25716f3565be9296f134550d6d6e376550d2d6cb765b24d1543435af1b5541575aa1296a35d550559685765a31b16816655053d6647a5991d96616655051d6536455f5bd6447055f59d57c5b58adb157c57584d996134e55eda957b6757a5895e86e57a18957b665759e15d67055ed5d57a6b56c9515b24455e98d59a5c56695157a5b55e92d57a4355e8ed541465531bd54c6b55319d5546455318d5413e00256d531445111ad5207251119d5035654292950134510dad4f376510d2d4db765364d144343532d754415651053d441475289514a24451c9ad4724b51c90d4723b51c1394704251051945c6b51719d4413e5125194412d00254d3746b5025f9409765045f1411745021c9374674dc9a93eb554fa9613716e4f45193d13c4dc5a9371664ee519371624e51a93a4684e4d9d3916a4dc51937c6b4df19d3713e00252d34c654d29a93496a4d259912d6f4c95b93247d4c85f93217244b59d30d654c29a912c6f4b75f52dc6e4b69c92e1704b61f912c674a79f929e7a4a79d929e724a75d929c764a698912c574a2d5912b6b49ed5912b634939f924d65492df924b76492d5912b5b48f5f912b4b47d5bd1f56747d1bd1f46747f9e11fe7047e5b11f45744a9a91e25844a5b91d1644675bd19d674671bd1ae7846b9c119c574665191296a4635f115c5f45715d15a5b45694d1627c45692d129664525191296244a5691295644a4f80093b444599111643fd5bd101544395b90e2724385f90e17c3fd59d0d1343fcdad0c1343fcd8d0b1644219f90a164420df9083764229a9081343fcd6cff16e4031bd0657c40319d0557c40317d00c574029ad00a6340296d00a534049f10127440292cff1663fc558ff13e0024ccfe4653a55bcfc56e3f11f4fc2723a559cfa5653e8da8fa1663a51bcf757d3dd1b8f73723dc5f8f71763a519cf3e7e3cf9e8f3e763cf9c8f3d763cf1d8e94573c91bcf24673a4da8f13663a4d08ef56f3bd59cef36a3a4928ee3553a45b8eb36d3acd7cec36c3acd5ceb13a3a4598ea35d3a4558e91460024ace816c397194e5b66396598e635d39659054d6f392550e1d6e38e5d0e1c7d3865f8e23653865f054d673825f0dd565374da8dd3663745a8dd166374594dd1641531bcdc1643655f8d947636a5b0d9466364514d91441531acd81643335f4d71543331b8ccb7e332dc8d53703329c8cc97e3325f4cc97c3325e8d1a60346580cc9763325c8cf17033c1f0cf0743321f8cd3703345f0cd1743321c854c6732f1f0c65763191f8ca16c319198c8466320578c8152319190c614531b198c614415318cc517c3075d8c41643071f8c1c76309198c236a30651054c5b302590b7e7e2df9e8bf17c2df9d8be1542df9c8b7d762f2510b7c7a2ee5f0b7c762dedb8b796e2e1598b84662e0da8b83662de5b054c572cd1bcb61442cd1acb517c2cd19cb3c642ce510b3463152da8ae45f2c65f0ae4572c35f0ae35f2be5f0ae3572bb5c0ae347152d98ad3642ad5bcac17c2ad59cab366152d38aa366152d08a94651525bca806229ed545496e28b1bca2c6b28b19ca546428b18ca296628cda8a336628a5185496a2851f4a116e15259c9046f24119c9045f241174904572751b89d45e2411549036f240db49b47c240dac9a47c240d9c9936c2631d09036325f5f09035f25b1f09035b256db090357250df094354240d4c92b7c24add09034b2435e090d70243190903471525988e1542385188e1441525888d1461525685495621d5d88747e21d1d889c64226dd08717e21f1f087b6c21ed908717615253c83c6f20f19c84b5d212d548396620e5185494a20a5907b57e1ed5e880d7c2025f07b5761ff1907b5721ed1e87b4761f71e07b17e1ef1a07c3541ef1807b17615251c794681e5190793641555bc77c7c1df1c0555671dad905546f1d75f05546b1551a873d7c1cedf0554671b15b86c46e1b11886c36e1b0db4703601b09b86ec6c1bb1806c1621b01b86cc6c1b31806c0621551986b36c1a75d069b641a6d705546315516c5545719f1e05536f196d9865b56196d385536a1911d064468154d9c5fc6d17ed645fb5117e9b85fa6217e5885f86e17e188553661771a85dc66176d985535a154d5c5956a16559859466164da859366164d245925e154d585736a15cd985724e1549a855a56156918552661525180092314319c50b6b14ad74508561421185083e1420b80085b12b19c4ab6b13ad744a85612a1184a83e132d5c4a83c12ed5c4a83412a0b8008531241f84907611719c483551161b8458661161184583e1160b80084b1131943c56f10d1f44347c0f159c3c46f0f119c3c4570f0dac3c3630f0d6c3c06e0f01983c0560f00f83cd6f0f359c3c02e0020ec3b0640bf5bc39c7c0e61f02fd670e20d02fb6b0de0d02fb630da0d02fb5b0be1b83426b0d098c3425b0be1982f8560c896c322430be1502f83e0c15bc305670be0b8008330bb19425d6f0b71f425d670971bc2b87e0ae1d825c6709715c2a3550961b82836d0a2db0283570961982735d096158258460960b80082b0931941e56f08f1f41e5670791bc1e46707915c1e06e0781981e05607d5bc1f5670781181e02e00208c1d06c06f1941c35d06e1900156f06a1d01947d066d941907c00559c180640051bc1607e0581f01607600519c1506c00515c14034004dac13034004d8c12034004d6c110640415bc1056700492801232038d940e3550041b807b6f01edb407b6701ed740b36c01ed5c0a35e01ed5407a6b01e98c07a5b01e4e80106601ad7401056015190053640095bc0447c00959c0336e009198023660041180103e00204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 1627 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_50 : treeBlockF 1600 1627 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nj_33_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_29 (fun _ h1 h2 => treeBlockF_at nb_33_30 h1 h2)
theorem nj_33_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_30 (fun _ h1 h2 => treeBlockF_at nb_33_31 h1 h2)
theorem nj_33_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_31 (fun _ h1 h2 => treeBlockF_at nb_33_32 h1 h2)
theorem nj_33_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_32 (fun _ h1 h2 => treeBlockF_at nb_33_33 h1 h2)
theorem nj_33_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_33 (fun _ h1 h2 => treeBlockF_at nb_33_34 h1 h2)
theorem nj_33_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_34 (fun _ h1 h2 => treeBlockF_at nb_33_35 h1 h2)
theorem nj_33_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_35 (fun _ h1 h2 => treeBlockF_at nb_33_36 h1 h2)
theorem nj_33_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_36 (fun _ h1 h2 => treeBlockF_at nb_33_37 h1 h2)
theorem nj_33_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_37 (fun _ h1 h2 => treeBlockF_at nb_33_38 h1 h2)
theorem nj_33_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_38 (fun _ h1 h2 => treeBlockF_at nb_33_39 h1 h2)
theorem nj_33_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_39 (fun _ h1 h2 => treeBlockF_at nb_33_40 h1 h2)
theorem nj_33_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_40 (fun _ h1 h2 => treeBlockF_at nb_33_41 h1 h2)
theorem nj_33_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_41 (fun _ h1 h2 => treeBlockF_at nb_33_42 h1 h2)
theorem nj_33_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_42 (fun _ h1 h2 => treeBlockF_at nb_33_43 h1 h2)
theorem nj_33_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_43 (fun _ h1 h2 => treeBlockF_at nb_33_44 h1 h2)
theorem nj_33_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_44 (fun _ h1 h2 => treeBlockF_at nb_33_45 h1 h2)
theorem nj_33_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_45 (fun _ h1 h2 => treeBlockF_at nb_33_46 h1 h2)
theorem nj_33_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_46 (fun _ h1 h2 => treeBlockF_at nb_33_47 h1 h2)
theorem nj_33_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_47 (fun _ h1 h2 => treeBlockF_at nb_33_48 h1 h2)
theorem nj_33_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_48 (fun _ h1 h2 => treeBlockF_at nb_33_49 h1 h2)
theorem nj_33_50 : ∀ i, 0 ≤ i → i < 1627 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_49 (fun _ h1 h2 => treeBlockF_at nb_33_50 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 1627 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1627 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_50
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3940589696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132936 * 2 ^ 32 + 3940589696)) (12 - 1) := by
  rw [show canon fullMask (3941132936 * 2 ^ 32 + 3940589696) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_87763

theorem PEqualNP.Outside.L_meta_87763 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3940589696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3940589696) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87763.table2_from_lowerBin (3941132936 * 2 ^ 32 + 3940589696) 12 PEqualNP.Outside.L_meta_87763.root_lb PEqualNP.Outside.L_meta_87763.wg 17 rfl PEqualNP.Outside.L_meta_87763.wfits PEqualNP.Outside.L_meta_87763.weval
