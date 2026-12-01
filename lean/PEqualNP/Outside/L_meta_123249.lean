import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123249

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

def m_0 : Nat := 0xf000f00
def s_0 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_0 : Nat := 0x1000700
def ep_0 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_0 : ep_0 = edgePack 0xf000f00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xff00ff00
def s_1 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_1 : Nat := 0x11003700
def ep_1 : Nat := 0x26000000000000000000000000000000040000000000110032000000000011000400
theorem epk_1 : ep_1 = edgePack 0xff00ff00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_1 : KnownBin bds_1 := by
  intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_1 : ∀ b ∈ bds_1, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_1 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 0 bds_1 (dagTraceF m_1 s_1 4 f_1) (cur_1 0) s_1 4 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_1 g_1 ep_1 bds_1 0 (dagTraceF m_1 s_1 4 f_1) cur_1 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_1 : LowerBin m_1 s_1 g_1 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xff00ffff00ff00
def s_2 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_2 : Nat := 0x1f005f11003700
def ep_2 : Nat := 0x40000026000000000000000000000e000a0000040000100000110032000010005011000400
theorem epk_2 : ep_2 = edgePack 0xff00ffff00ff00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1), (m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_2_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1019a133406680cb05920b1426182a53d48068815081a0033e067414d829a033402640cc8099013202600cc0090111c0a38046027a2453440540001 0x2005c00f82a00780f000306801b03c000c1a00060d000803800192a000493000207800802400413c00040a00b897805a4a402c24a01512300068e800346c00092e000496800249402e24402905e01282d00901580440a402104e00e825007011803408400183e00c81e80600f0003074001836000c1a80060d0003064000826000412800207802e03a00d01c006096005411001627800a13c0048960045140010258001938000492000205001a0680093400060a7002c508014274008136000c95001c49800103c00081d00209e000205000827800181400a12f004c948024494010246000d1d00068d801e27c00e13d00309e00144d400626400092600049280020b800105a00081600040a80020504248be20d45b10422b880514c0036be1fc35b000dab87dcd4c00369e1f034b000da387acd0c3ce4be1e125e0ef92d876c95c3b44a61ce2520e6127872c92c3824941bd2470d712306a890c35247e001a3b000d1d00068dc00346c1a82330004af869456c0012ae1a31530004a7867c52c00128e19a14300049f861c4f8003276000937000c9986044c800125e00092d01789580084a800124e17e12600049285f017c2da0bc16605b0a982d053415c2040ac0fb05307782903b413c1ae09c0cd04b05c82502d411c14208c09304302c821015c0fc08e07c00183b000c1d00060dc00306c04403301881900020bc00105c00082d01780f805807800403bd8434fea69a5f300d1f5a2687ab324fd38925e93891f3f64879dd23fcb511de5048df16646784c14fbe00a5db3051ebc828753613fa2109dcb0c4de25426707312f81a095be9c49dd48246e5c04f6a6825b23411d7e2086b8003f51981da77c0dcfe606665002f2eb01594f809c9d004646b01f13900d885805c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_2_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81702b1d60ac1582b0560ac1582724c19429c920986284500a0140204400801002002103086004400400000 0x1f8263e0447a038e0171b82a3603c6a038020d0040a01a3a0346c024f4049ac305e820b500159e0293b04e74094e4119a0210183e6607a060b80c168181e6403a024b0051e00a346029806510049a0083c01288021115a280084c500989c111301e01834012b88c0f00c1a00934 11 2047 5 31 11 2047 19 524287
def cc_2_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc22c20c20c20bc381e8006e96c16a16a06a06a06436216015e15e05e058358056154117f1220e2026020020001000000 0x5f054008245c0545b034008149245e914528f25e8d2528c24d8b24a88246852458405e8305d8205c7f05a7a05679055700546b0526a04e6904d6803e6503d6403c0183a018366103501834340326002e5e02d5d01e5a01d01a4800a3801a34581400093c0313001848330400183442234362345324c52244009284225000928362384d25c4c25400928009280093401b5e563525534a01b465425e5125a502564f2524e24e4b24a4a2464924201a3e3323d0193a0193901936481310192d0192a009290092801926019250092101839018310082d018290082501821040340182c0413c008144624c3314c019440183c4502c0181c4203c 12 4095 5 31 11 2047 20 1048575
def cc_2_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cc62311176b1580b95c2e162b0582a4fc783c1e0f055249048040200ac5028140300200 0xf8503e340fcd43c34cfa543b14cf6503785ccc0f31034be0b2e01cea503ab40e4d03c34eeed0bb14ee850b993ae24db785cdc0f00c34da0b3601c014e00444ce1733054030d3185cc4151b03cb6070054c 9 511 3 7 10 1023 18 262143
def cc_2_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ce70986609826094650906228818a5c55254132484f3384c22c4b020c8020062180330c0300c003 0xa04509f04c9602c9d04c008249734096244008149e3546915c9c1549b06c9a0649904c018449803c9502c9401c780548e2507e04476054900447c0448e4507b0547d024008447305400824720348a450710548904c874508604c810546703c63034810548003c01834 10 1023 4 15 11 2047 20 1048575
def cc_2_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f07e0782ec34ca90501a0111a20440881101f1be0744e05c0380700e01a1321640c05802e15c00d800800 0x94400824bc03c0183400814cc45eca452c924dc7245c605ec305ac2056c1052c0046ad045bf03e0183a018363a032be02ebd02dbb01eba01db845000a58b7254b62486a05cad0489c040b235cb115c00950af134008340084caa458a94500094ca614c0084cb445eb345ab0456ae452ad34e9434d01a4d4b24901a45ac241ab14d00949a814500941a7139a51310084d1d04900845a4041a3039a20319702c 11 2047 5 31 11 2047 20 1048575
def cc_2_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03e0782f01d87b03dd742d0d90ae25c0b05602633c8498809001c2304600821002004002300200000000 0x944dc45000a4c00844ec35eeb35aea356e7352ce34e6934d01a3de623901a3549231e415ee1152e014adf149db146de141ab13ddd13a0093900938db136a813500931da049d90410083dd8039008351a031d202cd64500084cd102c9d04400a4400824d2340d1244d013c008146f05c810543603c01834d5354d415cad154d303ccf02cce01cb2044cb244a6044c84500084cc503c01834c402cb235c 11 2047 5 31 11 2047 20 1048575
def cc_2_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4332c4ac5b02b1ac2b0ac2b0a4a909ca709497e58506400d3304c03006618060144411002204401 0x7f13c004142103c00c347c96c801647f83c7e82c7e01c00454004247881c7983c00c347882c004147d05e7c85d7c04e6084a7b846358427b03e00c3a00c361e0327a82e7a02d7901e7801d4fa4477258006485ba446a05834850600443f34c71950005385895c74a3800e340053857934740380043472a443e34c71b58711344493443144 10 1023 4 15 10 1023 20 1048575
def cc_2_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804a0a501280901480210d0808404105c12dc16c0b601a82d40680b011800bc15e02e05586ac05602b01406a000530200082001 0x8f09246c0a2384691b1349011d47c8da1e2751d1368d01d4640d8e46812334e719a4c88d0a42683183408b8a74585361c27515136878a0444532224990f340899a8448d32202b90e140851a0428d02186a10b340849280021720c0790502ca5a2f3f1176946bd4935da41ae3acd65606ab47352a29a8cf4d427669b3934500d2e944964034ab382519b124cd4906582bd3415d004accc45565c2a400951004a84b053a5229326142920a0c505021a275081360042e894164010ab0705182024c0c106020b800824 13 8191 6 63 11 2047 21 2097151
def cc_2_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb05fd785b36c192641905c9705c1705c1525414144d0134cc12c4832008018860144411002208002 0x1190409e1a69dcd168847543236968a74ac52650285251418c0a05084ea8226d3f03a9f01b43c502786a10e1408909c205142742a001a5c9b8944ccd72646a07c140981ae4bcd42542807c34c005ae4a8d325a4a07c12c3e1a04ad140012b92a12c941a849c5724a8a07c34c878a41c84d23c2491c028 10 1023 4 15 11 2047 21 2097151
def cc_2_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408218208207e27e07c17c07827807614b64a04814804804613683603032a32a02a02242201090e10a2081061041002 0x2bc2714c05400c1a1080f20a0a8008240040a59497ac84a56324ab012357c15a960ab5d04e61825570118fe0855b03ead01ed640f00307401836ac01a8060d0820655702eab016d5407aa803b4f250a7a285491b2a28c15026c00530538941f40d94b05880028002172980790502c3f1ae4c054246280b235c968ae4bc542442813c45c409aa5188e00346921150898a44245115e26800834900a047c502800510f140851a04704c2804691a140 12 4095 5 31 11 2047 21 2097151
def cc_2_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8298017467217207016e16c16c06a16a06a068168066164164031a2c22c02822422212201471210e20c10c00c0082004 0x147c01a320049705c4b40105d8002dbf8160020780103b2a054be930540970014a16c0687c83057c150de8a97a150379ae2c4570034a800954b881e002152ce8bcf945dbd9aede4d556869b78349bb9a2b9cd06ec4b37525100d26dd09240348a4f241b98acdc85466829a00949988a2802506e00b36f05100426db81240108a220418082a5ac0f2d60b94c0548282a002090010296c16ca58b25a8130030896903cb401659c0724e0892a05400412578092c48a16104c591ae1f8d40012a12a140 12 4095 5 31 11 2047 21 2097151
def cc_2_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05c06e01700a25d1028813c29e04f026853019804a0a50120290047062850c2801bc11c866603201804c006002e0805c000000 0x19e450ce9aa670530032889813ccd89a364171440a81a01c4a00c2900519c02199128cc0146584a32a05001a4400c9c6484900327190124c709a635140034980413400c960108c0032500083c00c9701c4880105c0082d021180064e00124801b5ecb9a9650d280368c00a5d0052a8029340148a01a3e0051ee4c57b222a58f14ac60a30064e8032720193800c9b62c4c40125a0092a00493628497122480183a00c1c8060d88c06200826c40128020780103a01a34c1a2861897b0a4a58424ac11230068e80346c0093e0049e8064b4062540192600c929600f4030740183600c1a8020b80105a0301d00c0d0060580302a01814 13 8191 6 63 11 2047 21 2097151
def cc_2_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01e08de1dc1d63d22d20d01d00ce1b2eb01ac2ac0aa1a817797417026e15aa5243ea3a23a026a260168160122120009 0xb44e02b46fd58364491ac240080946f81718e090850405c22e2e0d72c40b10b0548601a6cd173620b9b812c851a06885273c283b713adb09b6344bb06244dc04e6b024a28109400836203ada81b0ac0782203ad2128d9a283444a3628a000b44de22f6ed167748a5b9451da2286c8d3b5669a01a4d00d228025340128ba1139ce898e304bb042456005a8402b6c013b5e09adb03e6a81ca200c93c0622a01e0800ea5c4a35a8a096128004126b0d535647895128004923781714a0a80082c4a0140020919c04001a340049e00c4c00306801a3cc58a61144a0012484804c00c220020b0030500082400c105c41720c0a9a714c00ca25a44f34c2697006c82032094072ce0316e0147e0083fc4f3482696f06c81832088071f803107014b380868914001299a13546989e6804d1b40b8a30540e80e338061b002894010 12 4095 5 31 11 2047 21 2097151
def cc_2_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40d40cc4b8ab61b41ae3ae0ac1aa1a62a60a41a40a216bc6816044ca4a14a04814804424404024004000bb0a0005 0x3bc8d9dd460a81367701b3a86d8131387e894002492e40d924064004163f00a00104967020718261f0d01704888e050ec022758d03aa0a8b84508a82a7484f2544a9d9459eba28d4097ba84bbc624ae99230068e80346d9113ec28990024b7a2255d012600492df4176c80b526056a702ac50151c209c8d04200416d900ab9e04c00825004120b40782603a00b405b922324161180a1cd044d91aa0484e19e250009246f82e29c15001058ce02800412250082240a9c90448702a002091a2489c513ce522f72114b8e4bdc62525b9236c89140347401a36c789f6104c80125bc412ae1893002496c60b50d056700273b81356c08a8b04200416a2c0ab8404c00825004120b00782403bb3258d69280444a1900b087050 12 4095 5 31 11 2047 21 2097151
def cc_2_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21b20a289e29e098398082b7e27e07e07e07647606496216206206205665605414c44634414213e23e03a2172122009 0x6152002387fc8d17606c4d81905103c7f80e1fd0341040c19913c0020919813c0061704203c7ec8e1fa23465c5317506c4d41905604c0061104f03c7e40e1f80340f00c19613c0020919513c7d0171f30540d80f1f62387d48d19414c1541300184412c0f1f20387c40d03a030002091ef2387b88d04903c7b40e1ec0340d00c1d61407a8d31e934075454015018750980141287a0150e505c758d31d535c794901e334c054071e045e751175bc34d798d1401a4d0069140094d0025159312e6184896505a4b0159e4046788114e403e23c0c82e01e0500752a054002091e023c5a04a0009245cc1b1290640020b167028002090fc020 12 4095 5 31 11 2047 22 4194303
def cc_2_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9601280a50049819301102e20043813e927c00ec19c822e165a04b4016802d004c1c9801183220242046440c8018022c085408a80100a04380010000 0x8791400094c8711422156888158000a5c07496000a5487c9421d24886c9002a12c0021721a0508604f27045f9b916e6a45799114c01b5f006d6c01b57006d4c01b4f006d2c01b47006d0c00a5f00297800a5b97496800a5700295800a5395894800a4f00293800a4b93492800a4700291800a438f490800a3f0028f800a3b0068e800a370028d800a330068ca3815f8d856e2d1578a454e2414f88852e1914785c50c0193f0064ec019370064cc0092f0024b81612d00217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082e0020b40081f0020780081b002064008135f8048008111bc1721503c0060d0b234c002501bc25c718941ca2485ec1b13b0642d01721405884c150c105033012092040002091d9260844922102443ac1320f0488381107f0405e81713a054002090b115c2041520c26c82c9820a06c30c1a0b00648241817905c4e4150008242e0d40cb0483a00507e340760541c91482bc4d00083481cd2001b4475c981c825881892205244810520009443281609105039c132030488081106b0404dc15000824 15 32767 7 127 11 2047 22 4194303
def cc_2_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9005da5c05a15a05a04894804614604034004003c23c03a13a024b2402212201c31c01a11a01a00a80a0062060003000 0x93117a4a452006d3401b4589c9361b24592457a4815a91455a401520025380094d0064f80193a0064d8019328fc4b81a12a87c49a3e1220021340084500207400819002054008110025523c2688ec98000a5c8e896000a540889402e12c8e4160008548dc4f2322588c09422c1508c91400095c8c11423546c8d118000a6c0949a000a648cc982312588bc9422b1500021b22e0608b11422b2640b48f22a13c0025122825889c94000a4c89892000a44068902250480021102c23c88c4f21e2588709402b12c 12 4095 5 31 11 2047 22 4194303
def cc_2_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd61a3aa209e29e09a29a09a063c6016005a356256052250150019c1801801231201201201200c30c00c00c00c0006000 0x31626345998514401b5d006d563c25d8c4954009560025565f14e94052a5e1469205080193e0064e8019360064ca5712e0944aa3a1269604880085d0021540081d0020640081500204401b4400251000c509185025c45996d14401b5d006d563b25d8bc9540095e0025765a14e93852a591469005080193e0064e8019360064ca5812e0884aa3312695c4880085d002154008290020840081d0020640081500204400944006d1254244002112431489041224612c94449000b5c95517a53452006d3401b458a09361d24594857a5015a93c55a4e152002518009450064f80193a0064d8019328f84b81d12a89849a3f122002134008450020a4008210020740081900205400811006d124b24400251000b5091c572461509104f00193490c4b24212490406000814 12 4095 5 31 11 2047 22 4194303
def cc_2_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9037202e405c80b6076c02d40d982b301620a789c11c2fa65e00a431480230c440484090801b0c36006410c8015082a001c703010600060c0c00003 0x1181e27c05c4f60a80780f00d81e0008344ec0389d80f00040a001a3a00346c0064b80189128305e5000b49fc1593f02927d04e4f40949e41193c02100183e4ee07a0600f000c1300182500303c9d4074a812f1e02523564942dc91800d1d001a3600127c0064c80049681712a00124c0024947d02f0fc05a2be0ac59c1483502709404a18008c33810800c1f00183a00306c0060c80041700082d00103c05c07633a2fc6145b8b68af14914c00dafc4d35b0036af11cd4c00da7c4234b00368f0f0d0e1d92fc3625e86a4b70c895e18929c2a25285249f0a092e1092541e24781a48d02890e0491f801a3b0034740068dc00d1b4082330012bf01056c004abc0215300129eff852c004a3bf814300127e0064ec0049b80193300125efd04b80049680092700124a0bc48c010913f205f7cc0bcf7816ddf82d3bd0577460ace7414dc802938d04f6ec09cdb812dab02535304768208ccec10d9282132403f61c07cbdc0f55b81e00183b0030740060dc00c1b29f03550c068a100cd3a01900082700104c0020941780fa7301e00403a0029713892c000a5449c4a0954921261202632684b84c000293137924000a44490480918481288ac000a6c4a04d00029913693026c16c4d62c090c481208082621584a829092c501210982693480036889849a12d9302532584944a000293134124000a4448048099c521330a226504800108800251000da226224400108890c4e13009a241038 15 32767 7 127 11 2047 23 8388607
def cc_2_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x880440220110084142021010808403c19e00f007803c01d04e807403a01d00e416c1b601a82d011940a0818e0c00600300006000 0xa705729b150a648e001a34a604e297134a580e000834a48d7291350a245028c458a2d14288130a24d0288244a78d3e9d34ba68d1e9534300693c01a4b00691c01a430068fc01a3b0068dc01a33a5053e9314ba4051e8f143a384fe8d13ba284de871330064bc0192b00249c0192300213c0184b00211c018430020fc0183b0020dc018330020bc0182b00209c0182300207c0181b00205c018139d84f0008149dc5300194400c4b01904c0060d28502c0060728204ca041102603c 13 8191 6 63 11 2047 22 4194303
def cc_2_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc205f0af81781bc05d06b8caec5212901480a014a1a5012809404a0220d082840400a000f827423a01d00e806833401a00c82019 0xbc03caf80d00182c034132ba14aae45180083d0020d40401e002076f634fbd4d2ef2347bb0d0eeb24fba492ee8247b8c90ee223fb808eedf237b688ced814fb5c52ed3147b4850ed013fb3c4eecb137b284cc0092f0064ac0192ab2449ec8126b1c48c0084fb1412c00847b0810c0083fafc0ec00837af40cc0082faf00ac00827aec08c0081fae00781901b00205c3001301804800944002112a904cacd1400084caa00f2b004cabc112ae03c002572ab03caa4d02a81440024d2a605ca94152a403ca840f2b625ead494ab424aac891801a3a0028d80192e0024b40092501448ab105eab416aac056aa814aa704ea8c12aa2046a801080183e0640f41803c002098008250060780501d 13 8191 6 63 11 2047 22 4194303
def cc_2_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa050281408b441f6f1783c1e0cd60b0164a954285407d3c1707831180884020090402002 0xb78972dd254b704a000924b6c0a000824b6412000844030042ba02cb58d72d5350002172d4050ae40700b020b440e00083402808009010b39162cd450002132cc040020040019280020f00403001c0400192e0064b40082e01c0880192c3cc0f2c6034b100b2c3024b040b2c0024 9 511 3 7 11 2047 22 4194303
def cc_2_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0798730660b8b702c125a4809012024040480100200400800a3140280408801002004008004608010001000 0x55c0d2c30496c81c0029a5f8172fb0a950834b0012598072a40696881cc352f61694b0949583a460071d60c8db0425c0052d0029281c48b030bd8005abfc2b5fc14afd09d7d04abe4235f01080186c00c350061a0010980084a1801e0380e80c072f42b979950bc51c5e08d2ef27177134bb41c0010d2ea25000524b9d265cc912e525000524b9014001092e125000524 11 2047 5 31 10 1023 21 2097151
def cc_2_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41d202709341980cb065812c08e246062831018804402008f43275100c8003821c00c085822030c106002821400a00500088001 0x1b234b844a31f1240788d2dc128c740a00082408c920009240989431824cc5c910009240f40a01b2380024901e240c4897311254002490350280028d27602800209001b5ec8cd6801b56c80d4801b4ec78d2801b46c70d0b1b25ec6896b19256c5894b1524ec5092b13246c4090801a3e9dc8f70f13d0064e8019390064e0019360064d6c71310024b40192a0064a401926002494009240064840083d0060e4008350060c40082d0060a4008250060840181e03c048009440021100c01cc300900b01cc280900a01c024073084500021300801c0060900701cc140530204cc04112ab034b500700095c 13 8191 6 63 11 2047 22 4194303
def cc_2_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c28a18627497217207017006e16e06a26a06a06436216205a45815805425405215015004c22160e90a20a00a0005000 0x60f0018340020b2d113c0020532d15ccfc552f814ca805133e04c0061133d034cf00b01d01c91c11339024cdc093354500021302804ccc80f00183491c5732f03c0060d2420243a0070008440060d32701c06c0f00082cc9c0f000814ce897b38252cd892b34246ccc17b3105acc015b2e05208413b2d04dcb00fb2b03dca80f00183a0060db290350060d27803287c09b2802536007b2601d00692001a440068e000a34006120018449dc1000183403c07023234ba84a026234b944a322124c840a000824 12 4095 5 31 11 2047 22 4194303
def cc_2_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e09e09839809809239208e26366206015085004e14a24a04244014004003c23c0382380380380342321320038020001 0x35e05cd741501e03cd6c1735a03c0020b35813c0020536d05edb01776b05cda416b68056d9c15766054d901481c046d201176303ed800f75f03c0060e801836d700d4018349e80ca26026d64094a401ed5c077554500b096000a54d509102105cd201233f040be40f2a203409cd100095c9185434f2380068d2431380020d027348d304d34b038d241700084cd1514000b400021335245ed4516b50456d3914b4d35ed28d4b4834e074d3401a4dc5092401a45d1c9040094d8fc524009458f85074613dd104d40084d250124008452ec10743039d080c74004c 12 4095 5 31 11 2047 22 4194303
def cc_2_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a42a40a21a01a009e19a25df5825805044c24824424022ab2a02052002001651601031001000a30a00a00a0005000 0xdf91433724cdf11400093400291000a440021138c45ee2d14b8a35ee24d6b88356e18d481a34ecb4d3401a3de148e401a35c408c78315ee0054b7f14dde852b7d146dec5140093dde84ea3f139de44d8009350024d23e131de0127770410020f45d0390020d4ce031dd017340044dd013349044bf00f2a6034bec0f2a50340060f001834b000f00082cb304f000814dd457348154be8532a3144dcc1b372064dc413001844dc00d36f02c0680701f054d241136203cd780d35b02407c15027044da80f0018349440902005cd840f35d0340801736503c0060d36205cd8415001834d680935801c 12 4095 5 31 11 2047 22 4194303
def cc_2_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8026e96a26a06a06a06436406216206205c35c05823523212e21e81e01a21a0181142140086080080061060060022001 0xb644f000814e705b3a1164bf8532aa144e8013001844e7c0d39e02c09407000854e5409001834e500939201c08c0f39505ce500f00082ce480f0008140a417b9c05de6c13b6404ae6811b2e042e640fb9803de5c0f00183a0060db960350060d27e0328cc09b930255b807b9101daa40938f450aa00938e2540b092000a44dd41632d050070112fd03ca9c0d028344e08540009340a0d4246150e1c8e001a3490c4e0009341b00e000834e1091382450e044d000b44 12 4095 5 31 11 2047 22 4194303
def cc_2_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8207287206e26c16c06446216206205c35c05c05c05a15a05a05625415405405025005004c24a14a00df0c00a1062003 0xa6c0b4983be25c0a41b3bb058e84142ff03cab00d00085cef01301f454ee48e001a3490c4e00083407cd73ab148ed84d3b5038ec4d7000c50eb8d400095ceacd03aa15cea0d43a7340002173bb45e095177ba35de24d6750355ee0d47b7349ed0d0401a5dc6896401a55ecc947b215e0025740095c96056400955eb054a57151ec053baf14deb4517ac142ea44eba6136002174fc05900215555051e94127a4041e881700183c0060d39505cb0c0f00082c 12 4095 5 31 11 2047 22 4194303
def cc_2_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x80b7c27827807427216c36a16435a55a05a05a05a05815045004a34a04a04a04a04244204204203c33c038238034201a 0x3e516ceec5930014cab4513e305cf88153e104c006113e0034f7c0b02201c002113d403cf4c133b1024f48133db024f44133d9450980133d703cf44d03d2148f5c51260134ef015027044f280f3c6034f0c093d1340f5053bd3142f484ebd01360a0133c903cf140d3ca04cf2411001834f04073c604cf141102603cf0c1300082cf044f000814f7497bdc252f6892bd824609015bbb055f5813bd504df3c1336904af3811bcd045f3011331042f2c0fbc803df1c0f00183a0060dbc40350060d2800328e809bc202541c07bc001d 12 4095 5 31 11 2047 22 4194303
def cc_2_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6bb60b22b20ae2ae094d9218e28a26b06a05a85a05a05625605225205015004e14e04a21b81621600e40a2062041002 0x2001aa37815c6862a8afc53000ca23ff03c6e00680680704a00c05d01403a020ff5140004a60bc03c7f6068ff0d51bb8ae34215457a298006511fd0260018447f2078cf40d00e80e0ce0181760280680415d01e01515c572058c140f000c1a3f725a7ec4ac002534004a281712e00125a0060f98201eab803c00306a0060c80041300082500102cfd4054bf80a3f326c0014b80b4941f283439c0600480a8c0c0f15881a0203547e0268081141230a8000c547d46a0002151ca81202245e7388bafc4d65f79a8b5234d7dc692fb4d15c31a0801a4d7d84920069158b120beb15d7d22aa0025352c0a48009454ae282fa0165f382880084d1e4092002114b3820ba20547c8098f90171de02a30203c560068c040f15781a00183c0030680020b16a09e000814 12 4095 5 31 11 2047 23 8388607
def cc_2_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0fda3d43d02c84c61c60aecae0ac1ac0aa1aa0a81a80a80a4269e6616225854693e43e03a23a020d1e10aa0a0043002 0x10815a20fab0415248816480002571b78a80101200010b80741600042a01a0506f6098d101116581e28a0340568b80025100042202b35c8282b9040171ec82c3a705482c8b90485420782e3350507a2099004525fe8a0b7e04e71e09ad541159a82141903a83006cc200b5598128b801e02203b0591420a22c4124508208b103d1420ea2f41c4598368a50691460ba2841534e05869a00693400d22c1314e00129a002516088a14001397f8262f60169d302b40e04e00109a00213000422b340426fa07ce380f5aa01ab3403260e05aac80945b80f01001d5120690311414401a40b354058478b2813143822223024003468a144e00049a30f04c0030880020f000c1c0008340030600068f1638260018440030483cc0f20381a000a3c7d02d8e94591628a600194480c0980061120281e3e00340440383f00607900a025010588078f9c5b1d20b22c214c00328900c0f1cf81a02501c2ce03055405011008401450001298002130005222c103c 12 4095 5 31 11 2047 23 8388607
def cc_2_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a14c863d506c830410608104068d3195844ba44f7251528090248023091808a131a132c84a4202008f087803c01d084d01c4007 0x3c0780060d000d1a4412388804690fc4e00049a31c04c003088c400f21f01c43d0344f00610b8981cf0ac000954028240fac1b1d783200085c04a0b0002150110282d803c52806800211016a2f42e45d83a69b0e8d1400d26801a4500129b0e452a1c0a3000945001288fcc175ee82d3b005677c0aa002135ee82543704600108a002111c181f33a03261a05aad8094a800f01401d05a478fdc4f16b826293044454048b580f14901a3ea05c75c0a8b540f14881a43446c8668c00b89b0004b63df1607ec2580021b0128340008640440c0fa4171d682a2d303c5200690b8db0098982d204c51e0888dc0901592238205c0568a0e041318601e43045985e8a20b897a1712ec2424a85a48c0068e800d1b00092d00124af70169d602b38004e670084c2c0f55a81ac2c02685604a7800780980e82a244678290002511bf82e3460540010980741200042201a0405a0078a380d20a9aa01213059e098a341110c0123ab054001288ea81118501e42745e84c8a509497a1212902a24682a48a0068e800d1b00092d00124af68169d482b37a04e66c084c240f55a01ac2302684404a6ac0780900eace03c518069058962061280111206f80b8d141516681e28b034 13 8191 5 31 11 2047 23 8388607
def cc_2_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xca1ca0c62b68b60b22ae2a079659608e48646326015e15a25814884614223e23a238124a2211e21a2181088061041002 0x48c5422e83c0030d23026c8be9822f06c6d21a1a80648b81817903c5340d17883c8b40d17783c5300d015b507e0171db0546981100043c5dc0b14b82476a551a59445da4f14b1340d80501005c0501322a83c0030d178a380038d1219380010d22cb48003d1217a6084c9622c2488ae9122b148001511f786c768191c585c694151c304c8a81222984465c1017603c52a0d17503c0010b01183c0030d000e348a28e22823464613000c446340f22783889c0d1400305ca0f19103c0010b19093c07a0501303c0030d000e348988e225a348944e00053464013000c4462c0f2248388900d13f0305c20f18f83c0010b00d83c0030d000e3488c8e222a3463c13000c446280f2220388860d13d0305b80f00042c63a4f01a814 12 4095 5 31 10 1023 22 4194303
def cc_2_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9015202a405480a30d46028c05180a10542027c14f809f013c067804f009c053801c9511cf2300400c7c08a0b140026044c0080310000a2c0818002 0x47e2380034691f44e23e09a47b0380010687a8d723b9a84750180010291c80723822c46f45090669f208d2e3f9a3c7a34300349e00692c00d23801a4300347e0068ec00d1b801a338f229f1e052e3b0a3c741438e627f1c44ee3709bc6d13300325e0064ac00c9380192300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040c8008170010260020467322fce445b9c08af36914c00daf801b5b0036ae006d4c00da7801b4b00368e006d0e6c92fcd725b9a84af33c94e67127ccb24b99048f31890c00d1f801a3b00346e0068cc004afcc115e0012b6002568004abcbc1560012a6002548004a7cae14e00129b24c530004a580094a00128f210518004a2c6c1440012860025080049f80193e0012760024e80049b8019360012660024c800497a7312e00125a00217c0042d8008570010a600213c004258008470010860020fc0041f00083b00106e0020cc00c1900082b7e80540020a4004138008260010460020840040b80081600102a09c1123501e001834001299074972121284272486a40b91a41623402a364050718098d341117b01e29e03400107807c1523201e0018348604c1198922329223f106c76e0c8e2413231824462044662080bd40f14e81a0008545e8058a700917981e29b034 15 32767 7 127 11 2047 23 8388607
def cc_2_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20e903481a40d20670b3819c0ce0670310aea87403905b84dc0642b105880c405c1ae01700a064c126001480800400200100002 0x24f92a49b4589348a12601724b82a49603c003069254072569a7cac34b95268f290d0c00d27801a4b00348e00690c00d1f801a3b00346e0068ce518a7ca214b94028f27850e4e89fc9c13b93226f2504cc00c9780192b00324e00648c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c005a20b115c1882a0002d124791c001a3415e2689040e0005a4000b509022b922c5424491c001a349102711f04d23d81c0008340012991c80624922f49145a9208ad23914a469af48c35a9146ad21cd48005a7000b4d00349a00692400d22801a4100347a0068e400d1a801a3115629a250524540a28be1418e627b2184e63709ac8513100109a0021240042280084100107a0020e40041a800831001032002046408ae480150 13 8191 6 63 11 2047 23 8388607
def cc_2_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40da02131080820c101f84fc0742b905c80d836c03019800b821910c006003001800a085002801400a0020c1000800400086001 0x25700062f000c5d9806bb2d0d66481aacbf3510034ba00696400d2a801a5100349a0069149a0ae8fc1592622aa55c5465f0a4cbd1410010ba0021640042a80085100109a002114005a24ab15c9722a0002d125b91c001a3494c2692940e0005a4000b501622b81f45425911c001a340da2702bc4d12081c0008340012892540625da2f4ba45a9708ad2d914a5a9af4b435a9666ad2c4d48005a7000b4d00349a00692400d22801a4100347a0068e400d1a801a3193a29b2c05264c8a2caf14115627a1804e45409a8ce13100109a0021240042280084100107a0020e40041a8008319562b92a85425411c001a3494e2712984d25281c0008349426b87a4d424f8a01d6340 13 8191 6 63 11 2047 23 8388607
def cc_2_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x8113f89f06f426e63511a80beb5d12d0d4cea414f1a78134482c3e19f00f04669311170ca0c4e11f40f807823c01d081e80c0003 0x1220910368924a614c8f8288002d105789a24103894a2991ec5126f9a4001b449bc4913749125b0ae4871549622980025226e0a20009409b6090002110ee0aa4a314c8f22885404b2619364be2649444b91e0950004960fc1281ea248002481fb81c4d80180010287a8532508a24d32503d22991dc5126b2364d54609a44a07a05b2500a64761447ec05075893269a281d525c93e4991d45126881e4d23649844d92f49924f12e4742543c04780024b0b38941571240012413400600040a49d15c8e62a86f8512390a24cd03c9604b9218950d591e00092c128250180490004904cc01800102926c572380aa49a15c8de2a82e04b2652b44c956039a2b9264532370a20b712c92a2992bc9724292a00092c19c2502f8490004904c70180010282c4570004aa000c5e0018bb248d36629a4cc434596268200697400d2a801a4d00349200691400d20cc31599842a24d05347a8a49311452ce2820021740042a80084d001092002114004208008190010225784e05789a241038 13 8191 5 31 11 2047 23 8388607
def cc_2_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a01300a6004c0098012c0a1094200840106060c04180830106020c03f847e02f809f003e007b02d4447e58f01180c2e0444307820c0614080840002 0x41a4fa01c9f407800205000da6801b4500127a0024d68202f50005a9fe0ad3f814800c2300184500307d3f40f67e01727a02a9f604c0e808800c0f4f901d9ec0793cc0f2790164f10249e00380020d000d1e801a35001028006d3400da2cf705e9ea0b53d015a7782900184e00309a0060fa7701eced03c9d805c9e00aa7581303402200303d3a80769da2fd3945ba688af4b914c00daf801b5b0036ae006d4c00da7801b4b00368e006d0e9592fd2925ba484af48494e8f127d1c24ba2e48f45490c00d1f801a3b00346e0068cc004af80195b0012ae00654c004a780194b00128e00650c0049f80093d0032760064e80049b80193600126a0024bc00c9700192b00124e00648cc089100185f0030bc00616e8682d0018570030ac00614e8282900184f00309c00612e7c02500184700308c00610e7482100083f00107c0020f400c1780182e0030569d00a800c138018260030460c408800c0f80181e00303a002d22490ae0009589ce2a80025425d8a648d1440016892e8572460aa4b414c001291394510004a04ab13c9022692e4932459220c41240016a02c4572719364e22609c22d80025a2480b20009609702992285125b8a6489144 15 32767 7 127 11 2047 23 8388607
def cc_2_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x8668417a57a07817617606496405c45c05c05a15625605605413313203202e22e02e02e02a2072060060060060003000 0x5201480012880061328f8240018444f00802f00f0c209800182ca3a0500060901d01018312000302946d5a28d2b000095ca322a060848000c2e27a0580030a946014000c165160280030480d00800041a001a4d00348a00205000dae801b550030ac0061568a02750004aa2608d3d410800c1f51203da220794400b94001550f02608204400607a8700e800834a0e03941c0f00040a001b5d0036aa0024f40049a80185e0030bb43013a7f02550b0469de0840060fa8501ed0902e4fc0554200981e01100181ea0c03b40c0f281016501024 12 4095 5 31 11 2047 23 8388607
def cc_2_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xf67fa03c03c04e006813401a00cc0e602b11501a8054029034807c53c05e00b875c02611300980480a400a10481200821c002000 0xba88bf74516ee622bdc64530016be002d78005addbf35a0016ae002d58005a9dba35200169e002d38005a5dae34a00168e002d18005a1d9f3420034be00697800d2d801a570034a766894800d27801a4bb2449400691c00d23001a4300147e0028f800d1ed8f15fb182b761c55ec18a9d7e14faf82975cc51eb78a180093faba27a0024ec0049c80093700126a0024cea489880192f0032560064a400c93801923a7e24200217c0042d8008570010a600213c004258008470010860020fc0041f00083d00105e0020b8004158008290010460060880041080081f00103600205c00409d3d03c0030b94f016000c2a4fe0500030994e812000c224f50400030294e09b29b93000096ca6c2c00061b280034001864a6a0c00020d000c0a5333480036894c892298922530148001288006132978240018449de080006052968ac00095430c2400061729602c0018544fc0a00060b295014001824082040006052942365274600012d949858000c362800680030c94941800041a0f303ca46498006910c289800182ca440500060901e010001814 13 8191 7 127 11 2047 23 8388607
def cc_2_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc27ff7e07a27817807617607417407217207016846616416406406406405c425c2212202202202201c31c01c01c000e 0xabe8a0002532b712f56b25aad44ad5a494ab412756524aac848d58c90800d1f54823d0034740068d800d1a801a3400346558857ab08a956014aabc28c0064e800c9c801936a902620024980049280082d0010520020940041080081d00102b54855000492000924ab28a00064d2a98a0553340aaa6b9550d40004a85521400010280024e2a60ae54b154003268002052ae12f55b252ab449556091800d1d001a36aae2bd55856aa88ab550152a9e29d53852aa68a354a14200327c0064e800c9b00193200125c0024b40041f00183200105a0020940040e80081900102a00204400c9a546144a8a279510062a411e800a35a8e2bd50c54aa10a554114600127d5004f400c9700192d00107c0020f40040c800811 12 4095 5 31 11 2047 23 8388607
def cc_2_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2e19a2608922088202801f17c13c4c1304c0b82c0b02c0831c4611445014023080110040000000 0x1608d62c09a8000b4cb00690002d12b19a057f2480034880068d2b012655a240afa298002520004a254e1400032715084c2bc1ac576350abe2795644c2bc228000a4caec8a15ed5a2bd2b0000b5caca6b0002d52bc9a8577348aea680006972ba12855e13cab02615c8530004a4000944a942815c44f000c9a5700180010295b4932b6122001a340012b80068d00049a56725cacc4a80068d000d1a000944 10 1023 4 15 11 2047 23 8388607
def cc_2_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8818808808806ce6a16816806616606606604704604603683603602a62a02a02a02a01a818118016102a020001000000 0x1a34b3c6b4002d5800d2f001a5db2a4956749180051f59c23db3625350c4840041f00083d001052002086cb91a001a34b2e491664d68005ab000b4eb3068565897aca929001a4600348a0028faca11ed93129a842420020f80041e800829001042002d72c89ac000b54ad26a164096000d2a56213cab8261638530004a4000944aac2816344f000c9a58b46cb148c0002db2b59b4000b64b126c00069b2c4130001a34b0a059584932ad92058614c001290002512a80a0001938a862616100600040a000a44 12 4095 5 31 11 2047 23 8388607
def cc_2_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00d00d00d00a56a21a209c39829809809239019008e18e05ba5a05a05435405215205204c34c04c04c04063e13e001f 0x36ba006d540052f000a5db7c49d6c492ade9235a224200347c0068e800d1b001a32ad225b6f04a6dd892d501210010ba0021540041680082900104a00208400522001b44b70288002112d29242410480034696d44a2da092000b5c0012896e517adba29001b4d00368b6d897ad992d5b2256b624a400291800522801a3e0034740068d800d1958214daee28b5944b6d8094daf125a9c2420021340042280082d00105200209400410801b440014896b051000d1a000b50b502b969c542d291e001a34b4825168c491208140008240012996b517ad5a29001b4db30694006d1800da2daa25eb524b569895ad1129000a4e00149a0068facc11e801a3a00346c0068d400d1a001a32b0229b5d4516b1896da1129b4024b5284840042680084500105a0020a400412800821 12 4095 5 31 11 2047 23 8388607
def cc_2_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xae055c02b805700ac055606ac0489a48928e04fc41f803f007218e401c8039007200c4417822f005e00b411680211842008400e841d003a00740001d 0xbc08b177d142ed9a80019500032717a097af392d5e4256bc64a578893af09255de246bba4840068f80051d000a3600346577056aed0ab5d914ebb02840064e800c9b00192e00325a0020b400c1480082500304200606400c08e4e45fc988b792115f21229801b5f0036b6006d5c00da9801b4f003696006d1c00da1e4025fc7c4b78e895f1b129e3424fc644978b891f15121801a3f0034760068dc00d1980095f0032b600255c00ca980094f00329600251c00ca180093f00327c0024f40049b8009350032660064c80049780192b00124e00648c00c2fe1d05e0030b600616800c2be110560030a600614800c27e0804e00309600612800c23dfd0460030860061080041b80083600106a0060bef481700182b00305400609eeb81300182300304400607c00c0f00181d003468002d72ea9ac000b54b626a16e4d22d69a0001a5cb2a4a0002d32e99a4000b44b5268174892000d22000b6cb666d0002d92e81b0001a6cb9e4c17385b2e68b05a52304820416e0922d61205b7358b566a0002d32e59a4000b44b4468172892000d225c9148b9028971c120004225a5238b8a2717104d12081c001b5e0036ba006d56cf1a959934a00368c0029580052adc324eb6649570891ad4921001a3eb3c47a0068e800d1b001a350034680068cab5896dc1129b8024b5584840042e80085500105a0020a400412800821 15 32767 7 127 11 2047 23 8388607
def cc_2_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x9406586216206016005c25a15a05a05a05a05245205205205015004e146444109e080080080080042021020001000000 0x303a2f60645ac068ad80114800da7001b4d00149a00692400522801a4100347a0068d6ff8a6df0149bbc28b7f85040042680184900108a00610400c1c80183100105a00209400c925fb350bd848800649000ca45f414cbe62880024d01e80c5ed140bda6817bd162f7228001940bd82600d4062fe12d5fa256bf249d7e090800d1d001a36bee2bd7d856afa8ab5f2152be229d7c052af58a35ea14200327c0024e80049b00193200325c0064b400c1f00083d00106a0060c800c1480182100103a0060640040a801811bcc6b9794d4000c92001924 12 4095 5 31 11 2047 23 8388607
def cc_2_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xc608fc8c18638418408407e37e07c17c07c078245a4404404404404403863803800d60c00c00c00c0082080080004000 0x717800e2ee29359c4e6a381cd37131a4e23345c1668200697400d2a800a4d00349200291400d20e2215dc402ab7a05370f8a4e1e145be428200616400c2880084d00309200211400c2080082d00104a007152d291c001a34001068006d7000d1a619134c3007000655000e286133500038bc0071770e1aee0f359c066ab86cd470d1a4e173410014ba0069640052a801a5100349a0069170b0aedf6159bc82ab8545470a0a6e121450010ba0061640042a801851003092006106d291c000a34c1a2718304d27801c000834c206bd83cd6b071ab60b35200369c006d3400d26801a4500147a0068e40051a801a31bc427b8284e70489adea1310030920061040041e80183900106a0060c7028ae604150b4a4718084e30089a000834 12 4095 5 31 11 2047 23 8388607
def cc_2_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xe9ba0d9360b2ab1a86a08a220719c061180601804992040900220802006218060180330842004401 0xbf80797700d2fb016001828c7e0480060831082e613054bf605976c0931ea3663c460c760d80061a2f2032001860c400b9848152fd0165da024a8a0680f40531c926001a44c70250002492f9016001828c6e048006082f1026001848c6a088006102fc8165d9024be00580060a319812001820c62ad18c15831782e001858bbc0a80061431689e035014c58250002492fc01e5d8034bd40580060a3158120018200036a98a04d000e2862515cc482a0007153109a800195c 10 1023 4 15 11 2047 23 8388607
def cc_2_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xc101761aec05d80bb016e12dc05b80b7016e02dc05886b1010ab0a2e9400240848007830f001e003c006030c0018002c08501090206180c000030000 0x66135ccc06a00065732f8a800085ccbc0a196c4e000c9a65a03800106995d1632b22800194ccaa2800021332a02066f34fcdc6979acd1f331a1e6324fcc449797491f2e121e5923fcb047794c8df2911980194f00329600651c00ca180193f0032760064dc00c9980192f00325c0064ac00c9380192359024400213c004258008470010860020fc0041d8008370010660020bc0041700082b00104e00208cc481100081f00103600205c00409ff145ffda8b7f9515feea29801b5f0036bc006d6c00dab801b53faa6a4006d3c00da5fcb34a00368e006d1800da1800a5ff744bc002977d412e000a5b0014b400295fc992b000a55ef04a800294c00529000a4fec249c002937a6126000a4b00149400291f9c123000a45e4848800290c00521000a3f00347c0028f78c8aff1015bdf62afbd454f750a7ee414bd9e28fb1850c00c9f80193b0032720064dc00c99ebd13100125e0024b40049580092ad48253a2c4a000493800926ce024b944490004918009210010be00216c0042b80085300109e00212c004238008430010760060e80041c80083700106c0020cc0041880082700104c0020940040f80081e00103600205c00409987012c0e0b80061632782a001850c520d986819307826001848c9a0880061032593664a260c920d80061a301832001860c500b98641530c0aa4f0014b4a4700020d3239a4001b44c8c491914913220a4000944c4e0d985c19305826001848c8608800610311036614064bd00b80061632082a001850 15 32767 7 127 11 2047 23 8388607
def cc_2_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c096046163010848404202100f457a03a0c65c3001800c006002821400a0050028008304002000040000000000000 0x14919f852000ca26640480010899ecd733d1a8000a500032b99781400051c001934cb40700020d33aa2c6744500014800065332a02000193c0032580020f3451af68935ad0c6ada14d4b421a768334ad0068d9fcd0800d1f001a3d0034720068d564919001a310304619f457b3e0ad679156cf02a59dc53b3b0a5673146ce42840024f80049e80192e0032540064a400c940019260032459c44840041f00083d0010780020e40041a98a0320010620020780040e80081900102a62804800408989010cda4b99b09433511c669234cd02700064d33381c000834cca29000651332024000844 13 8191 6 63 11 2047 23 8388607
def cc_2_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023011808034002000f827c03e01e04f007803c01e00f007413a01c044281c10d0468034012208043041410a00500088001 0x34f11c001a34d3a271a704d34d81c000834d302780064d34b1ae695350d208b1a3d1434689e001934d4669fa88d2f4f9a3e9a34300349e00692c00d23801a4300347e0068ec00d1b801a33d3229fa5c52f4a0a3e93143d2427fa444ef4709be8c13300325e0064ac00c9380192300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b8008130464900021100049268835cd0e6a00989400042e0009240364700020d000492682458d028a007890000426000924 13 8191 6 63 11 2047 23 8388607
def cc_2_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60386dc00d826c03601a04cc16603205900c806012e09682b015802c01486a40500a801400a004a1a4041440800400200100002 0x2d74005aa800b4d00168a0028f40051d000a36ce246bb1457b610a96c014ad7e28c0024f40049d00093658e26a0604d000c9700192d00106c0020d40041718b022d7c0340020640040b0008110032680024935d1ae6b93500012480024935a22c6b3450003268002490004a404213cd5c6b9ab4d40004a8000938d508b1a9d140004a003613cd784bdaec96b5c12b6b7252d6c49dad492b591236b124200347c0068e800d1b001a32d602bdabc56b560ab6ab152d5429daa452b530a36a514200327c0064e800c9b00193200125c0024b40041680082900104a0020840040e80081900102a002047508ae6a0150 13 8191 6 63 11 2047 23 8388607
def cc_2_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d0ba0702e01c0342680d0190b20640b4b682b1351680c09612c0580b0131a22158280500a008610001000 0xdbc8b1b651436d22c6dc450db46b1b64d40005a0000930dae8b1b591436a1ac6d33500016800068f3688186d1244ca8249b895a3702b0001b5cdbe6a1b749b36d9326d825c0014b1a00950005286d524cda4489ac84a33989200085cda00a06300436509e0019340012880064d3651aa036234d92050002d100049a6ce36cd9a6c9b30d73659aa6b1238ce4469b2053000ca200093cd4a271b1c4d0004986c41441e6269b0c0605e09a6c1018 11 2047 5 31 11 2047 23 8388607
def cc_2_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xc22c20be29f09c19c09c09c09447ad7627607606e46836806426406405e342e4204204204013841ed1e0126101027001 0x1c00d737f9a86fd254cbc249c391b386230001b6ce166c1c289b0005346862640014c1c1c9738212a70124cdfc489ae04a33c89200086cdf80c0002550005aa0f32300012686480437d1b66f9364df06b9bdcd535b91c678234003291b085000049e6ab138dec2680024c0c88106f2354036469bc88e000d1a6ed038001068002d1000d226ec0480016880025237692a6ec24ccb4249bd0d2000da26f326cde24c9bc09737792a68424c001491bb8910005206b6128cee249bac1200042200094c0016982f08c00049a190010dd26d9ba0d93739ae6e6354d6a4719d88d000ca46c0140001279aa44e37289a00093031e041b5c9736a12a6da24cdc6489ad04a33a89218e010dac4b9b4c9536c9266e1244d662519d0490c680801e234 12 4095 5 31 11 2047 23 8388607
def cc_2_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x881012004007a6bbd702b3560ac1582b0506988d61a028c500730d1128240480720e01c01282004000800000 0xe3c4900069138d824000844e384b9c6c913320927233580036a9c889b39093268a25c0014b1c809500052871f24ce3a489af04a33e89271a0580010a864c040004ae71413c003269c50d502111a7130280016b80024d38c1b6717364e2c6b9c54d535d91c67c234e242980065100049e6af138e222680024c38492e706254e00499c3c9135d09467b124e104b9c149538112670d244d722519e84901311a000c50e00699c08d00004a070935ce106a0003143831a6705340003499bf4103819ae702350 11 2047 4 15 11 2047 23 8388607
def cc_2_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03601986ca0e40614508084042021010808403c19e00f007803c01b0cd806c03601b00d8060330004501430418200004000 0xe7c4700068d39e89c73c134e5a0700020d0005a2000944e968bdd2916ba3a2b744452e866bdd08d6b9f9ab73b35200169c002d3400d26801a4900348a00690400d1e801a3900346a0068c79d0a6ea9149d0028bce45077789eee6139da426bb2c4c40042680084900108a0021040041e80083900106a0020c400d2e735250e682b9ccc5400042e732050e604700068d39789c72e134e5a0700020d394a2c728450003499c9c900004266d1040e6e69fcd8d2f989a3f2c34300349e00692c00d23801a4300347e0068ec00d1b801a33e3a29fc5452f7f0a3ef7143e5627fca84ef9309bf2513300325e0064ac00c9380192300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b800813e3c68808c8d33f09a000c540034a9c701600062a000958 13 8191 6 63 11 2047 23 8388607
def cc_2_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x9814c026012829404a02501280883420a100f847c03e01f00f027803a088544001e08f007802c41600b0030a1410a00500280005 0x3af91c001a34eba2b9d70543ad11c001a34eb2271d604d3ab81c00083400346c0068d7aa11c001a34dd80700020d3a8a2c750450e9c2780064d3b01a7f5e34beb668fd58d0c00d27801a4b00348e00690c00d1f801a3beaa4740068dc00d1b001a33e3e29fc5852f808a3ef8143ea627fd484efa789bf4d13300325e0064ac00c9380192300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b80081300168940c943a48ae7481500010b8002d1000d1a746138e8a2689040e0005a4000b500034b9d04573a00a8732050 13 8191 6 63 11 2047 23 8388607
def cc_2_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xea17503a81d40de36f021d90c08214102080fc27e03f01d0ae41700b801c00d436a0350178cb42580ab05580ac050180a0000000 0x1dfc4f000c9a77d35cef86a0006973bd92800085cdfa0a1e48d3fc81a5f8b347f0c68600693c00d27001a4b00348e00690fc2121001a3f003477e048e800d1b801a36003467e0053fbf0a5f7a147ef2287bc44ff7409dedb137d9a2660064bc00c9580192700324600213c004258008470010860020fc0041d8008370010660020bc0041580082700104600207c0040d800817001026002d1000d1a77515cee82a0002d1000d1a772138ee2269d5c0e0005a44f62380016a1db4573b60a84f3238003469da84e3b489a24103800106800691000d1a001a44001299d90d63b19a8000b40eee8bddd916bb9a2b770452ede6bddb8d6bb59ab76835200169c002d3400d26f6724a00349200691800d22801a440034820068f7b311d001a399da4700068d800d1a801a31de029bb9c5276a8a2ecc141d0827bd944e7b109aea513100109a0021240042280084100107a0020e40041a800831 13 8191 6 63 11 2047 23 8388607
def cc_2_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2ce027013809034706285140880c30610262a2c11600a045002801400a003861c00e0070038010308002081000800010000000 0x314000d2e7a015cf3e2a1e30143ce91c001a34f38271e6c4d3c381c00083400349800697000d2679724c0018a80025500062f000c5df4e6bbdb8d67a39aafa4351f4669be84d27cf1a2f9a3410034bc00697400d2c801a55f324a400694688928001a4e00349a00693000d24801a45f30484006907cb11d001a36f2a2bbabc567430aaf94151e4229bc5c527820a2ef91410010ba0021640042a80085100109a00212400422800841003499e08903c891c001a340034b9e3c943c70ae78d1500010b9e30143c511c001a34f12271e204d3c381c00083400349c006937c111d785236f0649de0890800d1b001a35 13 8191 6 63 11 2047 23 8388607
def cc_2_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e50328188381140020010008003e09f00f807c03e01c0ce006823401a00d006413200550241120090020a0c1060000c000000 0x4ae000c50f7a699ef0d000062f000c5df946bbf24d67e31aafc3351e9669bf08d27df9a2f683410034ba00696400d2a801a5100349a00692400d22801a41e442bbc60567838aaefa151d1429bef8527dd8a2eab1410010ba0021640042a80085100109a00212400422800841f6e2b9ed8543da11c001a34f66271ec84d3d881c000834f5e4900069138e024000844f586b9eacd43dc9a7fb834bf6a68fec0d0c00d27801a4b00348e00690c00d1f801a3b00346e0068cfd70a7fad14bf5428fea450f7989fee913bdba26fb384cc00c9780192b00324e00648c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c0062a000b54003469e984e3d289a241038003498002d73d111c001a34 13 8191 6 63 11 2047 23 8388607
def cc_2_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xe86c90c80c61c22c20c20c20aea77c7417407026e16a26a06a06a056a19f161160160160122120120085061060060003 0x3d892e787254eae499cb49134d894667124fc8690006d13e193679a264ee04b9cec953b4126000a48fc6488002903f08a47df144d34251998493ef0240008440034b8664080cc008000a4d00148a0028f40051a80092a00124c00209bec012fd701e330024002d74005ad7983560016aa002d34005a2801a5e0034bbf4892bee123000a3d0014740028dbed91ad112340012740024dbed094ec212100106c0020d7ec815000829fac0500020980041080081e32e025e5c9529e91a7d3028003488658080ca808000a4d00148a0028f40051a80092a00124c00209be7012fcd01e32a024002d74005ad7963560016abe04d53b39a7000b4d00168a002d0bea12f7d225200348c0069140051e800a3a00146df448d67691a00093a00126df404a76009080083600106bf3c0a800414fcc02800104c0020840040f1940120018a9f20573e38a8000b54003469f144e3e209a7b10380016b8003143e08ae7c0150 12 4095 5 31 11 2047 23 8388607
def cc_2_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6018c030c1e180c3018407040e001bf037c06b48ad53570696312c0240346047430e409a8435005e18bc0148627042e4048286060c000c181800006 0x1b447fd2440008447fa450241014000b500008140008147fe45e7fc452001b4d001b457fb24d7f92450009460009457f805a7f705600084e00084d7f603d7f50350008160008150008149db45f9d545e9d345b9cf4579cb4539b5452001b5f9b035b001b579ab353001b4f001b4d9aa34b001b47001b459a93439a525f99d25b99725799025398f24f98824d98624b98224796e24596a24396523f001a3b001a3796023300095f95c15b00095795a15300094f00094d80c14b7f414a00094795714600094500093f00193b00093700193300092f3f812b00092719a12395405f94705e94005b93005a9290579090568fe0538e305200084f00084e00084d8e203f8d403e8c103d89403c00183b00183a0018370018368800358650348620334e903285e02f84b02e84002b32502a83a02782c02680e02305902280c01f7ff01e7f401d000c54000b4853d240001b5c7d23507ca26c7a326474b25c000a587f2254000a5077724c7432446a312866f1247a23544f62347f0028000b5c000b447ef348001b447c926c7a126477625c74225476e24c000a487ee244000a406a212866e124503234000c50000b5066d15c6a015066d15c7ea1547c814c7a014477513c7411347c725c79f25477424c7402446a01287e812478c254732244001b6c7ec3607eb26c000a68747264000a607c625c79e25477324c73f2447e916c7e716069f12866b12400086c7e606079d35473e3444f323469e138668134000b54000b44001a3469d1386691342410387c525c79c25477224c73d24469d1287e21247c415c79b15477114c73c1447e013c669134 15 32767 7 127 11 2047 24 16777215
def cc_2_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xa029e19a29a09a09819619608c58828618228208017e178360c6005465215204c34c04c04824614413c43a13a038101c 0x82003c81f03481a02481d34081902481a23081913481c24481b03c81803405f02c81702400183c00183481202481434081102481223081113481324481003400081482935482714c82314405e13c82113481e06c8160640d905c81504c00184480f02c01a01c000a5c000a5400095400085c80d04c001844000844001b4480a24400094480745000084c24101424104850303c0018340c402c251024000b5c00081480b45e809452001b4d001b4580824d80624580515a00095600094e00094d00094580014280405e80305a80205680105200084600084500183e00183a0018360018320be02e01d02a22602609402200081e80001d 12 4095 5 31 11 2047 24 16777215
def cc_2_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618608608607687607607036e16e06e06836806616606226015e12f82832801e51e01831420e30e0045040002000000 0x83f450000b5c83e35483d25c83c04c83b04406003c32802882102013335c000b5024715c24212483525c834254000a4c33912c83035024215000093833712c83925e83825a837256836252000a4e23f24a0a8246000a4283323e001a3a001a3683223283115a82f15682e14e82d14232812e01a12d00082d01d0290008250a402133d01919b01182613481d04481402c82b45082513481c05482a04c81302c82005c81b05482803481a03481201c82634081904481101c82524481f05c81805482403c81001c81705482202c 12 4095 5 31 11 2047 24 16777215
def cc_2_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x9289019008c28c08828808428218017e17c17827617417407027006e131f2e12832422212011c21c01a11a014300a000 0x86135c000a5c83e25486004c85f04484603805e03021f0244a114485a25885c24485a45006d12485835009015c08913408614400092406d14800094c07d12c13335c00094c84f45000094c00094c85d45e85b45285925a85725685624e85524d84e24585424285315e85215a85115685015200094e49c14d00094c23f14a0a814684e14500094284d13e00193a00193684c1320ce12e05e12d3f902909802100081d0bb01900081509401184402c84a45000084c84302c82403484201c82803c82202400183c00183484434084324484203c00081484935484814c84714484613c32813437705c84504c00184484102c0ce01c 12 4095 5 31 11 2047 24 16777215
def cc_2_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049024811c28e047023811c082341020810408203f09f80fc07a13d01e80f40780b90dc02d826618ba05022410630204082001 0x87d15c87c15087a238001a3487913887813487703800083487335c87235087014c86f14486814086b45886a45086713081201886834081101886724481001800081487f34f87e34b87b347876343001a4f001a4b001a47001a43000a3f001a3b001a37001a3387514f87414b87114786e14386d13f86c13b86913786613300192f00192b00192700192300084f00184b00084700184300083f00183b00083700183300082f00182b00082700182300081f00181b0008170018130018340008144ee14c00194400185c86404c86302c00181c82a24400094c00094c 13 8191 6 63 11 2047 24 16777215
def cc_2_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406203005800bc15e02e05700b60da05854c005e0ab11502a414e127013809814a0a3091808814209d10e807403a01910032000 0x83c89d03000094c89b14453d03c89903400093c0018448c034f8bf34b8bc3478b73438b624f8b224b8b12478af24376623f75523d7d123b001a37001a35000a338ae14f8ad14b8aa1478a91438a813f8a713b8a41378a313389f12f89e12b89c12789a12300084f89804b00084789704300083f80d03b00083786403300082f89602b00082789502300081f3fa01b00081719c01388a044001b4489224488905400084400084482602088f45082502088c03c81a23088714088a13481a134887340000b5088934088815c88615088403c88302c88202487701c89345e891452000b4d001b4589024d88e24500094d7f514a00194600094588d05e88b05a88505688105200084e00084d00183e86403d4ed03c85f02e84702a83b02682302200181e7f501d 13 8191 6 63 11 2047 24 16777215
def cc_2_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0b2b0b0b0b086808080806460605250505050424032303030222020202004 0x8be15c8bd150001a388bb2348ba1388b91348b8038000834000a4c8b52448b41288b3124000a4c8b02448ac35c8ab3508420380008348a64588a54508a225c8a1254000a4c8a0244 8 255 3 7 11 2047 24 16777215
def cc_2_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80dc02e01643b00d706a854c2a40d009450a005002801286901460a301102880420a1010028004001d0ce807403220064000000 0x4f3248000a4c8dd1288dc1244f6250000a4c8a024403623489b14401b13403613c01b23000083c001b5e8e135a001b568e0352001b4e001b4d7d134a001b46001b45001b448df3428de25e8db25a8da2568d9252000a4e001a4d000a4c001a4a001a46001a45000a42001a3e4ee23d8d813d0019390019358d713183312d8d61298d512584c12100083d00183900083500183100082d0018290008250018218d23448d12440008440018340008448cd4508cb04c884034000b508c715c8c615088c0348c402c8c30248b801c8d345e8d04528cf34d001b458ce24d8cc24500094d7f614a8ca1460009458c905e8c805a8c50568c205200084e00084d00183600183500183486002e84802a83c02682702280d01e7f601d 13 8191 6 63 11 2047 24 16777215
def cc_2_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xf97f03c1780ec3d83726e0cc998330660bc9782f05e0bc1782a2d40a81502a0540a81296501d719020821002 0x8fc16c9071648c214c88114490605c90504c00184490403c90203490002c8ff01c0008548ef0240008440018348f402c8ee0248e901c4f303c8f302c8ed0248e801c8f403c8f30342420248e701c8ef05c8ee03c8ed03406d02c8e601c8e903c8e80348e702c8e60240008148fd05e8fc05d8fb04e8fa04d8f903e8f803d8f703c00183a0018368f60350018344ef0328f502e8f202d8f102c32e02a8f00268ec0258eb02406b0228ea01e8e501d8e401c001c5c001c54000b5c001b540018480018444ee0400018348b52444f32348b02444f6234000a34000824 11 2047 5 31 11 2047 24 16777215
def cc_2_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047022851408a045021070028004002000fc17233901c02e006c13601a82d406a0128c9003c31c08c085042800c20600108002 0x7d35c91d25091635c91935024715c91125c08115407213491634e91534991434291334191114d07414591115008145090f35000085c92845e8ff45d92435e92735d000b59926355925352000b51000b5092434e92334992134291f341001a5d8db259001a5591e25191c15e91b15d91a15c85215983715591815291715191215091014d90e14500085d80305900085590d05190c04990b0417f703a90a03690805c90302490101c00084400183c0018348c403c8830348ef05c9030548c303c8820349010548b803c8770340008144f603c001834 13 8191 6 63 11 2047 24 16777215
def cc_2_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08c18638037e17e07c17c07a17a07a07a07814d64c04824233e23a23431eb1c11c01821421020c20c0082061003 0x84493d04c000b5024715c07d15015e1382601342410380008440018344f603c00081493f45e93e4527f814a93c14693b05692805593a04e93904d93803e93703d93603c00183a0018369350350018344f503293402e33102a93302607f02293201e93101d81d34088a02492b25092e2448890348c702c88802481d24488703492b4508c603c88603492f46c000c6092d45092c26c92a2608fd06c9280589070508c503c8850347f701c00085c0b115c24615091d15c919150000b5c916150000b5c91515092235c914150072240913150920134901038 12 4095 5 31 11 2047 24 16777215
def cc_2_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0c82aedae09aa96296080b8007e16e86e06e06a26a06816806616416216206015c22d82a12a026222220116502a001 0x53d03c95e03494415c95f15495d14c00194494a06c90c06489804c00184480502c80301c9410189480148ff01090615c95b15494906c90b06489704c00184480101c8ff01890d0149410108cb02c001824000b4e80034d93c05a90a05600084e95904d95804c00083e00083d8ca02d00182595624495546092f45c000c509460688fc06093b0548c903c88d034000b5495213406f45494e35006f15c13335c00085453d03c00183494145e8fc45d95335995135192734d000b49926345000b41001a4d950249001a458d924194f15d94d15583914d94c14994b14585014194a05994905100084d94804900084580104190805494524400084400183c0018340008144f303c00183406d02c24202424101c94616c9281648c814c88b1447f812c94405c94304c00184494202c94101c922044 12 4095 5 31 11 2047 24 16777215
def cc_2_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2ba1a2ca20a209e29e09c19c09a19439218e28e08c18a15995424e34c134c3213012c22a11a8181161122101008000 0x97325c97105c97604097b24a97d2463fd12919e1218cd03d88f03584f02e84a02908702282b02180701e7fa01d97b45097a24c976040976340978350977340975050844148973450843138971450000a4498145e98045997f45297e45197c450001b4d001b4597925a97425697224e96b24d00094d0009453fc12919d12197004e96f04d8cc03d88e03584e02e84902908502282902180601e7f901d81412886803496d45081312886703400084496c35496b25c80f1280009248a304c86604485403c82d03400082c01a0280008240ce0200008448a003c03603c001834001a3496935c9683548d804c00184483303c96703896603427803000084489b03c01b03c00183400193496425c9632548d704c00184484c02c962028961024034020 12 4095 5 31 11 2047 24 16777215
def cc_2_76 : Nat → List (Nat × Nat) := unpackCursorV4 0x8803e31e84e48710b881b0abed5d12d89644b205712b052987cc3e01d8cec07413909c808323e11930b8840e1e105502040c2003 0x9a35609793549a225c9a12548ad04c87404485903c83103485202c99f02899e02407f0208ac03c87303497824494e05c90f0540008448ab03c87203485802c83002413335c97524408105499903c00183424202499c46c99b46097424499a06c33106883706499806094d05c90e0548aa03c87103485702c82f02483f25408e03000084487003483f45086f03499303c00183407d12099656098b35c99525c9942548a904c86e04433803808d03085002c99202899102406b0209722547fb15884114800094400084c0ce04800084401a0408a803c86d03485602c82e024001b4497824400084497a24484324498e45e98d452001b4d001b4598c25e98b25297224683e24500094d98a14a98914600094500084d08c04a49d0460008450008448ce03d89003585502e86102d83d02508c02280801e7fb01d00092083e2548a704c86c04433603808b0309870248a603c86b03497325c96d2507fa1588a503c86a03433502808a02000094498556898456097224c96c2407f914898305c8a403c86903433402808802083f45c83f45c97b258977254978244 13 8191 5 31 11 2047 24 16777215
def cc_2_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b034079c1ce067033819c0c234085f82f817813b05912c41600ae096829484221824c0054326106343001020608300180003 0x9be3449bd2449b70440008349ba238001a349b91389b81349b703800083492f45e9ca45d001b4d9c934a9c8346001b45001b449a325999625198d24d9c624a9c32469c22459bf24400094d9bc14a9bb14600094595505d93e05a92105692d05500084d93e04a9b60460008450008448d003d89103585b02e09102280901e7fc01d0008448b503c4f303c001834001a34001c549b435c9b33548e104c0018448db03c9b20389b10344f50300008448b003c4f603c001834001a349af35c9ae3548e004c0018448d903c9ad0389ac0344ef030001b547d104c001844001834001b5c8631380009348df04c00184400083c00183800083400183006f05c9a803c001834000b4024714c98145c98d45098c24c94f06c91006483905c9a70589a605432e0508ae03c87503433a02808f0209a435485a03c0008449a003c00183406d02c 13 8191 6 63 11 2047 24 16777215
def cc_2_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20d20ce2c45c21c20c01c00be19b29437eb7a27627606a66626225853903803232a42a02432402401c416316014100a 0x9de14c9dd1409ca4607fe1489dc0548c003c87f0344a104c9d91409d724c9d445e9ca45d001b4d001b4598124d9da24500094d00094593f05a9240569d80469d60458d303d89303585d02e09202280b01e7fe01d001b449782440008449d445c94214800094495306c92306400084c9410480008448ff0408bf03c87e0348be02c87d0248bd03c87c03492f46c9d226c9d12609d006c8bc03c87b03400183c0018348ba03c8790347fd14895205c9200548b902c8780249ca56c9ce348001b449cd2489cc2447fc15890014800094495106c91f06400084c8ff0480008449410408b703c876034001b449c52449ba0449c72389c42349be1380018349c73449782449b90449c52389c42349bd1389b803483f4509a425885c02c9763409a434997d34195604d92e0459c103e9c00328d102d89202580a01e7fd01d 12 4095 5 31 11 2047 24 16777215
def cc_2_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xb50132726404c0198013002541ca017a34f401e013c007702ee01bc437806c06d801a8135006902d201785af005d02b8056c0ad015a00b2052c7004b 0xa0435ea0335aa02356a0035223e34e01d34a01c3460ab342001a3d001a39001a35001a319ff15e9fe1529f314a9ec14600093600093500192a00192600084900084100083d00083900083500083100081d0008150009240b235c1323500009500008149fc25e9fb2529f224a9ea246001a3a001a369fa15e9f915a9f81569f71520ab14e09414a0c014623e14200193e00193a00193600193200092e00092d00082d00082500081d00081900081500081180845c9f535c0009249f325c9f225001c15c0009580009540941509f101800081480745c9ed15c9eb1509ed450000a4c9eb4509ef5689ee560000c5c01d458000c540c045080634c9ec14c9ea14000085c9e90509e715c0008349e202c24124c9e204c000c5e9e5452000b4e80534d001a5d001a5500085600085500084e9e404d9e303e93c0329e102d001825000c5f000c5e000c5ba3045a000c57000c56000c53a2b452a2635fa2435ba1b357a15353000b4f000b4e7ff34d001a5f001a5b001a57001a53000a4f001a4d000a4b000a49000a47000a45000a43001a41001a3f001a3b001a37001a33a1215fa0e15ba0a157a0515300094f9fd14d00094b0009490009470009450009439f61419f413f9f013b9e81379e613300192f00192b00192700192300085f00085b9e005a00085700085600085300084f00084e00084d00083f00083e00083b00083900083395703200083100082f00082b00082700082300081f00081b000817000813 15 32767 7 127 11 2047 24 16777215
def cc_2_80 : Nat → List (Nat × Nat) := unpackCursorV4 0x800f89f034a662cc198321640aa1502a04508450821036c684c899026c4c090920240228400620a214011802 0xa1f458a1e450000c6c803468000c64a23460a22458a21450a2016ca1d16000086ca1c06024103080a34c80945ca1a35ca19238001a34a18138a17134a16038000834000c5ca14458000c54a004509ff14c9fc140a13058000854000944a11568a10560a0f15c0009580009549f9150132340027348000c6ca03468000c64a0d460a0c36ca0b360000944a09568a085609fe25c9fb250a0715c0009580009549f7150a0601800081413234c02734400095ca01238001a34000834000a44000844 11 2047 4 15 11 2047 24 16777215
def cc_2_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xe801d0039817281e501966b2c06501c903881698f2ad15500a804e8d1d00340c6800c8108a111002004400080007120c040c18180010400040000000 0xa3d450000940001928a4625ea4525aa44256a432520ab24e000a4a000a4623e242a4223e001a3a001a36a41232a4015ea3f152a3e14aa3c146a3b13ea3a13235912e01d12d00082d01a0290008250d80213700191a0011a3802c0008140bd13ca371340a3054a3602c01d01c92f45e9d4452001b4d001b4596b24d83e24500094d80014a0009460009458fd05e8ff05a93b05694105200084e00084d00183e86403d4ed03c00183a00183600183500183400183206002e01a02a21f0260ce02200081e80001db7f45fb7a45eb7945bb76457b72453b5c452001b5fb5735b001b57b4f353001b4f001b4db4e34b001b47001b45b4d343b4925fb4225bb3d257b35253b3424fb2d24db2c24bb29247b13245b10243b0b23f001a3b001a37b0323300095faff15baef15a000957ae2156ae015300094fadd14e00094d00094700094580c1437f414200093f00193b00093700193300092f3fe12b00092719f123ad905fac605eabd05baa605aaa3057a8e056a89053a7f052000847000846000845a7e03fa7003e00183b00183a001837001836a6e0334f8032a6b02fa5202ea4a02b35602aa47027a39026a350230b902280c01fa3401e7f401d000b58a2a45da22455000b56000b55a2e34e80334aa28346a2f342001a5d001a55001a3d001a39001a35001a31a11159a09151a0313da32139a311359f913100085d00085500083d0008390008350008315a5238001a342431380af134241038000834000b50132340a2945da21455000b5e000b5da2f34e80134aa23346a2e342001a5d001a55001a3d001a39001a35001a31a10159a08151a0013da2d139a2c1359f713100085d9e505a00085600085500084900084100083d9e503a000839000836000835000834000831000b54a2a468a29460000c5ca28458000c5480145080b34ca27058000854000834a2535c00083c93c030000b5ca1f150a1e150 15 32767 7 127 11 2047 24 16777215
def cc_2_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04b0a58128190148022090c18604302180fc43d09b0cd806423201900b845811a48d006021860a084041040800208100002000 0xa5e1440019240009441323500c4150000944a5913c00193406c018000944a5515ca54154000944035018a6a45ea69452a6825ea65252a5724da6424aa62246a60245a5f23ea5d232a5c15ea5b15aa5a156a581520ab14ea5714d00094a00094646d14500094423e142a5613e00193a001936a5313209412e0bd12d3ff0290d302100081d05d0190008150ce011a5005ca4d03ca38024a5002c35b024a4d02c35a024000814a5113c359134a4f06ca4e064343054a4c04c001844a4b02c09401ca4945080835c000b54a482540be03c359028a370200e8048251124000b5c132350000a44251148 13 8191 6 63 11 2047 24 16777215
def cc_2_83 : Nat → List (Nat × Nat) := unpackCursorV4 0x8868808428028007e17c17c07c07447407027006c22ff2a22052001e11261200e20e00e00e0083061060041040002000 0x1c54001b5c000b540018484fd040001834503234a7d028000a344fa028000a44503250000a44a77128a761244f002801e134a7401801e23000083c001b5ea7c352001b4da7b34a001b46001b45a7a25ea7925aa78256a75252001a4e001a4d000a4a000a46001a45000a44001a42001a3e4fd23d001939a73131a4212da72129a71125a5312100183900183100082d0018290008250018214fa03c0008144fd14c001944001854a6f02c00181ca6d450a6c35480825c000a54a510380bd030226024a67250477144a674500c4124a66018000924a63450a614500a614c 12 4095 5 31 11 2047 24 16777215
def cc_2_84 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08818808808428218208018007e17e07c17c07c07827803bf3a03813613412a5281280261241221220220220201010 0xa9e35c000c50a9b150000b5c001a5c01f45401f15c00085ca9103caa045e80345da9f35e000b5d000b5ca2f359000b55a99352a2e351a9d34ea9c34da9a345a99342001a5da79259001a55a98251a97249a96241a9515da5b159a44155a94151a93149a9214100085d8ff059000855932051a90049a8f041a8d05c00084c000814a8516ca8c164a8b054a8a02c80301c241014a8705c00085400084c000814a8815aa8615680405ea8505da23046a84045a8303e00183a0018364fe032a8202e36402aa810260c102294801ea8001d 12 4095 5 31 11 2047 24 16777215
def cc_2_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e17c97827427027006656606036006006006005655605605225205205204c34c04c0482198180180069060060003000 0x814ac516caa0164ac4054ac204c001844ac003cabf034abe02c80101c000844ab002ca9e044aaf02c00084cab402caa2054001834ab302caac024aa801c50303cab202caab024aa1054ab4044ab303cab2034251024ab034eaaf342aac03caab0340c402caa813c000814abc45eabb452802056aa0055a28046aba045ab903eab803dab703c00183a001836ab6035001834500032ab502eab102daae02c36902aaad026aaa025aa90240c302290d01eaa701d000c6c809460aa545c7f8168000964aa415880406caa0058a8c05000085caa203caa102c 12 4095 5 31 11 2047 24 16777215
def cc_2_86 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e078b7807807806696416406216206205e25e05e05e05a25a05625415405215015004e111f0a3081080042040002000 0xb5aadf35680034e000b4d00093a000936000846000845000836ade035958034adc46c000c5c809450adb168ada158000954ac5068a85060802054000c54ad7150001a54ad4244020154ad0018020450132350a87044acb03c00085424135c80145ea8545dad835dad6355000b4da2f349000b45a2e341ad5259ad3251001a4dad2249001a45a75241ad1159acf151a4614dace149acd145a58141acc05aaca059ac7056ac905100084dac804a8ea0498e4048ac7046000845941041a8d054ac303cac102c00084cac305caa2054ac105caa1054 12 4095 5 31 11 2047 24 16777215
def cc_2_87 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c19c09639609609419219209019008e18c18c08c088253b5015004844804614604604034004003e13c1135120009000 0xae9044001b44afd244aeb044afa45093d034af7244af2014af1014af203caf1034afe45eafc452001b5d001b55001b4d001b45afb24daf9245acc15eadb15daa4155a88152000946000945000856000855af804eaf604daf50457f8042af403daf3035a8801d7f801aada016af00158e4014000834aed23a001a36000836000835aeb35cae935c001a34ae8134ae5350000b40000c5e80545d000b5e000b59000b52aee351aec350aea34eae7342001a3d001a3500095e000952ae613dae413500085eae305dac704ea86042000836000835ac916ca8f164ae105ca8b05480502c80301c941018932014801010 12 4095 5 31 11 2047 24 16777215
def cc_2_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00ac2aa1aa0a81a23a20a01a00a009e163e6206015a35a05815615604684604223e23e03e03643601ec1e01c118200c 0xb1f450b1e24cb1b04cb1b23080a350b1c340b1a05cb18450b15450b2845eb27459b26452b25451b20450001b4d001b45b1d25ab19256b1724e80824daf915aae4156b1614e00094d000945b141424001291a112146e04e00084d00084c0008450c7042a6002ea6c02da480250c702283e01e7f901db12450b1135480825c9f502400084c001824b0f35cb0e354a4203cb0d038b0c03427a030a5f02ca3b02400084ca5e02ca7403c035014b0705cb0605401e03c00182cb0a25cb09254b08128000924a7304c001844a5d03ca3a034a5302cb05028b0402403a020b02244acb05ca91054000a64000a54aca16ca90164b0105cac4054b0004c00184480101c8ff0188ea014803010 12 4095 5 31 11 2047 24 16777215
def cc_2_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ce7ca2ca0c62c03c00b84b809ce9639609039008e18e08e06b25895804e534d3022c22251a41a018118018000c000 0xb4146cb40460b19244b3f06c369068a44064b3e060807254a6703c80745000084cad005ca6602c06c01402005cb3803c0018340c402cb3c560b3035cb3b25cb3a254b39128000924acf06ca92064a6503ca3f034a5802cb37028b360240c1020b172547fb1509e7044001b4480a244000944b1e244b3345eb32452001b4d001b45b3125eb30252b17246806245afb15aae615600094d000945b2f046b2e045a5702e0c902296b01e7fb01d806254a36128000924a6403ca3e03400082c01d028000824094020b1825cb122507fa150a6302ca3d024b2b568b2a560b1724cb1124000095ca4b1507f914000085c01d058000854094050a6202ca3c02480745c00084480745c47005cb1f258b1c25480a244afa158000944b1825cb1515046f05c0c8050b2404cb1f24ab23246b2214ab211464011291a2121a6102ea6d02da490250c802283f01e7fa01d 12 4095 5 31 11 2047 24 16777215
def cc_2_90 : Nat → List (Nat × Nat) := unpackCursorV4 0xce1cc193d9209018e18e07c97c07827427407406c46c054c4293e23c13a138122b2202012001e11c11c008a061041002 0xb5f03800094480b45eb7145d001b4db7034ab6f346001b45001b44b47259b3c251b3224db6d24ab6a246b69245b67244afc15aae715600094db6414ab60146000945000944abb05aa99056b5e046b5d045a6902e0ca0229d401e7fc01d00084c001854001c54b5b35cb5a354ad506ca97064a7903cb59038b58034500030ad405c00084ca7d03c4f001400185c50303cb5302cb52024b5635cb55354b54138000934ad306ca96064a7c04c001844a7503cb51038b500344fe030001b54a6f138000934a7b04c00184400083c001838000834001830001b5c0018340e8014251024000b4cb2845cb32450b3124cb4c158000954a4605cb4b058b4a054364050a6802ca40024b4835400084c01f054b47560b1d354b4625cb45254ad106ca93064a5b02cb44028b430240c302000084480a244132350b1a134 12 4095 5 31 11 2047 24 16777215
def cc_2_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ae0ae0ae07d97447407025ab5a05a05814694604033843803233203202a4224201108100100084080080080004000 0x80945eb7145d001b4d001b45b2824db7e245afe15aaea15600094db7d14ab7c146000945adc05dabc05aa9d056aa505500084dabc04ab7b046000845000844a6a02e0cc02292f01e7fe01d80945c00094c7f8140a1a044ad705ca9b05480b46cb7826cb7726000096cabe16000086c803068000864801060ad605ca9a0547fd140b7156cb75348001b44b74248b732447fc150ada148000944a25044001b44b6c244b63144b6e238b6b234b66138001934b6e34480a244b62144b6c238b6b234b65138b61134807450b4825847704c0cb020b24340b48349b23341afd14aae8146b6803e0cb03297801e7fd01db66344b65244000944b5f044b63238001a34b62138b61134 12 4095 5 31 11 2047 24 16777215
def cc_2_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe037c02f40de80bc037012e005b02b6012492480490092012206381c7008d03180630046008a0514022804500840d080210042008106aea82a6800a 0xb48b9b340b9b340000b50b9c340b9225cb9a250000a4cb83028ba245eba145aba0456b9f45223f34d01a3490a8345021341001a4d001a49001a45001a41b9e15eb9d15ab99156b9815200094e00094db9713eb8513a40e136b9613200192e00192a00192600192200084d00084900084500084100083900083100081d000819000815000811b8f340b8e340b9225cb91250b8f340b8e4549de35c381350b8924c260244b88128001924b87028000824b8402c001824b8301cb9434fb9334bb90347b8d343b8c24fb8b24bb8a247b86243b8523fb8223b40e23737923300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082900082700082300082100081f00081b000817000813bf045fbee45bbeb457be4453000b5fbdf35e000b5b000b5a000b57bda356000b53000b52000b4fa3434e000b4d001a5f001a5b001a57001a53001a4f001a4b001a47001a43000a3f000a3d000a3b001a39000a37001a35000a33000a31bd815fbd615bbd2157bd0153bce14fbcd14bbca147bc814300093f00093d00093b00093abbb139ba3138000937000936b95135b8113400093300093100192f00192b00192700192300085f00085b00085700085300084badd04a00084900084700084600084300084100083700083600083500082f00082b00082700082300081f00081b000817000813b71460a8a1580009547fe140ad806ca9c06400085c803058000854801050 15 32767 7 127 11 2047 24 16777215
def cc_2_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00e4132010a284042020050008004001d0ce807403a01c82d836c03505a02d006803209900c80640320168a1680a00404104002 0x7c34013335c07e350000950bbe140bc725ebc625abc4256bc3252bc224e1c224aba9246bc1242001a3e001a3a001a36001a32bc015ebbf15abbd156bbc15206a14e23f14a0a81460ce14200193e00193a00193600193200092e00092d00082d00082900082500082100081d0008190008150008110e515c9dd150bb7238001a3415e138bb6134bb5038000834bae140bb135cbb0350bad140bae340bad254bab458baa450ba805cba7054ba603c001834ba501cbba34fbb934bbb8347bb4343001a4f001a4b001a47001a43001a3f001a3b001a37001a33bb314fbb214bbaf147bac1430dd13f1c213bba9137ba413300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081300093413335c028350b9c154000934 13 8191 6 63 11 2047 24 16777215
def cc_2_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21ce2ce0ce09ba9818c68a17e67a27437026085e15265013e93833422e32262011081000e10e00a2062060022001000 0xb5c001a34000834000c5e000c5d92735d8ff35992635593a351bde349bdd341001a5d001a59001a55001a51001a4d001a45bdc15dbbf159ba0155bdb15100085d00085900085500085100084d000845adf03a000836000958ba235c000b58bd9354000b50bc7138b9e134000944bc6248b9d24400094cbbf148bd7144000940bb1138b92134028344bc5148b9a14413334c000940bd546cbd4460bd336c000b68ba0364000b60bc4138b99134000944bc3248b9824400094cbbc148bd1144000940b8313496b45c000b4c01a34806a344000b40bc2148b97144bcf0380008341c2248b85244983144bab14841014483f45cbaa14840f144bcc568bcb56098735c83e34cba913840e134ba5138bc1248b9624400094c0ce148021144000940bc9018000814000924bb135cbc5350bbe254000924000924ba5018000948 12 4095 5 31 11 2047 24 16777215
def cc_2_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xd301a4074016585cb018a1b100e181a7394c06940d280981a9b2d24224013e147808e811a8533046600c4118802e0658087478e801b043600680801a 0xbfe02c0f102c0008140f413cbfd13416f06cbfc02c02201c000a6c000a64000964bfa14c00194400086c001834000814001b5d001b5500095e00095d000955bf715280514a00094600085600085593a04e80304aa280468ff04200183ebf803d51103c00183a00183600183500183400183215702e02502a23a0260fc02200081ebf701d000814000814001b5d001b55000956000955bf513dbf413500085e00085da8804abf3046000816000815000814c8c45fc8a45bc86457c82453001b5f001b5dc8135b001b57001b55c80353001b4fc7934b001b47c74343c7325fc7125bc6d257c6c253c6924fc6524bc60247c5d243c5823f001a3b001a37c5323300095f00095dbf915bbf215a000957c5015600095500094fae014b00094795a14300093f00193b00093700193300092f40212b0009271a312300085f00085e00085dc4f04fc4904ec4604ba7f04ac45047c3e046c360438e3042c3503fc2903e00183b00183a001837001836c27033505032c2602fc1802ec1302b39002ac12027bff026bfb0230ef022bf901fbf601ebf201d9d035492f34cbba138b8c13493d034be346cbde464000b4c8ff3488fb344000b40bb9148b8b144bef0380008349de25c0e52549dd1383811349dc36cbed16cbec160bb8138b8a134bb7138b8813415e138be913497834cbe7238260234bb5138b87134be246cbdd4649d445c000b4c94134893a344000b40bea238001a34bb4148b86144be8138be6134be5038000834000b54001a3413334c000c5e000c5dbe3359be235192734d8fb349926345941341001a5d001a55001a4d001a49001a45001a41ba214dbe1149be0145bbc14100085d00085500084d000849000845000841000839000831 15 32767 7 127 11 2047 24 16777215
def cc_2_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81a80a61a60a60a4171a6c26c06826615875235205204e24a24a04a04434404214204204014003e138338034234001a 0x6d1380aa45800095cc2525ec24252c2324ac21246c2023ec1f23200095e25815a131156000952c1e14ec1d14ac1c146c1b142c1a13e00193a001936c1913216712e0f412d4030290ff02100081d1550190008150fc011c1603cbfe024c1602c394024000814c1713c3931343e706cc1504c001844c1402c16701c0f503c393028bfd0200aa458000c50c04244242124000a5cc0d24cc0c244000948c05140c05340c06450242140c04130c0225c001928000a5e25825a131256000a52c1124ec1024ac0f246c0e242c0b23e001a3a001a36c0a232c0915ec08152c0714ac03146c0113ec0013239312e02212d00082d02502900082510702139f0191a4011 12 4095 5 31 11 2047 24 16777215
def cc_2_97 : Nat → List (Nat × Nat) := unpackCursorV4 0x9989809429409409409409027e97266e26c16a16a06a06436406216016005c21ff1a21050a30a0062041040021020001 0xc5ea2f45a926456000c52c4435ec43352a8434e80134d001a4dc2f249001a45c42241c4114dc1d149c0f145c40141bf305ac3f05600084d80304900084590d041a8b03995b031c3d04cc3801cc380440008148fa15cc3c15494906cc3b04c001844c3a03cc39034c3702c80101c001c6c000b6c001b6400184850a040001834000a345070284f32344f3238000a5cc31128c30124000a5c02313402323000083c001b5e001b5d001b55c34352c3334a001b46000a5e001a5d000a5c001a5a001a56001a55000a52c3224ec2f24ac2e246c2d242001a3e50a23d001939c2c131c0b12dc2b129c2a125c1912100183900183100082d00182900082500182150703c00081450a14c00194400186cc2802c00181cc170380f40302330240009240f101806d124c22450001924 12 4095 5 31 11 2047 24 16777215
def cc_2_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xa409c49829809619608688418408028006ca6c06c052d4c34c04a14a04a04811d61a11810c6044021001000000000000 0xc1b02cc5f028c5e02406b020000854c02024001824c5c36cc5b364c0b03cc5a038c5903427e030c2002cc0102400085402303c00182cc5726cc56264c2c04c001844c1f03cc00034c1902cc55028c5402403c020000c5ebf745d000b5e000b5200095e00095200085ec5205dc5105c00084e00084da8603ac3f036c480588fa050a23044000b440aa458c4e45ec4d452000b5ea2f35a926356000b5294134e8fa34d001a3dc4c239001a35c2d231c1113dc4b139c4a135c1b131ae104990604100083d9320390008358ff031c3d044000814c4815ca84154a8812cac906cc4702c94101c8fb05ca84048c3c040bf301c000b48c38038 12 4095 5 31 11 2047 24 16777215
def cc_2_99 : Nat → List (Nat × Nat) := unpackCursorV4 0x821042083e37c0d65a0b40680d01732684c0945282504a088cd41a0340590b0133260358680a312220404000 0x4f303cc7d02cc7c024001c64c7f36cc7e364c3304c001844c2f03cc7b038c7a0344fe030000854c7836cc77364c2d03cc76038c750344ef030c1415800095400085c167058000854022050c2502cc09024c72024c7046cc6f460c6e06cbfc128000924c2403cc0803400082c022028000824167020c1104cc6b048c6a04432e040c6803c00183406d02cc2303cc07034c1d02cc67028c660240c1020000844c2202cc060240aa458242024c64568c63560c6205c364058c0f054c61050c2102cc03024 11 2047 4 15 11 2047 24 16777215
def cc_2_100 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f05282e500488391011c0e301460088091002200430285030a0214041827718494c7040e001b0236006c00d80180630006000c000c1814080448001 0xca0458c9f450cab46c000c68000c64caa460ca9458ca8450ca636cca3360ca116cc9e160ae4038c9515c000944c91018c9415c000924c90018000b4c00094c081154c9713c001934000814c95350c94150081450c91350c90150c9c46cc9b460c9a26cc99260c9816c000968000964c96160c9315cc92154c8f018000814000c5f000c5ebf645d000b5f000b5ed4a35dd4035c000b5b000b59000b57000b55000b53000b52d3b351d2f350d2b34fd2634bd19347d0e343000a5f001a5d000a5b000a59000a57000a55000a53001a51001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095f00095ed0b15dcf815c00095b000959000957000955000953000952cf5151ce3150cde14fcd714bcc6147cbe143cb313fcac13bc9d137c8e13300192f00192b00192700192300085f00085e00085d00084f00084e00084b000849000843c5004200084100083f00083bae203a00083700083600083300082f00082b00082700082300081f00081b000817000813c4715800095400085c941058000854801050c4e04cc44044c8b044c8926cc88260c8706cc85348001b44c84248c83244c37148000944c4d05cc4305400084c801048000844941040001b64001834001b6cc28138000934c3404c00184400083c001838000834001830000854 15 32767 7 127 11 2047 24 16777215
def cc_2_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5b50ccb12c42e3b0ac0b02c0a89fb785e0781d16c9b04e112350a31906010840100220800200000 0xcc546ccc4460cc326c1cf260cc0254cbf16c000b44cb6048000b4c000940cba238001a34000834000a44cb5028cb6350cb515ccbd46ccbc460cbb36c000b68000b64cb9360cb816ccb7160ae6048cb4038000834000944000924000b4000094ccb246ccb1460cb026ccaf260cae16c000968000964cad1600a945c01f4540a9350000b40000930ae5048ca545001f35cca0150ca745cca4450ca215cc9f150ca7350000b48ca5458ca4450ca2350000b48 10 1023 4 15 11 2047 24 16777215
def cc_2_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9760d8360d0b40cc69aa425494205801e2781b36c1b05d1705c152541411f470184601444104c01 0xce246cce136cce036043716ccdf160000924cd9028cd9150cdd46ccdc460cdb26ccda26002416c0009680009640fc160cd8018000814cd635c0b2350cce15cccb150cd435c07e350ccd15ccca150cc2140cd235c0b2350cd035c07e350cc1140000b5ccce25cccd250cc8050ccb35ccca350cc815c000d6c025568000d6415f560cd536ccd3360cd135cccf350ccc15ccc9150cc014000086ccc7060cc125407c34007c34012a450cc2350cc134000094c 10 1023 4 15 11 2047 24 16777215
def cc_2_103 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023428d023408d0224461a18015e08f223c00f003c00e823a00e803a00d063400c433100c403100bc22f00bc0291806800040000000000 0xca235ccfe354cfa128001924cb5028000824cc334fd0734b3b2347437343d0624fd0524bd03247cff243cfd23fcfc23bcfb237cf923300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b0008170008130009380a9450000940cdf25ecda25acc92561cf252cb724ecaf24ac9e246c99242001a3e001a3a001a36001a3213415e0fc15a15f156257152cf714ecad14acf6146c9614200193e00193a00193600193200092e00092d00082d00082900082500082100081d000819000815000811cf215c07d150cf0238001a34cef13810c134cee038000834cec03c001834cd901cce8458c9f450c9415cce6154ce513c001934c90018000814cf434fcf334bcf1347ced343001a4f001a4b001a47001a43001a3f001a3b001a37001a33cdf14fceb14b12e1471cf143cea13fce913bce7137ce413300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813000920 14 16383 6 63 11 2047 24 16777215
def cc_2_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406a03309980ca0d93298d3859c04a125011848c04116080f4462630057823621a00d0068020510008004001820c00600300006 0xd1f35cd1e350d1d15c07d150d1b35c000d6c803568000d6493b560d2535cd24350d2016cd1c160d0315ccf115000086cd1a060d16238001a34d14138d12134d10038000834000b4cd0214ccef140241040ae9038d1635c9ba350d0115ccf0150d1435c9b93503aa15ccef150d1235c9b8350d0225c10c250ae8038d1035c9b7350d0015ccee150d1846c9b6460d1736cd15238001a34cff16cced160d13138d11134ae7048d0f03800083400093400095c25745e02545a024456134452cab34dd0d349d0c345cb9341001a4d001a49001a45001a4143715ecdb15accc156cc3152000946000945cb813ecb013aca1136c9a13200192e00192a00192600192200084d00084900084500084100081d000819000815000811d0a03cd09034d0802c001824cc801cd0435c247350d0224c3aa244d01128001924d00028000824 13 8191 6 63 11 2047 24 16777215
def cc_2_105 : Nat → List (Nat × Nat) := unpackCursorV4 0x920a4418f098ec63018035c11700581160058015825601580501892c24007c51f005c8170054215005010a28184040810004001000010000 0xa3d001a3500094c0a9350000b40d2c45ed2945ad244569b645292735e8ff35a93b356a2e352000b4e000b4d001a4d001a49001a45001a41001a3dd3f23a001a39d3e238001a36001a35001a34001a31cbc14dcb1149ca3145c9b141cb913dd3d139d3c135c9613100084daee04a000849aec04800084600084500084100083daee03a000839000836000835000834000831d3a03c001834d2801c001a36001a35aed03a000836d37238001a34cb6038000834d34458ca4450c9515cd32154d3113c001934c91018000814d2c34fd3934b9253479b6343001a4f001a4b001a47001a43001a3f001a3bd3823a001a37001a36001a33ce014fcdc14bccf147cc4143d3613fd3513bd33137d3013300192f00192b00192700192300084f00084b00084700084300083f00083baec03a00083700083600083300082f00082b00082700082300081f00081b000817000813000b40d2e238001a34aeb048000834d2d46cb7b36cd2c360d0616ccf416000084ca86040aea038000b44d28048d28350d2a46cd2946080236c000b68000b648ff360d0516ccf3160d27038000834000b5cd2215cd1f150d1b050d2115cd1e150d23458247450d2224cd21240 14 16383 6 63 11 2047 24 16777215
def cc_2_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xea01d207a407382e603ca0734c6680cb059603280e500c9038e0b180de89a72cad45540aa0132446400c8019002d0a5a00ac115802b0056000d40003 0x3b112cd5c3500009502511383db12c13425e000a5a000a56257252d6324ed6224ad61246d60242d5f23e001a3a001a36d5e232d5d15ad5b156d5a14ed591423c212e02512d00082d02202900082516e0213e00191a6011106054d57034d5503cd5302c00183c001834000814d5614cd5414415613cd52134104064d5104c001844d5002c02501c001b5d001b5500095dbf715a00095600095500085e00085d8fb04e80104aa2304694104200183e00183a0018360018320f502e02202a23302616702200081ebf701de5b45fe5a45be57457e53453001b5f001b5de5235b001b57001b55e51353001b4fe4c34b001b47e46343e4525fe4425be41257e40253e3b24fe3724be31247e2c243e2723f001a3b001a37e2123300095fe1e15e00095d000957000955bf9153bf215200094faff14baef14a0009479e014695c14300093f00193b00093700193300092f40412b0009271a5123000857000856000855e1b04fe0804ee0104baa604ae00047df7046df2043930042df103fde103edd503dda903c00183b00183a001837001836d9e035d88034d8603350d032d8302fd7502ed6702b3bf02ad64027d58026d4f023153022bf901fd4e01ebf201d000944000b4ca2e45e80345a802456927452b7b35ed2a35ad25356d18352000b46000b45001a4d001a49001a45001a41001a3d001a39001a35001a31cab14dd4c149d4b145cad141cbd13dcb2139ca6135c9c13100084d00084900084500084100083d000839000835000831d4903c001834d4802cd47024d1b01cca735cd45354d1834fd4634ba9f347b7b343001a4f001a4b001a47001a43001a3f001a3b001a37001a33ce114fcdd14bcd1147cc5143d4413fd4313bd42137d4113300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813001a34aed048000834 15 32767 7 127 11 2047 24 16777215
def cc_2_107 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219209208e28a28a08a08a08245384a44434024004004003843803803423023002c216b1601600c5082061022020001 0xc41240a94500c414015e12c06c018000954d7814cd7714403d018d8225ad80256d7f24ed7e24213415e00095a000956257152d7d14ed7c14ad7b146d7a142d7913e00193a001936d761320fc12e15612d40502916902100081d0f2019000815167011d7104cd6d044d55034d6901cd7004cd6c044d5703cd6f04cd53024d7103cd70034d6f02c3c3024d6d03cd6c03400183c001834d6913c000814d7414cd73144d7213c3c21343a5064d6e05cd6b054d6a04c001844d6802c0fc01cd6604cd6504415703c3c2028d520202601340e8038251124000c580a9450000a54 12 4095 5 31 11 2047 24 16777215
def cc_2_108 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cbc6023011808c0440a2011007c33e01f00f807c03c09e00f007803c01e00e8274038088503c112309004801050608300084001 0x1b5d000b5500195e00095d000955bf4152af314a001946000856000855da604eda204ada1046d9f04200183ebf803d51103cd8402ed7302ad65026d5402200181ebf401dd9b15cd9a150597238001a34d98138d97134af1038000834d9335cd92350d8d458d8c450d8a018000814d9d34fd9c34bd99347d96343001a4f001a4b000a47001a43001a3f001a3b001a37001a33d9514fd9414bd91147d90143d8f13fd8e13bd8b137d8913300192f00192b00192700192300084f00184b00084700184300083f00183b00083700183300082f00182b00082700182300081f00181b00081700181300081451214c001944001864bf804cd8702c00181cd8504cd84044d7203815603023a024000924d8135012715c161134 13 8191 6 63 11 2047 24 16777215
def cc_2_109 : Nat → List (Nat × Nat) := unpackCursorV4 0x8224102080fc27e03f01f80f427a03d01d84ec07603909c80e40720390198cc8162087a83801c008184002001000218100080001 0xdc035cdbf35000085cd69050dbc038000834db9458db8450db525c000a5400083cdb2030db015c000954daf14cdae144dad01800081400093c00185cdd434fdd334bdcf347dcc343001a4f001a4d000a4b7992477842457db243dcb23fdc923bdc8237dc3233dc214fdc114bdbe147dbd143dbb13fdba13bdb7137db6133db412fdb312bdb1127dac12300084fbf804b000847bfa04300083fb0003b00083795d03300082fdab02b000827daa02300081f40601b0008171a7013da8138da7134af1038da503cda402cda3024da003c 13 8191 6 63 11 2047 24 16777215
def cc_2_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0340623c41882c2d80ac2a5d40280500a0140204400800a314028038c608c01803006000600000000000 0x6ef844ddd271bb84d2bc81c548854da0069bb40b3764126e801cda5068003d77781aaeef15e000aba001556fd4a957a14a9e128c0011580022aeed84edd8095bae11b75821000c3600186a0030d3614176ba02ad6604daac08afe80f5fa81ddd22b9ba25400022e6e8050d2e4700038d37389c6e6934af20700010d1e09aa6e525c000ca8f0a95371d2e000654dc6251b8a49371014000424 11 2047 5 31 10 1023 23 8388607
def cc_2_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60710b881c01e006f077815d8ae05606a054c1944c222005000782390dc02dc16c0b601b00c846013001608ac152101a0002000 0xb50dfe15002734402714c92745e000c5a000c56a2e452dff35adfd356aba34e80334d001a4ddeb249001a45dfc241dfb14dd7c149d61145dfa141df9139df813100084d801049000845948041ac403995f031df604c00183c00183400081493915cdf5154dd614cd9f14490c064df404c001844df302c80301c001c6c001c64001b6c000b64001848001844512040001834000a34000824000b54dca25cdef2544f6234dc725c5032340008244f6238000a54503240000a54de9128de81244f0028db525c042234db015cde515402613400081404213c02623000083c001b5e001b5d001b5cdf035a001b56001b557db352001b4edee34a001b46ded342001a5e001a5d000a5a000a56001a55000a54001a52dec24edeb24adea246de7242001a3e51223dde613d001939001935de4131d5f12dde3129de2125d7612100083d00183900083500183100082d001829000825001821001834 13 8191 6 63 11 2047 24 16777215
def cc_2_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xca5e30b00758aaa0d5029854c0a40d1067853c09e04d0a507280920c90218d0c086041090427823811c00c08582281092c090001 0xbf745e000c5d000b4de20345000856000855000846e1f045c51044dde02d001825ddd03cda8034af7138ddc02cda7024e1d248e1c244af6158af0148000944e07058939050a28044ddb03cda6034000b4492235ce19150e0d244028144260134e0b03815e24ce0a0280a9450028340e0d1383d1340e0f349e0e341e0d23e3d0232b02029945021e0b138e0a134e1a45ae1845692735e000b5a000b56a2e3528ff34e93934d001a3de17239001a35de7231e16149e15141d6313de1413ae13139e12138e11136e10135e0c134d7a131af804ab010499e304694404100083de0903a8ea0398e40389e3036000835941031df6044e0502c00183c001834e0504cab4044dda03cda4034dd903cda3034dd013c000814e0715caba154dd814cda2144a90064e0604c001844e0403ce03034e0202c8ff01ca88158000954af514893a05caba048df5040dd703cda1034a9e34c 13 8191 6 63 11 2047 24 16777215
def cc_2_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xca188f1057bae150e98c9a8c7055f93f07a4cad81300588b01061f13c2708d8938242408788d21820a810002 0xe3e03c001834251024afb158e3f148000944d6304ce3d048e3c044331040dbb03cd8f034d7f02cd5a024027044e3a03c00183415e120e1605cdf9054dba04cd8e0443da038163030d7c02ce39028e380240c3020000844db903cd8d034afa158db803cd8c0343d90281620200a9450260144e3303c001834e36568e35560af9148e3405c369058d61054e32050db703cd8b0343d8028160020d8a03406c01402804ce2f03c0018340c402ce30128000924e1505cdf8054db604cd89044d7e03cd59034d7a02ce2e028e2d02407f020db503c00085c04203c001834001a34e2b36ce2a364de604c001844d5f03ce29038e28034280030db003c00085cde503c03d01402603c001834001934e2626ce25264e24128000924de404c001844d7602ce23028e22024041020ddf02c001824 11 2047 4 15 11 2047 24 16777215
def cc_2_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xda01a81a2e4c1887914ee09cc2338c6504c609801aa0c4b128e11180a20242048204e049b8136026a04cc11901281446146450b8213080e300828002 0xe6116ce6016400095ce5f158e5e154000950000c5fd4e45e000c5dea235fea135be9e357e99353000b4f000b4d000b4be93349000b47e8d345000b43000b41001a5f001a5b001a57001a53000a4f000a4d000a4b001a49000a47001a45000a43000a41001a3f001a3b001a37001a33e8b15fe8a15be87157e8315300094f00094d00094be7e149000947e79145000943000941e7413fe6f13be62137e5d13300192f00192b00192700192300085be1e05a00085900085700085600085300085100084700084600084500083f00083b00083700083300082f00082b00082700082300081f00081b00081700081300095ca88150afe148d17054abc04893f040dd403cd9d034df3148000944e1a05cdff05400084c8030480008448ff040dd303cd9c034dd202cd9b024e1904cdfe044dd103cd9a034e5926ce5826000096ce0216000086c8030680008648ff060e1804cdfd044dcf03cd99034d2e03c597034dce03cd98034afd148dcd02cd97024e56348001b44e55248e54244afc158af0148000944abb05893e050d2d044dcc03cd96034001b64d87138000934df004c00184400083c001838000834001830001b6c7db04c001844001834dca03c00085cdef03c4f603c001834001a34001c64e5036ce4f364dee04c001844deb03ce4e038e4d034500030dc703c00085c4f001450303c001834001a34e4b36ce4a364e49138000934ded04c001844de703ce48038e470344f5030cbf054dc203cd950343dd028165020d50128000924dc104cd94044d8203cd5d03400082c0250280008240fc020dc003cd93034dbf03cd92034d8102cd5c024e4346ce4246000096cd6816000086c0250680008640fc060dbe03cd91034d8002cd5b024dbd04cd900443dc038164030ce2024dbc03c0e8014 15 32767 7 127 11 2047 24 16777215
def cc_2_115 : Nat → List (Nat × Nat) := unpackCursorV4 0x8ba8a088184284051a4e14e04e04e04264014004004003463402a52812422402212201e21e01c11c018204a021020001 0xe8225ee81252e7324ae65246001a3a001a360fa15e25815a131156167152e8014ee7114ae7f146e5f14200193e00193a00193600193200092e00092d00082d00082500081d000819000815000811000934000b5c00083425845d022459131455029451e7d35de76359e6b355e7c351001a5d001a59001a55001a5100095e00095de7b14ee7a142e7213ae6313600192a00192600085d00085900085500085100081d000815000b44e78458e77454000b5ce76358e75354000b50000924e73258e7225400095ce71158e70154000950e6a458e68454020354e66158e641540aa3580aa45c020450e6a450000b50e68340e66450000b50e64340e6e468e6d460000c5ce6c458e6b454000c50e69358e67354e65158e6315406f45406f15c 12 4095 5 31 11 2047 24 16777215
def cc_2_116 : Nat → List (Nat × Nat) := unpackCursorV4 0xd23d20d20ce2ce0b6cb60b60b03ae1ac179a7617607037006e137c3602682412402211a41a0181180069060041021001 0xc8b46cea016ce9f160e97348e91344e96458e90454000b5c941358804354000b50e9d238001a34e9c138e9b134e9a038000834000b44001a34e9713400094c0aa358e9845ee964528fd35ea2f35a926356941352000b4e000b4d001a4d001a45001a3d001a39001a35001a31e7814de69145e7613de95139e94135e5f13100084d00084500083d000839000835000831000b5c001a34e91134000834000944a2f45d801459926455804451000b5e000b5de9234ee90342001a5d001a59001a55001a51001a3d001a35e8f15de71159e6b155e8e151e7713de6713500085d000859000855000851e2004a00084600083d000835000c5c0224580fa454000c50e82158e7b154e8c048000844c6e154e86150c7246ce8936ce88360e85150e86350e85264e81258e7a25400095c167158029154000950e840180008140009240009380aa458 12 4095 5 31 11 2047 24 16777215
def cc_2_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7018612b4b5484a9015202a405382a7014e029c05380a7014a0a9405280a40320521c4c0077f02fc05f013e005b42aa182a58481011000040000000 0xec005cebf054ebe03c03501cedf15eede15dedd15ceda15aed9156ed8155ed7154ed1152ed014eece14decd13eecb13deca12eec812d00081dec301aec2019ec1018ebd016000815000814034011001a48001a44001a3400192ceb924ceb8244eb325ceb2254000934eba25eeb725aeb6256eb5252eb424eeb124aeb0246eaf242001a3eeae23d00193a001939001936eae13100192600192500082d001829000825001821001a36001a3500193600193500093400192e00192d00083d000835001a3c6be14c00192c0321202c704c00084400082403d04800095c000934035038001a3a001a36e2415a001956b0814a00194600193e00093d00093500193200192e045122eaa05ee2305aea9056c55052ea804eb0504aea704696204200183e2bc03d01803c00083a00083600083500183200182e00082a00082600182200181e03201d001a3c03212800192404804c00183c00082cfa445ffa145bf9b457f94453001b5ff9235b001b57f90353001b4ff8e34b001b47f8c343f8a25ff8925bf85257f84253f8224ff8124bf7d247f7c243ebb23feac23d001a3b001a3a001a37001a36f74235f7315ff6715ef6215bf5915af58157f48156f3d153f21152f2014ff1014ef0b14befe14aefd147eeb146ee0143ebc142ebb13fead13eeac13d00192f00192e00192d00185fe2105b001857c5305300184fb0304b00184796004300183f6bd03d00183b00183753f03500183300182f40802b0018271a802300181f00081deab01bea6019001817000815ea5013031011a87044000c5c8014588fd454000c50e98358e92354ea3048000844c87354 15 32767 7 127 11 2047 24 16777215
def cc_2_118 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8e8e8d3d0a6a0a0a0a0a0a07670705b58584340402b282828280500000000 0xedc553b1c18ec0053b7154edb06000214ed6573b3d4cecc4f3b252cec6063afc14ed6573b554ced44f3b4d2ced206000214ecf55000344ec5063b3154000cd3af814ec955000324ec4063b1d5cec6553b154cec44b000214 8 255 3 7 9 511 22 4194303
def cc_2_119 : Nat → List (Nat × Nat) := unpackCursorV4 0x8107a37a07a07627606c56c06c06c06826426406406026005e15e05c125c2401e31e01e01a2181161160160122009000 0xf0a15ef0815af07156f05152f04146ef3145f0313ef0213df0112ef0012d6c003d54203500081deff01900081503a011ed015cef3148ee91400b115c001950ef6344001a340af134ef9038000834ef6350ef515000094cef112c000a4cef112800094c001834efc45eefb45aefa456ef8452ef735aef4356ef334eee334d001a4deb1249001a45ef2241ef0239eef2310ab14d0019490a8145001941eee139eed13100084db05049000845eec041b090399630316bf02d541025ee7154eea14cee2018ecf14cee7144000934000924ec514cee2144ece25cee9254ee816cee6164ee514cee413cee312cee1018001814 12 4095 5 31 11 2047 24 16777215
def cc_2_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d0790f20e03c0380646c8188710620c038016d2a1502908e21252404808090020028c500a010220021002 0xf1e150ed53480b115cf19238001a340019380af134f18038000834000a44000944f1f45af1d456f1c35ef1b35af1a356f17352f0c34eece34df16249f15241001a3df14239001a35eaf231f13149f121410ab13d0019390a8135001931b0a04996404100083df11039000835962031eea144000934ef1144000924ed615cedc154035018000814f0f25cef3254f0e14cf0d13cf0c12cf0912cef6144f06018000814000934ef11440009246c113c0bc03c 11 2047 5 31 11 2047 24 16777215
def cc_2_121 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e27c97c07637607037007007006466026006005a35a05a05435405405405405404864234203e23e03e0383098023001 0x79695cf3f2a9e769b3d19327a295cf432a9e84533d049e7a012cf3e030003050002aa79b144f2d031dec513cb00c792014f362b9daa533cc89e79792cf2b031e46051b1016aa3025f322880014d3ca80c797944000a49e52063cb4ae79614cf2b289e544f3ca4960004146c3278a884d03cc1e79302d54404be48133c8c2201e81cf3c2bde76577ce8a779c94df38299e0a52bcdca379a945f34289da250bccc9f79893df3025de5c4b5b081eaa183500083be5006bc9c0cf92818f2202c0010540020a01e011f0f2b1d9c543c10a276ab44 12 4095 5 31 10 1023 23 8388607
def cc_2_122 : Nat → List (Nat × Nat) := unpackCursorV4 0x88084284080280064e5e35835805804e54e04e04a24a04a04624604604224204200fa0e0083080080042021001000000 0xf4c154000934f4f154000924f61156f57155f6014ef0814af5f146eda142f5e13ef5d13df5c12ef5b12d00081df5a019000815041011f3c16cf57158f4615000095cf4c13cf4f12cedc354001a340af134f55038000834edc450f52150000a5cf4f12800095cf4c13cf5745ef4045df5635df1b359efa355f54351f5334df51345001a5deb7259001a55f50251f4e249f4d24113415d001959131155001951f4b149f4a14100085de23059000855f49051e25049c56041f4715cf44144f3f018f3615cf44154000934000924 12 4095 5 31 11 2047 24 16777215
def cc_2_123 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a4394892190190090090090084668e6236016005e15c15a15a05815805805615411dc1a11621220a4005000000000 0xf80568f7f560f7e15cee524c001a44f1215ceed15400192cee3128001924f0c120f7703cf7602c000a3d000a35f7714af7614600181e00181df7b25af7a256001a3eeae23d00193ef7913df7813c00192e00192d00183e00083df7503c000835001832f66168f3b160f61154ed6454f71150ed635c0b115c000a54000954001834f6345ef3b45df7235df70355efc34df6f349f6e345f17341f6d259f6c251001a4df6b249001a45eb5241f6a159f6915113414d001949131145001941e26059c5705100084df68049000845c550416c502d547025f47154f4c154000934f4f154000924ed514cef614403d018000814f6626cf57264f6514cf6413cf6312c 12 4095 5 31 11 2047 24 16777215
def cc_2_124 : Nat → List (Nat × Nat) := unpackCursorV4 0xb83702c24ea9a3306604c0945282054006f2dc17c2f04f09c0fc1f03c2564a81502a04504c09010202000000 0xb115cedc154ef6144f9d018000814fa026cf9f260f9e16cf08168efa164f9c160f7015cf51154f1d14cef4144f19134001924001a340af134f9a348001b44f99248f98244f1714cf97148f96144ed1140f95048001844001a44f64238f93234f6d16cf4e164eb713cf63138f6b134f40130f41238f91234f6c16cf4d164eb513cf40138f50134f63130f0d238f8f234f1615cef0154eb113cf0c138f14134ee3130ee4238f8d234f1515ceef154eaf13cee3138ef2134f0c130f8b154f7b344f6524c001a44f6a16cf4b16400192cf63128001924f40120f8846cf87460f7a234f8616cf4224c001a44f6916cf4a16400192cf40128001924f63120f83144f0e24c001a44f1315ceee15400192cf0c128001924ee3120 11 2047 4 15 11 2047 24 16777215
def cc_2_125 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0134026014c0098013002600490692012402480490090052002400480090011e06301c6008b03140589409cf1202240030305810b000a181400005 0x1f7c2b8fbd1507dd91c00068d1f74270fb91347dc01c00060d1f686b8fb33507d58a03eb9161f5a8a0faa1307d59a03ea8911f8069efbf34b7de1a3bedcd0c00349e001a4b000d23800690c00347e001a3b000d1b80068cdf6c29efb514b7d90a3bec450df6027efaf13b7d609bbea44cc00325e00192b000c93800648c00309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00303e00181b000c0b800604e0648bf03045b81622bc09514c0036be001b5e000dadc078d680036ae001b56000da9c064d4800369e001b4e000da5c03cd2800368e001b46000da1c018d080034be001a5b000d2b800694c00349e001a4b000d23800690c00347e001a3e000d1ec00457dffe2b6ff61577f90a9bfb453dfd6296fe21477ef0a180064fc00327cead13d000c9780064b8003256001929000c918006489ee824200185f000c2d800615c0030a600184f000c25800611c00308600183f000c1f00020f5f8207800183b000c1c80060dc00106a001833000c1900060c5f5006000182f000c15800609c00304600181f000c0d800606400302e001813000c08bb58571ee42d8f5316477e0ae3e98561f4a2a8f0515076a8a63c7c571dee2a8f1b14c7d18a43e88511db4280f7115c7a90aa3c78531dea288001924 15 32767 7 127 11 2047 25 33554431
def cc_2_126 : Nat → List (Nat × Nat) := unpackCursorV4 0x9024802401200900460a3011808c0460200d0007c13d05e80f017803619b00d41680b401904c806403201900b845c000b8000000 0xfe0254fdf14cfc204cfa9040fdb05cfda050000a38fd8234fd7138001934fd6038fd5034fd3148001944f77120fcc040fd035cfcf35000195cfce150fcb040f76010fcc340fcb154fc9138001934fc6458fc545000194cfc4140fdd34ffdc34bfd9347fd4343000a4f000a4b000a47000a43000a3f000a3d000a3b000a37000a35000a3300194f00194b00194700194300193f00193b00193700193300092f00092b000927000923fd204ffd104bfcd047fca043fc803ffc703bfc3037fc203300082f00082b00082a00082700082600082300181f00181b001819001817001813f75011 13 8191 6 63 11 2047 24 16777215
def cc_2_127 : Nat → List (Nat × Nat) := unpackCursorV4 0x9050d61843082504200bf163cc05712e0548a8148a905027a8f01b3324514a01402444808890107a08401000 0xfd003cfb4030ffb358ff9350ff5150fcf03cfb3030ffb450000a5cff9450fce03cffe46cffd460001b6ceb7368001b64ffc360ffa358ff8350001a6cff7260ff4150f7a120fcd03cfb2030fcc03cff5450fcb03cff4264ff314cfca04cfb1040000a44fc903cff1358ff0350001b4cfef348001b44eaf340fee248001a44fc803cfb0030fec14cfc704cfaf040fc603cfae030fe7358fe5350fe1150fc503cfad030fe7450000a4cfe5450fc403cfea568fe9560001b5ceb1358001b54fe8350fe6348fe4340001a5cfe3250fe0140fc303cfac030fab030fe1450faa030 11 2047 4 15 11 2047 24 16777215
def cc_2_128 : Nat → List (Nat × Nat) := unpackCursorV4 0xe58e40e21e20de2abaa81a80a42a409c49c098296196063a6206016006005c25c05c05062182001e11e01c108a080004 0x20488b3022451000dae8006d540034ac001a55810127404892a03e48d00b242000d1f00068e800346c001a328028aebfe8555d6e25a257129801892896048400105a0018290004128006084003488001c501230a040751660388a2001b5d000daa80069780034bb01b24e808125406891a00e484001a3e000d1d00068d800346500415d7fc0aabad44b44b0252ffc12512b89080020b4003052000825000c108006064003022001a44000da2405c510b4a49024314880a824000211048c251013124000dae406117a02c8a4001b4d000da2c05097a0244b5011256808129000691800348a001a3e000d1d00068d8003464ff114d7f30a2bac44b447c252fef12511f89080020b4003052000825000c108006064003022001a44000da80918540b4a478001a34121894402449201005000082480722f403514800369a001b4580612f402c96a0144ad007252000d27000693400347c001a3a000d1b00068c9fe029afe414575789688fc4a5fd024a23e12100041680060a400104a00182100052a3f4c0f200a6d1004360000dae400cd600036a8eb535080112c0006951fa4078fb60307bd9184000531fa2098fb5040 12 4095 5 31 11 2047 25 33554431
def cc_2_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xe10392632406480c7058a0b100e200a8392459166a2803d107a00d441a0131065e089c4118421043e086828d00180410401c0838005040a000420001 0x128904435e8219ad4108d5a0806a4001b4e000da6800693400348a001a3d000d1c80068d400346303f14981f0a082ac4f5d942720a8135786098800612400308200083d000c1c80020d40030620b115c7848a816948e015e26800094c81e22f40ed16a0748ad039452000da70006d3400349a001a49000d22800690400347a001a350558a6bb8c52415028af0114181c09cc0dc4c400109a0018490004228006104003072001831000c16800609400303200181175711e80068e800346c001a3579e0af3d00569ec22acf631527680a73b8c529e0828cf0c142000c9f3ab84f400325c00192d000c1e80060d400103a00181900040a80060460e28bf06f45b835a2bc19514c0036be001b5b000dab8006d4c00369e001b4b000da38006d0e0c84bf06225b82f92bc16c94e0b449f05824b82a923c14490c00347e001a3e82791e80068dc00346a001a33000d19000657e0942bc00195b000cad000655e08a2ac001953000ca9000653e07a29c00194b000ca5000651e06c28c001943000ca100064dc00326c001935000c97c0d44b800325a00185f000c2d800615c0030a600184f000c25800611c00308600183f000c1e80060ec00306e001835000c1980060bc003056001829000c13800608c00304200181f00040e800606c00303200181700040a800604c003022001b5c8199ac0006d520206a10183488071a03f740f1f8006102436880e9b00006d32062690001b448059a03f700f1f7e06024612080992c3f6c0b1f7c040fda03c7de8180006db20246d0001b648179b040b85b205a2c0fd903c7de01816948c048624000082c7dc0103f5c0f1f76060fd603c7dd018408c96202e4910092307ea8163ee408204e078fb80308111b44070d8202c6b100d350000da640acd2000368900734081512400069120522910281448130240006111fa8078fb7030000d220006d120462885a523812189c40840e0001068001c58 15 32767 7 127 11 2047 25 33554431
def cc_2_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d61d60c49c21c20b28b20b01a84a80a61a609499408298208018007c245c4404023e13e00f80e00e00c10c0006000 0x82f2284174d920964d904626482e0a60006510003258f631287ae0920006481efc28903f25c81c12a416453000328800192c7718943b2849000324105425082bab441595820a6480f8315c82a228414cd5207c4b90372548290a60006510003258f0c128780892000648000346c001a3582809b00064d5ef0268eae12e000c9680020f400106a0b115c0004aa00064d00038bc001c5d81e1a6c138d2609a68b040341000d2e800695400349a001a49000d2280069060982b304b15109a0a6bcc052426228af63141000c2e800615400109a001849000422800610400305a001825000c0c8006044b4a4700af1340004ae00071780038bb04935d8219acc0e8d560906a2001a5d000d2c80069540034a2001a4d000d2284d0575e802b21311557ae0a8c11c52608c28200085d000c2c80021540030a200184d000c2282c4570b4a470001a3476989c02bc4d2082070000834 12 4095 5 31 11 2047 25 33554431
def cc_2_131 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b1534065824b0096012c024c1c9019200f461d0315c92b004e109c01184230044048408d861b0034046800c0218001c28340868005100a001008004 0x10855688422b00006d721066a0001a5c75892c0006951d5e4a108124c83f9223fb04d000346800193c13a89800020d20f46b90793500004a800024e0003474001a36000c9f00064c850a25400192683d82f38a416a0f00acc5a05283b8272c3412a0ec08c967042000c1f00020e800106c00183200041700060a800304c000822000c0f09d4074003468275138000c9a0c3c130001078001824893a2fc49116e23e8af118453000dafc458d6c0036af114353000da7c448d2c00368f11034388792fc41497a1fe4b70f425a87992bc39895a1c44a70d925286c127c32c93a18a4970b824a85b923c2a091a14848709924275d91fc0d48f9d5847b09515f84a0adc23055e1162a708714f8430a5c1f851e0fa28600193b000c9d413c4e400326e00193675d899bab04c400324e001926000c92800617dc4e0b600185762c029800613d6160960018474b282180060fc003076001837000c1980060bc00105b07c02b83a814800609c00104b07402313a010800607c8120360018170d4809c0f05700032b1072154000ca8410c530003291070144000ca03c244901622b906e26c83693041b05b00032d103a164000cb03b4c490b4a4700af1348351a40006d120d24910682448200a600065220ce2880019408330240006111f0c2a904c26c823932418c53000328800192c7a00943cc049000324105e250830a3641811820ba4a0f8b16c 15 32767 7 127 11 2047 25 33554431
def cc_2_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8bd1f43b2ec2deb06b1ac23888620809f17c1e1781c24a911404f13c07818460108310c02108002 0x522427049000146909c14c000496428c97a1444b50a125684f9293ad093a13c49af1423e84e91ec26c499fd024a00082d84d01480020944f0042000a3400062a4260d600036a909726c84b1320006971d6e4b0001a5475a9283fcc4d21204b908e25400051a4240d400018a108e340849a3642491800036d9091360000d363adc9a00034c8eb526084792e4234952000268000a340005a24228d2000368908925c84412a0006931d62490001a447579203f7c4d21044b908025400051a42091421006a0000b40 10 1023 4 15 11 2047 25 33554431
def cc_2_133 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09a19819809429407126a36a06816426025e15e05e05e05835805425215204e21ba1a01811420a50a0081080080004 0x1d664b8000a3485d8ae00024b21884bd0c325d86112e430496a1804ad0bf25585f12a42f4949d6048d0ac24577911f42f08f617424cfef125000416c2e40a400104a27a02175a12e42b092214c480eb8344000cae091854000346824313875c1a442c48e21602690af03885692e00029300014980bc03c000c1a42d917a16a8b50b4456859a2942c8d7a15c6a50ac34e7589a68006935dc6492001a45781920c2ac8e615446200194d11f8a4800651447c28308813d83f89a800213561a092000845854820ac380e52d00630a724c84e12600024a213c6b90a63548451263ac48f214a248eb924c78c91e4024492140050000824 12 4095 5 31 11 2047 25 33554431
def cc_2_134 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c29c09c09639607ae7437407407406e36e06e06a26a05e65e05a25a027a2222201e21e01c10e70e0083080023020001 0x51a43704921ba2b90dc13c0004963ae897a1c24bb0e024e85e925437c91a13e484f6b23e86f11ec36c499ff824a00082d86d01480020944fc0430ca25884f1283ac0911d726890d613486a81c3ae4d4048c2a0ed4238000d1a090c4e00032690d003800041a00029121382490d745e86a229434cd7a1a46b50d13568679a93abcd3a13c69b0ce24986692080068f5d9a472001a35786118c22453610228a00193d11f89c80064d447c262b0f0494b482080020f61980720008354b3818c32497214e4890c924c85692200024a21946b90ac354864136431c992106498eaf23c8630923ac895215a4890bb12475912a3ae0912026248eb325c 12 4095 5 31 11 2047 25 33554431
def cc_2_135 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408e38e08e08c18c08a18a08628606325c35c05825615225015005005004a348148048015a1401210e2045002000000 0x21e44a8eb824487b8923ae49300014690f714c0004963ad895a1e24ab0fe24e87e926c3f09321824950fb24687d122c3e4912144484f5023e87c11ec3d849a00624a00082d87a8148002094500042eba26c87892c43909400014b90f224c75922a00068d0486270eb235c87691c43b04d21d6070000a5c878a2f3add1761e06bb0d235985a1aac3bcd461dc6930ea341000d2ebd009640034aaf5e251874924c3a09040032ba258159000caa895c54612c29b08d14500042eb8a41640010ab0e7051715024b16c1061ca4b90dd25c0004944384db21c86c909824c75b91e438c4900014a90dd124 12 4095 5 31 11 2047 25 33554431
def cc_2_136 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3d82d42d40ca5c24a6ea609689608498407487406485e35e05e05e05835805425405024c219a1421401021000e1007 0x10ed3548589a23b508d1d664b8eb924c000d1a090c4e221a2b90ec15486b0a642c051000327910c25c87592a435493215e48911e348000da2442c9b21d44c90d425c85712a433c93223a49111c24484f920446c522234289119048000c224420db21d26c8eb523c7a011c3ccc8d1d6e461117128880092000719220e6d90e836475b91e3d8c8e1ebc468eb523088a894438c49219c6b90ab35475791e3b8c8e1d9a468eb1230889894431849219a6b90aa35475891e3c308e1e06468eaf23088889442944922084d10e126075b12a3accd5221a26910c038759a2809185400014a90dd12407981e00060d1d6a8bd0e145d8871acc42cd4616c69b10a3498849a2c33cd062104b3107251000d26bccc92400348af6324184b8aec23c55400329a258149000ca2895c505c560b2c5c051000426c41812400108ac5a04187292a440c9322064b90f22540004944410db21e26c910225c88092a4244931d6a479100124 12 4095 5 31 11 2047 25 33554431
def cc_2_137 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0152069c15301a40546068415080a1013619e513b037600e60dcc039807006e001b81318b169a2a0454007860e021c00203038107000c041800006 0x102828113d450409898025c4822768a00961200360240002d700012b913725c89b12a000291000124862d03801a814451117a2868a514225e8a012944fc93627c49513c24689d122b8c056991e2acbc914e4078a118b04e8ae026c4c712e04a89144e4179c5c0b513805662f829008413800109400084600d02144d40f800307400183628b01902f80b800105400082604a01103380780b403a05d12c00040e44c404225e0a800183489900e01cc4b00b803112f01402d80c00060501184b808b23c02d09444c44922600d912e06406f02e44b413225808885403c0004164b0517e5748bd2b645b959a2bcab114e5328a529635f9479adca1cd5e5086a728234f9401a5c9f8d1e4f868727a25f93612f49a096e4ca4af261253925929466893e30c49b16b24b8a4125491c91e45a48d21924583e91fc1448edfbc46ef7c23390b0afc82057a4062b71f315a8f50abc70c55a36c2a719b1528cd0a7c63c53a30c29b18513f8bd89f45e04ec003275177137000c9b45b84cdd7826516b12f8ad89745204b5cba0bee2c05b64702bb17414d79009eb1004b4f3023a5a810cd8c07e62a03b2b781b94540cc98c05e40a02b10b81386a808e28e03e00081d8a280dc4d006626602e0008158958098164045d704890b625c89492c44a095217a4a10d724c8591223ac895221c4d90ee264869126449892224a4890a22401230a800065522464d90c126885a13244889822422d9120160 15 32767 7 127 11 2047 25 33554431
def cc_2_138 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609229015da5a15625605035004c24c04824804614414404404403e33e03c13c01ef1450e3045040021020020001000 0x45791400012980009248b522f45a114a2cc4b51652568a5127458c9362ba48b15c2428b10af458456a2c02ad15f1520540a34574515e0627c00193a000c9b3b8c4c847c25d15c12d01601486ac08400103a0bb01900040a82500462b04b91562508a78a24560d7229a2a914e1448ab22809184922a88a114b14c8a9228090c49229e6a114e15c8a68a6452c4d22b48bd1594528ab92f455494a2a648d1512458a80ad453055a29429d14914d11f89308f849400124913e01904580892bc5717822780ce12c8a3014000209092a298ba512c89900a44fc97227c47914612c02d09000020922824a1141450 12 4095 5 31 11 2047 25 33554431
def cc_2_139 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009008c259a5615414a54434403e33e03e03a23813803422292201e21641411401021000c2082080061041021001000 0x36489e00d80f23086b51833568c11a74604d0a3004bd17f25a8bf12b45f4949d6849c001a4a000d233abc909e1847cecb23d82909cbb944c400325af01129000c92bb8c484d9007a571035000416c5f00a400104a5160218bb09a00024922f4498001a4481f0ae45e44f1e18258ecd14c000c9c45d44c22e62a917613c000c0a3b304f22e626800092475f09e00064d1d964991752448ba0b645c8591e242b917113c000c9645c00622de02916d4508b20a64524d722a26a916c2548b18ae04cc5122ce4b11692448b3a28090c49229e6a114e15c8b20a2090c52048c25813335c 12 4095 5 31 11 2047 25 33554431
def cc_2_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0be0b458777e47e07c17a17056e16e06c16a16a06623783413023002e12e02c12c02a110d0a3081080080061041002 0x467c17233c0780018348ce81601b007236a2bd1b415d8d98a746c853636227d1b013d8d789e00064e800326d1ac135000c9a3b444ca35625d1a812d8d389600020763440351a10198d000c467005800102a000814035808c52496230e4a91532448a509604c8d301622b8f19238000d1a02bc4d01d007000083405892246504d00012891914500005264664d7a3306b51973568cb1a908f8d3a32469a001a3d78a11c80068d5d5e46319515e8c98a9452852a2c62931901468c90a0c6404d815026a8080494b582080020f41b007200083500d018c6309723144a01321448c61ae46291423108a118e45e8c6a29462c97a3124a51872468b612282ac51847c28a0009448b189745244b627e03208c0118bd0a43b2c500003268ed423400051a3b50921d72498f09128 12 4095 5 31 11 2047 25 33554431
def cc_2_141 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42729c25294250942326a5a05cd7050d404110040100298a0280a01545014050140500140000000 0x8d715c8df1548de1540005248cf95c8dc1548da26c8e0a648e015c8df94c8de9448dd93c8dd12c8dc8188db8140005548d71348cf8140005448d69348d3018000d348d512c8d28188cf0148d715c8d694c76a13c8d492c8d2018000c148d513c8d49340005248d18188ce8148d314c8d293c8d21348d192c000414 10 1023 4 15 10 1023 24 16777215
def cc_2_142 : Nat → List (Nat × Nat) := unpackCursorV4 0x8023f05f80f817c03c09e00f007803c01e00e047003609b00d026803401904c80620b101802c005e0ac0d5821660a00110002000 0x8f011a47505423782711df03476e12a3b711423ae6b91da3508eb9a74758d263aa6851d43411231ae47489423a08a000095c8e71a847345723968a11c73408e39a04724d423906811c625004082a47a517a3748bb1e435e4939aec660d6524c6ab1e83528f39a8c794d423c869d1e33498f09a14778d040034bb17f259000d2ac7749463b849b1db2458e88af04d05762c22b21311558ec8a947605463a62a11d114e8e78a4c73050a39428314c13a8e289b0002175c5c0b20008558e2028b98013592408b1c215c8df09a46f04b2370028000944 13 8191 6 63 11 2047 25 33554431
def cc_2_143 : Nat → List (Nat × Nat) := unpackCursorV4 0xf85f03e0782e85c8780f00e01b87704748c108a00be17c0f05e03a14d4905011a33023184104208000800000 0x8ffa2809184923fa8a11fc14c0991a80918540486270000944000492480917a4028a520025e8ff129454092a3f648d1fa1568f48aac7e453a3f029b1f713e000c9d00064d9db42651f612e8fa89680020763e803200081503f808c7b094229e2591ee2508a70a247b91423d88a11f246c8f8a3047c11423de4d91ed2608f592846d45b23d22b11c11508a609600025723a42b91da1508a78a4471851015e2691c73408e90a7474052639c2851cb1418a789d47984d82646b91d71500005ae47585423c46b91d5150 11 2047 5 31 11 2047 25 33554431
def cc_2_144 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0a82a80a808147e17c16a96a06a06a06436406216206016005e15e05e058325a2212011e1145086061022001000 0x243c8b121d450915a2f48a91664528a5228451912228488497a43e4a518724e8c9126c14c8e9fc046d21c14e90d8a6c8685322ba25d15112d20581486b00862740320850118ab12846291424308c11f245c8c6a28485c9823de4b91552509038b446d05823f42a8000b5490a11a484c0d1dac8a8ed625c0004aa01bc17241407800183490222f46d117642a6b32123514939a6c844d2524c68b19634190812ec83c95400349b20e249000d22c5f490641a2b320c15109a0a6c82c52426228b15f14173082eb24c15400109b209049000422b17c1063842a80009440004923b504f000326824312c03600c000205240e4d91e92648a811e481857240a27920412c8f10a247fc9402642891cd144 12 4095 5 31 11 2047 25 33554431
def cc_2_145 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01d8781f00dc3b8360e44c8188710601c01802e15c0b80c59802c25049090120040068c350600c008810001 0x91f1a848ec8d238e26923903891d9a048e4d024788a123a2348e309a48e00e246c8a123435091922c48c514248a8bd244459921a29490914647e8a123d35e91b9a94544d3a2b869b23523d91991ac7ec56a38a2ad23014e9178a6c8b853232027d18713d58881ca5b00c62780320880118b6a2e48b05122da8b921e15c91192e48809423104b921d15c91391a471c4d244c07122524e91012141508e9fc246d15e12e8a909690300a435a04313b019043808c88cd42444289220450 11 2047 5 31 11 2047 25 33554431
def cc_2_146 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2b63b03b00aa3aa0a43a40a02a009e17b27817617607227017006e13f83e03a23a03053002c22821e51a21a018100c 0x92fa2e47584923fe2b11ce1448ea89245589622a84891d412491d91a49644d24ae0712592348e389a49540d24ae68923924492a81a496cd2a4b468d18a24d8ab12548f091a44048b18a14d8ff8a5496051a3d828b15612d8ff895493449a3dc24b25604a92a023450406411c02318a4508c522845511424a0299220450926a28498117a4bc8b325d45292e228c94d1423de4bd25225d928926c55492a49e48d24e24590b8aec7f856a3982ad1eb1558c98a746245362aa25b1fe12a92609347b44963a6249140019046808c6209722a44b124a568924ab0461c9322a249124815c8aa22e49185122a86b923215c91f22e48f11423fa2b11c81548e489a45491724622b91c73409209a4c8f0d0646c49b2342458c88a746205363fa275240136589024a5b410627a03208a011 12 4095 5 31 11 2047 25 33554431
def cc_2_147 : Nat → List (Nat × Nat) := unpackCursorV4 0xba2ba0aa8a629a69819239208c38a18438028008008008008007845715035004c236b3603412862232011e104d002000 0x48cc9124fe2b917123893e91a4604530003288eaf13c000c9c00064d1e1826013234091109a48ad17231a8a12522608c592648849124f62a927114492fa2e49c05123a426922335c9378a249dc4d01622b918a45c8c61ae47484d23a448126f23c93892749c090a4de47d26e232934a2f49491764f26bd27835293b1a74914d364ea68b2743429000ad474455a4e628d2721459368a246544fa31627b142019047808c97c8f23a02a916713c92fa2809184924d6ac120625c93512a49a48f241a2d91cf1648b309e45844b240825120b1248dd09004ccd724ce8d91f14608f7936498c9424cc2d916512c8c51ae45b49523962a91ec4508b6a2849915824a46d92633648c49ae487cd523804b92622549060b647285922be2591ba1288ec09248104824be8b91d7124 12 4095 5 31 11 2047 25 33554431
def cc_2_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ae0a64a41a0269c6616605a658158056156054154040a4003e13e03c13c03c03441cc1c01c0144140029020001000 0x91c9a04a7cd124ac4a129e24494e8a249541024a82a129b0348f922f4aad1765546952a934693c12f49ac9664ba4a526425192992846349365504952a6246952122c8605764022b51e11568f80aac6345364022952a01468f88a2c7945122d025d15912d94e0254a6811a28603209101176b0ae48405b23b82c800195c94c0ac4a5c5500032a0eb91447848923b504f252a6b929435494991c4a488d23082980019448bf89e4a444e2520268eda130000ca20006491db82a800193494480c000205251c8d928d4609461364a2c9825142d8001968000cb24a2058241e2b91db1548c189e00064d22fa27928613894289a3b444c246a4a91792489419220006531e18290eb4144000ca046084f0003269281134 12 4095 5 31 11 2047 25 33554431
def cc_2_149 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41ae3ac1ac08d088288086172a7207016656416405e35c15a15623513212e2264222201184180123120101100027001 0x4cc5322ac8b915825c8eb892475c5025728bd2ab45d93c92f498094a57e49d22b24d95f122caf490a4042b51e415695e0a34aec5162d425d15a12d8a200c82480464be4a013214495c09e4ae51724bc4c120524895b92248545b23c62c919814c9020a448445123742800b115c8f92364ac914256a4d91ed26095a0b647b894247448921415c8f00aa4550d4247048921305c8ef82a4aad5b2564ac92b13489581a249709822b24b12372548dd9244abc9124242d91de1648cb0a646e85223ce2892041409570244ab41122ac4a125b2509518a2496894254e4692a213494f81c455894254228923b24091e2284a9c8d23cc26929e0388b6a284a945322d225925914095191c4a888d24b02a12a11388f309a4a740e2536069257240 12 4095 5 31 11 2047 25 33554431
def cc_2_150 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0056002c005800ac095802b0055029f173a0a6c14d809a0334025c1c7098e01101a20043817c16f801e023c007800e81170c04d3080204180800002 0x1548b00a945096ea2c4b711425b609835804096ca2c4b611425c4ad12e15609700ae0d5c5425be0d92de06400042a0d101125b40792d703451e01202a4d701546a00aa35c0549a84b4cd7043c8b92d135c4f68ae4b555a25a8ac12d2468968230007517043a6b89ec15c0004264b2c10162a2b041212806402c20fc14066a0500b80209660264b395a259aac03571589658aa2c5052082225000085c06382420f81006680500b70200591ae0002d4048e2b800095096392e4b189500014980009285258a527a4518da027c5191321b7895086849a5920bce3205a96402b318414800109c09404a060023000210a58a07c00183a000c1b14600c800105c01a02a10f813000208803a03c35701da20a2fd0e917a86e8b743445aa18a2cd08116283e8af415456a08a29d02d14a80c8a33e34509ed9afcf5cd6e79c6af3bb3539799a7cb98d3a2b669b3b025f9d592dce9895e7324a739624f000d26ce4092e170493383247000d22cdf490e6ec48337223f9b511dcd888de6bc46735615f9a90adccf056a6622af30c1569830a9cc0c53e5ec29d18f14d98189fcbd84fa5e62772e6139923899c8b44ca43226307e12f82a895bf8849defa246e6205f71882db27415d8c00a72e304f000426cb5812c6ac0932cf047000422cb2810e588082bca03f59481dac4c0e53d006e9820334b70189b3c0bcc5c05657302728b811932007c83c03640d01910c80b86f404c35c022246140955a3049149722aa4a115a24891e9224b0855247c6b92c0134 15 32767 7 127 11 2047 25 33554431
def cc_2_151 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20d28d01ca3ca0c62c41c029d29c09828c68828428027e17c16c86c06a16626606416023d23632e418b123085042002 0x115434e8c41a6cbf08f65fc46ab180494b9820cbe00e466a0631c734c97e22802bc93238c47919435097d1a021105025f08a084313098122f4c051666008a52ff45197ea284ba4d3a29469b2fb25a97c92b02a093815649a000a4c8a991f461c8f562e07297203197b8148cd00862a44a115412c97aab44bd15822944b92e924c8a8920454c4b22bc8b81331448af22e02a85725d84b11692440548ae471c5325d84952ee2468b689745484b482c0521b302197400c83200465d88a11693509110ae03484825d08a00d112097922f4bc51665e08a52ef451976a284bac96a5d44ad2e924e8b192682a053847e29a00094c8b609745444b482a0521b202197380c831c0448e08a841015420a00c20fd1608de8a80b81582078aa4b955a25c8ac00a445c41f1a411b8d1016e29040e14497002c000215162c0704130189688224b740f25b20683450549698224b700f25b0068a3d0249660224b6c0b01548b00a9450 12 4095 5 31 11 2047 25 33554431
def cc_2_152 : Nat → List (Nat × Nat) := unpackCursorV4 0x9819239208c38c08638418218208207e27e07e07e07c16a96816423773603223013002c22062001c21060c2082023001 0x11c734c8e31ae4c7c94263c48131835c8f31a84c70d026348a114f34c95c126471cd3238e6993110294bb010cc44d0263069d31734998b1a14c54d0662868131323e98911ecc400a52ea04297604098722825d40c265e8bd30745d9951af4becd6665c6a532d3519959a84ca8d3a64e6933253429919a0cc80d0263a4bd2fb25998d9294c6494661e4a12ea23e8b291e8f6016661a0a2b190294ba010c8809426102580aa4589842284650532616ad130a5608c992e487c9026122b930712c8b6a2e462054260aad13045608b1a2e45b0d325d22911871408c8a2e02c49101546b919125c97e1ac4be8d523284680a935c 12 4095 5 31 11 2047 25 33554431
def cc_2_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00ae18748417e37647226e26e06a26a06a066252a5204e24643e43e03262c32c02a12432401e31c116316016000b000 0x99f2284d4517a6a08b334f4529a7228cd351426966b33493519759a74598d366902ad32f1559a30a74d1453668229933f13e8fd8992c740e52f206333d0190b000882a51701548b813335c0588ae02a4d4026468132c1588b48a44cd11400016b933645c999a284cd8d40001691334458999a284ced1b23308d133a46499ca304ce116266e8a133536c9991b04cbc5625d427132c4509980a64cb117263e6b91e63509941204ca51626488a116934c8e31184cb09266484831692398f3118a0280e52f00620af35c9941a64c6094238e68132945098b9a84ca09326108b931635099312e471cd025f88b132445098a9a84c78d3a5f869331c34298d1a0cc50d0264449d32124d1ec824cc38105638072977031 12 4095 5 31 11 2047 25 33554431
def cc_2_154 : Nat → List (Nat × Nat) := unpackCursorV4 0x847081eabc1780e89d03825b6b415929248a889011e2384520a01222403cc618c01442084008010009810002 0x13615689b02b04d7c9726b48b13584540005aa4ca05524462800aa3589ad2284a94d300016a13583409aea344d711826768b935b45899d22a46591426b26b13573549a40aa46545324422612ec25899612202a51426602a93555689aa2b04cbc9925d649135315c98422e4c985126106b934715c9940aa02bc4d25d88b92fe15c9a00a747f450a64826d32c13558f824a5ec10667c0321620119a61ae4d0c5722ce8b934a35c9a10ae02bcd426506811c62509a3a2c4bf91426108a13301549a21a4cbf8d0668649334224158f014a5e80866808a024324c 11 2047 4 15 11 2047 25 33554431
def cc_2_155 : Nat → List (Nat × Nat) := unpackCursorV4 0x9028658608608608607e47c14d84c04a14a04244203e23c13c03a13a036222a2201c31c01c018218016100b000000000 0x270049937f04c9c12b44e055821786b137e354000d2e3bd891201224937902800041200780f26de6953673469be12f4dec96a6f44ad378252000d273b8c929e0848c001a4275891f42f08f610627afe313575789680064a5fd024a00192136f81e95d00d400105b377029000412946008646c2a13755689ba2b04dccd7246a28136e1289b609200028d26dc8a136c4500004a04dc55a26e0ac0001b5c9b79a80006971d624b0001a547719284db44a26d624936615c9b20a848d05026cc6a0000b489b22284da51a26d08c0eb145c000e2c0007151e088a0001a4c9b39204d945726c62a1233130 12 4095 5 31 11 2047 25 33554431
def cc_2_156 : Nat → List (Nat × Nat) := unpackCursorV4 0x82504200c007c4d29a03405eab8559aa1504988ec9b2324640b196022a440880d41a03405900b00000000000 0x4e7cd41dec68139d4509cda28402450274aad13a45609d192e42f49627444a93782509d01264e7891273825139a1249cc2b44e5d581de46b9393258000d2a4e2c9121004a938d2449b60924e008d01548b00a945005522c02a514272aad13945609c99ae42f0d427244d9391264000d2a41fc9126d62480a935c0551a802a8d701526a138d35c9c482e4e18141fce8b938b35c9b30ae4e2017270a0a13893589c41a800064f26fe2613864589c2a284e3d5a271cac138c4689c52303ac5171fcc6b8001a4c9bf1204d9457270e0b9384050 11 2047 4 15 11 2047 25 33554431
def cc_2_157 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f0f4b1cc42e3b46b2ac2a1a4690a0653761c1701b164936449013c4f025890114310481000400 0x4ef916277a8a13cd5689e62b045a11727966b93c82389e291a4d245a246e2813c213899689a4efc0e2778068eb33549db0ac4ed05501546b00aa45c759a284ed91427666813b33409da1a80006d027644813ba4689dca3000071727708b13b7454000e284ed45627622a8001a440549a800071601528a13af5689d72b04eb49721824b13ac2549bd92802a5171d648a80a93507591ae4ea91b00038d0001c649d4a304ea116274e8a13a125c9cf92a000691273a25139b1240551ac02a91600038a13a1450 10 1023 4 15 11 2047 25 33554431
def cc_2_158 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a51421939a720dc9a1ae6584a89412804c4981302423905987b8c3180300510a012218c3006008410018803 0x4f7d1424a02993dd3500005a04f891a27c28c133b45c9f022c4ce91522be8a116a34c9ef0ac4f7055247a2612fc14c8fe8a002a4d426982b00af1349ed2b44f655827b06b934b16897d89e47ec4c01528a02461400005ae4f445427a62b93d01500005ac4f4cd027a28b13d045099da3645851a26748c93d64609eaa2c4f511427a42d93cf1609e511c4f1c8d27882713291349e081c4ef80d27924713c623491e0a84f0c4e26482693c00389de81a02a8d626942b02431309e522c4f251424762813c74589e322848e84c27888b13c345091c8a04f051627808a1238130 11 2047 4 15 11 2047 25 33554431
def cc_2_159 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06f03781a46cc1e603283901c805d1ec89640b00cd2e6813409a04d0238d1818c0401a0010007433905b841720a00110002000 0x4e849727fe4a939d1289ff0924ff40a27f804915e45c0551ae464457244e2812261409ad1ae4fe48e27f046922515099209a4fdc0e27ec06915e458999a284bb856265827097604097e1a74bb8d266346853f334198a1a04cb08fa61047ab230494be82090640e67e4062e6a35c9f81aa4fbc8e27dc468e661389f689a06e00416442b01b71209f581e4fa80d08320501620209f422c32911427ce298c9f14059082c06d804180a280c2202c9f28124f64d3e80a6974043479e61a1cdd093e6e04973682479b0121d0088fe8024774002379fd919cc1053e5fa29d2f414b9768a4cfe851e49228723f1429120a0cfd44fe6a827734d13a9fa09bcfc44da61426708412f82b095bfa449defe246bcb04f595025ac801253dc08e9840434be020cfb00fe7d20773e60379f20199b800bcc6005657a02728d011932407c83e03641701911000b86fc04c368022000b549ef8ac4f7455247c2800aa458 13 8191 6 63 11 2047 25 33554431
def cc_2_160 : Nat → List (Nat × Nat) := unpackCursorV4 0x8506101840210084020c183020c08301c917201bc36f0194a620d8415e0d7805b0cab129049832600884076c142030808100080000000000 0x16b8000b5c00062e507917a8248bb40845ca0e9af5070d768366b8001a5d86092c80069568344a341915ea0c0aed05c5700010ba36905900042ad05814666c8b941435c9e98ae50415b2812ad141356497822e5048d7269c2d13231649800ae4c1c4e265a2693584540005aa4f74551d664b93083589941aa4c58d000400b940d03c000c1a4f851767b28b33d44559e6228ccecd7a8206baa2f34e8af9a54f58d1945c6853b925d9d712cce9c9567484a2001a3da0791c80068d66f046335c15d9a78ad4d5056669a2b132515699b8aacc805526142a330014e9780a4c90c50a45228319613d9a789d09604e681c26d33913599589a095c4c5cda0bae3505965402ab18c14564c09297f04100041ed0300e400106ac6103120d80c86e80441526b92fc14c9840a04ca44d25dc8b92fc35c98a9a04ca49725de8bd2f445d976a2e5028d7a8126bb40835c9cb92ece509667144ab38125197f8af4c105765fa2b92ff14e9778a4c90850a45028334e13aa0389b4b901765c20b32d0055966828ac941252fc08241a0190dc808c9049427be25919115c9e80a84ecc90276c271403134 14 16383 6 63 11 2047 25 33554431
def cc_2_161 : Nat → List (Nat × Nat) := unpackCursorV4 0xa802982a5069408c662c1880e0087f05f815c8948a4f0cd993504d403500d403500d403404d003400d003010c003000c003000b8206a0006 0x9ee9ae0002d3026669943845ea0822ed0cd17288068d43f345000d26d0f892400348b0bd2419a88ad4ca855a87a28d43c14598109f4bc84e648a26522b131000426d0ec12400108a36404159401ca6040c483a0321bc011a0a1aa4c205626502a80af134a1cab65079592812ac143835c9a80b44c9c5925f627930713075912a007c1527c48bb3da4599eaa2acf351466746ad41e3555171a74584d2a7c068ca2f3429dd12ecebc9667504ab3a5251000d1ed0d88e400346b37b2319ae8aecd545666702ab30b1518cc09e895c4e66b626a25813173702eb8d81659520aac6405100041ed0d40e400106ae320318c88a745785262a828516d14198409d4c904d900e09283f04101580c82e00465f86b932925c98b9264bc517a5ea8bb3fa35ea049aed0ccd727304bb3952599c612ace089466022bd30515d9808a74bc452648828522a141a1909f4d404ca5ca0bb2e205996902acb3814564e09298004120e00c86ec0467a225933435c6529ae50a0d51940271427134a1181e50880d279a69f43034ba179a3cf68d0e6ea49f37124b9b4923cd8490e85c47f42d23ba1611bd0ac8ce60a29f2f514ba050a3c92850e85427f30b13ba1489bcd544ce10a25f05712b7f5093be0048d79809eb2b04b4f7823a61410e84c07f42503ba1201bd0840ccdc405e63102b2bd813946c08c99403e42001b11080b870004e814ad933b46ca0f22c504d14266a6d93d216c 14 16383 6 63 11 2047 25 33554431
def cc_2_162 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2038206f02d2189f0b3a0a700ce00931326024c04901920124023c1c6828c03180230046008c010c1a140b39e610cc201800ad060b9e06200410001 0x517c4f0001248f0224ca2f1223bb85528ba27800192c8f922f4ae514a3de4bd2692528c9126c57092a2a648d16c2458da8af46e856a3f42ad2041520558a74648535d9a27c00193a000c9b3c304c847e25d15c12d00040e817406400102a0ce0112430aa27c84f012825945902800041211c851288a0281c502097392a07104c28b22580ba120a2c026515c11005807008b03000041251509100016a000095c03e8a80002930001248001834a2691ed1308d689625544a12626680f034004817807945545ea29a2951489365ce48aa3614a4f88a313304b819e24545105e71c82d51401598ce0a400084e00e825007011800108544f03ea2701ed1240f0003074001836a2401a80060d0a3a06406002e000415000209819c04409401e05d00e80b08e03844600bb12c0e1818000207288802144501c06392a02e84a28882480a705453201e00020b2a688bf52f45ea9722dd4b115ea4a8a7511452a861afd41cd6ea046af4fd353a7e1a7d3e8d2e9f068f4f7343a7b12fd3c896e9b44b54d8257a6492b531894e98a49f4bf24ea5d126cbcc91e5cc48b16b2438a412142188fe0b0476feb2377c0919d2d857e9502bd4a115ba4b8ad524855e9082ad47d153a370a94bcc51e8da28d2e6145a3609fd1904fa8c227600193aa3009b80064da8b8266efe1328b5897d16c4ba29025ae6f05f71b82db2b015d8ca0a6bcd04f596025a7c011d30c0866e403f31901d95f00dca380664cb02f21401590840a444404e1cb0230e0810d16807c00103b45601ba2380cd11805c00102b44301305c808cfe95b28728d141046099d22a4d5cd525e46993dc1549810a60002d726b06980b115c 15 32767 7 127 11 2047 25 33554431
def cc_2_163 : Nat → List (Nat × Nat) := unpackCursorV4 0xda2cc7cc0ca1c62c41c40c40c02be1bc1ba1ba0b81b80b428964de463441440440421420401400156121101065003000 0x51fd140001249483560a3a13652049922aa479480154a3f09e45844b28f82891562500548a2090c4928f06a147715c92809a0002550001298000924a3801e00060d28f68b347a451a3c92d51d895a8ea49d1552428b10af51d05767ac28d473145a3909f00064e800326cf0513290589751c44b48480521c602100040ed1bc06400102a0c101199da2f504916a8148b340845899d22b50e114a7f48a34334508ae9a708fcd3400349aeb1249000d22bbc890660e2b53481568c80a702ac53632027d15d1398a989945b04c400109a01d049000422829010500c07283e03101500c82dc0468c6290f02140000c9a00028d1d70488ed3128a359a551a8d1a8d24bd46825aa3392b519894800349ceb124a7581230006909dc647cf0223d82c89cbc384c400325aeca129000c92bc3048400105b46502900041294740868be268000924a3192600069120702a946213c7718963c0c53000327145e130 12 4095 5 31 11 2047 25 33554431
def cc_2_164 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c29829429409408e38e06936806806616415294e24e04e04c14c04a14a04624414404214204200db063060041002000 0xa478a247544b291a2891d412c0004a652684b29164a949a244000492528117a93e8b349e452a4ea28c58055a9222ab3e0146a4e0a2d26c4f800327400193678409947604ba93225b1d312c00040ed26006400102a0c3011a4aa2e459d14292c8d9168460a4a22e45409a22ca4c94932588b10b652445629022a000095ca45896523cd7291a8b8000c50a458a804ccd700012b949145e8b0a2ed240d7a8386bb41b35c5179accce8d569126a4a2e351a471a75230d3691468b489342000d2ed1a09640034ab48825109a0aec6e85642622ab1f6151a438a4d2185040010bae3905900042ad2141462ac47915e154a3f89e52085722bc8a000094c 12 4095 5 31 11 2047 25 33554431
def cc_2_165 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a62a60a6090b8e18c18c078a7427027006e16e06c16c06c068268068064264027f2221e21c11c01c0144086042002 0x11692449528a252f917a97a8a52e92468ae922d2f051a97628b21a1448c909745244b68a40320c90118ac096459d1429728d92f245c8b422852e09a296e4b1165254a530b451d05822c02a915712c00062a45604c28f88b94a3150a3b8a200025504866b94ae250a5612a52ac9122be8bd47445da5a9aed2d0d5667669aa2f349a1f9a2a8b8d0400349b4b3249000d22d1989069642b54b1159a568ab52c054426829b4af14a8d58a4c69c52295a28c1311459020a0d2a84fa2ae26400084da5482480021158ce0824250190e3808d254552948279482154a5189600025329488a14a325ca4592a000249294eac14a626ca48932529455294427915f12c0998a2475c4b01542891d612c 12 4095 5 31 11 2047 25 33554431
def cc_2_166 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01ce1ce0ce09f89a29058e18a28a08628227a47a07627607037006c26826804523e33e028b2231e21a21a01a01a000d 0x11674508b3a2853c517a9e08b34ef452a77228d3811429644bd4b825da4992ad1e494a60e48d2eb2458b28ab535c5569be29d4de14da6e8a2c54050a8f225b15012aa5b893537049634e2494db0190b1808d3549622d248949646ca6ca30535c9625d448927b16ca6aa28453cd7299a2b94d545c9370ae471851015e2694ae14ea3c0a147984da2d226b4d135c9388ae459d17299e6b927015ca6692e49b894229e681222134a6ba2f45991769ac6bd4c4359a6a1a9534cd469a46a14d034ea671a1533057a9962bb26d15ca568a751d850a69026d2ea1351ed02cd3281464be47915e1548b389e53215829604d948626493491e531c5729002a916613c8b089648104a23ec24915f12097492a452494249028914f34c95c09a52ac5729582994c435aa619ab4570d3a29269b4aa15ea3a8a9464051a5d228b4c2136a6089ac8b84d2980072336031 12 4095 5 31 11 2047 25 33554431
def cc_2_167 : Nat → List (Nat × Nat) := unpackCursorV4 0x840f19d8bb0670cc15c2a14aa94120a403365c8a91412624c0819001c4380700c2180300600a21402440c001 0x2a02471500234a3309e53fc4e29fc268f051309af8a251748e29f646946b14c000ca23ac44f000327000193477189853e49728c44a0eb015c000cac0006551dc62a146a13c000c9a4dcc4d25e48b94bd4508b292a49985523de2594f5354a7a2b0535cd925d66a94b126ca4393253cc57294a2a915f12c8dd09446ac4922c224116745ca678a2459d1726944894d11449a612253ac8d29d02694e5038a7591a53900e29d04694e2034a729a253909129c40694ed34aa761a353a891a9d248b4e7146a730a2d38c12a9c208d1fc134 11 2047 4 15 11 2047 25 33554431
def cc_2_168 : Nat → List (Nat × Nat) := unpackCursorV4 0x9659038468218207a47437217207016846806422dc2a12a02a02a01e61e01c11c01c01060e10e00e00e0026001000000 0x8b3a2c54808e2a3e469516038a8981a45791429ea4b013214ca7a9a4cbb8d063cc27d14f13da2a00c832c0469d629151b234a750ac54684e2a2a07115e450a7492c45a49129ca4914e4148a8b9a2538c962a2c489515144a708ac544c4d22d48bd52445da919a55488d1a9de4b54f4259a7012c533895a9904a34bd24da90925547891aa3a48b51c244a4f0ad529c5669122ad483151a8c8a3546051657225d15912da8a025544811884c0521c8021a2980c8328044003249510258a8792a0006572a1c2b150d154000ca83ae0532a166b950a354a3409e54244e2a10268f08130000ca254191b2a0a8c150416c000cb40006592a062c0ed3124 12 4095 5 31 11 2047 25 33554431
def cc_2_169 : Nat → List (Nat × Nat) := unpackCursorV4 0xae3d501aa005302a601480a9004e084f9a9c051052181420282050401517230e46006450c01180030005c08b801700143424083820308000c0000000 0xaa212f550c94a9804952f724671f8ad32d055979e29c84114237589f14804c8678254225126aa102f38f416aa800acc6b052035027000212800108c0ce042a9f81f00060e800306c51f03200041700740a844c04c00082200d00f0c980750108b049d45006c1a6262414000107953b030a9e01e54e80b064e07153a03419a1220c98522a7628837f05c00042654e40f2a7006882e024af1a2fd78516ebbe8af5d9453aec1afd748d7ab9e6b75c935aae41abd704d5ab706a75a53528cd1a7d16cd3a30c69b5a225face12dd65c95eb244a759024fac7925d63891eb1848758823f000d1ed6148eeaf647357a237000d1ad5d88ce13246357115fab38af559056eab82af557153aa40a9531452e97e2954ba1499818a3cbd851a33428718614198189bcbd84da8da26b08712f82d095bfb449df04246e7405f71d82db2cc15d8d20a6bce04f59a025acb41253e808e98f0434c4020d51c0fc00107b54503ba9f01cd4f40dc00106b5370331928189ba80bcc6805657e02728f011933807c8520362240170e6009c918532a488c147e258a9a92a456890296a2d948c16499d8ae45845628382a915f150a3fa2e4b0053245829916845ea9222ed3c496a9a04ad2f224da9992554c891aa6248b4b915da500ad523855a9282ab2f214da500a554c051a92c28b41b1448f909745684b484e0521ca021a2a80c83300462d08b94f0268a62126454090293e2d147b1609e58a245a91b2a568a152d26ca5113050fc5b22c22d133a1648af8b052d05729142a94a42508a79a054915b2a56ac952a348a949a253b89a22b24a14b7248a9412252745a28f42c13d8144a9382454981128fe4b14ed258a9012253b0962a3e46951b134a8b81c459c9622d248951a144 15 32767 7 127 11 2047 25 33554431
def cc_2_170 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a6290b9008c28828427867617037006c26c06c06636415e35e05c15825425402f32452021271201010e10c1044002 0xc50aaf1a0558d1b2ac48c143c36c8cc1b44ce8d9232c6c155f35caae9aa46545b2ab02a13481348e5a2e556c5123144a00a9144aa92284cc04d2ab48d1559460aa613655609923124a13531449a18a2497d1726842891911348e71a655504d2aa46b9344144aa889a02c45723148b954d35c8c889a55351623228a024624c8c8a284d10962aac8b3555451aa99ad5540d66a9e6ad54e3519349a74624d3632a2bd54c15da3a8a5552c51aa9426d5491359a089a2cc012531608354303919c018889cd70034698b97134aa3024000211170626953c03497b9222628542a8c29832614040402c023014000108954105407402401f0d000016b807e3500004a85504500001488000928 12 4095 5 31 11 2047 25 33554431
def cc_2_171 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60c41c218fa8838808618417a57627417026e15aa5815615415215014e14a24a04a02151c21820e50e0045040040002 0x3b5493003607958435aac19ab5608d3ab0268558025eabf92d55f895aafa4a4ed024e000d250006919e18484eaf23e84e91ec2284f5fdc26aeb112d000c94bfbc4940032426f403d2bf81a80020b6af805200082528f810bc50d70003479578230abc92600024e213a69157834484492e0006932aee248000b44aa68a848b0d700018a918c130aada2e55d5162ae88a957336cab91b24cecd723306b14183548cb1a8553058231628154d45c93b92e491897231847955435caa8a2e02c49123a447919345eaa622ecc08d36ae069556f346ab71a2d5b4976ad44b556c256ab592acc08936ad4495569246ab4122d05c9123de47d18b23d59881ca6300c6a8805233a0218e822e02a8512658489561144ab3234559518260e4893091448c98965581172abc8a8000b44aa90a84718512ac28b9560350 12 4095 5 31 11 2047 25 33554431
def cc_2_172 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3e1da360d4741d02c8ac6b0ac2b095a50761c16c5b04e1214810225c901c8430c4300c02104401 0x809938ac2348000f44ad024cabfa48acfa44851240acf128ace924000e34000e54acdb6c000f68000f64acd360ac1a38000e34acc96cacc16076ab44acb25cacaa54aca24cabea48ac9a4484fa40757b4c000f48768344000f40ac1248000e44ac8938ac593493fa44940b5cac0b48000f44000e4c786248000e44757a40ac6928abb924000638ac3938000d347f835c757b4cac3248000e44ac5934ac5038ac4834abca34ac3834ac334c84eb40000e4478ca3400063478ca48809924 10 1023 4 15 10 1023 24 16777215
def cc_2_173 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209209208c38c08c076b7417216a46a06a06246206205855805805805045005005005004840fd0e00e0064060003000 0x15bc3548c892800028e2b6e8d95bf4648c6a2e55d4d723306995be238ade91a5538582b762695ba038adc81a0002d50001688001a34ad889a56b80e2b50068f1923cad809256b40a0003048000a3cad889456c0492b580515a7024ad711c56b48d2b5826800083407411e56a04a00032495a70248cc9af56dcd7642269d5b634d000d1ed6d48eab684735b3238ad911b00068d400346909f231ab28acd56454697a29318d141ad789b4ce44d6656268b320494c682080020f6b560755aa039ad481c56980d800106a0008341970188006d72b486b15a3354000da83c648e2b42070000834 12 4095 5 31 11 2047 25 33554431
def cc_2_174 : Nat → List (Nat × Nat) := unpackCursorV4 0x80040020010008003939aced606a0b501a80d024ed26092c2887411a0810407e23f015548ce4222008f847c03e01f00174080002 0xaeb23657151925728b919834c9021a447e4d1232c6815de238aee91a5554582bb82715bb134aed81c57680d2ba26d15b73608cb9aa4638d32ada2d930215c8c98a80002d52ba80780018348cb22f56dd176bae6b35d63514939a6c6ccd2524c68b204341000d26d75492400348b57d241ab98aed57c55667629a258149a1e0a2895c50697c27318e131000426d74c12400108ac6b04159981ca6380c6b806a956034c00051c57451b2b8e8c956235c8cb1a655405825f62895d0134aaf22a0002d12b982895cc24c00051e465cd5ab8e6ab1e734eae71a6c794d3000347b5cd239000d1ac2888c6ad42bd566159aa98a955685469882952fb146ae589b4d6c4d400107b5ca03900041a8cc40c63326d95c7358adf9a855a05b23262c156b15c97c89a0002d72abc698000b5cade09a571d17a3308ba92735d8dd1aca498d563f26a35c6349ae29a08006976afe4b2001a55ae2128d70c57a8302bb41715c12c0accce8556a9e2a4257151ab60a755c8536aba28b54f142a6189d4be44d80010bae3d05900042ad708146b806b95bc134 13 8191 5 31 11 2047 25 33554431
def cc_2_175 : Nat → List (Nat × Nat) := unpackCursorV4 0xad015a02a81d481a9014222781cf009e013c026034b8197012c065804b0095032a02540458a8a02d87998333006502c01446786840c0206240c00003 0x15fe144afe89a579c0503a40401d1130afe09603c0482bf60995fa04401681c05900c000104815e13800049a01b00e00014a95f624cafa9220002490b0a06803d028000c1a57bc8d2bde4895f224daf8922d7c08f6bdc46b5ed12aaf60933c980a8b0a04c4d101e07f00903cc0f1d082bcbfc15259c8a52818518c7027458413626809703f44880520bc00085a00042b008814abf009cb3704aafb823264810abe807d5f303daf581e00060e800306d5ea035000c1a14880c82ae05c00082a00041303f00882ce03c0f001d01691c073c8c01e42581d003000040e5798042bce0380f0128af309205c81b184807800082cb6522fdb2116ed808b36bd457b5b229daa9146d506bf6a635bb521abda88d4ed3e69f69834bb481a3da34d0ecca4bf65e25db0c92dd81096ad124af673256b3312ad55c93ea9049d4c624b983123c98490e49648508b23f82d91dbfc88ddf0846766515fb310af5978576cb829f65314eb280a5d1b852ac9a28f63f146b1a0a1c66c50ac6627f62913eb1309d80064eac4a26e001936b0d899bc844cac3225f61212eb02096ba0c17dc800b6cbe057636029af4013d66a096a050474c80219bd40fcc6c076583037290819933c0bc86205642a029114813876808c39c0435ff01f00040ed7e406ebd20335e801700040ad79404c1de0232b43548f91a64c085728ea2a11fc134aeba36571919232c6991ba3488d99a24660d02aac2c15e2138ae809a4b08db2ad02d95e0160 15 32767 7 127 11 2047 25 33554431
def cc_2_176 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20ae2ae09c99829048e18a28a08818428215385014c24824804614604034003e13e03e03833801af1a0162160122009 0xf2a13cb0f09a3cc4932c46488f6916cb110ae5880552c3e27800192cb0e80c58700523968a161615cb041b65834d92c344c961516c0550a2459c9626584896161548e82280002570001249618459b0ba28d82497ac2a4bb614255b09929459892a60e48c131156b0a0aac7e453a2c22953e01468dd0a13d784f80032740019367a0099095c4bac2625a00081d0aa80c80020541f802360c25c8ff9284c2051239c6a160a15cb072285831162c0e289194134b050a24c2114232829960713cb08a2cd841146c1e4ad60d255b0592747f890ac122bd60815da3c8a558185184b024c25712500049258140a42c80435fe01800040a57f40600010284c216cb018ae5808552c0229960014474089e059c4b2bf8050000824 12 4095 5 31 11 2047 25 33554431
def cc_2_177 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08448408408028007c27c07827806696036005e15c15c05a156256056056023a2011c21250c30c0063060060022001 0xb1f14cb1d934b1c92cb1b8188d694cb1d944b1c9440005248d314cb1b9448d925cb1ea5490616cb1e14cb1d144b1c13c8af92cb1b018b1a814b14148798940000d3400063476a23476a238759a5c784928b1935eb18b52b1834ab17b4675d25e000e5a000e5675aa52b1724eb16a4ab16246b15a427b1a3e798a3d82e1397a1131000d2d7ae129000d257a012131c83929183100042db15029000425291021b12134000d34000524b1424c000e4482596cb1393c7b192c79994c000d38b11930b10944b1213cb0f01879913cb10934000524 12 4095 5 31 10 1023 24 16777215
def cc_2_178 : Nat → List (Nat × Nat) := unpackCursorV4 0xec6f507613b00d806c03487a01d00670738135a980cb0628d140880ba29c04d826c03601908c025e0af01702b41541a809400028 0x5985166ab28a365f256b0d12ad53093a4a448413415612b8aa8002552c2a25d60812d21701487500863fe4a165d560b27a3455651824a24a119324c8ff12059485623642a13d61440005a259688d2cb2070ed534476a926596d17acb08a519935e5179ad2498d5a32c6a520434e8d91a6d95c936cac48a001a3db2a91c80068d6c564634c71498e00a082ac4f63ec2720a81358dd098acec12532a08200083db2a01c80020d532406363e14400049259489728e64a947923ca580b659444f240825924d250b27ab44c29582c9c8c119325c92612849389023662b9473148b1e8a058184b00016911d71300549ae4758542c944691d5140b1c89c59240e28f86b91d415077b1223bd8d0238e6811c93509941a0590c9423ac8b13d045099da2f28bd16ac968b2926456a1c22950111468668a164c35eb259acd920d4ac8e6a347334e8af9a68006936c5a492001a45b23120d9148f6c8846b60615ab210ab552c53815629b1611490540a2d90450a3b02831d3140aa589f52004e649e265262131000426acdc12400108b64004159d01ca6500c485a0321d3011 13 8191 6 63 11 2047 25 33554431
def cc_2_179 : Nat → List (Nat × Nat) := unpackCursorV4 0xc24c20c01c00be1be0be0ba2ba0ba0b818d68828428028008007a36a86a06a06626606604323a4381342058021020001 0x1258450b4011a4ca04d2cfe06967d350b3d9a059e4972cf04a012a054b06a2f584d176d106bd553359b439a95a18d46d066a1681349b3f1a0d9f0936cf448b67715eb3b0aed9d4572cc629d65f14da3b09d59084d87b80b3674051742826b3001163968b966b15cb3012e59a8572aa44b91ec250b3791a471c4d2cdc06966d24e8f612141788e9fea46d1d012eb07096934c0b445804b66b35cb351a859c917aab48b3671452b38228d9b1142cbe4bd66425daac127498c90a0ba474ff4236b348af59a0576cce2b961412eb0689693480b445604b608268b2f932583c952c122580009540005ae47489404ae8bd66445d99d9a6c844d2687e68b196341000d26bdac92400348aeb5241b048ad5854566cc62ad664151b318a304c451632a27d1ef13200042685b812400108a02204101700c8540046a9a4b9660350 12 4095 5 31 11 2047 25 33554431
def cc_2_180 : Nat → List (Nat × Nat) := unpackCursorV4 0x84308208c10803001b5360684d0191320640b9116220440790f01c23805d4a91321ca3806883a06008408801 0x3acc551e12248ed413cb4f1b65a74d92d3847169b234b180a60006512c5a27969a138b4c89a3c144c0003288001934000d1a0006491dec288001934b4900c0002052d2ead1696560b4a92e5a50942d262b8001958000caa5a44542cac299644144b1789e00064d2c5627968f138b4709a3b444c2cc04b960e258b462365a2d182cbe4b960d258b450b64738d72cf22b960e45cb3c0ae5a091624b08a1478148b218a247244d238e68168534992c1a0d9f4936cf648b1d214eb300a6d1e04ead0826ce8604d661022da091424b2681255340 11 2047 4 15 11 2047 25 33554431
def cc_2_181 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01d65d41d40ce3cc1c82c61a51a219e29649229018848238017a378172337e3602492402212201e21e00e80c10c0006 0xb115cb27ab65af1142d7e4d924c260b5f0b64934942d004a965a14cb250a24738d02cb2299649144b3f8aa5ad55a2d78ac96bb348b5d1a258409a2cfc4c925d250b1c1245ae4912cb02b96481548cb0a6457c522870289204140b5c0245adc1123fe4a125b2509e48a24968942d624693c6134b5701c47fc94278628925924092c2285ac48d26482696ac0348e5a285584532658259257240b571a2495894278028925534092a0a85ab04d277a06964f45eb5aa2edad0d2ad6668d55525ea6412cc97094a4c84a3253250aac926dac892ad6048d6af245b2e8aed1e856ac8e2ad64e155aac8a6d1e852a79828d30a145a198a2585c4bac2025ab3c0594cb028dab412ad5608c42f0290eb810d9f0992c4e4b16a9254000cae3d8c561d742a8001950b1909e00064d2d4e26967a254b528b6587c8e2d4646963114c000ca23ad44f00032700019347b18983b54532cae2b9645154000ca65a84522d40288001940 12 4095 5 31 11 2047 25 33554431
def cc_2_182 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1056202bc15780ac0746268c05180a301420a6c34d809a0334026804d009608f470ae7950120143e046430b8217002a085008883100220000080000 0x4ccd702646a16dd35c6670ae08c9172db66b8ccd15c012ab608c51b2dbe6d96de360b6e1ae5b68d419982d800085cb6a8283320572dac0b96d846cb6ba305b4c9b07802d16d516400043600024e00014b96d024cb6792200024a2da64bd674252a651254c34919ad02b4cc715637e09f14984c87be25422e12600042f03f01682be0ac000852b690272cf812ada208c998042b6701f00060e800306c52503200041700880a846604c00082201280f0f00076dee8bf6f045eb0922edefcd7ef7a6bd7b935dbd51ae5ea0d6eb926b37a7357a0a9aade90d4ef406a579c351bbf9a85df0d3eeec69776f347bb11a1dd7c97c0034bb75925b87a12cdd3095c0034ab746253ba1128dcf893ee6c49772e247b94921dc788fee30477713237b82119dc0457edf42bd66215db808a7dbe853adee2976f0149b448a1d9cc50accc28355c13fa6c09dd3244ea66226f30c136932899c2304be0be256ff61277c2891dbb417c0010bb6e005b1df82cdb6415c0010ab6d4053b66828ba1c13dc82096cc6047636821af480fd67a076a0a0374cb8199bec0bcc74056587027292011935007c86403622d0170ed809cc98532d8ead9651258b6592a49809026762b92041588cc8aa457c542cb629964c1441230985ad5582c224d1681264aa992647f8902d9228925f2500548a25a08d72d8c2680aa14c8ffa2e58305723ac2491d6140b63a2f5ad5176aac4bd25e252b629275568936d8848b6c3242a3d8ad592c55ad8428d6c1145b0c09758444b48600521d9021 15 32767 7 127 11 2047 25 33554431
def cc_2_183 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc3b44b40b029109008c28067c27a17627416c46c050e5005004654033653222c32822802802802042002001c204c002 0x131834cb7e1a2453891239c69d66034d98c11ec9b88d629c8a16fc240b78a2f58251742626bc13435d0005ae583cd3acbe69b70025eab512cdbfc94adfc4a36fd25099511edbec8d47ba0b36d3051b0712847384b2df28d96f8460b049365bc4972c1a4a160f12c8e822e04cc5702642b94d5258996122471c5329aa4956f32468e589758384b6dec8bd566459b7aa295bd1146de48a16f125eb0a92ed35c92a65e48c13115e12c0ae8002572c3425d60d12d083ab65bbcdb2ddc6c16ea0680004325b6c112dce0796e30341d702a5b74112dcc0796e20346ae0125b58152dca05813335c0991a80f505702666b8132350b739ae5b98d42dca0b83c1050b719ae5b88d42dd88d96eb4601ee9365ba85b07802c00008641d682a5ba4132dd00896e403cb7081a356c0902646b8133350 12 4095 5 31 11 2047 25 33554431
def cc_2_184 : Nat → List (Nat × Nat) := unpackCursorV4 0xee3a1e8391dcb70c5af2b86d1b42769c225845f27c1b46c1a168182601715c1522e8b02483604801 0x5ca11b2e4e8c172636c000db45c94d900036c1723138b8f89a0006910264680001b5c0991a85c751b2e388c171b26c8609345c68992e324c013234c75c1a204c8d01d70690001c6cb8ba340007192e2c8c171536cb8a1b05c30972e144a8001a44b840945c1849026669813335c000da83b7095201224970e0280004125c30d41db88a170a340b841a85c18d420122a171246cb88a305c409b21444d170f264b869305c2c972e124a9707128b82892472d172cc02a161556cb0d22e5c0cdb2e046c16f1158b2f8a804ccd723a44b813235c 10 1023 4 15 11 2047 25 33554431
def cc_2_185 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c0af1bc2e1b82c28aa207cdf07c1d2741c14310040100400c4300932046218051104400c403 0x2e828d974036cb9f9b059f0542e7425173812400051a5ce8d42e706a0000950b9ea365cf11800036d973b360000d363adc9a00034c8f40260b9c8945cdc492e642b9730150b3d8a00003162e6448173035075bab600075a0003ac8f61560b9a9ae5cd0d400034b9733250b959205cc45b2e5e2c167a140b96a365cb1182e566a972a26c75c9a25c90522e4428813334c0999ae3ae4d42e486a1721340b909a05c88d400034a1720240 10 1023 4 15 11 2047 25 33554431
def cc_2_186 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e19839619228e27c97827427406e36e06456406405c45c05c058242b4204204204203e2345340340321038020020001 0xbaa1224238952eac489738124ba492204ccd702646a013335c0991a85d791b2eba8c175c36c87c1b0000699211a4a975b24cbad1225cdc4902646b81333500999ae04c8d42eac6b975205cba78283fed172ea86b973215cba882e5d38142ea4499751240000ca65d20502e9e6b974e35075bab63fe91b2eb06d9757360baa9ae5d4cd400034b9747250b988b65d401b2e9a0c174925cba402e5d2d1b2e948c10f8368ba39b200069b004c07973b35ab999ab0006979e804b4f61256000d295d1493ae32495744246b869213adc8fa1f047b09113d7fb89abad44b4003252ffc125000c909c2c0f4b1006a00082dba18148002094a4a04367d150 12 4095 5 31 11 2047 25 33554431
def cc_2_187 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0738a43480889102114026d4d0991320604c017126840c74ce81b236060cc01622c0508a01130b814028005 0x4c8d029a22900af13498c0a651e0502efc8d953036cbbe9b04ca85328ec2814d01380005a25a08542ef22915cc144bbc9a84734572b986a0000a50b0c2b65ded1b2ef48c116036c8cc1b44ce8d923746c1681150bbc09c5ddc4d00016b9771150bb98ae47685400018b1773240bb89ae4768d42330ad916156899d2b247e9582eea6b9774350bb90b65dc0582ed847176a234bb409c4c7c4d2ecc0717640340999a6090c50299e27176c35c9519a85da8d725446a1680140bb41ae4a84d42ecc6b929d350bb21ae4a6cd42cfe08161756cbb72364a81182eda6d976b238bb491a59f854299c29176713899709a5d940e2ec6068f5046cbb09b65d80d82eb84d0001a64 11 2047 4 15 11 2047 25 33554431
def cc_2_188 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d0e2c25eb57025b05642590164059016405901640531940350013c14f01381471d0c43a24e413708d813504d403500d403500d402e1c02e 0x98d1a8453cd2238c6893102440140265df517aef48b5774456950229249cd7a3746b51fa3565171a94660d3ab9c69b72724db8e124dc50916e22482001a3dbcf91c80068d6e1a4636fe15eb7a0acda1854ace02a356214da698a553645269a42913191469990a2cc3c5123e228319613da6989d08fc4e6f3c26d33913599589a08f84c57a809ab40049505822a66c10400107b79d03900041aa6600c6d0a4a177912cb909205c904e2f3426970c25cbcb12a5c204a2f2a249794028bc981247411702666b91d215cb378a059b8102ac06b9790238bc791a59b45423cc26978e038bc681a47411626668a16f31588b489c4c60d3ade66933163429f99a0cc50d022d247d14f23dbc3814a700085736680bc5138bc489a4c44d02f0e4889c02444a702e5e10152f0607978203442c0165e04092efa69f79b34b8f41a3ca80d0ee7e49f73c24bb9a123dcb090ef3247f79823bbcb91bde488cee0429f6fd14eb7c0a5dbc8526f2228f68b143b418a159b0506f1827f4d913ba6909d5e2c4def1426d1f1133849097c1804adffa24ef87123744027b90812d9a608ec6f043bc401fde180eef0a06f78003338601798f00acb1404e52702326a80f90cc06c46802e1dd013 14 16383 6 63 11 2047 25 33554431
def cc_2_189 : Nat → List (Nat × Nat) := unpackCursorV4 0xa50e4158f063c08c0daa26905a406901a406901a016801a006801a00660998064099003ca0ec13320b462d00a8320287c11c0c604015c001 0x98c1ae4c7c97263c4996f645eb7ca2ede44d7af446bb1e535cbb092edd78966eaa4ab74b251b800af5c0c576e0029d6f6149b440a159c8506f7c27d4d6132b7782edbb0166db80ab6d805175c122009c112f7607800183451722f458516a2c08ac927452a981af5decd6aeea6ad76e352a0e9a34ce8d1400349b7bc249000d22dc64906e5047b71d239b8a91adc488c667629a23e149a1e0a288fc506ac627b49613999a89ac99c4c400109b7ba049000422acf81057aa07ab4103950601aa6700c6ee225933635cbd801e5ebc0d2f5a298bb1140bb71a7dee0d2e92068f530343ba0127dcf492ee6a48f72d243bdb91fded88eef6a46f7b4233b818a7dbe452ef4628f68c143bd989fc99c4eef6426f496133849897c1844adffc24ef88123744827b90c12d9aa08ec70043bd881fdeb80eef5806f7ab03338701798f40acb1604e52802326b00f90d006c46a02e1de013bd31a255995b2f528d95ce46099d1b25574d52f2269956a16cbbb89a46615b26708d97a336ca0e9ae5e94d42ee42d933445cbd31ae5dcc572de8ad97a246cae72345e951928386d96fe16ca6a0a44c6c5122ca27132e1340991ae4c6053229e28131f134b79a2e4c60d7263868131f25cb7aa2f5be1176de48b97a335ebd11aed06cd72ec04bb75d259ba992add28946dfe2bd70215db7e8ae5bfc53adea293687142b388a0d3504eaf4226d6ee05db7582cdb68156dae0a2eb924c 14 16383 6 63 11 2047 25 33554431
def cc_2_190 : Nat → List (Nat × Nat) := unpackCursorV4 0xd103a203400e702b6316a06d00d785ac075802ac0d501a50b166a2c04580840f0409f823f007d02fa01ec1309a5e06bc01740ae805d00aa202268008 0x1d644a8ed312838989e01080f2fc26b57e0356000d2f3adc969d6c4ac001a52bef9275f7892afba48d7dc2427a011f3d748f60c6272f65131000c96bcc04a400324af6312138901e96340d400105b7db02900041294a8086faa268000924bec926000691208e2c97d813c7a00963d785300032717d4130bea89e0002491eba4997d42447a58b25f4c4f000325964f459b63a28d990976c264b560f256b0d12ac64c93a4d248413415eb320aec6cc53a2be2953d61469020a13ccc4f80032740019367b189909604bac2625a02d0290f001080020741e40320008150b380892f8592fa02b97cf15466d09e03f04b2f9a05000082466c8965f14052c0a4797cd12c0aa0900002090001268000a5c0004925f2c97ac0a4a54db24a99e92335405699b02ac4d812e0b4091000217804a0b40240560004295f281396880957c90464cf8215f200f800307400183629501903d40b80010540008260b381103f00782a803a15512c00040e5f10042f8a03816423c0aa0945f104902520c97c304cbe102236080f000105984b45fc24a2de1151670868af83c453c14228e09cd7f04a6b7823357c111a9e074d3f030697813347c071a1e03497f0124bd80525db7b92bdbc0956c324a7604252ab2127d3c892e9b449535224799e12349a090e12847f06223b7ff91bbe248cedee2af804156b780aae00853eff429d7f414ba4b8a55fc451efd228d7e31438f98a15f884fefb427d7d713b000c9d5f584dc00326d7d21337ac89958644befa225d60412d74502fb91016d9ae0aec710535eb027ad0812d41c08e99d04338801f98f80ecb1806e52903326b81790d40ac46c04e1df023be700f8002076f980377c7019be300b8002056f820261530118f3a365ea4da283a6c97a23609950a645945029ac27131d134 15 32767 7 127 11 2047 25 33554431
def cc_2_191 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0d82d80d809bf9629229209208a47e67e07c16a96816616226016006005c223d1c31c01a11a0162087023001000000 0x2ffc6894ab244c00a2d600115924e6bd19835a8cb9ab28b8d4a37469d1f834d000d1edffc8e400346b7dc231bfe8af582c54a9be2954f314999f8a3481850415627b7fc13a8d589cc69c4e267e26c0a8135902098ad1812534408200083dbfd81c80020d533e0637f3154bfb89e5f9c512fec2597f7450bfb12652689100012497f9560bfc12e527095290e2c97f513c8dd0965fcd1726aaad1617560bf923451e496260e4a94dd2488fc8ae5270522fcc28148f34ca469ae0002d429342a00aa35cbf581e00060d124e8bd41245aa17a2cd0211626748aca2e452bf6a28dfc0d6afde6b37ee356bf69a8d270d3a2c269a001a4dbef1248006916fd84820ab14d8af8a482a05164162834a51399350988002135688092000845bf5020ad140e53420631ff23c8e80aa5f944f2fce2997e54500004925fa15823f04b97e62548ff11e473c592fc827916112cbec8a43d74500003268000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_192 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0b26b20b01b00b00a46a21a20a20a209669419409409408868237e27e07e064d6406406405291fa1c108a042002000 0x608492304048800194cc0f8a46078510003280eb215cc0e1b6606cd92fbc27981a138c0c89a3c204c0003289817568c0b2b060545700032b0001954c0a0a83b4c493024471811234bee09e60404e301e268eda130b789325820982d142a94ab15cbff09e584d17ac108bb35134dc061a2d98c55ade22ab80b146c050a2d9d4512ffa27d200132be580c85940470108b3565451b7892b585095700e2ad806155b338aa59904bac1025b61445e12c22ede8cd7a8386bb41b35c8cc1accce8d56f226a51e73518f29a80006975d6e4b2001a557a8128d98c5782682bb66314eb0a0a4d83c50ac3428316513a9a409b000217404a0b2000855083828d8304b3006ad1566468b0ba3053789629b8491307244bfc0ac47e05427c028960b12c0005a258305423c46b97f6150 12 4095 5 31 11 2047 25 33554431
def cc_2_193 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40c40aada81a429c49639609608c58637a67817807046a36816806236206015a327a241240148140048021001000000 0x3076ad1842564c209a46100d12c204c14ef258a6e12460fc91293c2b1201150bbf0a260f812307a0897e5258a7692c60dc9129d84b1836234c1909a60b80e22ce4b132c244c188a2459d16306e471836234c1681c60ac0d23a08a14f52580548a653d4d26de668332413e98409ead201253480834e8148c1911a539c56306227182a0348e822853989626584894e5248c171a2538c96305a4894e2048a708ac60ac4d305406961845ec1da2ee0e8d2b07268d4ee25aa7a12cd3809626924ad26b251ab2926e0e092b06a48d834245c19922527456aff22b37ed156bf40a8e0c051b05e28b6c712eb08096ad1c1653460a382c04ac148235ca8552fa6471826234bf08a60006511d6e278001938000c9a3d004c30484d97d826075b0b600065a00032c8f40160bf009e00064d2e82268001924 12 4095 5 31 11 2047 25 33554431
def cc_2_194 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5017e1ae82dc81b30d600ec0057029435280250046088c01140a28044028801021cd2696872c02442884090011f02184c300010a010202000400001 0x186226cc3093261809730be4b185e25484f92808ed1b00448b8e7b144c2d82c00021530a408985b15c1c88a810e44a00010a83dd0280a801000024e04c02680e803800052a00024a1d182bcc141525a60a5284c518e3427c52d1321cf09508e44981f40bc00085a00042b059c14b0b209cb4b04ac2c023269c10b0ae07c00183a000c1b14b00c800105c02502a11d013000208804403c39101d0b722e6154d730a86a043715c0a80a800021330a2080438018c2902661400b07240918500441c88ac61445507d60d800085cc2781e61380d181204966545fbe8a2f59791771626bf8b035bc571abe2a0d4f14c69f43a34dc521a5e27cd2713c68f897345c471a1d694d071184bf88b25bc4512be21c94f10649e001a4dc40125e1e89270f248e001a45c3a921c3649070e447f86923bc3191be1748cf01a2b780915ac028acdc0455edf42ad665153b2f0a8dc0451edf428d804145ab889fd59c4fa9ec27735613793d099c9b04ca12a25f06412b800893be2848dd160bee4505b66f02bb1cc14f0b809e00084dc2d025e1581270a608e000845c268218e401057b007eb4903b50901ba6940cce3205e64002b2c781394ac08c9b203e43b01b21b00c88e005c3ce0261e1011b0bab64d449728f24a14f1248bb68aa528052240428155413cc1dab05844982fc849184a244c008ae5fc0552330299161148a090a246e8502fca8b96c614caad8a6585d17b0768bb4f025a9a592b5598937090495847246c23122e00c57693e2b57ef156bf90aad59853693e2953da1469aa8a2d020512c9e25d61112db0c2b661091430884d97f52608cb8b645845a26742c91ba160c000a65fb8512fee4a1308350 15 32767 7 127 11 2047 25 33554431
def cc_2_195 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e28c18c08a157a5035004e14a24054004003843423402e32c12c02c02c0282188180161160141140048021020020001 0xa3486e0923c648e004607987f35ec3f1a961c4d2b0cc68cf3c25e000d2d0006959ec64a587d24ec3712561f091b0be484eb523e86f11ec2604f600426aeb712d000c94c00c49400324272303d2c801a80020b70f6052000825296010bdad1b0003499877240c3c12e43709200012910de358c3b9aa425c9b00034b9876124c3a1ae0006d630e66a8001b5078c91a61ac4d1e32491870048000422404c4930d6491013148c389ac0006d530de4b986e258c3692a42f49430d825186a124000d1a0006d100038b9868458000e2a619d1430cc4b0001a54c328a66190501dac8a8ed625c 12 4095 5 31 11 2047 25 33554431
def cc_2_196 : Nat → List (Nat × Nat) := unpackCursorV4 0xac7aa1a81a80a80a80a4267f6606226206206205c35c05c046b4603683413023003001e91c11c01820a70a0062003000 0x121146ca201a66254d02ad22d91ef160b7d8a255bc4f00016b9892134c4c81e00060d145e8bb15f45949322ac5891468806bd33b35dc4e9a76270d080034bb86e259000d2ae26c9471342bd41815da0b8ae08fc5666742ab27515211f0a8e03052adf628d56e13eaba09ecd5c4d64ea26400085d5a582c80021571300a243a0190f3008e258d7312426989234400052447488c2ab2ad95b6458c4aa2a55ccdb26766b9894238c4991a49d0503122269890038c4781a3ad51700038b0f3c454000e2861fc9600034a988d148c430a25a94952d4e8d9889250c449b261f8d600036a8001a5c7b192c0006951d6a4a1888128c3b0920002d231042900019448022363ad51731024b0001a54c430a26214123108089878244c410226204d721bc6a0001a54 12 4095 5 31 11 2047 25 33554431
def cc_2_197 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7058e031415e09b8096e06d80da02b401307248324c948027e24ec21d8038067000e001c0038007000a871481220e40086438c80180230006000018 0xec9128c5f8923b104a317a248ec8238c6091a63005b317c2c8f1515c8c08a63abc4f3178030001814000dae00064f09d42600008342780240002d70001288035018000da68006d15c922b4001956000ca7218c50800327c00193221f895000649b1720bce4805ac5c02b31d814800309c00084a000423000610800307c00083a00041b00060cb16e05c43e02ac5b01307b408800303c4ea01d000dae13a84e000326800185c46f82600020f327e8bf93e45bc9d22be4d914c0036bf93435b000dabe4c8d4c00369e001b4dc6c9a5e33cd2800368f92f346000da2e4b897f2464bd91e25bc8992d644895f2084ad8f8253c6d129000693c00349c001a4dc6c91fe3488fb19e47b85d15fc070addc1055ed1a2a758c14fa7b8a5cd7851e4f828711013f000c9d80064ddf182678ce12f84c896e3304af1902538c7127c61892e2ec48dd7824200185f72302d800615d8e80a600184f5a6825800611d35208600183f000c1d80060dc00306600182f000416e2e80af16a052001827000412e2d008c9d204200181f21e00d800605c3d60274771448cb22e457d16236a8a933b450c519ac6274d531642918a714493c898593d5b2d7c6a956a13c9000985b251b2ad22d98af160b63ab662891631388a933b35c9021ac4588d5232c6a18ad238c5611a49e0503156271891134c5501c62a40d000169135c46c8cb22e6294d628806a932a154c538a249d84c26b48b9896344b30ab66295172b6c8a143f354ab80a655a84f23de260000b44c51a2f628914a36a6bca2f35a4931ab4810d4a32c69d5b634d000d1ee2848e400346b85f231c040acd984546aea29b3591458cc09e88fc4e66b626a23e13100041ee2800e400106a9a7031 15 32767 7 127 11 2047 25 33554431
def cc_2_198 : Nat → List (Nat × Nat) := unpackCursorV4 0x900480240118475bb891c02de16d13681b40d8154c29854c090b432a104fc67c13d09d888743c31e00e8474007a030000c000000 0xc6f09e13c04b31ba0318dc014c7b92f63d89771ea49d8f424dc7991f63c88f71e247909f12dc7789563b84a71da2518e9126c74092e39c491da224200082dc7081563800a71be0518db02600041280020909de042001c5c000e2a0006d500034b85a52342d29243c244a2026248000a34c6c1ad0006d5800369c001b4d000da2e34cd0b1ae4bd8d625ac6a92b635094800348c001a45000d1f634c8f5d6225af011297f7892bb8c48400307a00183500041680060a400104a0018212d291a0006d1800368b8d125ac6812b000693800349a001a36000d1a80028d000305a00182586692e5604931e184798cd13884d89a630849319a478ec82307f409a3b4c5202666b80bc03c000c1a604896ae0e4ad58d24e8b892144448f9dc84658cb15ec080ad632855ad1e2a400194e11f8a502a0518003284f0313e000c9d00064d9dc6264f0c12e76409691040a43de04200081dc6480c80020543da022eca23c84d896630448201224986025ec6312d5c3c95b18a4a4001a4e11f92502a0918003484eb123e000d1d00068d9de446581115ab828ab55dc53a4fa2850a513e7c6899426c4b9d5e25a00082d21f01480020971880424400190f7008e2fc5531842598bd018 13 8191 5 31 11 2047 25 33554431
def cc_2_199 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0280a0262982426e5b060d8054d5041500400c4300c0300c0300661806018060180601800600000 0xc7625cc7e254c7325cc7d254c7b36cc81364c80a5cc7fa4cc7f23cc7e928c7d924c7c828000c24000654c76124c73028000644c75924c72828000634c78128c75124c72028c6f024c7823c804924c71828c6e824c7615cc7594cc7513c76992cc71018c6e014c7325cc72a4cc7223cc71928c71124000424 10 1023 4 15 10 1023 24 16777215
def cc_2_200 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a68a08818808618228208018008008006105845425215205204c34c04c04824804804804614600fc0e0064041040002 0x6488db32226c98d134cc9092e648093323e47991d24c2d291c642c950001488000a34c689a56470d1b2364ad911255c8d127646493723047d91723d851096e4584a722a24aeda121000416e4500a400104a4f5021c7b93664449632044a18d023c00052e642c9300016b9900238c8789a64380e00014b990b24c76e0aa644517b1fc8ba92735d000daca498d540036a3910349c869a080069771ac4b2001a55c86128e4289272124838d023ac8411b641c5770202b370f155c830a8e184536e1228a00085d72402c800215720a0a2e4a04963b820e40c9732004798fc124c7d01400029132004a8000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_201 : Nat → List (Nat × Nat) := unpackCursorV4 0xba8ba0ba0ba0b43b40b02ac294c9408298207287207205cb5635605605605035004e14e04c14a146213a1010c20a1005 0x1920348000da264b49b32204c8001a4cc8f92400069131fc48193d26cc9e0b664ec5832582b990f154c9592e64389531fe690001b44c9513664349900034998fe248000d22647c903272291938144c9b82400061132426b9935354c9493664289931b04998d623cc8f91c649c8d31fc46190135cc999aa64a09b32124c98d423cc7f11c64308d323e460001b4ec699a6e47096b2104ac001a4ec98926e4c093000347c001a3d00041680020972444d18f6260c8d92a0002d5325826992b03800052a3b5857026669853d03c000c1a647d17b1ec8bb92d359c951a8a49cd34003692926345000da0e4a49672504a2001a4dc9392480069171a848386215db858aae18053724c293925145b478a0b92c1658f00a200084dc9202480021158ec083903254c8592a00029100014685a523c76989440244909e0050000824 12 4095 5 31 11 2047 25 33554431
def cc_2_202 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9036c0ed805a02b3036602cc05980b301600e945d280a40346068c05180a30146026c44d019a0132062c745808a02dc71b8036025038033c0400001 0x346995e35c000d1e64708c00016b9957150cab0a8655d1632ac8a1953350000e3663591a00038c995c460cada2c65691432a46a0001a6ccac93065605b32aa2c19531502d291865491932a26b9950238000d1a653c4e329c26994d038000c1a00068d0b4a498001c5eca5a290006d3b1b069a001a56000d2a800693b29449b94923ec8e11900060e400306200082d000412800657328e8bd71745aca322b619d149d6269a23e3497581a282acd0400349a001a49000d2280069070ca2bd695152000ca300065169f2275365136000c95000649800109a0018490004228006104003072001831000c0e80060542646a0001950c3212f5a5094a8c4495363246000d1d00068db2882bd81415aca18ab5a4454815629cee314a7820a308f850800327c00193a000c9b00064c800325c00192d000c1e80060d400305a00182500040e800606400102a001811000e2f80071780038b796745a000e2b80071580038a7964452caf9afe574d6f2a86af94c353000da78006d3b1a469a001a5f000d2de5209680034ae001a56000d29800693c00349c001a4d000d1f80068f8003476001a39000d19e4bc8c800346386315fc098addc4c55ed202a600194fca28a6800652c003292001947000ca2800650f28428358e13fa7c09dcd884de4fc26600192f000c95800649c00324600185f000c2d800615c0030a600184f000426800612c003092001847000422800610c00308200183f000c1d80060e400306e001833000c1880060bc00305a00182b000c13800609400304600181f000c0d800605c003027940254 15 32767 7 127 11 2047 25 33554431
def cc_2_203 : Nat → List (Nat × Nat) := unpackCursorV4 0x83828301751c7383730173007300661a6600658163055f875f805f805f805e035d025d004e1e4b0624cd24802401171a1700160204a304800401040004000008 0x1323507848a800060d30d84bd69c252a2e9254db491a22647cf0d232cbf8af606856b2fc2ad69a1520558a7000652800328c23e14276689f00064e800326cf0c1327718973c004b4fa007a59303522301487d808400103b97d01900040a87c8045e024790ba12ccba890404c4930de4bd97a25ab8d12b65e494815649c001a4a000d2308f8909d5e47c001a3a000d1b3c508cb0d42bd69b152a7d8a54dac51a18c27cf8f13285d0973ac44b400105a444029000412e5e008488a0321f5011cbb0963c008e32ea468ef0154a358a63ac44f00036a87cf14c000c9e13e44c0fa209800084400041a0002d432e22b99701500004a61f340f000369a001b455378a5000651800327c00093d3e609e00024d400326597205e72702d65bc1598f60a400084e000c25000611800108400183e44b01e93b40f000107400083600041a80060cb2dc05c44402acb681307c808800303c4f901d000daa13e44e000326800185453d82600020f33b88bf9db45bcec22be75114c0036bf9d235bce69ad0006d5f3946ad9c8353000da7e714d3800369a001b47000da2e364d0f19e6859c225fcdb12f66bc96f3484b59a2257ccb92b664894f30e4a4001a47000d2300069171b247f98623ec6791ee1a457f0302b7718157b4c0a9d63c53e9f429736a1479400a1c4484fc0032760019377c7099e60c4be17025b98012bcbe094e5ec49f2ee24b97412377f090800617dc980b600185763c829800613d69c0960018474d502180060fcf9607a00183b000c1b96480d400306600182f000416e5cc0af2d8052001827000412e5ac08c9f004200181f22100d800605c3e0026001b58cb1a2ee56d1540036ac001b555171a76358d2b2c268ca2f342000d2e800695400347a001a39000d1a80068c702e2b3697151b8b89ee5a44e72d026b814131000c2e800615400107a00183900041a80060c40036a0132340cb122ee5691540036bc001b5d5179a76350d2b2b868ca2e342000d2ee52c9680034ac001a55000d1ee52c8e8003472001a36000d1a80068d0003463816159b4b0a8e19c4f72cc273965135b4889880061740030aa001849000c2080020f4003072000835000c1880060b400304a000b54cb1a3465891800038b9961458000e2a63511432c04b0001a54 16 65535 7 127 11 2047 25 33554431
def cc_2_204 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c42c21c20c01c00c008da8c08a18628417a57817807617227206e26c16c06c06824521d41821800a70a0062003000 0x62866785400014b8eb2454cd022f63591740036baa2f359000daaa8b8d4733e69b99d345000d2ee3f89640034ab918251cce124e66c9073342bb81a159b8d0aae66454703629369d14100042eb9381640010ab998051727824b1f810732c4b998d25c00052600028d331c6d9995364cca12a664c9331ac4785a5234cc812e000295331a48998d25c00052600028d0fa627853d03ccc89ad663cd5b1ae4bd98e25dcae123663091724e47d98b23d85e896e6284a731224af051213e901e96540d400105b98802900041293f808400369b8d334a000da30006d171ee4bd8fe25ac8d92b647c94800349c001a4d000d1f634c8f5d5e25aeca1297f4092bc3048400105a00182900041280060873042510bb124cc293666109921564a936f24c77191e66044e217426998225ccbb09266048f1e00460fef134 12 4095 5 31 11 2047 25 33554431
def cc_2_205 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0d5029854c0a40d2028053c15d0ac09582a8154028094008473e11e04f006c33601b00d026803401a004242000430200004000 0x3320488000a54cc69221694d71d668a0132340000c1a635117b31c8bb9c135dcdf9aa8006d3545e692001b455171a0e6f896b37a4b39ba256cde12880069373764958f3249c7892466e891800348b91f241c0e0acda785470de29b9b9149cdc0a2da68505ca00b2c7f051000426e6dc12400108ac7b0413ea016965809732c4a99b212800052600028d33644b99a1254cda9b66680d933684a99b324cc6a11e66c44a3360248000a4ccd609400028d33424a99ac2448098923c244b31aa4ad9a0255cb092366b891721847d9ad23d860896e6ac4ab3542539a9128cd4093669c49734c248f08121000416e6940a400104a500021c689b40006d933466b18d726ccd012c66549400014b99a1128 13 8191 6 63 11 2047 25 33554431
def cc_2_206 : Nat → List (Nat × Nat) := unpackCursorV4 0xb238cf2d7c42e035c00b40940528005000a001243a4803f147c04f801f003e00564ca8095001c1c38004c489801300102c2000400020c02040400001 0x30e86bd9e035ab929ab677cd49d5e69c23f34a0541a33ad0d0800347a001a39000d1a80068c70402b571f156ac58a74a0c50800327c00193d000c95000649800309200184100041e80060e400106a001831000c0c80060473f48bf9f845bcfaa2be7b914c0036bf9e935e000dad8006d680036af9e4356000da98006d4800369f98634e000da6800697c0034b6001a57000d29800692f38a494001a49000d238006918003486001a41000d1b80068d800346b87215fc0e8addc7855ed3e2a759014fa7e0a5cdc851e50428600193f000c9e80064ef3c2272001937cef09a80064cc00326200192f000c95800649c00324600185f000c2d800615c0030a600184f000c25800612400308e001843000c2080060fc00107a00183b000c1c80060dc00106a001833000c1880060bc003056001827000c11800607c003036001817000c09e64cd600036a99c126cccf93200069731ac4b0001a54c6a1280006d331a2681951244ce012e66789500036d99b3360000d3663589a00034c98d4260cdf92e66749533b42d99d9160ce19a40006d132bc4899d7148ceb0a26754120003088001c64000e2a66f4db33386c99d325ccda12a63508f31fc4718f3234c6b11864748d337c6bd9c435dcd19aae644d4800368c001b45000d2b00069573a249d9d024dce7922e34490b32247b8d123ace191b67388d71e246800082d00041280068d00038bd8d845d000dace730d440034bd9cb25dcdd127663c90800346c001a3500042e8002154003092001841cde1b6666cd933924b9994254c6c12663588f323e471918234c6a1180006d6b38e6ad8d334e000da6800691800348a001a36ce311ae4c08d000107a000835ce21b4670cd600036a99b5268cc713063549500018a99c0150 15 32767 7 127 11 2047 25 33554431
def cc_2_207 : Nat → List (Nat × Nat) := unpackCursorV4 0xe201808ae8337cb6e02da0594432806402c0118002f815f00be017c02f80521aa401440a88050027060dc09b0136006c0078c0e811c0204680800002 0x36ba001b55000caf30a05496a8294001946000c9f00024f4fac278000935000c9911284a800324c00185e00042d00021580030a5a0304e5a8825680811935a08400183e6d581e94440f000107400083600041a80060cb3fe05c44902acff01307e408800303c50601d000db614184e000326800186c61a02600020f349a8bfa4b45bd23a2be90d14c0036be001b5dd0f9ade86cd680036afa40356000daa8006d3f390696001b47c991a1800697c0034bc001a5dd1f927e8dc93b46849798724ad19923e8a891b4404878da242d0f91fe8748fb43647b88715fc110addca455ed442a759214fa7e8a5ce6451e50828711413f000c9d80064ddf20267a1a12f86c896e8604af428253a13127d07892e81c48de4224200185f72882d800615d9000a600184f5a7825800611d35608600183f3ea81e80060ec00306e59a035000c1980060bc00105ba0602bcfe814800609c00104b9fc023282810800607c88e0360018170fb809e4f4d5323a4699ed46ccf42320006d331fc6918f5344000da067e48e00034699f4450cf9a286500db33ee2d99f6160cfa0a867cd5933d88d99e7464000da6647cd23234688001b40cf911c00068d33e22719f0134cf781c00060d00016a813334c000e2f00071773da6b39ec3514939a6e3d4d2524c68b91f341000d2e800695400349a001a49000d2280069070e829b9eb149cf50a2da8450400109a00184900042280061040030720018310005ae00068d00038bc001c5d4939aee3f8d6524c6ab91a351cf41a4e79cd040034ba001a59000d2a800694400349a001a45ce391d00068db3cc2bb81f159b928aae7945440010ba00185900042a800614400329013335cc1092d5c8c95ab2249d179242000d1d00068db3c62bd81f15acf10ab5a84549da029c23f14a0540a33c3050800327c00193a000c9b00064c800325c00192d000c14800608400103a00181900040a8006046e402a8001934 15 32767 7 127 11 2047 25 33554431
def cc_2_208 : Nat → List (Nat × Nat) := unpackCursorV4 0x850b7d9bc0c8b5f2af056c6b41590ac04f387233901c04e003da1e00d8c6c03601910c805c41c907383801c00830400200100004 0x1468001b5e000dae8006d5743c6a58d834a000da300069580034ab91a24ec6b125658491b1fc484001a3ed0f11ebadc4b5eb82530031257a009080020b4003052000825000c108006d580036aa001a5e000d2ee64492b43848c001a36000d1a80028d000107a00083588393661f8931ec6479a1913886d89a6838493432478f2e2307fe09a3b4c4e01548b0001834c4412f587c94aa0249539c24688a91f3d048c80032bc25815a0988ab000654b42e29d4ff14ad0b0a34a18509ebc27c00193a000c9b3d004c9ec625cf2e12d3ed01e966c0d48980521fb02100040ee85406400102a1f901179811e436c4b341a241009124000d2f09609682624ac001a52aca127684892a74448da1124275b91f00068e800346cf50232c3b0af5a8c54aa0029539a14687189f3e444ca1b625ceb512d00041691240a400104ba1002122580c87e8047416289a0e12cd0480c3cbc4a3416248f29128d048923cb88e341a468f6c16cd060ae6828552c62298eb513cd0400c00060500036d87d914c000c9e14184c0fb609800084400041a68144e34082684f0038d008a66800510fae07803d018 13 8191 5 31 11 2047 25 33554431
def cc_2_209 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0cc0cc0c63c41c21c208fa8c18a17e67647417407406e36e06e06c16a12fe2e02642602222202201e21e01a2089004 0x1689a3d134d1e01c3b545301546b1a3e45ed1da290006d7945e6b4926356000da9647cd3b1e869b9c9249c8092080068f7230472001a35c7f118d65853674028b59413dd1d09ce8e44d650c262b560494d782080020f74700720008354d6818e8a4910001469a3635ccc61aa6644d333784d9a3524cc8f91e63d4973318491a28240d0e11e0002d2344e471a31134d1801c3bd8510003068001c5e517a2d24991580038a5a3235ed179a96630d3b1a869ba1c25ad1712b00069371ac492001a45c86120e6508e7266463a2d14da7f8a4ce8851745828359513d9cf09a80021356a2092000845d15820ad540e535c0627dc02d2ce812e8a493344e479a24124d11014689c9100014698eb24cd1212263949334444898f435cd141aa64a09b344c4998d423cd12894688c493442050001824000e3600071900036c8001a6c 12 4095 5 31 11 2047 25 33554431
def cc_2_210 : Nat → List (Nat × Nat) := unpackCursorV4 0xc507742ee805c81b8037002e005c00b8016022c00578195352a024c13c9a2c9a48209001181230046008c0100320003c08701080c100020000c68003 0xd301ae697cd434b8680001d6cc6b2b40007593236ac1a6435cd319a8696cd000034d9a62260d308b669785834b82a05a5240d2da2a6968db34b2470001a34d2c09c695c4d34ac070001834000cae3add1744ae8b2eb645509a228cea8d774a86b3a53355acd1a880069740034b2001a55000d2880065580032ab82414ab988a356644fa51826400192a000c9300021740030b2000855000c2880060640030220a9450000ca05f6096ae5e4ad59824e94592100068e800346c13415e7a00ad3d845584ae2a5a5114ea818a5694051a51028400193e000c9d00064d800326400192e000c9680060a400304200081d000c0c8002054003022001c5f000e2f68751740036bfa6e35d000dad8006d640036ae001b55000da9e9acd474d269fa6534bd2e9a3e954d0c0034be001a5e000d2e800693c00349c001a4b000d24800690f480484001a41000d1f80068ef394474001a37000d1b00068cc0032bfa5215d000cad80065640032ae001955000ca9e93c54711429f82314bb970a3da9050eb2e27f50213b9d309bca1c4cc00325e00192b000c93800648c0030be00085d000c2d80061640030ae000855000c29800614400309e00184b000c24800611c003086001841000c1f80060ec00306e001833000c1780060ac00304e001823000c0f800606c00302e001813d1a9ac0006d500034b991f258000d2a635094347c499a32244d2612269289b34922d9a48160d1e8a668c4513478499a30244d131a40006d134764b9a2f254000d26635092000348991f240d230a46914513488090001844000e2f68791740034bda4225dd2092e000693800349b98f23ad1711b6224536e5628a00085d00042ae8d89631e84a195c244 15 32767 7 127 11 2047 25 33554431
def cc_2_211 : Nat → List (Nat × Nat) := unpackCursorV4 0xd901b202fcd5f80be037216d425a80b5016a02d404e98970c992d300258131346200bc1081f0f02180c30005810b0006200410001000000000000000 0x13425e000d2d00069584ae4a55a024ed3f9254eb091b4fc484eb523e000d1d00068d9ed646582615ab9b8ab567453a52428510013e7c989943d84b9d6e25a00082d22781480020974fa0424500190ff808e9ec4b1eb6471a7a2347a70b25f84531d6e278001b64000c9e14384c0001068001b5d000daab61c5680032ac00193e000c9900021780030b400185600042969dc1396b2095a760464d902100060f8001074000836000c1969d40b889e055a740260ff0110006078a1c03a001b6428709c00064d00030c8df004c00041e6ac917f5628b7aae457d552298006d7f54e6bc001b5d000dab8006d5743e6a7a1b352000da7e748d2f39a694001b47ca41a364d0d0c0034ae001a56000d2aea9893f53c49da9824bcd21256a5c91f52048da8c243c89921687c8ff51647da1b23dc458afe09456ee6c2af6a6153ace0a7d41c52e75628f28f14388b09f80064ec00326ef92133d44097c3d04b750a257a81129d40093e9f04974f2246f59121000c2fb94816c0030aec81053000c27ad5c12c00308e9b0043000c1f80060ec00306e001833000c1780020b74f0057a73029000c1380020974e404650d021000c0f913406c00302e1fc013000da628b917b1ac8b58d5456493a2969a0d6b4c86ac001b46000da28006934003492001a45000d2080068f400346b3aa14dd380a4e9bc516a062835061399470988002134003092000845000c2080060e40030620a9350000da0699d16b4c68ac92735ec7f1ad646cd5945c6a4001b4e000da68006937398494001a46000d2280068f7398474001a39000d1b00068d4003468001a31a828a4ca34506b3427ba6d139d3609aca204c400309200184100041e80060e400106a001831000d1a69a91b000349998f2400005a269a11b34ce8c18d536c000db40006d931fc6c1a66238000d1a0002d734c02a1a5f150 15 32767 7 127 11 2047 25 33554431
def cc_2_212 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdff82f61f60f22f20e47d86d80d80d42d21d20ce29ba9a09819618c56165c25c04e74e04a24434404023c209a023001 0x1aa545ad51a2b249cd780036b4001b565171a963f8d3b23269b9d124ace9924e52491b242482001a3dd5111d63cc8e71e2471949236000d1ae47c8c6a16293295141ad009eea844e754026b2911315ad824a6d010400107ba9f03900041aa6c80c751e489a9b12800051a6a6c933358489a9d35ccd71aa66709935384998fe23cd4d0946a644933226b0001b54ce79a4646897335c491a8e2400005a86a54541d7068853d03c000c1a249d1780038b4001c565172296a58d6b5286ad9ae34ec6b1a680069371a8492001a45c93920e6d08e726a463a9314da848a4ceb051752428350a13994a09880021356b2092000845d48820ad680e5366063a8f24c00051a6464d7351c6a990a264d4692663588f00036bba1e35a000dab0006d540034bc001a5dc7a927635092b2b848d91f242000d1f68788f5d6a25af301297fe092bd8c48400307a00183500041680060a400104a001821d4389443dc4921d24c9a8a25cd4492a5cec931e80479a8613887b09a6a1c9334f6249a8623c7ad918400c4d01528a0f0914007981e00060d2fa64b5739256acf1274a4c90a22e47cf6423209a0af00065680032ac257152d420a7542452b50628d29114279989f00064e800326cf631327a00973d6c4b48a205220002100040eea0806400102a1fe0117ae11e43d84b34f4241013124 12 4095 5 31 11 2047 25 33554431
def cc_2_213 : Nat → List (Nat × Nat) := unpackCursorV4 0xd503a8075006a00ba357206e00ce1c9c01340a00d19cd30065020a0013021c1438007000e00150e2a00540050b040c06040c00101020004000010000 0x16b8001a34517a2ee35116524c8ab8d7451000daf0006d7757c69dabd342000d2e80069640034aa001a51d54925000691800347a001a35d5e0aed43856676e2ababb15100042e80061640010aa001851000c1680060940032700aa458c4692f589c94aa204953b5246000d1d00068d9e782bc25815a0988ab3d8c54b57229d50e14ad5c0a34a6050800327c00193a000c9b00064c800325c00192d000c1e80060d400305a00182500040e800606400102a0018119d90a200064d1d6a8bc25845a098a2b3ae914b56c69b5a43499db9a2ead4d0400349a001a49000d22800690710c2bd6a9152000ca70006536a1e2753b1136000c95000649800109a001849000422800610400303a001815000e2fea2d1780038bbacf35fd671adeb2cd5f5886a6001b4f000da68006d2f57e692001b47d5d1a28006d0c003682001a5bd5392d00069640034ae001a56000d29800694400348e001a46000d2280068fc003476001a37000d19e23057f04e2b773e157b540a9800653c00329a00194bd5b8a4800651f56828a001943000ca0d6884fea182773b013794b09980064bc003256001927000c91800617c0030b6001859000c2b800614c0030a200184f000426800612c003092001847000422800610c00308200183f000c1d80060dc00306600182f000c1680060ac00304e001825000c11800607c003036001817000c098006d733226a1a5a254d469a40006d1354a4b9a96254000d2663589200034898fe240d521266a549100036d9a9c360000d3663589a00034c98fe260d519266a509135602d9aaf160ce71a40006d134d4489aad148d560a26aac120003089a1e45e000e2e8006d3755268a001a56000d2a800691b55048ba4124400041680020973a06b19ce348000da26a749632324a19612440005a26a905401526a0eb9340 15 32767 7 127 11 2047 25 33554431
def cc_2_214 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf015e02a435480a90152028c35180a30146028c04f05901c6b6cd0096082b025600a80930426004a04940128025004a006068c0017022e005808016 0x6b7c8e35bc46824313805789a239c0e35ba069adb238d6d11a090c4e015e2688e6038d6c81a6b5c8e35ac469ad5138d6a09a00020d35de691aed344d759246ba49111ca291ae71444a88363134170001099ae303cd7001a6b700b35b0049ad301ce5022ff26517792e8b7c8945ae5e22bf2b915b9428abca035fe4e9af7264d7792e69fc9234ee449a6eb1097f5544b7a55257d21929e7b893f3a849794c247c9b121f2108fc00347bc7e23be3a91d71c08e78b0471c57237e2691b00068d788c469c3b233c6d118e2a057f0782b7828159bb10abdad854ed542a35d914fa928a5d44452677628f2ac14394c8a0f0c44feb4a27bc2913be0889d70344e77f2271bf6137de789b6f304d775a269b981338cd898c4604be0ca2570251277ca091ba6417dca60b6d0e057641029af9013d6e4096b5c04950a823a72c10d36a083b8a03f00041eee000ef698075b46039d9501c6c980df5f406c000835d7801a6b480cd1c60627dd02f321015971809ca5c0464da01f22900d899005c402027990244000e2e63511631ee8a8001c50d619ac6af8d535a0490001a44d251aa6b28d434988d9ac9350d668b66b305835942a1ac9464d6122c6af51500036b991f358c6b9aa0006d43590470001a34d6389c6b184d358a0700018340005a202a8d635868bdac2452c7b9af28bcd6924c6ad91f352000da70006d3400349a001a45000d1e80068e400346a001a31ad209eeb044e758026b29813100041e80060e400106a001831 15 32767 7 127 11 2047 25 33554431
def cc_2_215 : Nat → List (Nat × Nat) := unpackCursorV4 0xf247903c81d05a70d3029814c0a60510a881440a204c151547843c01a10d005842c011148803051800c006001860c0060000c000 0x1b0534dd819a2e0ac927604483513239d80118ad844e75fe26321305cd7e81e6bf00b0003049af301cd8f22eec7516b6468adb204555b01a4ec7cd075f24bdb1e25dd7c1276c7493763847dad323d47211e00064b7636255b1a129d8c0946c5c49800324a001924d89890e0a4166d560a351204994d020ec400b761a055b0c029d850146c1c09b60c04bafe024d7d810ebdc1735ec0a024123cd7a09400064935e6051af2024d7c9a7ebe0d2f5ea68faf1343000527800292c00148e000a4300051f80028ec001472000a3700051980028c400329e00194b000ca3800650c00327e00193b000c9b80064cc00125e00092b000493800248f15209f83d04bbb1823dadc10ebb407f52603b9de01bcab40cc00105e00082b000413800208c00303e00181b000c0b800604c003069adf02cd6d8126b5c0735dc079ade02cd6d0126b580735cc079ae2034d760126b540712a40b9aea03cd728166b840935a8039ae803cd7201600060935ba039ad90142d291c00068d35cc271ae513447481c6b900d0b4a470001a34d7109c6b844d11d0070001834 13 8191 6 63 11 2047 25 33554431
def cc_2_216 : Nat → List (Nat × Nat) := unpackCursorV4 0xa14e6550c84421f4dc6c361b0bc5c2e138984c1f0f078351a0d0450e8603011048200200 0x654d828240006444dbb40000448d6ba3c000d24d87828d848245b1a39d8ca31d7a13cd6b12cd87018d84014d8b13cd7a12cd8a818d8a014d8923cd88928000d24d79024d6aa3cd87928d87124d790245b1239d85a31d8295cd7993cd6a12cd84818d840149deb5094db40c15858b56050a89848d82240d80b40d80b40 9 511 3 7 10 1023 24 16777215
def cc_2_217 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20560eb01580ac0560280d4009c14e027013809814c02601300980461a3011803d41c08d045c31660b005802421200804286005 0x901054d9f81e6cf80d36784b8787254d9d9261cb4913674251b39124d9b82e186015366629847b144d9882e0ed415366009834b044d9781e6cb80d368a69fb4434bda09a3eb4cd0f58a49faab24bd2b123e91090f3de47f9d523bca691be4dc8cf15429f83e14bbb28a3dae050ebb627f52713b9df89bcab84ce23225f06612b813093be5448d59009eaf004b687823ed0010dc1207eada03b50b01becf40cf67005fb3602bd9a813ecd008f66403fb2d01bd9600becac04d374680b630484dc9a02d881210144909b82405b0824202516136c8a08ea34cd9491c00068d3650271b271345b002c26ec140001079b1c038d738186c949736480a1b04024d9112e6c841436060489b724cd8c8940006493616051aff024 13 8191 6 63 11 2047 25 33554431
def cc_2_218 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606b03581985c22e103081801be0df02f03588ac0560288b440a204e0d6c2b405a0281530494107103001800c00600108002000 0x6d649335aa479b5d128dae0926bc80927806a129d340c168ac545852253c281b58240daa9a06d54d036b2695b57346c16924ed58906a2c473b542315b281ced380c6cb2299b5213cda889a6b544b3624029b4f344da712226dc1136f28bbb7845adbea2b6de915768a6bdb7935dda21a76de0d376ea47bb7423adb991cedc88e36e246db70235db491a6d988c70582b36ad151a8a0a4ca705076c627bb6013adaf89ced784e36b626db5a135da989a6d404c56c8093b4d041d7881b6c700d4001068000a540005226d2c4a36942484f00280004a201b00601d0040e9a15e5780ad343c55986e2a4be514e56d0a528585192002847de13e32209d171c4d8a602644db12e22b095099449840824480405e00042d00021590020a493a04e00042500021191fe085b4903e000c1d00060d8a5e065b4802e22a0156d1c09840604494101e47280eed0c5736842a0c38044 13 8191 6 63 11 2047 25 33554431
def cc_2_219 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4b14c4301b4eb2a0e80a024481200801a6681a0681a064590604ea380e021880200441004001000 0xdb6a34dac134dbfb5cdb6234dbf150dab934db5a34dbe35cdb5234dbd950120b54db7a34120b44db7234dac934d6b234dbb938dbb134d8b034d6b234db1138dae934d7a034db7a5cdb724cd6ba3cdb0928dae124000c24db6940db5940db7b4ddb734adb6346db5345c17149b57141a8b93994f9315b3039da7831c95a5cd1e24cd6ba3cdb4128db3924000c24db2a38db2234d6a134d7e834db1238db0a34d6a134d79834 10 1023 4 15 10 1023 24 16777215
def cc_2_220 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81902f35e0bc161a5746480ce99d03a06c8d81b0315620ad9582562fc5c0a19402264408811022031406000 0xdcfa38dcf2348d1938dce934120838000434dcda38000e348ce938dcd134120838000434dd5b48dd4b448d4248dd3a4490916cb2c15c8cb14cdd293cdd1934dd012cda8048d7d844dce018dcc814d77234dc7138dc6134d7a0342d2a38000e34dca138dc8934dc28380004342d2a3c000e34dc9928dc8124dc2028000424dca238dc9a34d75134d7983474ba4cd7623cdc8928dc8124d79024dc7238000e34121938057934dc1838000434121a3c057a34dc6128000d24dc10280004245f136c74b35c4a0b4cdcba48000e44dcb238dcaa34dc9148dc7944dc6938dc5934dc0848000444d788345b31484df140000c485b29484de940405048dc2a38dc2234dc1938dc1134d74034dc4b48dc4344dc3a48dc32445b21584de150dc094cd8e14447294040485849f050000444 11 2047 4 15 10 1023 24 16777215
def cc_2_221 : Nat → List (Nat × Nat) := unpackCursorV4 0xca06503281940be35f02f81742ba05c06e01700aa3d502a814449c1a0b90007043801618b004452200b185801460a0050000a000 0x811b58ddf35080bb48ddeb40dde03cddd830ddc24c23e2441e8a4020cb50ddb05c1db054dda84c1a6044dda02cdd9824131358dd8b5012a348dd83409f93500658484e0040de5b4fde534bde4347de2b43de224fc1fa4bc19a49997247a072439f8a41de1a3fa9423ba8e239996a37bcf233bc5231d6314fd5614bd2b947d22943cf813fceb13bca7137c9c133de112fddf92bddd127ddc92374d84f72a04b6888476418435f303f5b983b5b383950b8374e60334df831ddb82fdd902bdd7827dd70233ef81f32281b2e4017298813dd6134dd112cdcf818dcd81490a15cb2d14cdd513cdd092cdcf018000c14dd413cdd312cdd2124dce818dcd0142d2a38000e348d5138dd3134da9038d7e0342d2a38000e348d4938dd2134da8838000c34dd1238dd0a34057934d6a838d79834 13 8191 6 63 10 1023 24 16777215
def cc_2_222 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007803c01e00ee0f703b03d41ea07407515a80d406a0320d0e1840c1048e044022011007843c01e00a143861030800400200004 0xded8a06f645037ac481bd6240dee9a6ef70d2b7b468dbd8345c1b0a4ef5c506a3e273bd51315b581ca7100c72582b9a3d14cde989e6f1c4b37a4031bd1014df622eefad16b7e68adbf0455c1a9acefbcd46a3c693bed341de592f6fb097779449dbeb24ddf511f6e808f634e479be612ddf28956f904a77c0251bdf126def092ef504937a0242b6a0494e1820ee3c0b76b6055b86029da98146c1c09b64e04bafe024d74810c02449048404933b35e12c1ad60d0d642626ad4383529fa1a8d0ccd4233069c23f34aa8e9a482a0d1a3ce68578b3418f29a000068f623a472001a35de7118e24457b07e2b5834159c198ac4cb855ad722a56af151add8a754a052aa3a29351c1489968a34abc50a5482835af13e8cb09ec4684ba0d02550281267cc0912da412538408200083d22a01c80020d779a0624dd01d22b80c899805440a023bc925c8e4928090c8f378e251bc6124d6a0146bc80926488b989234498c11856f0d523cc6992fc250de08ae43b05537802990b0144 13 8191 6 63 11 2047 25 33554431
def cc_2_223 : Nat → List (Nat × Nat) := unpackCursorV4 0x80020007e09f807e015a852113063c40e823a00d843408d003010a8626108061d0c6831610580160058012103840e003410d003010618006 0xdff01e6ff40d381869fc0b34be049a3ee80d0f58e49faad24bd2c123e91890f3e247f9d723bca791be4e48ce95e29f4dc14bbb38a3f02050eff827f4b713b9e109bf01c4cf80c25fc0512be01093f00448dd3809ee5504b689823b21010d7d007eb7403b50c01ba7340ccfc205e64602b2e481394c808f7fe03fbfc01bdfd80befe804e7926a12a3340c1b8ac548052278c4a12a2240c1b0ac5ac4542a3e2912a7140b0ba344f311822d08b12a04508d59a66fe08e37ee469835168b580b0547856254c2a15af13cdf509c6e9c4c36b4071b06034ded8926d600a37ea6a1bf425cded0926d5c0a37b2249b04024df91a86fc49737b0249b03024df72284f0c9337c6251bd7124dab0146c080937c4251bd6124daa8146c040937dc8a12a124cdf08946f544936a8051b0002405792a6f7449360a0480af244dee0926d640a27866a12a13409960ac45a45237d2479bc6124df40146f9c093744479bc6124dae8146c240937c4681be2340c1b924ef8c906a40473be12315b601ca7140c77ba2b9bdc14cde389e6e844b36b8031b08014 14 16383 6 63 11 2047 25 33554431
def cc_2_224 : Nat → List (Nat × Nat) := unpackCursorV4 0xc225d12e81740b225902b855c0ae053128854409e12e85682b405418888400200100060828210108004002001000410200100002 0x1ba1234de989a70800e383e069ba1234de389a6d880e361e069ba223cde30926d840a361c048b6e0394e3818ee888f37d2249c17028e0b012704c942786289c132509508a270891778428b5c26456e11a2af030d7b8446bbc0b34ee109a6f0788f783a475c1c239e0d91c70688db83246bc18234e0a918e0e05678282a3521149e090a0ef144db7d426b32b1345b6824a71810772407bb6003adc381ced780e361a06db28035d8501a6bac0c5da6251c0f03c000c1a01b40b31564bd4dc25abb392b58e094abb849d4b724a9e112346ec90a23647d06923a81491b3e648ca2c42bc25815a0988ab457c54a3f229c23f14a0540a346e850b82027c00193a000c9b3e5c4ca40825d1a812d26f01691600a44ce04a20602100040ef03806400102a203011a558ae7028542c722891bc154e0201e700c0c3800298488144 13 8191 6 63 11 2047 25 33554431
def cc_2_225 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60ba6ae692e8a48247666a66a06a05e65e052636e3603603603603603602c50d00c00c0082080080042021001000000 0xc72238e1f234e0b938de9134120838000434c6f238000e34120938000534e0b038de8834c79348e22344c9526cd1da5c000e4ce21a3ce0a948de8144e20928e1f924db3048d89844e1e828e1e024dd5234de3934e1b038e19834dd623cde3124e1a828000c242d2a38000e34e17138ad8934db2838d888342d2a3c000e34e16928ad8124db2028000c24e1b238e1aa34e16138ad6134120838000434120a38000634e19938000d34e15838ad3834aeb36cc5135c90234ce1d248e1ca44e1c238e1ba34e15148ad7944de2934db1848d88044e1a038e19034e17238e16a34dd4134e16038e15834e18348e17b44c1c268b59260a90a58954250e1524cdf52448d4240b0b968a3d1608b415890095099c944daf848d86044e1435ce13950e12b5ce12150121b54121b44 12 4095 5 31 10 1023 24 16777215
def cc_2_226 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00aa1aa80aa02a8082a1e887a01e027411d007209b846b0da0368011e147011c047011c0450900516a858011143050c001860600006 0xe3012e1e749538be49873e244e2f09471744938de69fc6e34be359a3f10cd0f37649f9ce24bd2c923f1a890f54447f9c323bca811bf1a48cf15a29f84114bbb58a3daec50ebbc27f52a13b9e409bcac44cf8cc25fc6512be31093f18448dd3a09ee5604b68a823b21410d7d407eb7503b50c81ba7380cf8b805fc5b02be2d013f16408c9be03e45901b13480b881c04f1e6698001a3ce2711c71108c3832271bde134db801c00060d37b6249b6d028e2b12e71545437b4249b6c028dec8926dac0a38a64b9c52150dec0926da80a00034a9bdd124db781400069137b8249b6e028e2822ef13d16b8a88adc51455e2612f714097789649dc4f24de2711f710c8f71e2479839159b598a8d488526552283c3912de0d09570bc4a7830251bdf126dfb892ef50493752242b6f0494e402080060b76e2055b88029db48146c5c09800304a001824d76810f1285738922a05a523cdd08946f184935ac050001824e261a7f12cd2f89068fc47343000d27800692c00348e001a43000d1f80068ec00346e001a33c560a7e10052eed228f6ba143aee89fd4a44ee78a26f2b0133000c9780064ac00324e001923000c27800612c00308e001843000c1f80060ec003072001837000c1980060c400305e00182b000c13800608c00303e00181b000c0b800604f88a479c42128e2009270f80a0003048001a34dd109c6f1c4d35ae071af4034c7811c71088d04862700af134db401c6c540d31d4471c4023412189c02bc4d36ce071b14034 14 16383 6 63 11 2047 25 33554431
def cc_2_227 : Nat → List (Nat × Nat) := unpackCursorV4 0xb045802c01582ac05602a054c1a40b185802c005a1ac045442801400a005002020e0860430018004202001000800010000000000 0xe3f9a67138d131e4680001a44e0e0a46f905136e6091b1a044e3e9ae71f05438f46b9c791502d29aa1694d138ee8bbc7645ae3da2b71e11578de6bdc7735de371a771d8d3788e46dc4e235000d1a60e8566d682a35231499550a0f0e84f783a275c30139e0d89c6f944db7f026bbe0134dd5898adc0125392083b9703ddba01d6e240e76e4071b1b036d9481aec600d35de062ed413c78c91800020b38e60404f303cd641af6738d6b4b26ada26352cf91a7670cd2b2a068d8ff342c6b92f00069680034ad8d4252c8d127000692800348d8fe242c8f91f63c88f623c27b06a13981509abe684c623a25bc74129e39092be5c484fc807a6470392e501a94cc0c400105bc7102900041294bc0878da2b9c6c150d1392264009538d04b90ed254e3392642c49138c8079c63030 13 8191 6 63 11 2047 25 33554431
def cc_2_228 : Nat → List (Nat × Nat) := unpackCursorV4 0x9613f61f80fa17c0b4cd9c4baa5d02e05684b2143b20890408014001f84fc07c13e015cc94c3e6193099815c0a00500280140005 0x5ae475c54145c8bdc9f45de469ad7254d6793c6adc9f351e4f1a32498d1400349b927249000d22e35090667629b20b149a1e0a2c57c5062d42731f2131000426a52012400108a80104140581ca4bc0c79382a147f258e4da2b726115524e6aca2e3550005aa7254d3b91869bc7723ae2811b72685668f42a35241499558a0f0884eb7d826cb710494e5020ede40eb63c06dc9635c8ea0a872315b391eac9c98464e4a9b671b88e3896469c0b138de509a6d100e35f0069c963540005ae4758540001689c8d45ee4aa2ef2511579268a4926356e4a1aaa8b8d3b92669a001a3dc8c11c80068d71fc463618159b278a8c6604f63ec27335b1358dd09880020f526407200083547f818f238d723aa2a1c90150e471a25f949639228adc8f455e469af7230d7545e68ca2e3450005a271d88eb89e46d83b159b5a8a8f22c526402283c2113adf589b722812527c083b7803ad8e81b720c8e000346824313805789a6ddc0e000306824323805791a72084e0003269b76038000c1a72048e0003469c20138df409a09040e000106824123800051a72004e0003269c1f038df381a67b0db35846b991f34ce3f924000691388e469c1e148df30a272204e390e269b75048000c2272180e390a069c45234e4189c72084d3902071c80034 13 8191 5 31 11 2047 25 33554431
def cc_2_229 : Nat → List (Nat × Nat) := unpackCursorV4 0x8633f21cd6e226a3b501a80d026803309980c826213101598ac03ec1e08d4e6a03501988cc06223101788b445a021605d8054001 0xde492e52ac9538da251c4a124da18146bdc0939388b9c90458e3611c71248d38142711c9134da101c6bd80d39368b9c8f458e5f9b671ac8e3890469cbe16ce5e8b070244e3790269b41038d7a81a72d85739682a1c7d238e2b11a709c543850271bf4134dbf81c6c940d397229dcb81428eaa2e72d89739208b9cb435cbfb92c49349423ae69dc9c34dd65126e9709178f8475c55236e588a4c93450784e275bf5136dbf01d6c900db91e8bdc9345de5d9af72e8d7796e6b9c9e34ee4d9a6eb249374b648bc7b23ae2a11b72d457a93c2b3cb3152e590a8f2c05430842936bc141e1309d6fcc4d95760b3caf051dbe81d6c8c0db9502b9ca6150e3d11c714c8d38482a1c25138df889a6df00e3644069cab14ee550a147511739504b9c9c45ce531ae52909623dc4a11d634ee481a6e7d09372a648bc7923ae2911b728c5263dc283c2413adf909b6dec0eb64206dc9b45ee4fa2ef2b4d7b9586bbca935ce4a1a7723cd373e649b952245e3c11d71448db94e2bd49d159e528a972905479442a152b1499590a0f08c4eb7e026db7a03ad9001b72311a39368c9c91454e469a671bc8e3898469c0c138de589a6d140e35f2068000b54 13 8191 5 31 11 2047 25 33554431
def cc_2_230 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f053e027c04f809b0936026c04c829607280a20643028405080208141007f06ec25d803b007600e809b8337006e00dc01a82348169009e680a68002 0x1cca054e6d81673745739b82a1cdb05c55402873645739b02a0ab035c0588ae09185401622b824615055e23673809b39be4c1cde16c5538b000021915340a8dfd044e6d01e735c0d39ac059cd502412322e02c51401622b8246150e68a2e348897143e8b8d1f35ce678ae200d5b14448d8d2536ce698b673485839a02b9cce15000042e7324141a366b9cca05ce63a3673309b39964c0aa7168e648b200021b00014b8000a4ce630947314490001299cc745ee57a293808569a342acabe14a50e0a31f984f8a6c26400085e47f82d24ec1580010a400084e400825288c118001085cc403e000c1d00060d8a6a065cc302e22e015730809841204480301e55380ef52917fa908bdc9245dea61aff52cd7b93a6bbd4c34fea59a77528d2fa90693cbc343e571a17284d07a8e4be001a5dea192de690967a7c4ae001a55e9d129f4d894759649faae24bd2e923e91c90f3ea47f9d823bcaa11be4e88cfa6a2bfd2c15ee948aef45c573a2a2b7497159e8a0abd054557a222a7d04152e7f0a8f39054315c29f84314bbb78a3daf450ebbe27f52c13b9e709bcacc4ce23e25f06b12b816093be6c48f9c20be00085de6a02daa9816799a0ae000855e64029f304145d3c09ee5704b68c823b21810d7d607eb7603b50d81ba73c0ccfca05e64802b2e601394d008c9c003e45b01b13500b882004f7922b9c0a150 15 32767 7 127 11 2047 25 33554431
def cc_2_231 : Nat → List (Nat × Nat) := unpackCursorV4 0xad3540a9054029c14b0e4851c28e047023811c08a145022811408a03f19f80f427a03d01d84ec076039086d83401a00814286005 0xe81a2f74091679648a5ca4451c5792f5fd496aee04ad24c252af0127528892a79e48d1ed24289011f41b48ea05a46cf9f23209a0af46e856a3f42ac2571520558a7457c52a7ac28c23e142e8089f00064e800326cf9c1328b089752644b49c405a45f029135812882c08400103bcff01900040a88240463a88b9c9c3508ea9a77270d379208a11d534c8ea1a77240d363ac8b91d735c0588ae72c5142fec299ca3450a518ae73d00f39e6060f7115ce788aa3c785339e0289cef018e7700a12e45339d8289cea03ce7481a05e81739cc0a9cfd34fe7e1a773ecd2f9f4693cf9347e5e9a1f2c0d0b944683acc24fd57925e97891f4904879f623fcec91de5548df2764678af14fe7c0a5c76451e4982875e013fe7b89dd9044de3da267cf612fe7a895f3c849f9da246e9f04f72c025b47011d910086bec03f5bb81da8740dd3a20667e702f325015973409ca6e047ceb01fe7400df39c05f9ca02690d56ce718b673885839bc0d0000864e6782a73740b39b2048a9b0546ff02273700f39b0069cd1024 13 8191 6 63 11 2047 25 33554431
def cc_2_232 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006803401982cc06603204f28760b32168cb40541a4191828814402200f867c03e01f00d0a680320990022a1000800304180003 0xe8e12e12ac943a34059d19024e941a7dafcd2eb8668f569343e93927cad492f13448f568243e9311ff4948efa0c46fcbe233e910a7f48452fa4028fd1f143d6689feac04ef4c226fa49133cfb897e7684af2b024f93c123e8f027f47412fa3608fd1804375001fb9640eda4006ec890335f6817ade00ad44004e9d20233f480f992c06cb9c02e538013e898aa527d5b29408d9d1626ca4c9304ce85929142a97ee144e7c89645855b27aa8d977536ce830b65064573a242a13d145cbb89ae744c573a04ad9d0346ce8293652649a3a244c941816c1231ae0918d7333c4a9a95244e86892655d1734c06b9d0b15ce8502e742414048c8b9d0f45ee7da2ef3e9173a206bdcfd35de7e1ae7440d3ba1e693cb3342e529a0f438977a184b3d08255e83928f41857ba0a2bb41715ce7102ef37c16799c0abccb05178489474000f00030680c402c 13 8191 6 63 11 2047 25 33554431
def cc_2_233 : Nat → List (Nat × Nat) := unpackCursorV4 0xce5e703381942c02e0030017c18ec4312084fc27e03e05f00f80761bb014269c14c0848818208104002001000800010000000000 0x31acad995b46cd321b60006973a764a1d4216cea08b074b8573a102a1d4006ce9f83074f4973a780b99ad368e9d9b200069b3a5a2d9d0716028181e6a70d6b4c46ad9b334acac9a3000697b1fc4b591b256000d29000693b1a849595c246000d2163588fb35a47b12212de9c894f4e0495f382427ec03d2e781a80020b7a6e05200082529a810c7615b3a2c2d1419164e828b0475d1701624b91d645c05892e742c553a1a8b9d3005ce9782873e517ba0a8bb1d345ce999af7494d77a684bdd2625de9a11f74cc8e796a465ca7231e990aef4c4567a5c2abd2d151e7182ef3801679a00abccc05180989209440923308ba2574598cba2a84d11466766ba23e359a1f9aa82acd440034bbd2b259000d2ac4889468322ad33a155ab48a7611052aee428d6bf142ab409f54b44ea7a426d2b513289089741b84aa05c24cfa012200042ef4a81640010aa45c05127180e91800644d802a20c011bb991e4f4cd33a48091d23044 13 8191 6 63 11 2047 25 33554431
def cc_2_234 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20f84030805d87b9056a12d405982b203640268c4b8397012c065804b008e10872cf43178e290c52007460c0517022a084c1050908040c080820002 0x120145cb6193047d4923abe4891e3164c008ae46605317bc6c8d2935c47f9a675744e3ab8269d5a04800042234a0d33aa4069c8a45cead0a624c4500001088000a5c0005220002513ab08bdc8a4526f98ad349c5597de29c94214200042f200c1690040ac00085247d827000212800108c941042eab81f00060e800306c53a032eab017118c0abaaa04c20f02247f80f24c407526469800083cea881875480f127c8b8931148ea88a2248c191c340b800084cea801e753c0d3b068bfd7f45eebd22ef52915fa908abc97453e44a297528d5faf26add48355e4b9a7f5e0d3b91269bace25fd5892de99495f4964a79f824fced925e57491f27c487d7723f000d1ef5d48efae2473d70237000d1af5b48cf2264638b015fc248ade114566eec2af6c8153b600a8d78453ea5c2973d714795b0a1f5b04feb9227bd6a13beb289cf5904dfac226bd5e1338f9898c4904be0de2570301277d0891ba8417dcb40b6d26057645029afb813d6f2096a240474e9821f56c0fc00107bd5903beaa01cf54c0dc00106bd4e0334980189fb40bcc980565d102729c811939007c8c203626e017106809f2555b39308b9d49358e4d9a874985b39fa2c1d4945ee46a2ea498d7924e6ba000b5ce489a7726cd37a682bd4a0159e880a9740c5479f82a0abc059e63828f2351b3a928b9c8f450e489a674945b39f62c1d4945ee4aa2ea498d7945e6ba000b5ce4c1a7723cd37a662bd49f159e878a974085479f42a190c56cea31340006993a642d9d0e160e9e92a02c457048c2a00b115c1230a87518db335a6c0001a64cce92a6a50913a622d9d0c160ea2894751049048c8b00b14500588ae0918540003299d3c140e980267428103a5e2b9d09150 15 32767 7 127 11 2047 25 33554431
def cc_2_235 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3030c0c207080b9268587b99d857505c837201c807009618550d54054053c549191c2401d00040010003e0891a1e187801e0005d0100001 0x75f4543a928adc94455ebf1ab75f0d579526a9c9f34ee461a6f5ec5668f62a3c9445e517a2ef278d7924e6bbc9e34ee4a1a4f244d0b930682001a5dc6b12c80069572184a3d0615ea0c0aed05c5722c22b333a155e7c8a947605463a62a000085d40182c800215521a0a3c9f45de49a2d724515b9308aa92735ee4f9aea8bcd3b92669a001a3de2191d63cc8e71e2471c47236000d1a80068d323e463617159b638a8c5a052657228319613ddd009d46ac4e634e271bc513699c89accac4d24082628090494ea02080020f75a60748ea03947201c6bc40d800106a0008344a0818e7a0d934ce6b98fe34cebb1240006913ade469d7634cc8b9a00006910fe02784f603cd469ad6998d5b3f269d920342000d2f635896b1aa4ac001a52c7a927000692800348d91f242c7f11f645c8f624c25bd74129eb9892be8c484fde07a5d2035000416f5c80a400104a53a021c8c1a600068f3adc461d6f23cc8b9a475b8d132204c9aa525c000d265718d92ef46b91ba34cb628b075ac522b9628977934ceb009a722d1730904d1d6b24c8fa920527c5a2c9e2c135b144eb381e00060d3ad28bdc8b452bf212d5de095abc449d20524209a0af458456a2c02ac2571528d98a708fc52815028d204142eb409f00064e800326cfa31328dd09747d44b48cc05221102100040ef59806400102a20f0119ed234593d1823ec699847168ae589e757c4c02686bd41235aa149acd020d626746ac257352b621a8c658d3847e6940a83469089a100068f624c472001a35eb1918e12856b08c2b3777156b620a8d74053a56e2855cb13e8cc09e80020f48c6072000835eb10189194064420023d6013c 14 16383 6 63 11 2047 25 33554431
def cc_2_236 : Nat → List (Nat × Nat) := unpackCursorV4 0xa33b4602880cd87960b2a065404a808d11160a280c5008a011402280430485030806100351a6a00d40188431006102b8143e686030c0016042c0000b 0x8cb22f09611682628ad199452bd91a75070d368366980ab34999d1a2caf8d0847c682001a4d8949248006917b404838a715eb658a950f453a67629b53513aa9889ccf704da57c26200084d2348248002117b3e082b7e0394ed018f6745328f4ad9471258ece12a4af490296a2d933b15cb260a228a51b10028b8e92344ecc82c0002153b0e089d9915c5400a82df45200010a8abc04849782076600f3b2e068000a5400052600060d3b2649bd92245ec891ef6408d4a7a07800094c7518af311c549514294a2714647e82f00021680010ac941052000427200c12945008c000842eca81f76500f7b1e07800183a000c1b76380d400306853c032ec681711a40abb1804c21402240080f2a000752908b8b7b35c4979a87628573b122a000084cec30202df00e3b0e098a80158ec30aa2b601b00010b8c44044e5022ff5e117b9328bbd8335bebf9ad75e8d67a986afd4b356e501a9f264d47a9868fd4b346ebc9a2eb3c97f5644b7a69257d26929f6c893c00349bdb024bed6124f6ac91c00348bda8243cc3920e7e88ff3b847795f237c9f919e2c457f0962b777c157b650a9f69c53e87429bda514bed10a4f68451fb3c28bd9b143a370a0d78c4fea6827752f1399ed89bcb044ce57426312712f838895c0c849df48246ea205f72d82db4ac15d9180a7d9a04f000426f65812fb16093d88047000422f61410d4fe082bf003f5bf81dade80e544c06e9db0334ea8189fc40bcc9c0565d402729d811939807c8ce036270017109009f5251939188c1cbf354ec10a8724d17b9188bbc9e356ea49aaf604d1bb0068bcb7344eb489cc8084c7ab007293f031 15 32767 7 127 11 2047 25 33554431
def cc_2_237 : Nat → List (Nat × Nat) := unpackCursorV4 0xa059e19839809809806d66636606415a54e64a23c73c03c00d8006000000 0x196246cc6a22e6af8d13b624b0001a54ed512276c4d733166a0001a54d681af68d4d4b326695960346c7b92f00069680034ad91f252000d27635892b2c248c001a42c6a11f662c8f625225bdaf129ed7092be9848400105bdad02900041294f008724e8b8001a4ced492076a89333166b1da9354ce093600069734644893e146c8afa2e6274d13b4c2b143d15495f8984f7d173b3a289c9a56ced312e51c4942a6649143c154a500a447c8503af68b3c9a451c5912f594494a8fc4953de2468da8af09605682622ad2041520558a7458452a7c028c23e142ed209f00064e800326cfa61328af89751c44b400103bda301900040a88500464168b953035c8f91a850f4533b38281532138 12 4095 5 31 11 2047 25 33554431
def cur_2 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_2_237 (Nat.sub p 7584)) (cc_2_236 (Nat.sub p 7552)) (Nat.blt p 7584)) (cc_2_235 (Nat.sub p 7520)) (Nat.blt p 7552)) (cc_2_234 (Nat.sub p 7488)) (Nat.blt p 7520)) (cc_2_233 (Nat.sub p 7456)) (Nat.blt p 7488)) (cc_2_232 (Nat.sub p 7424)) (Nat.blt p 7456)) (cc_2_231 (Nat.sub p 7392)) (Nat.blt p 7424)) (cc_2_230 (Nat.sub p 7360)) (Nat.blt p 7392)) (cc_2_229 (Nat.sub p 7328)) (Nat.blt p 7360)) (cc_2_228 (Nat.sub p 7296)) (Nat.blt p 7328)) (cc_2_227 (Nat.sub p 7264)) (Nat.blt p 7296)) (cc_2_226 (Nat.sub p 7232)) (Nat.blt p 7264)) (cc_2_225 (Nat.sub p 7200)) (Nat.blt p 7232)) (cc_2_224 (Nat.sub p 7168)) (Nat.blt p 7200)) (cc_2_223 (Nat.sub p 7136)) (Nat.blt p 7168)) (cc_2_222 (Nat.sub p 7104)) (Nat.blt p 7136)) (cc_2_221 (Nat.sub p 7072)) (Nat.blt p 7104)) (cc_2_220 (Nat.sub p 7040)) (Nat.blt p 7072)) (cc_2_219 (Nat.sub p 7008)) (Nat.blt p 7040)) (cc_2_218 (Nat.sub p 6976)) (Nat.blt p 7008)) (cc_2_217 (Nat.sub p 6944)) (Nat.blt p 6976)) (cc_2_216 (Nat.sub p 6912)) (Nat.blt p 6944)) (cc_2_215 (Nat.sub p 6880)) (Nat.blt p 6912)) (cc_2_214 (Nat.sub p 6848)) (Nat.blt p 6880)) (cc_2_213 (Nat.sub p 6816)) (Nat.blt p 6848)) (cc_2_212 (Nat.sub p 6784)) (Nat.blt p 6816)) (cc_2_211 (Nat.sub p 6752)) (Nat.blt p 6784)) (cc_2_210 (Nat.sub p 6720)) (Nat.blt p 6752)) (cc_2_209 (Nat.sub p 6688)) (Nat.blt p 6720)) (cc_2_208 (Nat.sub p 6656)) (Nat.blt p 6688)) (cc_2_207 (Nat.sub p 6624)) (Nat.blt p 6656)) (cc_2_206 (Nat.sub p 6592)) (Nat.blt p 6624)) (cc_2_205 (Nat.sub p 6560)) (Nat.blt p 6592)) (cc_2_204 (Nat.sub p 6528)) (Nat.blt p 6560)) (cc_2_203 (Nat.sub p 6496)) (Nat.blt p 6528)) (cc_2_202 (Nat.sub p 6464)) (Nat.blt p 6496)) (cc_2_201 (Nat.sub p 6432)) (Nat.blt p 6464)) (cc_2_200 (Nat.sub p 6400)) (Nat.blt p 6432)) (cc_2_199 (Nat.sub p 6368)) (Nat.blt p 6400)) (cc_2_198 (Nat.sub p 6336)) (Nat.blt p 6368)) (cc_2_197 (Nat.sub p 6304)) (Nat.blt p 6336)) (cc_2_196 (Nat.sub p 6272)) (Nat.blt p 6304)) (cc_2_195 (Nat.sub p 6240)) (Nat.blt p 6272)) (cc_2_194 (Nat.sub p 6208)) (Nat.blt p 6240)) (cc_2_193 (Nat.sub p 6176)) (Nat.blt p 6208)) (cc_2_192 (Nat.sub p 6144)) (Nat.blt p 6176)) (cc_2_191 (Nat.sub p 6112)) (Nat.blt p 6144)) (cc_2_190 (Nat.sub p 6080)) (Nat.blt p 6112)) (cc_2_189 (Nat.sub p 6048)) (Nat.blt p 6080)) (cc_2_188 (Nat.sub p 6016)) (Nat.blt p 6048)) (cc_2_187 (Nat.sub p 5984)) (Nat.blt p 6016)) (cc_2_186 (Nat.sub p 5952)) (Nat.blt p 5984)) (cc_2_185 (Nat.sub p 5920)) (Nat.blt p 5952)) (cc_2_184 (Nat.sub p 5888)) (Nat.blt p 5920)) (cc_2_183 (Nat.sub p 5856)) (Nat.blt p 5888)) (cc_2_182 (Nat.sub p 5824)) (Nat.blt p 5856)) (cc_2_181 (Nat.sub p 5792)) (Nat.blt p 5824)) (cc_2_180 (Nat.sub p 5760)) (Nat.blt p 5792)) (cc_2_179 (Nat.sub p 5728)) (Nat.blt p 5760)) (cc_2_178 (Nat.sub p 5696)) (Nat.blt p 5728)) (cc_2_177 (Nat.sub p 5664)) (Nat.blt p 5696)) (cc_2_176 (Nat.sub p 5632)) (Nat.blt p 5664)) (cc_2_175 (Nat.sub p 5600)) (Nat.blt p 5632)) (cc_2_174 (Nat.sub p 5568)) (Nat.blt p 5600)) (cc_2_173 (Nat.sub p 5536)) (Nat.blt p 5568)) (cc_2_172 (Nat.sub p 5504)) (Nat.blt p 5536)) (cc_2_171 (Nat.sub p 5472)) (Nat.blt p 5504)) (cc_2_170 (Nat.sub p 5440)) (Nat.blt p 5472)) (cc_2_169 (Nat.sub p 5408)) (Nat.blt p 5440)) (cc_2_168 (Nat.sub p 5376)) (Nat.blt p 5408)) (cc_2_167 (Nat.sub p 5344)) (Nat.blt p 5376)) (cc_2_166 (Nat.sub p 5312)) (Nat.blt p 5344)) (cc_2_165 (Nat.sub p 5280)) (Nat.blt p 5312)) (cc_2_164 (Nat.sub p 5248)) (Nat.blt p 5280)) (cc_2_163 (Nat.sub p 5216)) (Nat.blt p 5248)) (cc_2_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_2_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_2_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_2_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_2_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_2_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_2_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_2_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_2_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_2_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_2_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_2_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_2_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_2_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_2_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_2_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_2_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_2_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_2_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_2_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_2_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_2_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_2_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_2_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_2_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_2_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_2_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_2_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_2_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_2_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_2_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_2_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_2_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_2_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_2_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_2_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_2_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_2_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_2_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_2_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_2_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_2_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_2_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_2_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_2_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_2_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_2_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_2_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_2_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_2_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_2_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_2_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_2_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_2_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_2_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_2_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_2_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_2_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_2_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_2_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_2_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_2_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_2_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_2_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_2_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_2_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_2_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_2_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_2_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_2_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_2_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_2_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_2_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_2_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_2_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_2_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_2_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_2_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_2_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_2_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_2_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_2_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_2_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_2_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_2_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_2_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_2_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_2_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_2_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_2_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_2_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_2_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_2_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_2_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_2_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_2_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_2_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_2_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_2_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_2_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_2_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_2_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_2_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_2_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_2_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_2_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_2_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_2_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_2_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_2_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_2_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_2_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_2_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_2_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_2_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_2_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_2_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_2_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_2_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_2_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_2_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_2_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_2_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_2_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_2_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_2_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_2_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_2_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_2_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_2_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_2_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_2_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_2_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_2_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_2_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_2_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_2_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_2_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_2_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_2_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_2_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_2_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_2_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_2_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_2_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_2_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_2_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_2_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_2_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_2_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_2_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_2_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_2_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_2_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_2_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_2_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_2_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_2_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_2_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_2_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_2_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_2_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_2_0 p) (Nat.blt p 32)
def f_2 : Nat → Nat × Nat := unpackForestF 0xec2a4fed8b5cec2a4bed6929ed6925ed6829ec2a49ec2a47ed524ced4b54ec2a43ec294fed325cec294bed193eed1819ec2949ec2947ecfa41ecf841ec2945ece94cece254ec2943ec284fecb95cecb83cecb834ec284bec603eec603dec824dec8245ec823dec8235ec603cec6035ec602eec6026ec2849ec495cec4950ec2847ec384cec3154ec2843000b4fea745fec1150ec0346ec0345ea745eebdb56ebe950ebdb55ebd959ea745dea7356ea734eea723febb34cea723beb9129eb9125eb9029ea7239ea7237eb7a3ceb7344ea7233ea713feb5a4cea713beb345eeb313eeb383ceb3019ea7139ea7137eb1231eb1031ea7135eb013ceafa44ea7133eae138eae134ea703fead14cea703beaac5eeaa83eeaa82eeaa826ea7039ea7037ea903cea7944ea783cea7834ea7033000b4be60b4fe60b4ee60b4bea4c5ee60b49e60a5fea236cea2128ea2124e60a5be9f96ce9f960e9f86ce9f860e60a57e9e25ce9e05ce9db64e60a53e9b929e9b925e9b829e60a51e6095fe96a3ee96a39e9695de96959e9785ce97850e96955e96951e6095ee95259e95059e6095de8c34fe8c24fe8c23fe8c23be91848e91844e8c14fe8c14be8c147e8c143e8c04fe8c04be8e25ce8c047e8c82ce8c824e8c043e6095ce8b26ce6095be60957e8995ce89264e60953e82b4ee82b49e82a5de86924e82a59e8495ce8485ce84850e82a55e82a51e8295ee8295de60952e7fc5ee7fc59e7f93ee8003ce7f819e60951e72b4fe72b4ee72b4be72b49e72b47e7294be7293be7292fe7292be7983ce79830e72927e77154e77144e77018e77014e72923e76144e7281fe7483ce74834e7281be72817e73054e72813e60950e7116ce71160e6085fe6aa6ce6aa60e6a96ce6d95ce6d950e6d85ce6a83ce6c15ce6c150e6a834e6a82ce6a824e6085be6716ce67160e68c5ce6715ce6795ce67150e60857e64a6ce64a60e6505ce64964e60853e6145ee62928e62924e6103ee6102ee61026e60851000b47e5eb6ce5e96ce5e960d69457e57b5ee57b5de5c14ee5c142e57b5ce5b25ce5795ee5a35ce57952e57951e58949e57950e57851d69456e5135ee5135de5514ee55142e5135ce5425ce5115ee5335ce51152e51151e51949e51150d69455d6935fe4f351e4f346d6935ee4e150e4d456e4d159d6935de4c464d6934fe4b354e49c5de49b55e49b4dd6934ee45456e48150e45455e47344e4535ee4535de45149e45049d6934de42938e42934e42838e42834d6923fe40138e40134e40038e40034e3fb4cd6923be3e35ce3e150e3b456e3cb5ce3c950e3b455e3b35de3b34dd6923ae38929e39820e38925e38829d69239e2cb4fe2cb4be3615ce36150e2cb47e2ca43e2ca33e33a5ce33a4ce2c92fe2c92be3183ce31830e2c927e2c923e2ea5ce2ea4ce2e928e2e924e2c82fe2c82be2c827e2c823d69238d69237e2aa5ce2a950e27456e2925ce29150e27455e2725de2724de2723ed69236e23b4fe23b4be2495ce24950e23b47e23b43d69234e22a3ce1e344e1e23ce21234e1e128e20234e1e124e1f234e1e028e1e024d69233e19248e19244e19238e19234e1aa38e1aa34e19038e19938e19034d6913fe15348e15344e15a38e15a34e15838e15834e1524cd6913be13b5ce13950e09456e1235ce12150e09455e0935de0934de0f838e0f834e0923de0923ae09239e09238e09236e09235e09234e0b028e0b024e09231e09151e09a50e09141d6913ae0713ee0783ce07019d69139dfd34fdfd34be05150dfd347dfd143dfd133dfd12fdfd12be0183ce01830dfd127dfd123e0014cdfd01fdfe83cdfe834dfd01bdfd017dfd013d69138dfba38dfba34d69137dfa350dfa25cde8456df8b50df8a5cde8455de8351df7450de8341de825dde824dde823edf3a3cdf3828df3824de812dde812ade8129df0a41df1340df0a31de8128de8126de8125deab4ddeab4aded940deab46dec940deab45dea941deb240dea931de8124de893cde8818de8814de8121d69136de6a31de6831d69135dd734fdd734bde4a5cdd7347de3128de3124dd7343dd724fdd723fdd712fde015cde014cdd712bdddb50dddb40ddd83cddd830dd7127dd7123ddc24cdd702fdd985cdd984cdd982cdd9824dd702bdd8350dd8340dd7027dd7023d69134dd6134dccb48dd513cdccb44dd413cdcca44dd3134dcc93cdd2134dcc934dd0a38dd0a34dcc92cdcea38dcea34dce934dcc818dcd238dcd134dcc814d69133dc5a48dc5a38dc5a34dc9a38dc9a34dc5948dc8128dc8124dc5944dc7238dc5938dc6128dc5934d6903fdc0b48dc0b44dc0a48dc0a44dc1238dc1234dc1138dc1134dc094cd6903bdbf35cdbf150da6c56dbdb5cdbd950da6c55da6b5dda6b4ddbb138dbb134da6a3dda6a3ada6a39da6a38da6a36da6a35db534ddb534adb6940db5346db5940db5345da6a34db3928db3924da6a31db2238db2234da693ddb0a38db0a34da693ada6939da6938dae128dae124da6936da6935daa34adac240daa346daa241daab40daa231da6934da893cda8934da6931da7344da7244da6841d6903ada5128da5124da383eda382eda3826d69039d95b4fd95b4bda115cda1150d95b47d95843d9f03cd9f034d95833d9ca5cd9ca4cd9c928d9c924d9582fd9b85cd9582bd95827d95823d9994cd9581fd9705cd9704cd9703cd97034d9581bd95817d95813d69038d93a38d93938d93934d69037d9225cd92050d7dc56d90a5cd90850d7dc55d7db41d7da5dd7da4dd7da3ed7d92ad7d929d8ca31d7d928d7d926d8a13cd8a018d8a014d7d921d88a3cd88928d7d82dd87128d87124d7d82ad7d829d85a31d7d828d84018d84014d7d826d7d825d7fb4dd82240d7fb45d7fa41d80b40d7fa31d7f931d7d824d7e03cd7e02cd7d821d69036d78b4fd78b4bd7b05cd7b050d78b47d79128d79028d79024d78b43d69034d69b48d7703cd69b44d76024d69a48d7503cd69a44d7403cd69944d72138d72134d72034d6983cd70938d70934d69834d6ea38d6ea34d6e834d6982cd6ca38d6ca34d6c834d69824d6a238d6a234d6a138d6a134d6981cd69033000b43d68248d5a35fd5a35bd6616cd66160d5a357d65150d62c64d62a38d62938d62934d62838d5a353d6045ed60452d60139d60135d5a349d5db4ed5db42d5d95dd5d951d5a345d5c14ed5c146d5a149d5ab4dd5ab41d5a145000a4fd3945fd3945bd5796cd57960d39457d55948d55944d55848d39453d54345d54245d3935ed3924fd4fc5ad52150d4fc56d4fa3ad4f939d4f935d4f839d3924ed4cb5cd4ca4cd4da4cd4c928d4c924d3924bd39247d48b5ad4a950d48b56d4894dd48941d48841d39246d47a4cd46b54d46a4cd39243d3923ed44a5cd44a54d3912fd43a4cd4323cd3912bd4114ed41146d41019d39129d39127d3ea4ad3ea42d3e821d39125d3d92cd3d234d39123d3902bd3a04ed3a046d3a02ed3a026d39029d39023000a4bd37949d37945d27b5dd36139d36135d27b51d3546cd27b4fd3346cd33460d33238d27b4bd2f35cd2f350d2f260d2f16cd2fb5cd2fb50d2f160d27b47d2e150d2b454d2b36cd2b238d2b138d2b134d2b038d27b43d29b59d29b55d2795dd2814ed28146d27951000a47cfe45fd26244cfe45bd2426cd2416cd24160cfe457d22148d22144d22048cfe453d20a5dd20a5ccfe356cfe24fd1c45ed1e134d1e038d1c452d1c139d1c135d1c039cfe24ed1ab5cd1aa4ccfe24bcfe247d15b5ed18134d18038d15b52d15a56d1594dd15941d15841cfe246d14a4cd10b54d13a44d10a4cd10928d12244d10924d11244d10828cfe243cfe23fd0f23dcfe23ed0e246cfe23dcfe12fd0ca3ccfe12bd0a94ed0a946d0a819cfe129cfe127d0824ad08242d08021cfe125d0712cd04234d0415cd05924d04154d04924d04018cfe123cfe02bd02138d02134cff04ecff046d0014cd00144cff02ecff026cfe029cfe023000a43cef45fcfca38cef45bcfb16ccfb160cef457cfa150cf7d64cf7a38cf7938cf7934cf7838cef453cf5359cf5351cf5149cf5145cef35ecf2b49cf2b41cf295dcf2951cef356cf115ecf1156cef139cefb5acefb52cef135000a3fcb5c5fcb5c5bcec96ccec960cb5c57cea948cea944cea848cb5c53ce9a5ccb5b5bce724ece724dce7245ce7235cb5b5ace5b51ce5a5dcb5b56ce4a5ccb5b53ce3356ce3235cb5b4ece1b68ce1b58cb5a5fcdbb5dce0150cdbb55cdba5acdba59cdba51cdba4acdba46cdb949cdb945cdb849cb5a5ecd836ccd8254cd824ccd925ccd8128cd8124cb5a5bcd2a45cd2a3dcd6244cd292acd2929cd2928cd2926cd2925cd2924cd2829cb5a5acd1b58cb5a57cd0928ccc45eccc34dccf150ccc345ccc249ccc241ccc15dccc151ccc051cb5a56ccb25ccc9b64cc9a54cc9a4ccb5a53cc435acc825ccc4356cc425dcc6a5ccc4245cc423dcc4129cc4125cc4029cb5a52cb5a3ecc226ccc2264cb592fcc125ccc0a3ccb592bcbe95ecbe956cbe819cb5929cb5927cbc25acbc252cbc021cb5925cbb12ccbaa34cb5923cb582bcb685ecb815ccb8150cb6856cb682ecb6826cb5829cb5823000a3bcb4139cb4135ca145acb2939cb2935ca1452cb0468cb0460cb0458cb0258ca135fcaf35cca135bcaac60caac58caac50caaa60caa96ccab458cab450caa960ca1357ca9950ca6c64ca6b5cca6a38ca6938ca6934ca6838ca1353ca4c52ca4a4dca4a3eca125aca345eca3456ca114dca195eca1956ca1141000a37ca0254c5a45fc5a45bc9da6cc9d96cc9d960c5a457c9b948c9b944c9b848c5a453c9ab54c5a35bc99b54c5a353c9824dc9824cc5a346c5a25fc92359c95934c95838c92351c92259c92251c92249c92149c92145c92049c5a25ec8fb6cc8fa5cc8fa4cc8fa3cc5a25bc8ea4cc8a346c8a256c8a24ec8a24dc8a23ec8a23dc8a129c8a125c8a029c5a25ac5a257c82c5ec82b49c87134c87038c82b41c82a51c85a4cc82a49c82a41c82a36c8295dc82951c82851c5a256c81a5cc7cb64c7ca5cc80254c7ca4cc7ca3cc7c928c7e254c7c924c7d254c7c828c5a253c6da5ec6da5dc6da4ec6da4dc6da3ec6da3dc6da3cc7823cc6d92ac6d929c6d928c7515cc7514cc7513cc6d926c6d925c6d924c7125cc7124cc7123cc71128c71124c6d82ac6d829c6d828c6e13cc6e018c6e014c6d826c5a252c5a23fc69b5ac69a5ec69a5ac69a56c69a52c69a3dc5a23ec6825ac68256c5a23dc5a12fc66a3cc5a12bc6495ec64956c64819c5a129c5a127c6225ac62252c62021c5a125c6112cc5e234c5e16cc5f924c5e164c5e924c5e018c5a123c5a02bc5b05ec5b056c5b02ec5b026c5a029c5a023000a33c59148c26b5fc26b5bc57960c26b57c54a38c54a34c54938c54838c54834c26b53c53944c26b4fc52c5cc26b4bc5045ec50452c50239c50039c26b49c26b47c4c34ec4c342c4c251c4c15ec4c83cc4c051c26b45c4b35cc47c54c47a38c47a34c49344c47934c47838c47834c26b43c46948c26a5fc26a5bc26a57c44364c44128c26a53c42144c42048c42044c26a4fc41044c40b5cc26a4bc3db5ec3db52c3da4ec3da46c3d829c26a49c26a47c3c25cc3b354c3b124c26a43c39b5cc39b54c26a3fc35358c38048c3525cc35258c35254c35128c35a48c35124c26a3bc32458c32450c32258c3214cc32140c26a37c2f26cc2f264c2f25cc2f258c2f254c26a33c2684fc2d95cc2684bc2b84ec2b846c2b83ec26849c2a35cc2a350c26847c2904cc27154c28044c2703cc27034c2684300094fbe0c5fc25244be0c5bc2324ac23246c23245be0c59c2226cbe0c57c1ed64c1eb48c1eb44c1ea44c1e848c1e844be0c53c14c5dc14b4ac14b46c14a4ac1b238c1b234c14a46c14a45c14a44c18a34c18938c14946c14945c16b44c16a44c1484ac15134c15034c14846be0c51be0b5fc13234be0b5bc1226cbe0b57be0b53c0f248c0f244c0f148c0f144be0b4fc0cb6cc0cb64c0c938c0c934be0b4bc0a568c0a560c0a15cc0a150be0b47c07a38c07a34c07938c07934be0b43be0a5fc05345c05146c05145be0a5ec03459c03156c03155be0a5dbe0956c01d68be094fbfdc5abfdc56bfda39bff344bfd95ebfd93abfd839be094ebfad60bfaa5cbfb450bfb24cbfa93cbe094bbf9c5cbf9468be0947bf535abf5359bf5356bf5351bf5241bf583cbf5041be0946bf2560bf394cbf2254bf2c50bf213cbe0943be093fbedb5abedb56beda4ebeda4abeda46beda42bed829be093ebec24cbec13cbe093bbe0937bea93cbe9a44be993cbe0933be092ebe795cbe7954be081fbe692cbe081bbe425ebe404ebe4046be403ebe0819be0817be281cbe1124be104cbe1044be081300094bb66b5fbdf13eb66b5ebdd249bdd83cbdd049b66b5dbd5b4bbd5a3fbd5a3bbd5a37bd5a33bd593fbd5937bd583fbd783cbd7834bd583bbd694cbd5837bd5833b66b5cbd4c6cb66b5bb66b57bd335cbd2c64b66b53bd0b5ebd0b5dbd0936b66b52bcea39bce936bce839b66b51bc034bbcd134bc023fbc023bbc0237bc9a54bc9924bc9828bc9824bc0233bc0147bc6a38bc6a34bc6838bc6834bc013fbc0137bc0136bc4934bc003fbc3a44bc003bbc0037bc0854bc083cbc0834bc0824bc0033b66b50bbec6cbbeb60b66b4fbbbc6cbbbc60bbcb50bbb938bbb934b66b4bbb835cbb8350bb9a40bb816cbb8b5cbb8160b66b47bb1c6cbb1b6cbb635cbb1a38bb535cbb1a34bb435cbb1938bb335cbb1838bb235cbb1834b66b43bb036cbb0360b66a5fbad46cbad460bad36cbad24cbad244b66a5bba6b6cba6b60bab35cba6b5cbaa35cba6b50ba8a4cba8a40ba686cba735cba7350ba6860b66a57ba3c6cba3c60ba425cba405cba3b64b66a53ba1a4eba1a46ba1829b66a51b9fc6cb9fb6cb9fb60b66a4fb9bc6cb9bc60b9bb60b9d350b9b928b9c350b9b924b66a4bb97b5cb97b50b97a50b99240b9796cb98350b97960b66a47b9546cb95460b95354b9526cb66a43b8fc6cb8fc60b8fb6cb8fb64b92350b8f938b90350b90b40b90240b8f934b66a3fb8cc6cb8cc60b8ca6cb8ca64b8ca60b66a3bb8a468b8a460b8a36cb8a360b66a37b82c6cb82c60b82a6cb82a64b87028b82a60b86350b82a5cb85340b82a54b84350b82928b83350b82924b66a33b8136cb81360b6694fb7da5eb7da52b7da51b7da50b7e240b7da35b6694eb7c46cb7c460b6694bb78c5eb78c52b78c51b79a46b78c50b78a5eb66949b7736cb77360b6685fb70c6cb70c60b7096cb7084cb70844b72b5cb72b50b7285cb7083cb7135cb71350b70834b6685bb6d36cb6d360b6eb5cb6d35cb6db5cb6d350b66857b6ac6cb6ac60b6b05cb6a964b66853b6725eb6704eb67046b67a4cb67a44b6703eb66851000947b65a54af2c5fb64944af2c5bb60c5eb63134b60a4eb60a45b60a42b60946b60945af2c59b5f26cb5f16caf2c57b5bd64b5bb48b5bb44b5ba44b5b848b5b844af2c53b55c5db55b4ab55b46b55a4ab58a34b55a46b55a45b57344b5584ab56134b55846af2c51b54a54af2b5fb53934af2b5bb5296caf2b57b51a34af2b53b50148b50144af2b4fb4cb6cb4cb64b4ca38b4ca34b4c938b4c934af2b4bb48d68b48d60b48a5cb48a50b4895cb49018b48950af2b47b47138b47134af2b43b4546cb45460b4516caf2a57b3a35eb3a352b3a351b42349b42136b3a350b41450b3a349b3fa34b3f834b3a341b3eb50b3a24db3db40b3a245b3c25cb3c250b3a15eb3a15db3a15cb3a051af2a56b33c5eb33c52b33c51b37234b37034b36a4eb33c50b3535cb35350b3395eb3395db3395caf2a55af295fb31951b31946af295eb2fc59b30350b2fa56af295db2ed60af294fb2a45eb2ca34b2c838b2a452b2a24db2a245b2a239b2a039af294eb28a5cb2893caf294bb27568b27460af2947b2035eb20359b24a34b24838b20352b20351b20241b2023db20235b21a50b20156b20142b20041af2946b1f14cb1aa54b1a94cb1d944b1a944b1c944b1a93cb1b944b1a818b1a814af2943af293fb1535eb15352b1534ab15346b1524eb1524ab15246b15242b15029af293eb13a4cb1393caf293baf2937b1213cb0e244b0e15cb10934b0e154b0e13cb0f134b0e018b0e014af2933b0d264af292fb09c59b09c51b0b154b09a5db09955b0992daf292eb02c59b02c51b02a56b07450b02a55b06458b02a4eb05144b0295eb0295db0393cb02946b02829af292db0015cb00154b0014cb00144af281fafe944afe934afd12cafd04cafd044af281baf504eaf5046afaa4cafaa44af503eaf503daf624daf6245af623daf7a44af6235af612aaf6126af503caf5035af2819af2817af381caf3124af2813000943a9bc5faf1138a9bc5baf0160a9bc57aed238aed234aed138aed038aed034a9bc53a9bb5fae9b59ae9b51ae9a49aea03cae9849a9bb5eae846cae8134a9bb5bae534dae5239ae624cae5136ae5039a9bb5aa9bb57ae145eae1349ae1341ae1251ae115eae1051a9bb56ae035cadcc64adca38adca34ade354adc934adc838adc834a9bb53ad335dad334dad323aad3239ad3238ad3236ad8128ad8124ad3136ad6238ad6234ad6134ad303aad3039ad3038ad3928ad3824ad3036a9bb52ad1b58ad1b54a9ba5fad0838acea4cacea44ace928ace924a9ba5bacc36cacc360acc16cacc160a9ba57ac9a5cac9a54ac9a4cac9a44a9ba53ac8938a9ba4fa9ba4ba9ba47ac6928a9ba43ac4934ac4838ac4834a9ba3fac3834ac334ca9ba3babe35aabe356abe34eabe342abe25eabe25aabe256abe252abe029a9ba39a9ba37abca4cabbb44abb924a9ba33ab9458ab9454ab936cab9364a9b95fab434aab4346ab4345ab425dab4256ab4255ab424aab4246ab4245a9b95eab2c68ab2c60a9b95baaec6caaec60ab045cab0350aaeb5caaf340aaeb54a9b957aad944aac468aac460aac264a9b953aa4c59aa4c51aaa134aa4b5aaa8b5caa8934aa4b59aa4b56aa4b51aa6c58aa495daa4946aa4936aa4935a9b952a9b83faa314ca9b83ba9fa5ea9fa52a9f85eaa0940a9f856a9f83ea9b839a9b837a9e03ca9c144a9d034a9c03ca9c034a9b83300093fa9aa54a21c5fa9824aa98246a98245a98146a21c5ea21c5ba96a6ca21c57a93564a93348a93344a93244a93048a93044a21c53a8945da8934aa89346a8924aa8fa38a8fa34a89246a89245a89244a8d234a8d138a89146a89145a8ab44a8aa44a8a944a8904aa89934a89046a21c52a86a58a86a54a86958a86954a21b5fa8435ca84354a84138a84134a21b5ba81c6ca81c60a8196ca81960a21b57a7f238a7f234a7f138a7f134a21b53a21b4fa7da34a21b4ba7ca5ca21b47a21b43a21a5fa7ab54a79d60a7995ca21a5ba6dc5ea6dc59a6dc52a6dc51a70b4aa70b46a75a34a70a46a70a45a74234a70946a70945a72344a72244a7084aa71034a70846a6dc50a6d94ea6d94da6d945a6d925a6d819a21a5aa6cc60a21a57a6545ea6535ea6ac5ca65352a65351a65350a68b5ca6534ea67b5ca65342a66a5ca6515ea6515da65051a21a56a63d60a6395ca21a53a21a4fa6035aa60356a60136a60135a60039a21a4ea5dc5ea5dc52a5d946a5d945a21a4da5bc6ca5ba68a5ba58a2195fa54b5da54b55a54a49a5495aa54959a54951a5494aa57250a54946a55a54a55a44a5493ea54849a2195ea51560a5126ca51154a51c50a51a5ca5113ca2195ba4c45ea4c459a4c452a4c451a4c145a4c13ea4d244a4c12da4c019a2195aa49c6ca4ac5ca49c5ca49a58a21957a42c5ea42b5ea47b5ca42b4ea46c5ca42b4da45950a42b45a42b42a42a51a42949a42941a42851a21956a3f560a4115ca3f264a3f154a3fc50a3f13ca21953a3e144a37c59a37c51a37a5aa3bb50a3b95ca37a56a37a4ea3795da37945a3793ea3792da3803ca37819a21952a21946a2193fa32b4aa32b46a32a5ea32a5aa32a56a32a52a32829a2193ea3124ca3113ca2193ba21937a2f93ca2ea44a2e93ca21933a2192ea2181fa2b92ca2b84ca2b844a2181ba2445ea2a244a24452a2424da2405ea24056a2403ea2403da2523da25235a2512aa25126a2403ca24035a21819a21817a2281ca22124a2181300093b96245fa1db46a1db45a1da49a1d946a1d945a1d84996245ea1c56ca1c35c96245ba1aa39a1a83996245aa1935ca1913e962459a10b4ba10b47a10a3fa10a3ba10a37a10a33a1093fa10937a13b54a13934a1083fa1083ba10837a1103ca11034a10833962458962457a0b45ea0b35ea0b35da0b35ca0b251a0b15ea0b15da0b15ca0b051962456a0a35ca09564a0935c962453a0635da06239a06136a0683ca06039962452a03b5ea03b5da03b5ca039369624519f234b9f2347a019349f223f9f223b9f22379fe2549fe1249fe0289fe0249f22339f21479fb2389fb2349fb0389fb0349f213f9f21379f93419f90319f21369f6b549f6a389f6a349f69349f203f9f503c9f50349f203b9f3c589f394c9f20379f28249f20339624509ee4689ee4609ee4589efc509ee1589eeb509ee15496235f9ec5689ec5609ec35c96235b9e7c609e7c589e7c509e9b409e796c9e84589e84509e79609623579de5689de5609de35c9e4c589e4c509de2389e34589e34509de2349e1c589e1c509de1389e04589e04509de0389dec589dec509de0349623539d8c689d8c609d8c589d8c549db4509d89589d93509d9b409d92409d895496225f9d65689d65609d625c9d625496225b9d3c6c9d3c609d3c589d3c509622579cd5689cd5609cd25c9cd2549d0c509cd24c9cfb509cd2449cec509cd1289cdc509cd1249622539cbd689cbd6096224f9c8d689c8d609c8b5c9c8a6c9c8a6496224b9c25689c25609c6b5c9c24689c5b5c9c24609c43589c43509c205c9c2c589c2c509c20509622479bf5689bf5609bfa4c9bf84c9bf3549622439bba5e9bba5a9bba569bc8289bba529bb8299622419b9d689b9d609b9b5c96223f9b5d689b5d609b5b509b74509b59289b64509b592496223b9b1c689b1c609b1a409b33509b195c9b24509b19509622379afd689afd609afa5c9622339abc689abc609abc589ad4509abb589ac3409abb5496215f9a9d689a9d609a995c96215b99ec5e99ec5999ec5299ec5199ec509a635c99eb599a535c99eb5199e9569a3c5899e94e99e94d9a13499a12499a124199e94c9a045099e93e99f45099e81996215a99946c99946499946099945899945099b35099936c999c58999c5099936096215799814c986c5e986b52986b51996249986b50986b4e99445099424c986b4999325c986b42992450986b41990a4e990a4d986b4098f25098f240986a5e98e340986a5298d450986a5198834e98834998834298834198834098823e98823d988b40988029986a50987450986851962156983d68983d6098395c98445098392c96215398256898256096213f97bc5e97bc5997bc5297bc5197f23597bc5097e45097ba5a97d34097ba5697c45097b82996213e97a56897a56096213b973c5e973c59973c52973c51977246973c50976450973a5a973a56973a4e97445097381996213997256897256096204f96bd6896bd6096b95c96b86c96b86496dc5896dc5096d84c96b83c96c45896c45096b83496204b968568968560969b5c968468968b5c968460962047965d68965d6096604c96595496204396285e96285696325c96325496283e962041000937961154895c5f96013495da4e95da4595da4295d94695d945895c5e95bc5c95c13c95ba44895c5b95a26c95a16c895c57956d64956b48956b44956a44956848956844895c5394d45d94d34a94d34694d24a953a3494d24695294c94d245950a38950a3495093894d14694eb4494ea4494e94494d04a94d83494d046895c5294b95894b954895b5f94835c948354948238948234948138948134895b5b94446c94446094426c94426094416c944818944160895b57942938942934895b53941a44895b4f940934895b4b93f95c895b4793ea34895b4393d954895a5f936b5e936b5293b934936b4e936b45936b4293694693694593724e93724293723e937232936944895a5e934d60934a54934a3c895a5b93346c93316c895a57931560931364931254895a5392645e92fc5c92645992645292645192a34a92a34692ca3492a14692bb4492a04a92a83492a04692645092625d92624d92814c926246926245926c50926126895a5292456892456092415c895a4792314491745e91745991745291745192034992013691745091f35091735e91c45091db4091c23491cb4091c03891735291b45091723d91a350917235918c58918c5091714e91714d91714c895a4691614490d45e90d45990d45290d451913234913038912a4e90d45091135091114490d25e91045090d25290ec5890ec5090d14e90d14d90d14c895a4590bc6090ba6089595f904b59909a34909834904b51904b49904a5d904a55904a4990495990495190494990503c90484989595e90226c90215c90213c90212c89595b8fa45e8fa4528fa25e8ffc508fa2528fe4508fe14c8fa2468fa1568fa14e8fa14d8fa13e8fa12e8fa12d8fa01989595a8f5c6c8f5c608f5c508f5a6c8f74508f5a608f64508f5a508959578e245e8e23528e23518f31368e23508e234e8e23498f135c8e23428efa348ef8348e23418e22518e224d8e22458ed3508e21528e21518ea34e8ea3498ea3428ea3418e21508e92508e214e8e84508e21498e6b508e695c8e21428e5c508e21418e33508e33408e3b408e32508e21368e20518959568e115c8dba648db95c8db94c8df1548db9448de1548db93c8db92c8db8188dc1548db8148959538ce15e8ce15d8ce14e8ce14d8ce13e8ce13d8ce13c8d695c8d694c8ce1358ce12e8d493c8d49348ce12d8ce12c8d194c8d193c8d19348d192c8ce01a8ce0198ce0188ce85c8ce83c8ce82c8ce01689595289594f8c835e8c835a8c83568c83528c815e8ca1348c81528c81418c8c508c813689594e8c3c5e8c3c528c635c8c3a5e8c54508c3a528c44508c3a4689594d89593f8be35a8be3568be34e8be3428be25e8be25a8be2568be2528be02989593e8bca4c8bc93c89593b8959378bb13c8b7a448b796c8b99348b79648b793c8b78188b78148959338b6c508b625489592f8ae45e8b4a448ae4528b3c508ae25a8ae2568b21448ae24d8ae15e8ae15a8ae1568ae1528af4508ae1458ae12d89592e8a4c5e8a4c528ac35c8a4a5e8ab4508a4a528aa4508a4a468a94508a4a458a495a8a6b508a695c8a694c8a49568a59348a494e8a494d89592d89581f8a312c89581b89ac5e89ac5289aa5e8a0c5089aa5289aa4d89aa4a89ec5089aa4689dc5089aa4589a85e89a85689b25c89b25489a83e89581989581789901c89612489606c89781489606489604c89604489581300093389425889425483a45f892a48892a4483a45b89026c89026089016c89016083a45788cb4888ca4888ca4488c94888c94488c84883a45388b92883a35b88a92883a35388992883a34b88892883a34383a25f88335988613488603888335188334988334588325988325188304983a25e88036c881a5c88025c88025488012483a25b87aa4e87aa4d87aa4c87aa4687aa4587aa4487aa3d87b94c87a92687a82983a25a83a25787924c873c5e873b5d873b51873b49875a38875934875838873b41873a49873a4187385183a256872a5c871b6487192483a25386d25d86d24e86d24686d23d86e15c86e13c86d12686d02983a25283a24f86645e86a93486a83886645286635e86635a86635686803886635286624986624186603983a24e86335c864a4c86326c86326486312483a24b85ca5e85ca5d85ca5c85ca5a85ca5685ca5585ca5485ca5285ca3d85d95c85c92685c82983a24a83a247854c5e854c5a854c56854c52854b5e857a38857934857838854b52856a5c854b4e854a39854a3185484183a246853a4c852b5485292483a24384d25e84d25a84d25685002884d25284d24d84d23d84e14c84d12684d02983a24284b35884b26c84b26483a15f83a15b846c6c846c60846b60848350846a5c847340846a5483a15783a15384434884425c84425483a14f83a14b83fd6883fd6083fb5084145083fa4c84035083fa4483a14783a14383a02b83b05e83cb5c83cb5083b05683b04e83b04683a02983a02300092f83915481ac5f83814481ac5b83626c83626083616c81ac5783334883324883324483314483304881ac5381aa5f83194c81aa5b83046c83046081aa5782f45082e36482e14c81aa5381aa4f82c94c81aa4b82b56882b56081aa4782a45082935482914c81aa4382813681aa3d825b49825b4582595982595181a95e82335d82335182314982314181a95681f35e81f35a81f35682083881f35281f14981f14181a94e81bc5e81bc5a81bc5681bc5281b93981b93181a94681a92e00092b819b587d445f818b487d445b816b6081696c8169607d445781334881324881314881314481383c8130487d445380fc5981194480fc5181083880fa4e80fa467d435a80d45980d45180d24e80d2467d435280845e80b94480845280a84880825e80992480825a8082568082527d434a803c5e803c52803a5e803a5a803a56804124804028803a527d43428013688013608013588012587d415f80014c7d415b7fbc6c7fbc607fbb607fdc507fbb587fcc507fbb507fba607d41577fac507f9a647f994c7d41537f73587f73507f73487f72487d414f7f614c7d414b7f1d687f1d607f1b507f3c507f1b487f2c507f1b407f1a507d41477f0c507efa547ef94c7d41437e134f7e134b7ed05c7ed0507e13477eaa347ea9387ea8387ea8347e13437e99487e104f7e104b7e735c7e73507e71507e10477e63407e59547e10437e49387e103f7e103b7e24587e24507e21407e10377e10337d403c7d4b4f7d4b4b7de95c7de9507d4b477dc2387dc1387dc1347dc0387d4b437d494f7d494b7d9b5c7d9b507d49477d49437d493f7d493b7d6c587d6c507d49377d5b407d52447d49337d40300009277d29587d2954752c5f7d11487d1144752c5b7ce26c7ce2607ce16c7ce8187ce160752c577cab487caa487caa447ca9487ca9447ca848752c537c9a34752b5b7c8a34752b537c7a34752b4b7c6a34752b437c5954752a5f752a5b7c346c7c34607c316c752a57752a537c1944752a4f752a4b7bf5687bf5607bf15c752a47752a437baa5a7baa567ba93d7ba93c7bb14a7bb1467ba83c752a3575295f7b435d7b89507b43557b43497b43457b42597b42517b42497b41597b41517b404975295e7b1a6c7b194c7b193c7b192c75295b7ad1567ad14e7ad1467ad13e7ad13d7ad12e7ad12d7ad01975295a7529577a4c5e7a4b5d7aa8387a4b517a4b4d7a91507a4b457a4a517a79287a4a497a4a417a613c7a49497a49417a48517529567a395c79f26479f15c7a215479f15479f14c79f13c79f12c79f95479f01875295379115e79115d79114e79114d79114c79114679b15c79114579114479113e79914479113d79112e79794479112d79495c79494c79494479493c79492c79101a79101979302d79101879184c79184479101675295275294f788c5a78f150788c56788b5e788b5a788b5678c23878c038788b52788a49788a41788a3978894978894178883975294e78625c78614c78613c78612c75294b77f95e78492c77f95a77f95678301877f95277f94677f93e77f93d77f92e77f92d77f81975294a75294777645e77645a77645677c83877645277635a77ab5077a95077635677634e77624177892877623977623177613977613177604175294677514c770a5477096c77394477096477094c77093c77092c77114477081875294375e95e75e95d75e95c76d95476d81875e95a75e95675e95575e95476915c76914c76913c76912c76901875e95275e94e76795475e94d75e93e76615475e93d75e92e76495475e92d76215c76215476214c76212c75e81a75e81975e81875f05c75f05475f03c75e81675294275293f75725e75c24c75c24475725a75725675725275724e75925c75925475724a75724675724275713175293e75293d75281b75385e75385675384e75384675281975281300092375184872eb5f72eb5b74f96c74f96072eb5774d23874d13874d13474d03872eb5374a45e74b93474a45274a13974a13572eb4974734e74893474734274715d74715172eb4574604872e95f72e95b74436c74436072e95774335074226474201872e95373fa5e73fa5273f94e73f94672e94973d35d73d35173d14e73d14272e94573ac5873ac5473ab5873ab5472e93f73825873825473815873815472e93b731c68731c60731c58731c54735450731b58734340731b5473345073195873234073195472e93772f16c72f16472f15872f15472e93300084f6a745f6a745b72c26c72c2606a745772a34872a24872a2446a74536a735b6a7353726b6c726b647268387268346a734b723b6c723b647239387238387238346a73436a725f6a725b72146c7214606a72576a725371e14871f03c71e04871e0446a724f71d03c71c02871c0246a724b71956871956071905c71983c7190506a724771692871783c7168287168246a724371436c7143647140387140346a723f71126c7112647111287110287110246a723370fb4570f8456a715e70e24870e2446a704f704c5a70c950704c56704a3970494970494170493a704939704938704936704935706b49706b41706a3e70493470513870513470483a6a704e70115c70104c70284c70103c70103470102c6a704b6a70476fc35a6ff1506fc3566fc2416fc14d6fc1416fc1396fc1316a70466fb04c6f99546f984c6f982c6a70436a703f6f135a6f7a546f134a6f13426f124e6f124a6f12466f41286f41246f12426f113d6f29546f11316f11296f11256a703e6eb3556ef8446eb15e6ee1386ee1346eb04e6ec82c6ec8246eb04a6eb0466eb0426a703d6d534f6d534b6e815c6e81506e80506d53476e69386e69346d53436d523f6e525c6d523b6d52376e225c6e21286e21246e20286d52336d514f6d514b6dfb5c6dfb506d51476d51436de0386d513f6d513b6dc4586dc4506d51376d51336daa5c6d512f6d512b6d90306d51276d695c6d694c6d69446d68186d51236d502b6d50236a703c6d39386d39346cf84e6d183c6d182c6d18246cf84a6cf8466d003c6cf8426a70356c4b4f6c4b4b6cd15c6cd1506c4b476cb9386cb9346c4b436c494f6c494b6c935c6c93506c49476c49436c493f6c493b6c64586c64506c49376c50186c49336a70346c382c6a70336c204c6c20446a702f6bb25a6c0b506bb2566bb24e6bb2426bb14e6bb14a6bb1466bb1426bb13e6bb94c6bb9446bb1326a702e6b414c6b41446b413c6b783c6b78346b782c6b405c6b603c6b60346b40546b404c6b493c6b402c6a702b6b284c6b28446a70276aca4e6aca4a6aca466aca426aca3e6aca326ac95a6ae3506ac9566ac94e6ac9426a70266ab8346a814c6aa83c6a81446a982c6a81346a804c6a802c6a70236a701e00084b6a59496a594564735d6a383c6a382c6a38246a0b4b6a2b546a093f6a093b6a09376a093364735c69e23a69e23869e13969e13564735169d03c69834b69823a69ba3869813f69813b69a45869813769895469893c69813364735069723869646c69636064734f693c6c693c6069435069383864734b68d35c68d350690c58690a4c690a4068d16c68eb5c68eb5068e95c68d16068db5c68d060647347687c6c687b6c68b35c687a3868a35c68793868935c68793468835c68783864734368634968634564715d68403c68403468402c67cb4b67ca4f67ca4b68235c67ca4768024c68012868002867ca4367f35467ca3f67ca3b67ca3767d12867ca3364715c67b14e67b14664715167234f67234b67915c67234767723867713867703867234367603c67214b67213f67213b67445867213767295467293c67213364715066fc6c66fb6c66fb6066f96064714f66c46c66c46066c26c66c26066c95066c01864714b66b35c663b6c66a35c663b6066935c663b5c66835c663b50666a5c666a5066395c66535c66535066395066415c66386064714765fc6c65fc6065fa6c660b50660b4065fa5465f96c64714365a46c65a46065a36c65d23865a36065a16c65a16065ab5065a95c65a03864713f656c6c656c60656a6c656a6065696c65696064713b64f46c64f46064f45864f450653b5064f36c65245865245064f36065135064f16c64fc5864fc5064f160647137647c6c647c60647a6c647a6064796c64b93c64796064a35064a15064795c6479546483506481506478186471330008475f945f6458445f945b643a6c643a6064386c5f9457641b48641a48641a445f94535f935b5f935363d36c63d36463e02c63e02463d03863d0345f934b63ab6c63ab6463a83863a8345f93435f925f6390245f925b63746c63746063706c5f92575f92536350486350445f924f63403c6330286330245f924b630d68630d6063085c6308505f924762f02862f0245f924362cb6c62cb6462c83862c8345f923f62a26c62a26462a02862a0245f923362885d62885c5f91565f904f62545e6254526252396251396251355f904e62395c62382c5f904b5f904761fb5e61fb5261fa4161f94d61f94161f8565f904661e84c61b95461b84c61b83c61b83461c04461b82c5f90435f903f61535261534a61524e61812861812461524a6152466152426151316151296151255f903e61402c5f90335f902f60ca5e60ca5260ca4a61145060ca4660ca3e60ca3260c94e60c94a60c94660c94260c93e60c9325f902e60a13c60b02c60a04c60a02c5f902b5f902760024e60024a60024660024260624c60624460023e60023260015e60015260014a602450602b4060213060014660125c60013e6001325f90265ff02c5fe1345fe02c5f90235fd14c5f901f5fb83d5fb81d5f901e5f993d5f99355f98465f901d0008435c0c5f5f78385c0c5b5f616c5f61605c0c575f2a385f49345f29385f3a385f29345f28385c0c535f03595f03515f01495f01455c0b5e5edb495edb415ed95d5ed9515c0b565ecb545c095f5eb9445c095b5e9c6c5e9c605e9b6c5c09575e89445c09535e78385c094f5c094b5e5d685e5d605c09475e48185c09435de25e5de25a5e2b505de2565de2525de24e5de2425de15e5de15a5df1405de1565de1525c09395d234f5d234b5d23475daa385da9345da8385d23435d214f5d214b5d835c5d83505d21475d73405d6a545d21435d54585d54505d21375d285c5d28545d283c5d281c5d21335c09385cb45e5cb45a5cb4565cb4525cb15e5cb15a5cd3405cdb405cd2505cb1565cb1525cb13e5cb1325c09355c134f5c134b5c8a5c5c8a505c13475c7b405c74545c13435c124f5c124b5c12475c3a4c5c39285c38285c12435c123f5c182c5c181c5c123b5c093400083f51a45f5bda455bd94a5bd9465bd84651a45e51a45b5bba6c5bba6051a4575b9b485b9a485b9a4451a4535aec5d5aeb4a5aeb465b73445aea4a5b5a385b5a345aea465aea455b403e5aea445b2b445b2a445ae94a5b0a385b09385b09345ae9465af8385ae8465ae84551a4525ac35c5ac3545ac0385ac03451a35b5a835c5a83545a81385a902c5a90245a80385a803451a35351a34b51a3435a51585a50585a505451a25f5a43545a1d605a1a5c5a1a545a18285a182451a25b59f46c59f46059f06c59f06051a25759b56059b25c59b25459b12859c03c59b02859b02451a25351a24f59745e59745259725e59725259704659704551a24d51a24b59556859556051a24758a45e58a45958a45258a45159204c590a4659094a59094658a45058f45058f24c58a25a58d34058da3058d05c58a25658c45058a24e58a14e58ac5058a14251a245589450588b5451a24358635c58635458603858603451a23f58225c58225458212858305c58305458202858202451a23358124458005c58004c51a15b57845e57ea4457845257824d57d45057824557804e57ba4457804d57804557803d57803557883c57883457801551a15a571b51576a3a571b50575b5c571b4e57435c574134571b4257193d572b5057193557185d51a15657085c51a15356f35656f03551a14e56d46c56d16856d15851a05f563b5d56b950563b55563a5956a244563a51563a4956395956801856395156394956394556385a56583c56385956385156384a56384651a05e55f16c55f05456185c55f04c56085c55f03c55f03455f02c51a05b553c5e553c5255384555383e55383d55383c55383555382e55904455903c55903455382d557b4e557b4255382c55382655583c55583455382555382455413c55381d51a05a55245c55215851a05755083c55082c547c5e547b5e54f35c547b4e547b4d54d950547b45547b42547a51547a49547a4154795d54795154794954794154883c54784954784151a05654685c54516454505454502c51a05354015a54385c54015654005d54004554003e54002e54002654001d51a05251a03f53e828538b52538b4a538a5e538a5a538a5653b12853b124538a5253a01853893153892953892551a03e53782c51a033536c5053635451a02f529c5e529c52529a5e533450533018529a52529a4a531c50529a46530c50529a45529a3e52f144529a3252995e52995a52995652c93c52995252994d52993e52a15c52a15452993251a02e52593c52802c52586c52586452682c52584c52582c51a02b524c5052425451a02751d25e51d25a51d25651d25251d23e51d23251d15e51d15251d14a51ec5051d14651d13e51d13251a02651c02c51b13451b02c51a02351a01e00083b5189395189354f045a51634e5163425161395161354f0452513c68513c60513c585138584f035f512b5c4f035b50e46050e45850e45050e16c50f45850f45050e16050e0604f035750b35c50b23850b13850b13450b0384f0353509c585098584f015f507d68507d6050795c4f015b505c60505b6c505b604f015750356850356050315c5030184f01534ff35e4ff35a4ff356500a384ff3524ff15e4ff1524f014d4fba5e4fba524fb95e4fb95a4fb9564fb9524f01414fab5c4f013f4f8a5c4f8a504f88184f013b4f4d684f4d604f6c504f494c4f5c504f49404f48504f01374f395c4f01334f0c524f084d4f083e4f104c4f082d4f005a0008374ee94c4ee9404ee0543fa45f4eb2454ec9404eb0464eba4c4eb0453fa45e4ea45c3fa45b4e826c4e82604e806c3fa4574e63484e62484e62443fa4534db45d4db34a4db3464e3b444db24a4e22384e22344db2464db2454e003e4e00324db2444deb444dea444db14a4db1464dba384db9384db9344db8384db0463fa4524d8b5c4d8b544d88384d88343fa35b4d635c4d63544d60384d60343fa3533fa34b3fa3434d403c4d30584d30543fa25f4d23544cf5604cf25c4cf2544d003c4cf0284cf0243fa25b4cc46c4cc4604cc06c4cc83c4cc0603fa2574c8d604c8a5c4c8a544c983c4c88284c88243fa2533fa24f4c4c5e4c4c524c4a5e4c4a524c494a4c49463fa24d4c38243fa24b4c1d684c1d604c185c3fa2474b7c5e4b7c594b7c524b7c514bea464b7c504bd4504bd24c4b7a5a4bab504bab404bb3404ba8504b7a564b9c504b7a4e4b8c504b784e4b784d3fa2454b6c504b5b544b5a5c3fa2434b335c4b33544b30384b30343fa23f4b0a5c4b0a544b08284b08243fa2334ae9544af0344ae94c3fa15b4ad9543fa1534ac04d4ac04c3fa1464ab2444aac603fa05f4a43594a91344a43514a42494a415d4a73504a41554a41494a41454a40594a40514a40493fa05e4a096c4a2a444a085c4a084c4a082c4a081c3fa05b498c5e498c5249e84c49894649885649884e49884d49883e49883d49883c49883549882e49882649881e49881d3fa05a49546c49724449545049526c495c504952603fa05748545e48535d48535548535248534e48534949135c48534249013448534148525148ea5048515e48515d48515c48cb50485152485151489b4e489b49489b42489b4148515048895048514d487b504851454850514850494850414850363fa05648405c47f96447f85c47f84c47f83c48185447f83448085447f82c47f81c3fa05347205e47205d47204e47204d47203e47203d47203c47203547202e47983c47983447202d47202c47202647685c47683c47683447202547202447201e47303c47303447302c47302447201d47201c3fa0523fa03f46ab5a46ab5246ab4246aa5e46e12846e12446aa5a46aa5646aa5246a93d46a93146a92946a9253fa03e46145e468b44468a4446145246134d46124d466c5046124546584c46114646105e46105a46315c46315046105646182c4618244610523fa03d44ab4f44ab4b45e95c45e95044ab4745c23445c13845c13445c03844ab4344aa4f459a4445992845992444aa4b44aa4745824444aa4344a94f44a94b455b5c455b5044a94744a94344a93f44a93b452c58452c5044a93744a93345025c45025445024444a92f44a92b44e83044a92744d94444a92344c83444a84b44a84344a82b44a8233fa03c440c5e449244440c52440a4d447c50440a4544085e44603c44085a44513444334044315c443b4044315044085644103c44102c4410244408523fa03543334f43334b43e15c43e15043334743ba3843b93843b93443b83843334343314f43314b43935c43935043314743794c43794443314343313f43313b435458435450433137434340433a444331333fa03443184c43182c3fa03342fb5c42f84c42f8443fa02f42645e42e24442645242d45042625a42c35042625642624e42624d42624242615e42615a426156426152427c5042614542613e4261323fa02e425450420b5442094c42094442093c42084c42234042124442103c42082c3fa02b41fc5041db5441da5c41d84c41d8443fa027416a5e416a5a416a56416a5241a25c41a254416a3e416a3241695a41835041695641694e4169423fa02641545041504c407b5441403440794c41334041224441203c40794441102c40793440f83c40f83440786c40eb4040ba4440b83c40d23040c93440b83440b82440786440784c40a34040824440923040893440803440782c3fa02340684c3fa01f40045e40524440045240024d403c5040024540015a40005e40005a40005640005240001d3fa01e3fac5e3fea443fac523faa4d3fd4503faa453fa85a3fa8563fa83d3fa8353fa01d0008333f9254328c5f3f80283f73483f7244328c5b3f33603f326c3f51543f316c3f41243f31603f3060328c573ef3483ef2443f11243ef1483f013c3ef1443ef048328c533eb2463eb2353eb1293eb02a3eb8253eb81e3eb028328b523e625e3e98283e62523e62353e61293e602a3e68253e681e3e6028328b4a3ddb5d3ddb593e395c3e39503ddb553e21383e21343ddb513ddb493e015c3e01503ddb453dd9493de34c3de3403dd945328a5e3d4b4f3d4b4b3db15c3db1503d4b473d8a383d89383d89343d88383d4b433d7a483d494f3d494b3d5b5c3d5b503d49473d4943328a5c3ca35d3d29383d29343ca3513ca34d3d12383ca3493cf95c3cf9503ca3453cda383cd9383cd9343ca3413ca2523ca2423cba4c3ca23a3ca15d3ca151328a563bcb4f3c8a383bcb4b3c62503c615c3c61503c60503bcb473c3a383c39383c39343c38383bcb433c2a363bca423c124e3c12423bca3a3bc94f3bf93c3bc94b3bdb5c3bdb503bda503bc9473bc943328a543b145e3b145a3ba15c3ba1503b14563b89383b89343b14523b135e3b135a3b615c3b61503b13563b49383b49343b13523b124a3b123a3b11393b1b583b1b503b1135328a4e3a6b4f3afa383a6b4b3ae15c3ae1503a6b473aba383ab9383ab9343ab8383a6b433a6a3a3aa2383a693f3a693b3a84583a84503a69373a713c3a6933328a4c39cc5e39cc5a3a415c3a415039cc563a29383a293439cc5239cb5e39cb5a3a015c3a015039cb5639e23839e13839e13439cb5239c94d39c941328a46392b4f392b4b39925039915c399150399050392b47396a38396938396934396838392b4339293f39293b393c58393c50393a40392937392933328a4438d35838d26c38d26438d25438d24c38f24838d24438da5c38da4438d05832895f388b6c388b64388b5c388b54389b5438982838894c38893432895b387a4437e46c386a4437e46037e36037e26c38435c38435037e25c382b4c382b4037e25438135c38135037e24c37fb5c37fb5037e24437ea5437e06032895737b36c37b36437b35c37b35437b134328953375b48375a6c379238375a64375a5c375a54375a4437625437624c37584832894f372b6c372b64372b5c372b5437293432894b371a44368568370a4436856036835036f45836826c36e45036826436cb5836cb5036825c36b45836b45036824c369b58369b50368244368a44368050328947363b6c363b64363b5c363b54364b5436482836394c36393432894335f15e36194436181835f15236081835f14a35f14635f01a328931352a5e352a5a35cb5c35cb50352a56352a52352a4e352a4a359c58359c50352a46352a4235295e35295a356b5c356b5035295635295235294e35294a353c58353c5035294635294232892934634f34634b35015c35015034634734da3834d93834d93434d83834634334614f34c13c34614b34ab5c34ab5034614734614334613f34613b347c58347c5034613734693c346133328928338b5e338b5a343b5c343b50338b56338b52338b4e338b4a340c58340c50338b46338b4233f14833895e33895a33d35c33d35033895633895233894e33894a33a45833a45033894633894233892132892532934f32934b33625c336250329347333a38333a3433393833383832934333214833204832924f32924b32f35c32f35032f15032f05032924732924332d13832d03832923f32923b32a45832a45032a14032a04032923732923332892400082f3278542ebc5f3268442ebc5b324a6c324a6032486c2ebc57321b48321a48321a443219483218442ebc533208542eba5f31f8242eba5b31dc6c31dc6031d86c2eba5731ba4c31b92831b8242eba5331a8442eba4f3198242eba4b317d68317d6031785c2eba4731693c3159283158242eba4330f35931413430f35130f34931215c31215030f34530f15d310b5030f15530f14930f1452eb85e30935d30935130934930c13430c03830934130915d30915130914d309b503091452eb856304b5e304b5a304b56306138306134304b523049393049352eb84e2ff45e2ff45a30215c3021502ff4563009383009342ff4522ff14d2ff1412eb8462f525a2fdb502f52562f524e2f52422f515e2f515a2f51562f994c2f99442f51522f514e2f514a2f64582f64502f6b402f61302f51462f51422eb82e2ec25e2ec25a2f2b5c2f2b502ec2562ec2522ec24e2ec24a2efc582efc502ec2462ec2422ec15a2edb502ec1562ec14e2ec1422eb82600082b2eab5829fc5f2e93482e924829fc5b2e6b602e6a602e696c2e696029fc572e3b482e3a482e39482e39442e384829fc532e21382e21342e024e2e02462e01292e012529fb5a2dda4e2dda462dd9292dd92529fb522d7c5e2dc1442d7c522d7a5e2da1282da1242d7a5a2d7a562d7a522d79292d792529fb4a2d045e2d61442d04522d025e2d025a2d395c2d39502d02562d1a3c2d19282d19242d02522d01292d012529fb422cdb5a2cda462cda3d2cd92929fa522c9b5a2c9b422cba482c9a5e2c9a522c9a3d2c992929fa4a2c83582c825829f95f2c694c2c693c29f95b2c446c2c44602c43602c426029f9572c214c2c282c2c201829f9532bfb582bfb502bfb482bfa4829f94f2be94c29f94b2ba5682ba5602ba3502bc4502ba3482bb4502ba3402ba25029f9472b814c2b813c2b801829f9432af25e2b624c2b62442af25a2af2562af2522af24e2b325c2b32542af24a2af2462af2422af15e2af1522af14a2afc502af14629f93d2a525e2a52522a524a2acc502a52462a515e2a515a2a935c2a93502a9b402a91402a51562a51522a514e2a514a2a51462a595c2a59542a514229f9312a023d2a015e2a21442a213c2a20182a01522a014a2a01462a013d29f92100082729e83c29e058274c5f29d048274c5b29aa6c29aa6029a96029a860274c57297b48297a48297a44297948297848274c53296158296058274a5f295028274a5b292c6c292c60292960292860274a5729124c291028274a5328f94828f848274a4f28e828274a4b28c56828c56028c15028c050274a4728b028274a4328704e28704628703d28703c28702e28702628701d27485a28304e28304628303d28302e28302628383c28301d27485227c85e28083c28082c28082427c85a27c85627c85227c83d27c82e27c82627d03c27c81d27484a27505e27b03c27505a27505627803c27802c27802427801c27505227503d27503c27502e27502627501d27484200082327395423645f27294423645b270a6c270a6027096c23645726db4826da4826da4426d94426d84823645323625f26c01823625b26ac6c26ac60236257269c5026836426883c26801823625323624f26683c26601823624b264d68264d6023624726381823624326134926134526115926115123615e25eb5d25eb5125e94925e941236156257c5e257c5a25c950257c5625ba38257c52257b5e257b5a257b56259238257b5225794925794123614e24a34f24a34b25515c25515024a347252a3825293825293425283824a34324a14f24a14b250b5c24a14724fa5424a14324a13f24a13b24d45824d45024a13724a85c24a85424a83c24a81c24a13323614c242c5e242c5a242c56247a38242c52242b5e242b5a245950242b56244238244138242b52242939242931236146236b4f236b4b24015c240150236b4723da3823d93823d93423d838236b4323694f23694b23bb5023694723a81823694323693f23901c23693b237c58237c5023693723693323614400081f23503c234058234054139c5f23124823124423203c231048231044139c5b22e26c22e26022e06c22e83c22e060139c5722d034229b48229a48229a4422994822a83c229848229844139c53227238227234227038227034139b5b224238224234224138224038224034139b53221a38221a34221838221834139b4b21ea3821ea3421e93821e83821e834139b43139a5f21bb4521b94a21b94621b846139a5e139a5b219c6c219c60139a57139a53215c59215c51215a5d215a46215826215825139a52139a4f139a4b21145e21145221125e211252211026211025139a4a20fd6820fd60139a4720745e20745920745220745120c03a20c03620745020b45020734e20a45820714e209450207142207c58207c5020704e139a46206450205b54139a43139a3f139a3320383420284c20283c13995b20183c139953200c501ffb541ff83c13994b1fec501fcb541fd8341fc84c1fc83c1399431faa5a1faa561fa81513992e1f9a6c13985f1f3b591f81341f3b511f3b491f3b451f3a491f395d1f53501f39551f38591f385113985e1ef96c1f205c1ef85c1ef8541ef84c1ef8341ef82c13985b1e025e1e02521ed8241e024a1ecc501e02461eb9441e004e1e004d1e814e1e81421e813a1e8b401e81361e004c1e00461e00451e00441e003e1e484c1e48441e003d1e003c1e284c1e28441e00351e184c1e00251e093c1e001d13985a1df25c1398571de04c1d245e1d235d1dca381d23511d23491da9341da8381d23411d22511d215e1d8b5c1d214e1d214d1d73501d21451d21421d53401d515c1d213a1d3b501d3b401d21361d20491d20411398561d105c1cf1641cf04c1cf0341cf02c1398531c885d1c884e1c88461c883e1c883d1c883c1c88351ca05c1ca03c1c88251c903c1c881d1398521c7c501c725413984f1bbc5e1bbc521bbb5e1bbb5a1bbb561c3a381bbb521bba391c22441bb95e1c0c501c09341bb9521bb94d1bf4501bb9461be4501bb9451bb93a1bb9361bb8491bb84113984e1b795c1ba04c1b786c1b78641b784c1b78341b782c13984b1ab85e1ab85d1ab85c1b503c1ab85a1ab8561ab8551ab8541b283c1ab8521ab83e1b085c1b08541ab83d1ab83c1ae85c1ae8541ab8351ad05c1ad03c1ab8251ac13c1ab81d13984a1aac501aa2441398471a145e1a145a1a14561a7a381a14521a135e1a59341a58381a13521a485c1a134e1a12411a113d1a2c501a11351a10391a10311398461a004c19e15419e04c19e03419e02c13984319325e19c82419325219b82419324a19ac5019324619305e19903c19305a19305619783c19305219304d19303e19303d19303c19303519302519383c19301d13984213983f187b5a190924190828187b5218f924187b4a18e828187b42187a5e187a5a187a5618ba4c18ba44187a52187a4e187a4a187a46188a5c188a54187a4218793d13983e17c25e18602417c25218502417c24a18445017c24617c23618281417c12e17c05e18084c18084417c05a17c05617c05217c04e17d85c17d85417c04a17c04617c04213983d15c34f15c34b17995c17995015c347176a38176a3417693817693417683815c34315c24f17512815c24b15c24717224c17224417212817202815c24315c23f17092815c23b15c23716da5c16da5416d92816d82815c23316c84815c14f15c14b16a35c16a35016a05015c14715c14316883815c13f15c13b16645816645016604015c13715c13315c12715c12615c12316303415c04b16182c16182415c04316002c16002415c03b15f03415c03315c02b15c02315c94a15c94615c01e13983c15025e15025215024a159c5015024615005e15704c15704415703c15005a15005615583c150052154b4015414415004e15205c15205415203c15004a15004615083c150042139835143b4f143b4b14d95c14d950143b4714b23814b13814b13414b038143b4314394f14394b148b5c148b5014394714394314393f14393b145c58145c50143937144b4014424414393313983414282c13983313a85e14084c14084413a85a13a85613a85213a84e13d85c13d85413a84a13a84613a84213a83d13b03c13a81d13983213981e00081b138a5810bc5f137a4810bc5b135a6013596c13596010bc57132b48132a4813294813294413284810bc5312f45913124412f45113013412f14e12f14610ba5a12bc5912bc5112b94e12b94612b92e12b92210ba5212745e12a24412745212715e12892412715a12715612715210ba4a11f45e125a4411f45211f15e11f15a12315c12315011f15612093c12092c12092412081811f15211f12e11f12210ba4211ca6811ca6011ca5811c85810b95f11b93c10b95b11746c11746011726011945011725811845011725011706010b95711645011526411513c10b953112a58112a50112a4811284810b94f11193c10b94b10d56810d56010d25010f45010d24810e45010d24010d05010b94710c13c10b94300081710a83c10985810985400145f10724810724410704810704400145b104a6c104a6010486c1048600014571013481012481012441011481010481010440014530fea380fea340fe8380fe83400135b0fc2380fc2340fc0380fc0340013530f8a380f8a340f985c0f98540f88380f883400134b0f62380f62340f60380f60340013430f4b4c0f4b400f405400125f0f13450f2a400f10460f1b4c0f104500125e0f023c00125b0ee46c0ee4600ee06c0012570012530e7c590ec0440e7c510eb3400ea8540e7a5d0e7a460e913c0e792a0e79260e78260012520e684400124f00124b0e145e0e48440e14520e125e0e12520e293c0e112a0e11260e102600124a0df5680df5600df05c0012470d7c5e0d7c590d7c520d7c510dc12c0da93a0da9360da8360d7c500d9c500d7b4e0d8c500d784e0d784d0012460d6c500d5b540d5a3c00124300123f0012330d314c0d313400115b0d21340011530d14500d03540d013400114b0cf4500cdb540cd94c0cd9340011430cc1280cc0280c43520ca9280ca8280c434a0c415e0c91240c41520c81240c414a0c71340c6c500c41460c41310c41250c41240c402500113e0c125e0c12520c124a0c1c500c12460011320bf82d0bf82c0011260bea6000105f0b735d0bd1500b73550b73490b73450b72590b72510b72490b71590b71510b883c0b70590b70510b704900105e0b396c0b585c0b384c0b383c0b382c0b381c00105b0aa25e0aa2520aa24a0b0c500b084c0aa2460aa0560af1380aa04e0aa0460aa03e0aa03d0aa03c0aa0350aa02e0aa02d0aa01e0aa01d00105a0a746c0a74600a726c0a7c500a72500010570a603c081c5e081b5e081b5d081b5c081b520a3238081b5109f23a09f23609f13a09f1360a023409f03a09f036081b5009e350081b4d09d150081b45081a5109b928081a49081a4108195d09935c099350081955097b5c097b50081952096a5008194e09545009512c081949093b5009395c081942092c5008194108ab4e08ab4208ab4108ca3a08ca3608f12408c93608da3408d93408c83a08c83608ab4008a94e08a94d08a93608194008735008734c088a4c08715c087b4008714008193a084b50084b40085340084a5008193608185108283c08282c08184908184100105608085c07e16407e03c07f13c07e02c07e01c00105307805e07805d07804e07804607803e07802e07802d07983c07801e07882c07801d00105207725800104f06c35e06c35a06c35607423807403806c35206c239072a4406c15e07135807113406c15206c14a06c14906c14106c13a06e45006c13606c04906c04106c03900104e06b45006735406715c06703c06934006824406813c06702c06701c00104b05d45e065a4405d45205d24d06445005d24505d05e06203c06202c05d05a05d05605d05205d04605d03e05d02e05d02d05e03c05d01e05d01d00104a05c45005b25405b24800104705145e05145a058b5c05895c05145605793405145205134e05124105114d054c58054c5005114505113905314c05113105104105103905103100104604fc5004f84c04a35404e84c04a15404a06c04a06404a04c04a03c04bb4004b24404a02c04a01c00104302d45e02d45204804402d25e04745002d25202d24d02d24a044c5004484c02d24604345004304c02d24502d05e02d05d02d05c04005404003c02d05a03db5003d95003e34003d94002d05602d055038b4e038b4203894e03ab4003894203893a03934003893602d05403605c03603c03602c03601c02d05202d04e02d04d02d03e03305c03305402d03d02d03c03105c03105402d03502d02e02f85402d02d02d01e02d85402d83402d01d00104202c14000103f02435202434a02425e02924c02924402425a02425602425202424e02625c02625402424a02424602424202413100103e022a4c02282c00103301905e02103c01905a01905601e84c01e84401e81c01905201904e01904a01904601a85c01a85401a83c01a81c01904201903d01901d00103201814c00101f00ba5e00ba5200ba4a015c5000ba4600b85e01304c01304401303c00b85a00b85601183c00b85200b84e00f05c00f05400f03c00b84a00b84600d83c00b84200b83d00b83c00b81d00101e00a844001a5e001a52001a4a008c50001a4600193e00193d00683400394e00394200393a004b4000393600392600193c00193500213c00193200101d00081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 7603 bds_2 (dagTraceF m_2 s_2 8 f_2) (cur_2 0) s_2 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_0 : treeBlockF 0 32 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_1 : treeBlockF 32 64 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_2 : treeBlockF 64 96 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_3 : treeBlockF 96 128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_4 : treeBlockF 128 160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_5 : treeBlockF 160 192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_6 : treeBlockF 192 224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_7 : treeBlockF 224 256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_8 : treeBlockF 256 288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_9 : treeBlockF 288 320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_10 : treeBlockF 320 352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_11 : treeBlockF 352 384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_12 : treeBlockF 384 416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_13 : treeBlockF 416 448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_14 : treeBlockF 448 480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_15 : treeBlockF 480 512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_16 : treeBlockF 512 544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_17 : treeBlockF 544 576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_18 : treeBlockF 576 608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_19 : treeBlockF 608 640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_20 : treeBlockF 640 672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_21 : treeBlockF 672 704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_22 : treeBlockF 704 736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_23 : treeBlockF 736 768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_24 : treeBlockF 768 800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_25 : treeBlockF 800 832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_26 : treeBlockF 832 864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_27 : treeBlockF 864 896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_28 : treeBlockF 896 928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_29 : treeBlockF 928 960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_30 : treeBlockF 960 992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_163 : treeBlockF 5216 5248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_164 : treeBlockF 5248 5280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_165 : treeBlockF 5280 5312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_166 : treeBlockF 5312 5344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_167 : treeBlockF 5344 5376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_168 : treeBlockF 5376 5408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_169 : treeBlockF 5408 5440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_170 : treeBlockF 5440 5472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_171 : treeBlockF 5472 5504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_172 : treeBlockF 5504 5536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_173 : treeBlockF 5536 5568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_174 : treeBlockF 5568 5600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_175 : treeBlockF 5600 5632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_176 : treeBlockF 5632 5664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_177 : treeBlockF 5664 5696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_178 : treeBlockF 5696 5728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_179 : treeBlockF 5728 5760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_180 : treeBlockF 5760 5792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_181 : treeBlockF 5792 5824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_182 : treeBlockF 5824 5856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_183 : treeBlockF 5856 5888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_184 : treeBlockF 5888 5920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_185 : treeBlockF 5920 5952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_186 : treeBlockF 5952 5984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_187 : treeBlockF 5984 6016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_188 : treeBlockF 6016 6048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_189 : treeBlockF 6048 6080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_190 : treeBlockF 6080 6112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_191 : treeBlockF 6112 6144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_192 : treeBlockF 6144 6176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_193 : treeBlockF 6176 6208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_194 : treeBlockF 6208 6240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_195 : treeBlockF 6240 6272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_196 : treeBlockF 6272 6304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_197 : treeBlockF 6304 6336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_198 : treeBlockF 6336 6368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_199 : treeBlockF 6368 6400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_200 : treeBlockF 6400 6432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_201 : treeBlockF 6432 6464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_202 : treeBlockF 6464 6496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_203 : treeBlockF 6496 6528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_204 : treeBlockF 6528 6560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_205 : treeBlockF 6560 6592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_206 : treeBlockF 6592 6624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_207 : treeBlockF 6624 6656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_208 : treeBlockF 6656 6688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_209 : treeBlockF 6688 6720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_210 : treeBlockF 6720 6752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_211 : treeBlockF 6752 6784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_212 : treeBlockF 6784 6816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_213 : treeBlockF 6816 6848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_214 : treeBlockF 6848 6880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_215 : treeBlockF 6880 6912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_216 : treeBlockF 6912 6944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_217 : treeBlockF 6944 6976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_218 : treeBlockF 6976 7008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_219 : treeBlockF 7008 7040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_220 : treeBlockF 7040 7072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_221 : treeBlockF 7072 7104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_222 : treeBlockF 7104 7136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_223 : treeBlockF 7136 7168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_224 : treeBlockF 7168 7200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_225 : treeBlockF 7200 7232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_226 : treeBlockF 7232 7264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_227 : treeBlockF 7264 7296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_228 : treeBlockF 7296 7328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_229 : treeBlockF 7328 7360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_230 : treeBlockF 7360 7392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_231 : treeBlockF 7392 7424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_232 : treeBlockF 7424 7456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_233 : treeBlockF 7456 7488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_234 : treeBlockF 7488 7520 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_235 : treeBlockF 7520 7552 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_236 : treeBlockF 7552 7584 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_237 : treeBlockF 7584 7603 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
theorem nj_2_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_2_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_2_1 h1 h2)
theorem nj_2_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_1 (fun _ h1 h2 => treeBlockF_at nb_2_2 h1 h2)
theorem nj_2_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_2 (fun _ h1 h2 => treeBlockF_at nb_2_3 h1 h2)
theorem nj_2_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_3 (fun _ h1 h2 => treeBlockF_at nb_2_4 h1 h2)
theorem nj_2_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_4 (fun _ h1 h2 => treeBlockF_at nb_2_5 h1 h2)
theorem nj_2_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_5 (fun _ h1 h2 => treeBlockF_at nb_2_6 h1 h2)
theorem nj_2_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_6 (fun _ h1 h2 => treeBlockF_at nb_2_7 h1 h2)
theorem nj_2_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_7 (fun _ h1 h2 => treeBlockF_at nb_2_8 h1 h2)
theorem nj_2_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_8 (fun _ h1 h2 => treeBlockF_at nb_2_9 h1 h2)
theorem nj_2_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_9 (fun _ h1 h2 => treeBlockF_at nb_2_10 h1 h2)
theorem nj_2_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_10 (fun _ h1 h2 => treeBlockF_at nb_2_11 h1 h2)
theorem nj_2_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_11 (fun _ h1 h2 => treeBlockF_at nb_2_12 h1 h2)
theorem nj_2_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_12 (fun _ h1 h2 => treeBlockF_at nb_2_13 h1 h2)
theorem nj_2_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_13 (fun _ h1 h2 => treeBlockF_at nb_2_14 h1 h2)
theorem nj_2_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_14 (fun _ h1 h2 => treeBlockF_at nb_2_15 h1 h2)
theorem nj_2_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_15 (fun _ h1 h2 => treeBlockF_at nb_2_16 h1 h2)
theorem nj_2_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_16 (fun _ h1 h2 => treeBlockF_at nb_2_17 h1 h2)
theorem nj_2_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_17 (fun _ h1 h2 => treeBlockF_at nb_2_18 h1 h2)
theorem nj_2_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_18 (fun _ h1 h2 => treeBlockF_at nb_2_19 h1 h2)
theorem nj_2_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_19 (fun _ h1 h2 => treeBlockF_at nb_2_20 h1 h2)
theorem nj_2_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_20 (fun _ h1 h2 => treeBlockF_at nb_2_21 h1 h2)
theorem nj_2_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_21 (fun _ h1 h2 => treeBlockF_at nb_2_22 h1 h2)
theorem nj_2_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_22 (fun _ h1 h2 => treeBlockF_at nb_2_23 h1 h2)
theorem nj_2_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_23 (fun _ h1 h2 => treeBlockF_at nb_2_24 h1 h2)
theorem nj_2_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_24 (fun _ h1 h2 => treeBlockF_at nb_2_25 h1 h2)
theorem nj_2_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_25 (fun _ h1 h2 => treeBlockF_at nb_2_26 h1 h2)
theorem nj_2_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_26 (fun _ h1 h2 => treeBlockF_at nb_2_27 h1 h2)
theorem nj_2_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_27 (fun _ h1 h2 => treeBlockF_at nb_2_28 h1 h2)
theorem nj_2_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_28 (fun _ h1 h2 => treeBlockF_at nb_2_29 h1 h2)
theorem nj_2_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_29 (fun _ h1 h2 => treeBlockF_at nb_2_30 h1 h2)
theorem nj_2_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_30 (fun _ h1 h2 => treeBlockF_at nb_2_31 h1 h2)
theorem nj_2_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_31 (fun _ h1 h2 => treeBlockF_at nb_2_32 h1 h2)
theorem nj_2_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_32 (fun _ h1 h2 => treeBlockF_at nb_2_33 h1 h2)
theorem nj_2_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_33 (fun _ h1 h2 => treeBlockF_at nb_2_34 h1 h2)
theorem nj_2_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_34 (fun _ h1 h2 => treeBlockF_at nb_2_35 h1 h2)
theorem nj_2_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_35 (fun _ h1 h2 => treeBlockF_at nb_2_36 h1 h2)
theorem nj_2_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_36 (fun _ h1 h2 => treeBlockF_at nb_2_37 h1 h2)
theorem nj_2_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_37 (fun _ h1 h2 => treeBlockF_at nb_2_38 h1 h2)
theorem nj_2_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_38 (fun _ h1 h2 => treeBlockF_at nb_2_39 h1 h2)
theorem nj_2_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_39 (fun _ h1 h2 => treeBlockF_at nb_2_40 h1 h2)
theorem nj_2_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_40 (fun _ h1 h2 => treeBlockF_at nb_2_41 h1 h2)
theorem nj_2_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_41 (fun _ h1 h2 => treeBlockF_at nb_2_42 h1 h2)
theorem nj_2_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_42 (fun _ h1 h2 => treeBlockF_at nb_2_43 h1 h2)
theorem nj_2_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_43 (fun _ h1 h2 => treeBlockF_at nb_2_44 h1 h2)
theorem nj_2_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_44 (fun _ h1 h2 => treeBlockF_at nb_2_45 h1 h2)
theorem nj_2_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_45 (fun _ h1 h2 => treeBlockF_at nb_2_46 h1 h2)
theorem nj_2_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_46 (fun _ h1 h2 => treeBlockF_at nb_2_47 h1 h2)
theorem nj_2_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_47 (fun _ h1 h2 => treeBlockF_at nb_2_48 h1 h2)
theorem nj_2_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_48 (fun _ h1 h2 => treeBlockF_at nb_2_49 h1 h2)
theorem nj_2_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_49 (fun _ h1 h2 => treeBlockF_at nb_2_50 h1 h2)
theorem nj_2_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_50 (fun _ h1 h2 => treeBlockF_at nb_2_51 h1 h2)
theorem nj_2_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_51 (fun _ h1 h2 => treeBlockF_at nb_2_52 h1 h2)
theorem nj_2_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_52 (fun _ h1 h2 => treeBlockF_at nb_2_53 h1 h2)
theorem nj_2_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_53 (fun _ h1 h2 => treeBlockF_at nb_2_54 h1 h2)
theorem nj_2_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_54 (fun _ h1 h2 => treeBlockF_at nb_2_55 h1 h2)
theorem nj_2_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_55 (fun _ h1 h2 => treeBlockF_at nb_2_56 h1 h2)
theorem nj_2_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_56 (fun _ h1 h2 => treeBlockF_at nb_2_57 h1 h2)
theorem nj_2_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_57 (fun _ h1 h2 => treeBlockF_at nb_2_58 h1 h2)
theorem nj_2_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_58 (fun _ h1 h2 => treeBlockF_at nb_2_59 h1 h2)
theorem nj_2_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_59 (fun _ h1 h2 => treeBlockF_at nb_2_60 h1 h2)
theorem nj_2_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_60 (fun _ h1 h2 => treeBlockF_at nb_2_61 h1 h2)
theorem nj_2_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_61 (fun _ h1 h2 => treeBlockF_at nb_2_62 h1 h2)
theorem nj_2_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_62 (fun _ h1 h2 => treeBlockF_at nb_2_63 h1 h2)
theorem nj_2_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_63 (fun _ h1 h2 => treeBlockF_at nb_2_64 h1 h2)
theorem nj_2_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_64 (fun _ h1 h2 => treeBlockF_at nb_2_65 h1 h2)
theorem nj_2_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_65 (fun _ h1 h2 => treeBlockF_at nb_2_66 h1 h2)
theorem nj_2_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_66 (fun _ h1 h2 => treeBlockF_at nb_2_67 h1 h2)
theorem nj_2_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_67 (fun _ h1 h2 => treeBlockF_at nb_2_68 h1 h2)
theorem nj_2_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_68 (fun _ h1 h2 => treeBlockF_at nb_2_69 h1 h2)
theorem nj_2_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_69 (fun _ h1 h2 => treeBlockF_at nb_2_70 h1 h2)
theorem nj_2_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_70 (fun _ h1 h2 => treeBlockF_at nb_2_71 h1 h2)
theorem nj_2_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_71 (fun _ h1 h2 => treeBlockF_at nb_2_72 h1 h2)
theorem nj_2_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_72 (fun _ h1 h2 => treeBlockF_at nb_2_73 h1 h2)
theorem nj_2_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_73 (fun _ h1 h2 => treeBlockF_at nb_2_74 h1 h2)
theorem nj_2_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_74 (fun _ h1 h2 => treeBlockF_at nb_2_75 h1 h2)
theorem nj_2_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_75 (fun _ h1 h2 => treeBlockF_at nb_2_76 h1 h2)
theorem nj_2_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_76 (fun _ h1 h2 => treeBlockF_at nb_2_77 h1 h2)
theorem nj_2_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_77 (fun _ h1 h2 => treeBlockF_at nb_2_78 h1 h2)
theorem nj_2_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_78 (fun _ h1 h2 => treeBlockF_at nb_2_79 h1 h2)
theorem nj_2_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_79 (fun _ h1 h2 => treeBlockF_at nb_2_80 h1 h2)
theorem nj_2_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_80 (fun _ h1 h2 => treeBlockF_at nb_2_81 h1 h2)
theorem nj_2_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_81 (fun _ h1 h2 => treeBlockF_at nb_2_82 h1 h2)
theorem nj_2_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_82 (fun _ h1 h2 => treeBlockF_at nb_2_83 h1 h2)
theorem nj_2_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_83 (fun _ h1 h2 => treeBlockF_at nb_2_84 h1 h2)
theorem nj_2_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_84 (fun _ h1 h2 => treeBlockF_at nb_2_85 h1 h2)
theorem nj_2_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_85 (fun _ h1 h2 => treeBlockF_at nb_2_86 h1 h2)
theorem nj_2_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_86 (fun _ h1 h2 => treeBlockF_at nb_2_87 h1 h2)
theorem nj_2_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_87 (fun _ h1 h2 => treeBlockF_at nb_2_88 h1 h2)
theorem nj_2_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_88 (fun _ h1 h2 => treeBlockF_at nb_2_89 h1 h2)
theorem nj_2_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_89 (fun _ h1 h2 => treeBlockF_at nb_2_90 h1 h2)
theorem nj_2_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_90 (fun _ h1 h2 => treeBlockF_at nb_2_91 h1 h2)
theorem nj_2_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_91 (fun _ h1 h2 => treeBlockF_at nb_2_92 h1 h2)
theorem nj_2_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_92 (fun _ h1 h2 => treeBlockF_at nb_2_93 h1 h2)
theorem nj_2_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_93 (fun _ h1 h2 => treeBlockF_at nb_2_94 h1 h2)
theorem nj_2_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_94 (fun _ h1 h2 => treeBlockF_at nb_2_95 h1 h2)
theorem nj_2_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_95 (fun _ h1 h2 => treeBlockF_at nb_2_96 h1 h2)
theorem nj_2_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_96 (fun _ h1 h2 => treeBlockF_at nb_2_97 h1 h2)
theorem nj_2_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_97 (fun _ h1 h2 => treeBlockF_at nb_2_98 h1 h2)
theorem nj_2_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_98 (fun _ h1 h2 => treeBlockF_at nb_2_99 h1 h2)
theorem nj_2_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_99 (fun _ h1 h2 => treeBlockF_at nb_2_100 h1 h2)
theorem nj_2_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_100 (fun _ h1 h2 => treeBlockF_at nb_2_101 h1 h2)
theorem nj_2_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_101 (fun _ h1 h2 => treeBlockF_at nb_2_102 h1 h2)
theorem nj_2_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_102 (fun _ h1 h2 => treeBlockF_at nb_2_103 h1 h2)
theorem nj_2_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_103 (fun _ h1 h2 => treeBlockF_at nb_2_104 h1 h2)
theorem nj_2_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_104 (fun _ h1 h2 => treeBlockF_at nb_2_105 h1 h2)
theorem nj_2_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_105 (fun _ h1 h2 => treeBlockF_at nb_2_106 h1 h2)
theorem nj_2_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_106 (fun _ h1 h2 => treeBlockF_at nb_2_107 h1 h2)
theorem nj_2_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_107 (fun _ h1 h2 => treeBlockF_at nb_2_108 h1 h2)
theorem nj_2_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_108 (fun _ h1 h2 => treeBlockF_at nb_2_109 h1 h2)
theorem nj_2_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_109 (fun _ h1 h2 => treeBlockF_at nb_2_110 h1 h2)
theorem nj_2_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_110 (fun _ h1 h2 => treeBlockF_at nb_2_111 h1 h2)
theorem nj_2_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_111 (fun _ h1 h2 => treeBlockF_at nb_2_112 h1 h2)
theorem nj_2_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_112 (fun _ h1 h2 => treeBlockF_at nb_2_113 h1 h2)
theorem nj_2_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_113 (fun _ h1 h2 => treeBlockF_at nb_2_114 h1 h2)
theorem nj_2_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_114 (fun _ h1 h2 => treeBlockF_at nb_2_115 h1 h2)
theorem nj_2_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_115 (fun _ h1 h2 => treeBlockF_at nb_2_116 h1 h2)
theorem nj_2_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_116 (fun _ h1 h2 => treeBlockF_at nb_2_117 h1 h2)
theorem nj_2_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_117 (fun _ h1 h2 => treeBlockF_at nb_2_118 h1 h2)
theorem nj_2_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_118 (fun _ h1 h2 => treeBlockF_at nb_2_119 h1 h2)
theorem nj_2_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_119 (fun _ h1 h2 => treeBlockF_at nb_2_120 h1 h2)
theorem nj_2_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_120 (fun _ h1 h2 => treeBlockF_at nb_2_121 h1 h2)
theorem nj_2_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_121 (fun _ h1 h2 => treeBlockF_at nb_2_122 h1 h2)
theorem nj_2_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_122 (fun _ h1 h2 => treeBlockF_at nb_2_123 h1 h2)
theorem nj_2_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_123 (fun _ h1 h2 => treeBlockF_at nb_2_124 h1 h2)
theorem nj_2_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_124 (fun _ h1 h2 => treeBlockF_at nb_2_125 h1 h2)
theorem nj_2_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_125 (fun _ h1 h2 => treeBlockF_at nb_2_126 h1 h2)
theorem nj_2_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_126 (fun _ h1 h2 => treeBlockF_at nb_2_127 h1 h2)
theorem nj_2_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_127 (fun _ h1 h2 => treeBlockF_at nb_2_128 h1 h2)
theorem nj_2_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_128 (fun _ h1 h2 => treeBlockF_at nb_2_129 h1 h2)
theorem nj_2_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_129 (fun _ h1 h2 => treeBlockF_at nb_2_130 h1 h2)
theorem nj_2_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_130 (fun _ h1 h2 => treeBlockF_at nb_2_131 h1 h2)
theorem nj_2_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_131 (fun _ h1 h2 => treeBlockF_at nb_2_132 h1 h2)
theorem nj_2_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_132 (fun _ h1 h2 => treeBlockF_at nb_2_133 h1 h2)
theorem nj_2_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_133 (fun _ h1 h2 => treeBlockF_at nb_2_134 h1 h2)
theorem nj_2_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_134 (fun _ h1 h2 => treeBlockF_at nb_2_135 h1 h2)
theorem nj_2_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_135 (fun _ h1 h2 => treeBlockF_at nb_2_136 h1 h2)
theorem nj_2_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_136 (fun _ h1 h2 => treeBlockF_at nb_2_137 h1 h2)
theorem nj_2_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_137 (fun _ h1 h2 => treeBlockF_at nb_2_138 h1 h2)
theorem nj_2_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_138 (fun _ h1 h2 => treeBlockF_at nb_2_139 h1 h2)
theorem nj_2_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_139 (fun _ h1 h2 => treeBlockF_at nb_2_140 h1 h2)
theorem nj_2_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_140 (fun _ h1 h2 => treeBlockF_at nb_2_141 h1 h2)
theorem nj_2_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_141 (fun _ h1 h2 => treeBlockF_at nb_2_142 h1 h2)
theorem nj_2_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_142 (fun _ h1 h2 => treeBlockF_at nb_2_143 h1 h2)
theorem nj_2_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_143 (fun _ h1 h2 => treeBlockF_at nb_2_144 h1 h2)
theorem nj_2_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_144 (fun _ h1 h2 => treeBlockF_at nb_2_145 h1 h2)
theorem nj_2_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_145 (fun _ h1 h2 => treeBlockF_at nb_2_146 h1 h2)
theorem nj_2_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_146 (fun _ h1 h2 => treeBlockF_at nb_2_147 h1 h2)
theorem nj_2_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_147 (fun _ h1 h2 => treeBlockF_at nb_2_148 h1 h2)
theorem nj_2_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_148 (fun _ h1 h2 => treeBlockF_at nb_2_149 h1 h2)
theorem nj_2_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_149 (fun _ h1 h2 => treeBlockF_at nb_2_150 h1 h2)
theorem nj_2_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_150 (fun _ h1 h2 => treeBlockF_at nb_2_151 h1 h2)
theorem nj_2_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_151 (fun _ h1 h2 => treeBlockF_at nb_2_152 h1 h2)
theorem nj_2_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_152 (fun _ h1 h2 => treeBlockF_at nb_2_153 h1 h2)
theorem nj_2_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_153 (fun _ h1 h2 => treeBlockF_at nb_2_154 h1 h2)
theorem nj_2_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_154 (fun _ h1 h2 => treeBlockF_at nb_2_155 h1 h2)
theorem nj_2_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_155 (fun _ h1 h2 => treeBlockF_at nb_2_156 h1 h2)
theorem nj_2_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_156 (fun _ h1 h2 => treeBlockF_at nb_2_157 h1 h2)
theorem nj_2_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_157 (fun _ h1 h2 => treeBlockF_at nb_2_158 h1 h2)
theorem nj_2_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_158 (fun _ h1 h2 => treeBlockF_at nb_2_159 h1 h2)
theorem nj_2_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_159 (fun _ h1 h2 => treeBlockF_at nb_2_160 h1 h2)
theorem nj_2_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_160 (fun _ h1 h2 => treeBlockF_at nb_2_161 h1 h2)
theorem nj_2_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_161 (fun _ h1 h2 => treeBlockF_at nb_2_162 h1 h2)
theorem nj_2_163 : ∀ i, 0 ≤ i → i < 5248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_162 (fun _ h1 h2 => treeBlockF_at nb_2_163 h1 h2)
theorem nj_2_164 : ∀ i, 0 ≤ i → i < 5280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_163 (fun _ h1 h2 => treeBlockF_at nb_2_164 h1 h2)
theorem nj_2_165 : ∀ i, 0 ≤ i → i < 5312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_164 (fun _ h1 h2 => treeBlockF_at nb_2_165 h1 h2)
theorem nj_2_166 : ∀ i, 0 ≤ i → i < 5344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_165 (fun _ h1 h2 => treeBlockF_at nb_2_166 h1 h2)
theorem nj_2_167 : ∀ i, 0 ≤ i → i < 5376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_166 (fun _ h1 h2 => treeBlockF_at nb_2_167 h1 h2)
theorem nj_2_168 : ∀ i, 0 ≤ i → i < 5408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_167 (fun _ h1 h2 => treeBlockF_at nb_2_168 h1 h2)
theorem nj_2_169 : ∀ i, 0 ≤ i → i < 5440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_168 (fun _ h1 h2 => treeBlockF_at nb_2_169 h1 h2)
theorem nj_2_170 : ∀ i, 0 ≤ i → i < 5472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_169 (fun _ h1 h2 => treeBlockF_at nb_2_170 h1 h2)
theorem nj_2_171 : ∀ i, 0 ≤ i → i < 5504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_170 (fun _ h1 h2 => treeBlockF_at nb_2_171 h1 h2)
theorem nj_2_172 : ∀ i, 0 ≤ i → i < 5536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_171 (fun _ h1 h2 => treeBlockF_at nb_2_172 h1 h2)
theorem nj_2_173 : ∀ i, 0 ≤ i → i < 5568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_172 (fun _ h1 h2 => treeBlockF_at nb_2_173 h1 h2)
theorem nj_2_174 : ∀ i, 0 ≤ i → i < 5600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_173 (fun _ h1 h2 => treeBlockF_at nb_2_174 h1 h2)
theorem nj_2_175 : ∀ i, 0 ≤ i → i < 5632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_174 (fun _ h1 h2 => treeBlockF_at nb_2_175 h1 h2)
theorem nj_2_176 : ∀ i, 0 ≤ i → i < 5664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_175 (fun _ h1 h2 => treeBlockF_at nb_2_176 h1 h2)
theorem nj_2_177 : ∀ i, 0 ≤ i → i < 5696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_176 (fun _ h1 h2 => treeBlockF_at nb_2_177 h1 h2)
theorem nj_2_178 : ∀ i, 0 ≤ i → i < 5728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_177 (fun _ h1 h2 => treeBlockF_at nb_2_178 h1 h2)
theorem nj_2_179 : ∀ i, 0 ≤ i → i < 5760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_178 (fun _ h1 h2 => treeBlockF_at nb_2_179 h1 h2)
theorem nj_2_180 : ∀ i, 0 ≤ i → i < 5792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_179 (fun _ h1 h2 => treeBlockF_at nb_2_180 h1 h2)
theorem nj_2_181 : ∀ i, 0 ≤ i → i < 5824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_180 (fun _ h1 h2 => treeBlockF_at nb_2_181 h1 h2)
theorem nj_2_182 : ∀ i, 0 ≤ i → i < 5856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_181 (fun _ h1 h2 => treeBlockF_at nb_2_182 h1 h2)
theorem nj_2_183 : ∀ i, 0 ≤ i → i < 5888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_182 (fun _ h1 h2 => treeBlockF_at nb_2_183 h1 h2)
theorem nj_2_184 : ∀ i, 0 ≤ i → i < 5920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_183 (fun _ h1 h2 => treeBlockF_at nb_2_184 h1 h2)
theorem nj_2_185 : ∀ i, 0 ≤ i → i < 5952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_184 (fun _ h1 h2 => treeBlockF_at nb_2_185 h1 h2)
theorem nj_2_186 : ∀ i, 0 ≤ i → i < 5984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_185 (fun _ h1 h2 => treeBlockF_at nb_2_186 h1 h2)
theorem nj_2_187 : ∀ i, 0 ≤ i → i < 6016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_186 (fun _ h1 h2 => treeBlockF_at nb_2_187 h1 h2)
theorem nj_2_188 : ∀ i, 0 ≤ i → i < 6048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_187 (fun _ h1 h2 => treeBlockF_at nb_2_188 h1 h2)
theorem nj_2_189 : ∀ i, 0 ≤ i → i < 6080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_188 (fun _ h1 h2 => treeBlockF_at nb_2_189 h1 h2)
theorem nj_2_190 : ∀ i, 0 ≤ i → i < 6112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_189 (fun _ h1 h2 => treeBlockF_at nb_2_190 h1 h2)
theorem nj_2_191 : ∀ i, 0 ≤ i → i < 6144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_190 (fun _ h1 h2 => treeBlockF_at nb_2_191 h1 h2)
theorem nj_2_192 : ∀ i, 0 ≤ i → i < 6176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_191 (fun _ h1 h2 => treeBlockF_at nb_2_192 h1 h2)
theorem nj_2_193 : ∀ i, 0 ≤ i → i < 6208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_192 (fun _ h1 h2 => treeBlockF_at nb_2_193 h1 h2)
theorem nj_2_194 : ∀ i, 0 ≤ i → i < 6240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_193 (fun _ h1 h2 => treeBlockF_at nb_2_194 h1 h2)
theorem nj_2_195 : ∀ i, 0 ≤ i → i < 6272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_194 (fun _ h1 h2 => treeBlockF_at nb_2_195 h1 h2)
theorem nj_2_196 : ∀ i, 0 ≤ i → i < 6304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_195 (fun _ h1 h2 => treeBlockF_at nb_2_196 h1 h2)
theorem nj_2_197 : ∀ i, 0 ≤ i → i < 6336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_196 (fun _ h1 h2 => treeBlockF_at nb_2_197 h1 h2)
theorem nj_2_198 : ∀ i, 0 ≤ i → i < 6368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_197 (fun _ h1 h2 => treeBlockF_at nb_2_198 h1 h2)
theorem nj_2_199 : ∀ i, 0 ≤ i → i < 6400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_198 (fun _ h1 h2 => treeBlockF_at nb_2_199 h1 h2)
theorem nj_2_200 : ∀ i, 0 ≤ i → i < 6432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_199 (fun _ h1 h2 => treeBlockF_at nb_2_200 h1 h2)
theorem nj_2_201 : ∀ i, 0 ≤ i → i < 6464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_200 (fun _ h1 h2 => treeBlockF_at nb_2_201 h1 h2)
theorem nj_2_202 : ∀ i, 0 ≤ i → i < 6496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_201 (fun _ h1 h2 => treeBlockF_at nb_2_202 h1 h2)
theorem nj_2_203 : ∀ i, 0 ≤ i → i < 6528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_202 (fun _ h1 h2 => treeBlockF_at nb_2_203 h1 h2)
theorem nj_2_204 : ∀ i, 0 ≤ i → i < 6560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_203 (fun _ h1 h2 => treeBlockF_at nb_2_204 h1 h2)
theorem nj_2_205 : ∀ i, 0 ≤ i → i < 6592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_204 (fun _ h1 h2 => treeBlockF_at nb_2_205 h1 h2)
theorem nj_2_206 : ∀ i, 0 ≤ i → i < 6624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_205 (fun _ h1 h2 => treeBlockF_at nb_2_206 h1 h2)
theorem nj_2_207 : ∀ i, 0 ≤ i → i < 6656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_206 (fun _ h1 h2 => treeBlockF_at nb_2_207 h1 h2)
theorem nj_2_208 : ∀ i, 0 ≤ i → i < 6688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_207 (fun _ h1 h2 => treeBlockF_at nb_2_208 h1 h2)
theorem nj_2_209 : ∀ i, 0 ≤ i → i < 6720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_208 (fun _ h1 h2 => treeBlockF_at nb_2_209 h1 h2)
theorem nj_2_210 : ∀ i, 0 ≤ i → i < 6752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_209 (fun _ h1 h2 => treeBlockF_at nb_2_210 h1 h2)
theorem nj_2_211 : ∀ i, 0 ≤ i → i < 6784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_210 (fun _ h1 h2 => treeBlockF_at nb_2_211 h1 h2)
theorem nj_2_212 : ∀ i, 0 ≤ i → i < 6816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_211 (fun _ h1 h2 => treeBlockF_at nb_2_212 h1 h2)
theorem nj_2_213 : ∀ i, 0 ≤ i → i < 6848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_212 (fun _ h1 h2 => treeBlockF_at nb_2_213 h1 h2)
theorem nj_2_214 : ∀ i, 0 ≤ i → i < 6880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_213 (fun _ h1 h2 => treeBlockF_at nb_2_214 h1 h2)
theorem nj_2_215 : ∀ i, 0 ≤ i → i < 6912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_214 (fun _ h1 h2 => treeBlockF_at nb_2_215 h1 h2)
theorem nj_2_216 : ∀ i, 0 ≤ i → i < 6944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_215 (fun _ h1 h2 => treeBlockF_at nb_2_216 h1 h2)
theorem nj_2_217 : ∀ i, 0 ≤ i → i < 6976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_216 (fun _ h1 h2 => treeBlockF_at nb_2_217 h1 h2)
theorem nj_2_218 : ∀ i, 0 ≤ i → i < 7008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_217 (fun _ h1 h2 => treeBlockF_at nb_2_218 h1 h2)
theorem nj_2_219 : ∀ i, 0 ≤ i → i < 7040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_218 (fun _ h1 h2 => treeBlockF_at nb_2_219 h1 h2)
theorem nj_2_220 : ∀ i, 0 ≤ i → i < 7072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_219 (fun _ h1 h2 => treeBlockF_at nb_2_220 h1 h2)
theorem nj_2_221 : ∀ i, 0 ≤ i → i < 7104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_220 (fun _ h1 h2 => treeBlockF_at nb_2_221 h1 h2)
theorem nj_2_222 : ∀ i, 0 ≤ i → i < 7136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_221 (fun _ h1 h2 => treeBlockF_at nb_2_222 h1 h2)
theorem nj_2_223 : ∀ i, 0 ≤ i → i < 7168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_222 (fun _ h1 h2 => treeBlockF_at nb_2_223 h1 h2)
theorem nj_2_224 : ∀ i, 0 ≤ i → i < 7200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_223 (fun _ h1 h2 => treeBlockF_at nb_2_224 h1 h2)
theorem nj_2_225 : ∀ i, 0 ≤ i → i < 7232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_224 (fun _ h1 h2 => treeBlockF_at nb_2_225 h1 h2)
theorem nj_2_226 : ∀ i, 0 ≤ i → i < 7264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_225 (fun _ h1 h2 => treeBlockF_at nb_2_226 h1 h2)
theorem nj_2_227 : ∀ i, 0 ≤ i → i < 7296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_226 (fun _ h1 h2 => treeBlockF_at nb_2_227 h1 h2)
theorem nj_2_228 : ∀ i, 0 ≤ i → i < 7328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_227 (fun _ h1 h2 => treeBlockF_at nb_2_228 h1 h2)
theorem nj_2_229 : ∀ i, 0 ≤ i → i < 7360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_228 (fun _ h1 h2 => treeBlockF_at nb_2_229 h1 h2)
theorem nj_2_230 : ∀ i, 0 ≤ i → i < 7392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_229 (fun _ h1 h2 => treeBlockF_at nb_2_230 h1 h2)
theorem nj_2_231 : ∀ i, 0 ≤ i → i < 7424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_230 (fun _ h1 h2 => treeBlockF_at nb_2_231 h1 h2)
theorem nj_2_232 : ∀ i, 0 ≤ i → i < 7456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_231 (fun _ h1 h2 => treeBlockF_at nb_2_232 h1 h2)
theorem nj_2_233 : ∀ i, 0 ≤ i → i < 7488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_232 (fun _ h1 h2 => treeBlockF_at nb_2_233 h1 h2)
theorem nj_2_234 : ∀ i, 0 ≤ i → i < 7520 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_233 (fun _ h1 h2 => treeBlockF_at nb_2_234 h1 h2)
theorem nj_2_235 : ∀ i, 0 ≤ i → i < 7552 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_234 (fun _ h1 h2 => treeBlockF_at nb_2_235 h1 h2)
theorem nj_2_236 : ∀ i, 0 ≤ i → i < 7584 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_235 (fun _ h1 h2 => treeBlockF_at nb_2_236 h1 h2)
theorem nj_2_237 : ∀ i, 0 ≤ i → i < 7603 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_236 (fun _ h1 h2 => treeBlockF_at nb_2_237 h1 h2)
theorem nc_2 : ∀ i, 0 ≤ i → i < 7603 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7603 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := nj_2_237
theorem lb_2 : LowerBin m_2 s_2 g_2 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def g_3 : Nat := 0x111f175f111f377f
def ep_3 : Nat := 0x20200000064000002660000e0048000e0048000e060a000e040811101200111032201110145011100440
theorem epk_3 : ep_3 = edgePack fullMask g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 9, g_2)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_3 : ∀ b ∈ bds_3, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 fullMask g_3 ep_3 0 bds_3 (dagTraceF fullMask rootStock 8 f_3) (cur_3 0) rootStock 8 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_3 ep_3 bds_3 0 (dagTraceF fullMask rootStock 8 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin fullMask rootStock g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def wg : List Gate := [⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [12, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007708800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 4007708800)) (10 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 4007708800) = g_3 by decide]
  exact lb_3

end PEqualNP.Outside.L_meta_123249

theorem PEqualNP.Outside.L_meta_123249 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4007708800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007708800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123249.table2_from_lowerBin (4007717024 * 2 ^ 32 + 4007708800) 10 PEqualNP.Outside.L_meta_123249.root_lb PEqualNP.Outside.L_meta_123249.wg 15 rfl PEqualNP.Outside.L_meta_123249.wfits PEqualNP.Outside.L_meta_123249.weval
