import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88055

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

def m_0 : Nat := 0x22222222
def s_0 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_0 : Nat := 0x20222
def ep_0 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22222222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xf000f0
def s_2 : List Nat := [0x500050, 0x300030, 0xf0]
def g_2 : Nat := 0x100070
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_2 : ep_2 = edgePack 0xf000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f00
def s_3 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_3 : Nat := 0x1000700
def ep_3 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_3 : ep_3 = edgePack 0xf000f00 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f0000000000
def s_4 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_4 : Nat := 0x100070000000000
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_4 : ep_4 = edgePack 0xf000f0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaaaa
def s_5 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_5 : Nat := 0x22a
def ep_5 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc00000000
def s_6 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_6 : Nat := 0x44c00000000
def ep_6 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_6 : ep_6 = edgePack 0xcccc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xff0000000000
def s_7 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_7 : Nat := 0x170000000000
def ep_7 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_7 : ep_7 = edgePack 0xff0000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x2222222222222222
def s_8 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_8 : Nat := 0x2020200020222
def ep_8 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x2222222222222222 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x4444444444444444
def s_9 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_9 : Nat := 0x4044400044444
def ep_9 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x4444444444444444 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_10 : Nat := 0x10005000100070
def ep_10 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x20a0000022a
def ep_11 : Nat := 0x20000000000000000000000008000000280000020a0000020800000200000002200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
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
def g_13 : Nat := 0x105000005070
def ep_13 : Nat := 0x402000000000000000000000004000000020000000000000000000001000000000200000105000005040
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xff000000ff00
def s_14 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_14 : Nat := 0x170000005700
def ep_14 : Nat := 0x400000000000000000000000000000000000000006000000020000001200000002000000140000005400
theorem epk_14 : ep_14 = edgePack 0xff000000ff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaaaaaa
def s_15 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_15 : Nat := 0xa022a
def ep_15 : Nat := 0x22000000000000a002800000000000a020800000000000002200000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaaaaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_5
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x5555555500000000
def s_16 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_16 : Nat := 0x1115155500000000
def ep_16 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_16 : ep_16 = edgePack 0x5555555500000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x33333333
def s_17 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_17 : Nat := 0x11131333
def ep_17 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_17 : ep_17 = edgePack 0x33333333 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_17 : ∀ b ∈ bds_17, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc00000000
def s_18 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_18 : Nat := 0xc044c00000000
def ep_18 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_18 : ep_18 = edgePack 0xcccccccc00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f
def s_19 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_19 : Nat := 0x10f070f
def ep_19 : Nat := 0x60000000000000e0008000000000000000000000000010002000000000001000400
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0
def s_20 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_20 : Nat := 0x10105070
def ep_20 : Nat := 0x40600000000000000020000000000000000000000000101000200000000010105040
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f00000000
def s_21 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_21 : Nat := 0x10f070f00000000
def ep_21 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff
def s_22 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_22 : Nat := 0x1f007f
def ep_22 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_22 : ep_22 = edgePack 0xff00ff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x11005700
def ep_23 : Nat := 0x46000000000000000000000000000000020000000000110002000000000011005400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff0000000000
def s_24 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_24 : Nat := 0x1100170000000000
def ep_24 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_24 : ep_24 = edgePack 0xff00ff0000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff
def s_25 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_25 : Nat := 0x577f
def ep_25 : Nat := 0x28000000000000020800000000000002200000000000005440
theorem epk_25 : ep_25 = edgePack 0xffff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_25 : ∀ b ∈ bds_25, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff00000000
def s_26 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_26 : Nat := 0x175f00000000
def ep_26 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_26 : ep_26 = edgePack 0xffff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_7
theorem sub_26 : ∀ b ∈ bds_26, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x5555555555555555
def s_27 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_27 : Nat := 0x1115155511155555
def ep_27 : Nat := 0x400000000440000044400004004000040000000404000004000011101000111000000000000000000000
theorem epk_27 : ep_27 = edgePack 0x5555555555555555 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_16, s_16, 5, g_16), (m_1, s_1, 4, g_1)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_16
  · exact lb_1
theorem sub_27 : ∀ b ∈ bds_27, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0xa020a000a022a
def ep_28 : Nat := 0x200000020000000220000a0008000a0028000a020a000a020800000200000002200000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_11
  · exact lb_15
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333333333333
def s_29 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_29 : Nat := 0x1113131311131333
def ep_29 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000001110101011101000
theorem epk_29 : ep_29 = edgePack 0x3333333333333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_17
  · exact lb_0
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcccccccccccccccc
def s_30 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_30 : Nat := 0xc044c000c444c
def ep_30 : Nat := 0x40000000044000004440000c0048000c0008000c0408000c000800000000000000000000044000004440
theorem epk_30 : ep_30 = edgePack 0xcccccccccccccccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_12
  · exact lb_18
theorem sub_30 : ∀ b ∈ bds_30, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0f0f0f0f0
def s_31 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_31 : Nat := 0x1010105010105070
def ep_31 : Nat := 0x402000000040000040600000004000000020000000000000000010101000101000201010105010105040
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0f0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_10, s_10, 5, g_10), (m_20, s_20, 5, g_20), (m_2, s_2, 4, g_2)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_10
  · exact lb_20
  · exact lb_2
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0771d8751d4350c8f20c8311c4310c42f283e00801f17c1f07c1f07c1c3701c070193640eb07401 0x1303c1203c04014040481a03c1902c0801c1603c1334e123421e45e1d4521c15a02142039321b05e1805a17056150520383e1403d1103c03835038320201d080140a25009150080500603c0502c0401c0f45e0e4520d1520214a0c05e0b05a07056030520383e038320201d9e34f9334b76347533434e24b482433923b2a2332504b1f0431003b01033038230001f 10 1023 4 15 11 2047 20 1048575
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87e0f83e0f0adfb42d0b06c0b02c0b02c0a4e90a429098e606edb06c183600f93c0e1380e03440d 0xfc0a1e1a73b3428e8bd1914a29ad2b342884bd0496a012b3e2525647a0e0c5e81503829740500e0981c10b3234664a0c854188282f23c5c250b40a1c22f374526c6a4acd29a92f3425a604acb0949591e8382907042a48e1409c04038402a47052938271804a4c08c2c1081c1f038324003a201001c1a2015a1a2840e4c920271504a4608c0c1081c1f2203d420780e0d41c192001d 10 1023 4 15 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a18248208208207c37c07c07c07c07444584404403e33e02c92c02a12812802800ed0c10a1081061060060003000000 0x2f89062129c22438007af0095c238b6469684e0211e5612807249540a3622eea45ae28adb915769af6c35dd669da8d363124b7241d2475a08e7391c66236584638c4eae89c1d0491c083640eac01cd7038a806c0c0c5791c52138a20712cd4a29a55024e824953c919a1214b23d070520e085992003824966b4d8d0a69273e24a9848cb090a591e83831940540e0a648140382607042f00a1d8142f2345e490cc8f2189442028 12 4095 5 31 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb09602c0580a09402804c24a890120240480710e01c0304600c018030048c901201482805002404000400000 0x845c0395c801507f0507835c7d25c7c2507b1507834e723429145e6b45d9235e6d35d9234e91349713426e3419025e412598f2528e2518c25089152811507e05e180597a05279051770507535c7425073150720507035c6f150651385c038560342f23c641285b0280382465238642345a038550345f020 11 2047 5 31 11 2047 20 1048575
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2198720e40bc7782c1d80ac3582a0bcc6c6d056224448090101200400518a01402804849012020202000000 0x9845e6c45d9d35a9c359923566c351923469a345a02493e24147239382319f049150411e0390f0317534470354332509b150080502f2389913804038970289503c9d45e9c45d914556a4529a356913559834e6a34d9623934231940390b0318d2508815078050871503345c8b1500385c7d0508d35c8a1508005c7c0508d34e743428745c8835c8b25c8a2507f05c7b05083020831208834e87349733426f34186129851218401e82012 11 2047 5 31 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_5 (Nat.sub p 160)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x4fa499f09202d3e522f4a45d9b2a128d5a649c4a34e97051288e6541e4a03901696eed39dda4bba5e774a4ee94635a73ba508a4b914941dca94134e82693044a60890c101e8324104049dca83f9507f0a0ee179ed2e3da507b2a0ee149dc28bc34e770a002d1dc9ae39250722a0e4141522b37b5c6f2a0a915551af2a35d5469ca8d35511d2a23954470a88d9911c3223454274bc4a57890af01e5f240bc049509c2d2385a468b44e1501d2a03954070aa4a154142a03601686a24e1441c27a4e4f48c0292d252724a464947a920a9241400a433a8bc75148e9ad1d25e42250840a0e92d1d2563f05074948e8151db4e3b684740a0051d95c5e2b8a456d48ad2f15a5a314a062540c42815a562d4785a4a0b41415a522b47a028cca11c141382609c4c11804259004e2008c400f4801e1001d010862317846290895a110bc320f064160885a110ac2c0f044290883d1269c24d08441e0083b028bc0514808a90105e020b41094020a804050020ac080f010160201c020a40407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 161 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 161 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_5
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff
def s_32 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_32 : Nat := 0x1f005f001f007f
def ep_32 : Nat := 0x2000000040000000600000000000000000000e000a000e000800100000001000200010005000100040
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_22, s_22, 5, g_22), (m_2, s_2, 4, g_2)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_22
  · exact lb_2
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff00
def s_33 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_33 : Nat := 0x1100170011005700
def ep_33 : Nat := 0x400000000600000046000000000000000000000006000000020011001200110002001100140011005400
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23), (m_3, s_3, 4, g_3), (m_24, s_24, 5, g_24)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_23
  · exact lb_3
  · exact lb_24
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_33 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 9 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 9 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffff0000ffff
def s_34 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_34 : Nat := 0x175f0000577f
def ep_34 : Nat := 0x4020000000000000000000000048000000280000060a0000020800001200000002200000145000005440
theorem epk_34 : ep_34 = edgePack 0xffff0000ffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11), (m_26, s_26, 5, g_26), (m_14, s_14, 5, g_14), (m_25, s_25, 5, g_25), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_12
  · exact lb_11
  · exact lb_26
  · exact lb_14
  · exact lb_25
  · exact lb_5
  · exact lb_6
  · exact lb_7
theorem sub_34 : ∀ b ∈ bds_34, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504404403e33a23811ce02d001 0xa15d4959415549513135685e585d585c3859585578523851385058354c5e835d43554949493a2136685e585d585c38595855885238513850481d5815525c585c3850495038503850645a445633564b4e495a21564939584d3849584538413839381938119347494b7147493b1137384b5847383b5837481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_34 : Nat → Nat × Nat := unpackForestF 0x145745a3c35d128e516952e145626ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 11 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 11 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 11 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 11 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff
def s_35 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_35 : Nat := 0x111f577f
def ep_35 : Nat := 0x466000000000000e002800000000000e020800000000111002200000000011105440
theorem epk_35 : ep_35 = edgePack 0xffffffff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25), (m_5, s_5, 4, g_5), (m_0, s_0, 4, g_0)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_19
  · exact lb_20
  · exact lb_22
  · exact lb_23
  · exact lb_25
  · exact lb_5
  · exact lb_0
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a0cc01 0x1aa6bc5a78acd134e1f1c32585c90a92132c228e96792cf19ad4b4a8e94fd6999d2f3a46f12da23b43f106670bce11ac1f4836905d609801f 10 1023 5 31 10 1023 15 32767
def f_35 : Nat → Nat × Nat := unpackForestF 0x399f 1 6
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 2 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 2 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 2 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 2 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 2 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffffffff00000000
def s_36 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_36 : Nat := 0x111f175f00000000
def ep_36 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_36 : ep_36 = edgePack 0xffffffff00000000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_21, s_21, 5, g_21), (m_24, s_24, 5, g_24), (m_26, s_26, 5, g_26), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_18
  · exact lb_21
  · exact lb_24
  · exact lb_26
  · exact lb_4
  · exact lb_1
  · exact lb_6
  · exact lb_7
theorem sub_36 : ∀ b ∈ bds_36, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_36 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 14 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 14 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 14 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 14 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def g_37 : Nat := 0x111f175f111f577f
def ep_37 : Nat := 0x40200000064000004660000e0048000e0028000e060a000e020811101200111002201110145011105440
theorem epk_37 : ep_37 = edgePack fullMask g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 8, g_31), (m_34, s_34, 8, g_34), (m_35, s_35, 8, g_35), (m_36, s_36, 8, g_36), (m_33, s_33, 7, g_33), (m_28, s_28, 6, g_28), (m_32, s_32, 6, g_32), (m_29, s_29, 6, g_29), (m_30, s_30, 6, g_30), (m_9, s_9, 5, g_9), (m_27, s_27, 6, g_27), (m_11, s_11, 5, g_11), (m_19, s_19, 5, g_19), (m_12, s_12, 5, g_12), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21), (m_15, s_15, 5, g_15), (m_13, s_13, 6, g_13), (m_5, s_5, 4, g_5), (m_0, s_0, 4, g_0), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_25, s_25, 5, g_25), (m_6, s_6, 4, g_6), (m_20, s_20, 5, g_20), (m_7, s_7, 4, g_7), (m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23), (m_2, s_2, 4, g_2), (m_24, s_24, 5, g_24), (m_4, s_4, 4, g_4), (m_26, s_26, 5, g_26)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_31
  · exact lb_34
  · exact lb_35
  · exact lb_36
  · exact lb_33
  · exact lb_28
  · exact lb_32
  · exact lb_29
  · exact lb_30
  · exact lb_9
  · exact lb_27
  · exact lb_11
  · exact lb_19
  · exact lb_12
  · exact lb_8
  · exact lb_10
  · exact lb_22
  · exact lb_3
  · exact lb_16
  · exact lb_17
  · exact lb_21
  · exact lb_15
  · exact lb_13
  · exact lb_5
  · exact lb_0
  · exact lb_18
  · exact lb_1
  · exact lb_25
  · exact lb_6
  · exact lb_20
  · exact lb_7
  · exact lb_14
  · exact lb_23
  · exact lb_2
  · exact lb_24
  · exact lb_4
  · exact lb_26
theorem sub_37 : ∀ b ∈ bds_37, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd401a8035006a00d209a40348067c5cf819d0b380e6c1cd81990aeb2507497a52c0e4a3c3587ab0dc65635ab0549b2900cf4b1898243426880328001 0x3a8d80711800d8360038600322b8060550024a200493c00703000e1200b0220038180242800489500249e02945f0508b609115c10229806a5f0094b601a95c02529806a4f00949601a91c02521804a3903e2be07856c0d0ab81715302a29e05052c098a38111430070be00e16c01c2b80385300709e00e12c01c2380384300705e00e0ac01c1380382300703600e05c01c0983556f068ad60bd59c15ab1806c6f0178dc0531ac09635006c670258cc05318c05e31006c5f01b8bc05316c1522d006c570298ac05314c06e29004b4e00d4de0129ac03533804a6300d4be01296c0352b804a53009472052508080a000386f0070d600e19c01c3180385f0070b600e15c01c2980384f00709a00e12c01c2480384700708a00e10c01c2080382f00705600e09c01c1180bd6e01bada03759405eb1012c6601b8ca02f17805e2e80cb4d02f692032d1406da0809a6600747c036534024a480f94500928202f17805e29009b560178bc03716405e2900dc510134ac00e8f809c1880dd6e01bada02f1b805e3680bc5e01b8b202f14806e28812b6e0196da032db0095b480cb650256c405ed84069b0009a5600747c03e5b4024b480f9650092c204a18806030017d6e02fac405f1a80663300cc5e0198ba03315406e2900cb6600769c02e9b809535012a660174c40329580652a80ca4e01b49a03252408ca080f92d00925203e49402490817d6e01bac40331b80be3100cc5d01b8b40331580662a80cc540136cc00ed3805d3700da6a0254cc02e9880652f00ca5d01949c03693408ca680c94501b25a0124a407c928049210136be026d6c04dab809b5301369e026d2c04da3809b430174be00e96c01d2c803a570074a600e94405d27809a4b01949200e91c05d2180ca4101347e0328ec0651b809a330192be02656c04cab80c95301729e04653404ca580994702328a02e50c04c9f81193b02326e0264cc0649780c92b01924e03248c06429009b560172bc02e54808ca500f946009adc0135b40d63680dc6901f8ca03718407db700cb6d0196d803eda4065b280fb620236c201cd8004d2b011a5400747c02e5b805cb680b95e0092b202e548024a881194a01f28c026d5806ca500d9460178dc0371a80963300bc620098bc013174065a680db4a023692014d2006da300cb45019688036d0404d33003a3e01b2b401256406cab00495101b28c03e51405eb7012d6a01facc02f5880262f004c5d0196ba03ed64065aa811b510234cc03e9780652e003a3e0232d403e59806caf00d95d01b29c01252406ca100494101f27c0464c80be2f80e45b0168ae05f14c065af817b5b0196ae05ed4c065a780a34b01968e024d0c0412b003a3e02f2be04656c030ab81195300829e04652c018a381194302327e0324ec0649b8119330de8be1b516c2fa2b8584530ac6be150d5c291a785134709e4be13496c2592b84825308c49e10c92c2112384024306c47603c8dc01c2f80385b0070ae00e14c01c2780384b00708e00e10c01c1d80383a00706e0080d801c1780382b00704e00e08f22a2fe3a45bade8af38914e6d9afcd035798a69f2ccd1e5092fc9825b8f24af1bc94e2c127c4e24b85c48f08c90de511daff2375ca2b6a6054d330a5a081433ba2766784acba09180385b0070a600e12c01c2180383b2640742b40d801c158038230e003c00e04c0080900003f 15 32767 6 63 11 2047 23 8388607
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c127009c0250894025008a29f4d4bc91073f14f813e00f023b04cc83204c022d0c80d0b542c00b002c00b002c007101c007001c0001c000 0x229704a583a9504a50331f0fa7c129e07a74129c3d170f01f03870331504b583ed505a5c12960fa5412943a1580e1639054175b89d6a1f5985d62131784c5d129744a4912904385d0e16438550e147f56ff95afb567e158c4b6f12dac4b6712d8c4b5f12d6c4b5712d4c4b45129bcba6e129ac4a6a1299d2a661298c4a621297cda5e1296c4a5a1295f72561294c4a5212914386f0e1ac38670e18c385f0e16c38570e14c383f0e0ec38370e0cc382f0e0b4382b0e0a438270e09438230e0845c6c271a06c64171807c582714291401b170ec581b1508c50a05026130c85326140940c06c7c1f1e06c74cd1c3117090503007c0e1c231302e53231403ad608b50840c0ec68231805c5cb91606c5417140cb54129606a54b456201400e162c0541f5b8ed6216db87b6a26d985b621ad586b551a9746a55128e4385d0e154383d0e0e838390e0e078360e0d578340e0c6716c98582506c0e180cb44129206a448c52221440e1221044 14 16383 6 63 11 2047 18 262143
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0c9eb2a1a8a8292219eeb66a23911323a14880d20e247c6e5e023714d9aab566e797b41590b941c54c4850cc93fa70ed2332f0cbb21263148e151f28c5a450e30c22ac009040004 0x5c5f118b62715c2daf89b570b6a622d3c65a388b430b4be2696c4d2b85a531149e3692c6d2388a432347e328ec651b91a33070be0e16c1c2b838530709e0e12c1c23838430707e0e0ec1c1d038371906c0e0cc1c178382b0704e0e08c2e2f88c5b138ae16d7c4dab88b4f1b68e1297c252d84a57094a61293c252584a4709486128ec251b8385f070b60e15c1c298384f070960e11c1c218383b070740e0dc8c1b0382f070560e09c1c1185c6e098d4131982e3106c5e098b41315846290cb4d0d68a169b84d3506a660b4c41a9786d2d06a56114a4169382d268fa3a0d46c0e1341c2483845070820e0e87c1b0382d070520e0941c1085c5f118b62715c2daf89b5b0d6ae16d4c35a78db4b0d68e22d0c2d2f89a571149e3691c7d1f86a37070be0e16c1c2b838530709e0e12c1c23838430707e0e0ec1c1b83833070560e0a81c13978260b8be2316c4e2b85b5f136ae22d3c6da385a5f134b62695c2d2988a4f1b4963691c4521ba23b5a46e1654c44a18b93b1726e2e4bc5c958b927172460e17c1c2d83857070a60e13c1c2583847070860e0ec1c1d038372f06c0e0bc1c1583827070460e06c1c0b83813070241717c462d8bc5a138ae2f1582daf83b5b076ae0ed4c45a783b4b0768e0ed0c2d2f89a571149e3691cbd1f8ca3d2f46e328d42caf8995b132ae1654c44a78d94b1b28e2250cbc9f9793b2f26e5e4cdc895ac1270bade2f5b446b58bd6a13ace2f5986eb285c6f178dc2f1b4462f8dc5e178ba16dbc4db388b5f1b6ae16d3c5da68bb4a1768e2ed18a5a2de3440b4de269ac4d3385a63114be3696c6d2b88a530b49e2e9345d258ba4a09493749205d238ba46b848b6c9102d2184a4170476ac8dc5ca55a148070de0e1ac1c3383863070be0e16c1c2b838530709e0e1341c258384a070920e1201c238b8460708b641101c2183841070760e0e81c1b978360705e0e0ac1c138382311ada171b82e3685c5e0b8a426d58353684a690d4ca129843c370386d2f0d80e1a41c3283862070c20e1801c26838450b8de2f1ac5e3385c630b8be2f1745e2d8dc59178af5d1542e298bc51176cc2ed582d378ba6d174d62e99d1d3285a630b4be2e9745d2d84a59174ae8e9542d2984a513549e3a92c752391a43070de0e1ac1c3383863070be0e1741c2d83859070ae0e1541c29838510709e0e12c1c23838430705e0e0ac1c1383823138be2716c4e2b89c53174be2696c4d2b8ba531349e4692cd52389a431329e6a52cd4a3899432325e8e4ad1c9391923070be0e16c1c2b838530709e0e12c1c23838430706a0e0bc1c1583827070460e06c1c0b83813138de6b1b44e358dc69138ce4b1944e318dc61138be2716c4e2b89c53176dc2ed78a5a311a6f474da269ac253489a67254ca4698c25308ba5f474ba2696c4d2b92a55174a62693c8d259aa47134864a58aa8b00386f070da0e1ac1c3483867070ca0e18c1c308385f070b60e15c1c298384f070960e11c1c2183835100680e0bc1c1583827070462717c462d89c57118a66a97c4d2d89a57234a62293c6d258da47114863657c4cad899571b2a6364bc6c958d9271b2460e17c1c2d83857070a60e13c1c2583847070860e0bc1c1583827070460e06c1c0b8381313ade235ac4eb388d63138de2f1b846358dc6a138ce4b19846318bc621b6ac36d18d53789a6b134ce4698c452f8da5d1b4b63695d1d2a88a531149e369346d2584a491b48e8e914452184a411b2954c5201c378386b070ce0e18c1c2f8385b070ae0e14c1c278384d070960e1241c2383845070860e1041c178382b0704e0e08c3eb78bd6e1dad64b5a83eb392d661dac62f5883e378dc6b0f8ce3718ca5b30db5e1b69c3a9bc8d359aa671d4c64697d1d2e87a5b094b21e95ca52a91a53094a23693d1d2687a4b0f48e8e9146d218386f070d60e19c1c318385f070ba0e16c1c2c83857070aa0e14c1c288384f070960e11c1c218382f070560e09c1c1188d6d09ad21f59426b085c6e0b8da171782e290cb6d0f6ca1a9b4253486a65094c2269684d2b06a4d0d48a1e1b81c369786c070d20e1941c3103861070c00e1341c228383a2f06c135bc26b704d6d0b8de2f1ac5e3385c630b8be2f1745e2d8dc59178af411542e298bc510b6de2edb45db3a3b650b6be2ed745dab94b553569e3ad1c25358ba6a094d21a99c5d3304a63094c21a95c5d2b12a550d49e1292c352384a43094761a8dc1c378386b070ce0e18c1c2f8385d070b60e1641c2b83855070a60e1441c278384b0708e0e10c1c1d8383a0706e5e0d81c178382b0704e0e08c4e2f89c5b138ae2714c5daf89b571369e46d1c252f84a57094a61293c252584a4709486128ec251b8995b1329e6a52cd4a38994323276464dc24918385f070b60e15c1c298384f070960e11c1c218383b070740e0dc8c1b0382f0705a0e0ac1c1383825070460e06c1c0b8381313ade275ac4eb389d63178de2719c4e2f91c57096de2edb825b684b67096ca12d8c25b104b5f096b612d6825ab9ab56096a612d2c25a384a67254cc12994252f8da5e094b612968252b9aa56094a612948252584a4a0948e52918251f84a3e0947a124aa70940386f070d60e19c1c318385f070b60e15c1c298384b070940e11c8c230383f0707a0e0ec1c1b83835070660e0bc1c168382b070520e09c1c1283823070421317c1e2d83c57078a64ad7c4dad92b57136a626d3c4da589b47136864a97c652e92a57194aa2e93c4d2389a3f3546e1a57c1cad83957072a61a53c24a5849430d27e124ec349b84933092561a49c26b784d6e09ada271bcd63686c6b1b8d21b19c963289c631b8c22717c4e2d89c57138a63edbca5b686b67256ca2ed7d1dae89b57256aa26d3cd5a386a6f174dc2e9b4352f8ba5e094b61296425298ba52094a21a93c25259aa4a0d48e6a918252184a3b0d46e0e1bc94370386d980d80e1ac1c3483867070ca0e18c1c3103861070c00e17c1c2d83857070a60e13c1c2583847070860e0ec1c1d038370c06c0e0bc1c168382b0704e0e0941c1185d6e11ad41f5982eb105c6e0b8c413178262e8cb5d0f6aa46d343da284a6a134cc12974252c84a55094a21292425208385d070b20e1541c288384d0708a0e0e88c1b05c5f178b62f15c2e2985b5f176ae46d3c75a384a5f094b612968252b8ba560949e1292c252384a4309476128dc2caf8395b072ae0e54cbca78e94b1d28e5e50c8c9d8c93a2326e324d824978392b0724e0e48c2eb78bd6b17ace1758c2e378bc67238be3b15c25b784b6d096d612da825b38bb66096ca12d7c25ad84b57096a612d2c25a384a6f174dc129b4252f8da5e094b612968252bca256094a612948252584a4a0948e52918251f84a3e0947a0e1bc1c3583867070c60e17c1c2d83857070a60e12c1c25038472308c0e0fc1c1d83837070660e0bc1c168382b070540e0a41c14038270904c0e096481203823070422717c462d89c57118a65ed7c4dad89b572f6a612d3c1da583b47076865e97c4d2b88a4f1b48e5e8fc651e97a371946a1a57c24ad86957092a61252c34a3849430727e0e4ec349b83933092561a49c4eb788d6b13ace2358c4e378bc6e0d8d6371a84e3392c660d8c62f188262f84c5e098ba6adbc4db388b5f1b6ba36d5d1daa86b4f1b69a36d1ca5a286a6f094d61a99c253184a5b1b4b412964352b8da56094a61294435238da468a48a128ec351b8386f070d60e19c1c318385f070b60e15c1c298384f0709a0e12c1c2503849070900e11c6c23038458e0880e10c1c208383b070740e0dc201b0382f070560e09c1c1185d6e13ad41b5982eb10cb5d0d6aa36d343da284a6a0d4cc1a978252e86a4e09484129041c2e83859070aa0e1441c1d0f8360f8be3716c3e2b8dc531d6be46d5c6da787b47094be1296c252d04a572f4ac1294c252784a4709486128ec251b8e95f2f2b65e55c74a98394f072961e51c1ca19193b19274464dc649b0492f072560e49c1c9187d6f1bad61f59c6eb18ec6f238ce3717c3e2b84b6f096d612da825b39ab66096c612d7c6daf04b5d096ae12d5425a984b520969612d1c25378ba6e094d6129a8253392a66094c612988252bc5256094aa1292c252504a472948c128fc251f04a3d070de0e1ac1c3383863070be0e16c1c2b83853070960e1281c23918460707e0e0ec1c1b838330705e0e0b41c158382a070520e0a01c13848260704b100901c11838210dade2f5b876b592d6a0dace4b59876b18bd620f8de371ac3e338dc63098be13178262e8eb6f356ce3ed7ca5ae86b57296aa36d3d1da687b474768a1a9bc25359aa6a0d4ce6a998253186a5f1b4bc3697435278da4e094961292425218da4209482128ec351b8386f070d60e19c1c318385f070ba0e16c1c2c83857070aa0e14c1c288384f070960e11c1c218383b070740e0dc181b0382f070560e09c1c1189c5f118b62715c462991b5f136ae22d3c6da384a5f094b61295c252984a4f094961291c251d84a371b2be2656c4cab8d95311286364ec6c9b84923070be0e16c1c2b838530709e0e12c1c2383843070760e0e81c1b918360705e0e0ac1c1383823070360e05c1c0989d6f11ad62759c46b191c6f138ce2317c6e2b84b6f096d612d9c25b184b5f096ba12d6c25ad04b571b6ac12d5425a584b47094de2e9b8253584a6a094ce4a998253184a62094be36978252e84a4b094941291ca52304a3f0947c128f4249541128070de0e1ac1c3383863070be0e16c1c2b83853070960e1281c23918460707e0e0ec1c1b838330705e0e0b41c15838290704e0e0941c11838210b4d8129a04d3204a60 18 262143 7 127 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf406f204f200f200ef06ef00ef00e98be509d61ece10cb06c016b418aa938b3f80165fc1549654015400540052045102510051004f044f004d83343323a10047 0x5c6c09c6806c6405c6007c5809c5006c5c0ec5806c5408c5006c7c07c7806c747c4707b1701e87c0ec6808c6005c5c7945806c5405c500cb5404a5806a54781581e85406b6606b6508b5e07b5a07b5608b5206a6d06a6504a397e56f7d56b7a5677756306c6f0bc6e0cc6b7646a06c670cc660cc630bc6206c5f0cc5e0cc5b13c5a06c570cc560cc530dc5204b4e06a6f04a6b06a6704a6306a5f04a5b06a5704a5304a390bd6e0bd6d0bc6a0dc690bc660bc610bc5613c550bb5d1cb590cb550bb510b95d049590f955049510bc5e0dc590bc520dc5103839128310dd6e0dd6d0bc6e0bc6d0bc5e0dc590bc520dc5113b6e0cb6d0cb6c13b690cb6513b621cb611db600f96d049690f9650496113862730607445f1cc5b724571cc530cb5f1db5b0cb571db530cb4f1cb4b0cb471cb432195f1195b21957119531c94f1194b21947119431193f0c93b0c93711933ac45fab45b9f457994539835f973579534f943479325f9225b902578e2538b24f8924b88247862437f23b752377103605d6f0bd6e0bd6d09c6b0bc6a0dc6907c670bc6605c630bc6107c570bc5612c5505b6f09b6705b5f0bb5d09b5714b5509b4f07b4705a6f09a6b09a6705a6305a5f0ba5d09a5b04a5909a571aa5505a5304a5109a4f07a4b07a4709a433f23b352370386f0386b03867038630385f0385d0385b03859038570385503853038510384f0384b03847038430383b0383a03837178360382f0382b038270382304c6e09c6a06c6604c6205c5e04c5a04c5608c520cb4d06b4509a6a06a6606a5e08a5206a4e06a4d0384d0384903845038410383a0f83609d6f0bd6e0dd6d09d670dd6508d630bd6209c6712c660dc6508c5f0bc5e0bc5d0bb6f09b6708b5f0db5708b4f0db4d0db4714b450ba6f09a6b09a670ba6308a5f0da5b0da5708a5308a4f0da4d0da4b04a490da476e24508a4304a413e23b342370386f0386b03867038630385f0385d0385b0385703855038530384f0384d0384b03849038470384503843038410383b0383a038370e0360382f0382b038270382306d6d04d6909d6504d6105c6d04c6907c6504c6106b6d0cb6506a6606a6509a5a06a5607a4a06a460386d0386903865038610383a0f836038106a24c692401784c03840038281782465348631201783c03830632340995c0795407c5f0bc5e09c5b0dc5909c530bc520dc510bb5f09b5709b4f07b470ba5f09a5b09a570ba5309a4f07a4b07a4709a433d23b312370995b0794b6b13b681376712f6612b64127621230385f0385b03857038530384f0384d0384b0384703845038430383b0383a038370c0360382f0382b03827038230381b03817038130381209c5f03c5b03c5703c5307b5f03b5b03b5703b5307b4f09b4b09b4312a5f0ca5d12a570ca550ba4f09a4709a3f07a371295f1295b12957129530b94f0994b099470b9430993f0793b07937099333c12b3012709d6f0dd6e0dd6d07c6f0bc6e0bc6d07c5f0bc5e09c5b0dc5909c530bc520dc5112b6f14b6d07b6712b650bb5f09b5709b4f07b4712a6f6c26d07a6b04a6907a6712a6512a6304a610ba5f09a5b09a570ba5309a4f07a4b07a4709a433b23b2f23712962611600386f1286e0386d6006c0386b038690386703865038630386203861038600385f0385b03857038530384f0384d0384b0384703845038430383b0383a038370b0360382f0382b0382703823 16 65535 7 127 11 2047 20 1048575
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd196cd12c892c1dbbadcae33a6209de19acc92e08aa1802a75aa6e5d62ee5c1b51aa4cd3459d3aac335d286c1d6c17970da80c840b840b8009c709c00789001e 0x5c5f08c5b09c5705b5f09b5705b5308b4f0cb4708b4305a5f09a5b09a5705a5308a4f0da4b0da4708a430ca3f0ca3b0ca370ca330c83605c5f08c5b09c5705b5f09b5708b4f0db4704a5f04a5b04a5704a5304a4f04a4b04a4704a4304a3b04a371183605c5f08c5b09c5705b5f09b5b06b5705b5306b4f0db4b06b4708b4305a5f09a5708a4f0da470fa3f06a371c82605c5f08c5b09c5705b5f09b5708b4f0db4705a5f09a5b09a5705a5308a4f0da4b0da4708a438123b782371c93605853088430b83b0b8370b82f0b82b0b8270b8230381905c5f08c5b09c5705b5f08b4f05a5f09a5708a4f0da4715a3f0ca3d15a370ca350595f0995b09957059530894f0d94b0d947089431593f1593b15937159331e92b1e9270383a05d6f0bd6d08d6b0bd6a09d670bd660dd6505c6f0bc6e0bc6d08c5f0dc5e0bc5d05b6f09b6708b5f0db5705b4f0bb4d0bb4a0bb470bb460cb459e34405a6f09a6b09a6705a6308a5f0da5b0da5708a5305a4f0ba4d0ba4b0ba4a04a499d2480ba470ba4610a459c24405a4304a418023b772370b94a9b1480b8469a0441c83605c6f0bc6b0bc6705c6305c5f0bc5d0bc5b0dc590bc5713c5505c530bc510bb660bb5605a6f0ba6d0ba6b0ba6711a6505a6305a5f0ba5d0ba5b04a590ba5710a5505a5304a5111a4f0ea4b0ea4711a4309c6f13c6d09c6b0cc6909c670cc6509c630dc6109c5f09c5b09c5709c530bb6e0bb5e0cb460ca6f10a6d09a6b04a6909a670ca650ca6304a610ba5f11a5d09a5b09a5711a550ba5309a4f11a4b11a4709a4308d6e08d6d05c6d08c5908c5109b4606a6d04a6906a6504a610986e1c86c09d6f08d6b09d6708d6309c6f0bc6e08c6b0cc6a09c679646608c630bc620cb560cb4611a6f09a6b09a6711a6308a5f0da5d0da5b0da5711a5508a5308a4f0ca4d0ca4b04a490ca4710a4508a4304a4107d6f0bd6e0cd6b18d6a07d670cd660cd630bd6207c6f0dc6b07c670dc630cb660cb5e0cb4e0ea6f11a6b11a670ea630ca5f10a5d07a5b04a5907a570ca550ca5304a510da4f11a4d07a4b07a4711a450da4304d6f04d6e04d6d05c6f0bc6b0bc6705c6305c5f0bc5d0bc5b0dc590bc5713c5505c530bc5105b6f0bb6d0bb6711b6505b5f0bb5d0bb570cb5511b4f0eb4704a6b0ba6a04a6906a670ba6604a6304a6106a570ba5610a5506a4f04a4b06a4704a4304a3b06a372183609d6f09d6b09d6709d630bc6f09c6709c5f11c5704b6f0bb6e04b6d04b6704b6504b6304b6204b5f04b5b04b5a04b5718b5604b5304b4b04b4704a6710a6604a6504a5f0da5e04a5b04a5a04a5713a5604a5304a5204a4b04a4a04a470ca4604a3f04a3e04a3d1184604c5f10b5f09b5b10b5709b5309b4f09b4b09b4709b4310a5f0ca5d10a570ca550ba4f09a4709a3f11a370695f0694f0494b049430693f0493b1893a0693710936049330492b0692704d6f04d6e04d6d09c6f13c6d06c6b0dc6906c6710c6509c630dc6109c5f09c5b09c5709c530fb6f0cb6d06b670cb650bb5f11b5d09b5711b5509b4f11b4706a6f0ba6e0ba6d06a5f0ba5e04a5b04a5904a530ba5204a5106a4f04a4b18a4a06a4710a4604a4304a3b06a371086e9106c2183605c5f0bc5b0bc5705c5305b5f0bb5711b4f0eb4704a5f04a5b04a5704a4f04a4b04a4704a4304a3b04a370595f1194f0e94b0e947119431193b0c93a119370c9360492f05d6f0bd6b0bd6705d6305c6f0bc6711c5f0ec5704b6f04b6d04b6b04b6a04b670bb6604b6504b5f04b5b04b5704b5304b4b04b4704a6f0ba6e04a6d04a5f0da5e04a5b04a5a04a5713a5604a5304a5204a4b04a4a04a470ca4604a3f04a3e04a3d11846048268f02406d6e06d6d05c6d04c6907c6504c6108c5908c510cb6d09b6506a6d04a6906a6504a6106a5d06a5509a4a09a461c83609c5f08c5b09c5708c5310b5f09b5b09b5710b5304b4f11a5f09a5708a4f0da4710a3f0ca3d10a370ca350695f0495b06957049530494b0d94a069470d94604943069370492b0692709d6f08d6b09d6708d6309c6f0bc6e06c6b0dc6a09c678d46606c630bc6204c5f04c5e04c5d11b6f09b6708b5f0db5d0db5711b5506b4f0cb4d0db470cb4506a6f04a6b06a6704a6304a5b0da5a04a5906a570da5604a5304a5106a470da4610a4504a3b06a370d8468c0441c83607c5f0dc5b07c570dc530eb5f11b570db4f07b4704a5f04a5b04a5704a5304a4f04a4d04a4704a4504a4304a3b04a370e95f1195b119570e953079471193b0c93a119370c9360492f07d6f0dd6b07d670dd630ec6f11c670dc5f07c5704b6f04b6b04b6a04b6718b6604b6304b5f0db5e04b5d04b5704b5504b5304b5204b4b04b4704a6f0ba6e04a6b04a6a04a6718a6604a6304a6204a5710a5604a5504a4b04a4a04a470ca4604a3f04a3e04a3d11846048268a02406d6f0bd6e0ed6b18d6a06d6710d660ed630bd6207c6f0dc6b07c670dc6304c5f04c5e04c5d0eb6f11b670fb5f0cb5d06b570cb550db4f11b4d07b4711b4506a6f04a6b18a6a06a6710a6604a6306a5f0da5e0da5d06a4f0da4e04a4b04a4904a430da4204a4104a3b06a372183604d6e04d6d05c6d06c6907c6508c6108c5908c510cb6d09b6511b5d09b5504a6d04a6904a6504a6104a5904a5104a4a09a460986e1c86c1183609d6f08d6b09d6708d6311c6f09c6708c5f0dc5704b6f04b6b04b6704b6304b5f04b5d04b5b04b5a04b570db5604b5504b4b04b4704a6f0ba6e04a6b04a6a04a678726604a6304a6204a5f0da5e04a5d04a4b04a4a04a470ca4604a3f04a3e04a3d1184605a6c04a6809a6404a6008a5c04a580ea5404a500cc7c0fa7c04a7807a7404a70831701e87c0cc5404b580fb5405a5c04a580fa5404a50811581e8548556f8456b825678056304b6f04b6b04b6704b6304b5f04b5b04b5704b5304b4504a6f0ba6e04a6b04a6a04a6721a6604a6304a6204a5f0da5e04a5b04a5a04a5713a5604a5304a5204a45 16 65535 6 63 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa8f520e9c25341a213410e800d0009d8b361660342a68500ff2dfe03c8d69bec04d3141c2837826f00de01b0335826b00d601a423384487c58e002c 0x5c8a00221b01d0c80885c0242c03a150090a0b813004c2e01e151702800985c03c2a01a0516e060bd4705e0b82d8501760f80487803c3a0121c0130b8078540742a0121201d088078440bcb62e05816e0d80486003c220124f01f268078540240c03e0502f4a80493c07c9a04e150090300f8140be2fae516d6c8ae17c530252f81296c094ae04a530252781292c0948e04a430bcaf85e56c2f2ae179530bca7ad452c2f28eb4143024978124b409256049270bc9281217c2b0bc0485b0242b81214c090a40484f024258121280908e138460242181207c09adc04d6d03e368231a40f8ca08c6104db12c8d80092da04959024a88235a813acc05c6e046350271980b8c404c5e0262e822d296069004959024a88125142fadebe56b5d2b385f58c094de04a6b0253381298c094be04a5b0252b81294d662800492a024378561b8090d60486a02433ac4198090c6048620242fabc178090b60485a0242b84e158090a6048520240ecc517e608b7204578d229c6057e282b70f157868a9c2053e0a297021477e0a1be816df00a6f704b77821b180c57e036ae01302eb782f5b817ada09c6b05e350371a40f8ce0bc6602e3182f1840f8ae0bc5609e2a816dbc136ce05b5f05dae826d5c196aa09b4f03da38169bc134d609a6702d3181697c174ba09a5b0252c82695c214aa05a530252882693c0f49607a4704d21a148ecfc46e7403604eb782f5b81bada09d6706eb282358c17ac409c6709e33037194118be0bc5e05e2e82edbc136ce08b5f06dab822d3c1969a0db47065a282e9bc134d609a6705d3182297c1b4b60da570452982293c1b49a0da4b0252483691c2148a08a4302520a108ecfa46e1c83601c142a4931504801c94c0e492290d20392780985c03c2a01f17c178bc09c5b06e2c82714c178a40dc5105daf826d5c1369e07b4705d2f82696c134ae0ba5304d2781e92c0f48e09a434191d9ec8dce626c0985b03c25aa80ed4e06ea602f52815a8c09d440460381904e2f81ed7c0f69e09b4b04da184e97c194ba13a570652a82e93c1348e09a3f03d1b84e57c272b61395709ca982e53c132960994705ca18264fc0f2760793704c9987a4ac3d24e0385204eb78375b81bada07c6f05e3702f1b40f8be0bc5e04e2d837164138a60bc5206e2884edbc196da07b67065b282ed7c136ae09b4f03da384e9bc214da07a6b0253481e99c214ca13a630253082e97c134b609a5705d2982693c0f49607a4704d21a088ecf446e13962508b004e1b9400d872036 15 32767 6 63 11 2047 21 2097151
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd089866f0425fc3bf036566ca05901b0875e0eba0d21592c6fba9a7432c858b4957122223c23b327114de115991db637106e00d81180c27243c4801e 0xe9520794a049221181d04b6a18b660db5e04b5d04b5504b520ba6e04a6a18a6604a620fa5604a5504a3e04a3d0e9620795a0493204922049200482d0482adf029de028048261782517824048210e9520794a0c932049220595e059520494a1082c0bd6e18d6a0fd660bd6204c5e04c5d0fb5edc35c18a6a0fa660da5e0da5d0da4e04a490da4204a410e9620f952db1500794a049221785d0f8590f855da05103834d81601786cd70600595e05952049221182c04b5d04b5a0db5604b550ba6e04a6ad626604a620da5e04a5d04a3e04a3d189620d95a049320492ad51280482dd4029178250482105b4f0eb4b0eb4705b430ca3f0ca3b0ca370ca330594f1194b11947059431193f0e93b0e937119330c92f0c92b0c9270c9230584f1584b158471783f0e83b0e837178330b82f0382b0c8270c8231181f1181b118171181305c5f0ec5b18c590ec5705c5315c5105a5f15a5b15a5705a5318a4f0ea4b0ea4718a430e94f0594b1394a0e947139460594315935d21341592f0492e0592b1592705923049220585f1585d1585b15857178551784f0e84b0e847178431782f1782b17827178231581b07c5f13c5e0dc5b07c570dc5317c520ea5f18a5b18a570ea530da4f07a4b07a470da430d95f1595e0795b0d95707953139520d92f0492e0792b0d92707923049220e85f1785b178570e8530d84f1784d07847138450d8431782fcc02b17827c90230d81b13c5e17c520595e059520492e049221784d1384513d6e17d620ea62b52321796a179660d95e1795d139550d9521793ec81320b86e1386a178660b86213856138550483e0f83a0f836048321382dcf02c0d81e0d81d17d6e0dd6217a620da5ab42321796e179620d95d0d95a0d9561795517954cb13a179360b86e0d86a178660b8620d85e0d85d0483e0d83a0f836048320d82d1382c1381e0d81d0d85c078540782c0d824139541181417a62cc25a04a321796a179661795ecb1520493e1793d0f935049320b86e0f86a178660b8620d85e0f85a138560d8520f8360f8350f82d1182c0481e0481d179340d85c078540782c0d8240f9341081417a62c925a1796e17962c815a179560493d0493a0493617935179340b86e0486a17866048620d85e0485a13856048520483e0483d0482d1082c0f81e0481d17c5fee45beb45717c5317a5fe925be625717a53e024fdd24bd9247d3243d1152d014ab31221785f1785b17857178531784fce04b17847cd0431782fca02b17827c70230885c068580e8540685004814c4470c31701e87c06878078740687006d6e06d6d07c6d08c6907c6508c61049610695d0695505c6e08c6a09c6605c6206c5e06c5d0695d069550494917d6fc556bc256717d6306a6f04a6b06a6704a6306a5f04a5b06a5704a53049220f86f1586e0686b0f86a0f867c1066068630f8620f85fc005e0685b0f85a0f85713856068530f8520481d 15 32767 6 63 11 2047 20 1048575
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd52b9f2eef45b4aa64337562723c62721ae0119c933806508ca018c2296146b08424f84185b2e0a43647e20f030fba1f003c087020d821a0402c8001 0x135b809ada05c6d0363481f194118c208c5904628826d8a006c00496d024b4812594092c204959024a88125281328c098697f830b580c4132d4089526a8a00124880b0dc0986a04c330161880d0a4048220240e8275bc11ad609d67046b18129bc094d604a670253181297c094ba04a5b0252d01295c274ac04a55024b78565b8092d60496a024b3bf8598092c604962024af83e578092ba0492f024970124b4130d61886306c2d82214da60820482b0241181206dfa03204813024088275b813ada0996a04cad0261b40f0d40786604c3281e1681303a09d6f04eb5bed5a413ace09d630beb082e9bc134d609a6705d3182697c314b618a5704d29856588312b40985f0bc2f02616c270b40985709c2b02614dec0a40b82f024170260ac1f0540b82707c1302608c090441581d02e2f83b16c1d8ae05c53065a7832d2c1968e0cb4302caf84656c232ae0595308ca783a52c1d28e119430649f8324ec1926e0c933690100175bc1dad618d69076b381758c2bac205a6f0ad3585699c0b4c618a5f0752d83a95c314a61596a0c4a93445001d0be1885e02c2d84e1681d0ae1385602c298561482b06af90340ac178120b80b0560f82a0ac1383e0980b046048220ac0e81f5bc27adc0dd6b03eb383758c2fac40ea6f0c53586299c1d4c60da5f03d2d81e95c1b4a61896a09ca93405001b0de1586e03c3584e1a81b0ce1886603c3184e1881b05e0482e03c1583e0a81b04e0f82603c118120882703a09d6e046b1026588112b40986604432822178110ba0482e0341501a098090440881d04e2f027148130a40984a046b70235b4138dc05c6d04e2f023164138a408c5104db13d4d800d2da04969034b2812584130c41386004c29026129e64b8088380241801a091e26900483c0341402208013ade17d6e046b582759c11ac617d620bd378269ac134ce17a630452f84e96c274ae08a530c4b104e568130de1586e04435bd81a8130cef406604431856189e405e0482e0441583e0a9e004e0f826044118120882703a0bd6e06eb683759417ac413c6606e3282f178178ba0da4d0252483e914094820e9620c4b00365681b294189485c8910361742f0aa0d84d0bc2485e1141b0820bc5e06e2c82f1481b8a20594a024970124882f09a1384505e2f02f1481d2a40794a5c09105e1342708a1381d06eb70375b4178dc0bc6d05e2f037164178a40dc5107d368129a41f4ca04a6109cb13b45801d2a40794a5b09104e1b82f0da1786c09c3484e194270c4178617603005e1342708a0794a03ca30124880905a1782505db7012db4096ca04b62025ad062d581f4cc04a6506d2f012968274ac04a520251f0128f42b2c41895a024990124a9d42500483d0bc1a8120b42f052178250241081e5280f28c1782d07c1285e0b41f04a1081d026b70135b4278da0dc6907e32837184174dc0ba6d05d2f012964174a404a510c52503e9181f2c4e81600aca9062528092440f86e0bc3685e1b01f0d20f86507c3105e185ce0c01782d07c12b945800b2bc0595208416042074178dc0dc6a7223302f188098bc04c5d06d2d0129641b4ac04a5106d2303e914312c40d95a06ca538c520092440d84d06c25388125c20900d8460bc2285e1101b0821182c 15 32767 6 63 11 2047 21 2097151
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb45bafd2ab52a5d69837919a872a86047f9a7ccb726a6c58649f6441610d562c4f5b44ea44813fd3389d354d2aea241b210c162c0f9a0ccb01ec01c000c40003 0x2e2f82316c138ae05b5f045a780e8e80b2be0995b04cab81654c1129e0e94b074a382250c1927e0c93b0649b8324cc130b60585306c2582210c190760c8330bc1084606c2302605c5f0462d82715c092be0495b024ab81254c0929e0494b024a381250c130b60585306c2582210c2f0620481b0240981717c118b609c5702daf826d6c0d6ae05b53035a783ad2c0d68e08b4304c2d81614c1b096088430341d83e0cc2f04205c5f0462d82715c0b2be0995b04cab81654c1129e0e94b074a382250c0b0be0985b02c2982213c1b096088430bc1882e07c2f0360b8170bc098175bc27ada08d6b0aeb502759c2bacc13d6502e3784f1b8278da08c5f0c62f0571742b6951f3480ad234789100b2de0996b04cb381658c112be0e95b074ab82254c0b29e0f94d0aca5856528092931d1480aca38565181f28b1c14402ca1812504130d61786902c318561841b0b6178590442985e144170961584a0bc24c6c1202b08c058430ac2085e0c42f036178130262d832d7c196b60cb57065a9816d3c1d6960eb4702da181a55c0929606947024a181a4fc09276069370249983216c190a60b84b02c2183a0ec2f066178210340d81204c09ade04d6e026b68171bc1d8d60ec6702e3181717c1f8ba0ec5b0c62c83b15c278aa05c5307e2883e95a324a80496b0acb50125a40d2ce0f966024b18125840d2ae0f95607caa81a53c0929606947024a182e1ac0b0c60b85b0bc2c81614c1f0a20e84b0bc2185e0c40d03604813024a50225181b0520d821046b50275980b8dc06c6a04e33017188098bc04c5d045a545cd20092b404959044ab0125440929a0494a024a48125201128c04945024a0836164110a20d849044208360c4132d409952750a00124880d0d40885e03c2d01e158110a4048220240e8275bc13ad609d6704eb18129bc2b4dc04a6d02533812994094c604a620252f81296c094b404a570c52b01294c092ce0f966024b281257e2c2bc0495b024ad01255c272ac04953024a90124bc0925c0492d04c3585618c310b609853748208120ac090460481b8a80c81204c0902208d6a04eb30171b8098d404c6602e3101b1780d8ba0695d044ad0225580d2aa0594d044a50125241128c0694507ca20125041b0b20885106c248221041b06209c5f04e2d82715c138a604a5b04d2784292c2148e09a43034af83e578092b6049530aca901a53c092961894a034a383e518092860692f04c2d85614c3109609843084158420a421046e70210340d81204c210580996a04ca93a05000d2540486a0442f01e1680f0ac0885288820b9c1000b0540681d026b78135b809ada09c6f09e3681b1ac1f8d206c6707e3282718e268c209c5f04e2d82715c138a60fb62891b001a5bc1f2dc0f96d034af83e578092b604959024a9856548092a20694f024a58625280d28e0f946024a181a1ac1f0d20f8638803082616c2b0a61884b04c21b980c40d0360481302e2f83b16c1d8ae05c5302d2984693c1d4960ea4708d2181257c092b604957024a781252c0928e049430249182e16c0b0a60e84b0bc218460ac23052118230bc1081206c0902605d6f076b583b59c0bac604a6f025368129ac094d404a670ad33012994094be04a5b0252b81294c092de0f96e024b681257c312bc0495b024ad01255c272ac04953024a90125361c2980492f024970124b4170d6058630742d85e14c2f0820482b0241181206c2f0320481302408b945000dadc06d6d02e368131a40f8ca04c610462c8231440d2da04969034b28125840d2ba0695504ca5026518130d30c0617201882717c118b609c570462984297c134b609a570852981290c0d2be0495b034ab81254c092961394a034a383e518092860692f04c2d86214c1b09608843084158420a421046e10210340d81204c132d408952718a001a4a80b0dc0986a04c33016188090a40d8417082001a0a80d03a09d6f046b582759c11ac609c6f0ae3701b1ac1f8d409c6785a3301b18c1f8c404c5f0262f0131741f6950a348034b78125ac0d2ce04963024ad84e568092b20695707cab01254c092a20694707ca303e514130d61886306c2d82214c1b097090490342183e105c00620681b0240981f17c1d8b607c570762983a97c234b611a570752981e92c092be0495b024ab81254c0929e04947024a181248c310b60e85303c2584e10c230561182908c11b780840903604813074b101e568092440586e04c350261980b0c40685a0f420b78100090440481d03eb783b5ac0face0ed63025378129ac094d404a670c53301298c094be13a5e0252e81295c094aa04a53025290125bc2b2dc0496b024b501259c312cc04963024b101255c1f2ac04955024a6c1c5300925e0492e024968621ac1d0c60785b09c29b7410409056048230240dc18064090260481103e2f83b16c0f8ae0ec53065af832d6c196ae0cb53025a581a57c092b606957024a981a53c09296049430349f86216c1d0a60784b09c218320ec19066dc0210340d81204c1d2c40795a6d8a001a4a80b0dc0986a04c33016188090b40682a0340e81b5bc1fadc0ed6b0c6b501b59c1facc0ed630aeb101f1bc1d8d607c670763181317c098bc04c5d07d2f4109700d2de0496b0c4b501a59c1f2cc04963034af83e5781f2ba0694f07ca701252c092920494309ca1012504310d60e8630342d83e1641f0a70305103c2584e10db20620681b024098125281328d010296b810b60501ae0800c834 16 65535 6 63 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe569c613861f0c0dd13ad37388da34aba34f2270bc7d97ec4d3a9535231d45827750d859b0036006a08d401a8035006808ce099c031884968396801c 0x282ade1cd6b9fab387358c0d6de04b6b035b3812d8c0d6be04b5b035ab812d4c094640f96f0f4b701a5ac1f2d40f967094b301a58c1f2c40f95f0ccaf01a56c1f2b40f9570f4ab01a54c1f2a40492d01c3780e1ac070ce0386301c2f80e16c070ae0385301c1f80e0f4070760383701c1a80e0cc0703e0381d01c0d80e0640702e0381501c0980e0440b2d80496804cb2012580132b807954034924f09c2762f80497803cba0125c0132b80795410c3e00e1c009adc04d6d02e2e8231640f8aa05c5102534812984094aa0385d01c2c80e154070a205d6e04eb501f5980bac40ec6a03e33013178098ba04a5d02524812904070ba0385901c2a80e14407092038419eab78735ae74ace1cd63025b7812dac096ce04b63025af812d6c096ae04b530251d0125be722dc0496b024b501259c252cc04963024b101257c332bc0495b024ad01255e702ac04953024a90124b4070de0386b01c3380e18c070be0385b01c2b80e14c0707e0383d01c1d80e0dc0706a0383301c0f80e074070360381901c0b80e054070260381105eb702f5b4178d40dc6905e3302f184178ac12c5505d2e8129641f4aa04a5105c2e86a164350aa0b85101c0e82f1781b8b20bc5206e2880e068070320381601c088375b81bada0bc6e05e3682f1781b8b20bc5206e2883e9b4094d20fa650253084a58a6a2c01286e0e4368721b0250d212865094310721843b0c00381d9b22f87316e688ae1cc5310d2f87a96c434ae1ea530e52787a92c4348e1ca430e42f87616c390ae1d8530e42787212c3908e1c8430e4178760ac3904e1d82301c0edcd17ee48b765457afa29d6c97eb44b757257aa129d4893e9e4974c247a5921d2856e8c2a74314ba10a1cf84ae6e2460385f01c2d80e15c070a60384f01c2580e11c070860382f01c1580e09c070460381f9980f00e04c0702405d6f0aeb704f5b4138d615c6a09e3481f19c278cc05c6309e3081f15c278ac13c5502cb78265ac132ce0596302caf83e574132b60495904cab83e5540b2a60495104ca781e52c0f28e0994304c3581618c130b61785902c2984e1440f0961384904c2185e1042f0621781b0bc098275bc2badc13d6d04eb384f59411ac615d6204e3384f198278ca08c5f0ae2f0571741d2de0996b04cb383a58c112be0e95b074ab82254c1129e0f94d074a58125241d28e0f945044a1812504130d6fb069074318621841b0b60885306c2586212411086f604177018b1406d7c02607c5f09e2f02716c138a615c5204d2d81e92c1d2be0995b04cab83a54c1329e0794b03ca382650c2725e1392b09c9384e48c130b60e85303c2582610c270561382909c11bb008588036bd01309c1602f5b81bad20bd6206eb08265a81d2c40795a04ca93b450186254bc1220443501616a5c082ec0400241701a0a80d04c0482203c0e84f178278b215c5209e2883a5480f29407946950974904882f09a13845958a64a81024e4812623803c22490500130b8078549181a01f17c278bc09c5b09e2c82714c2b8a413c51074af82656c132ae0e95304ca781e52c0f28e0994304c2d82615c1d0a60784b03c2382610e580632901f9400dc9405e4402609d6f09eb70635b40f8de13c6e09e3681f17c278bc09c5b09e2c82714c2b8a413c5109db14bcd80272de0f96d03cb58125a40f2ce0f96509cb18125841d2be0995b04cab83a54c1329e0794b03ca382650c270dc0786b09c3484e18c270c52d0619083002616c1d0a60784b04c21bac0c584036ba01302e2f82316c138ae05a530452180e8e40b2be0995b04cab81654c1129e0e94b074a382250c2b25e1592b0ac9385648c130b60585306c2582210c2b056158290ac1185e0842f03617813 15 32767 6 63 11 2047 21 2097151
def cc_37_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c60a239c87239fd3f76f0dd096700859cc7642617f235770d4d214ab151c1d42694e74535a84cf8e2bd048ec11d0d4661c196046305122d4438a0ec4420b5018d4040400e040007 0x1d81c01c080235b409ad207d65026b08171b80b8da05c5e02e2901a9b4094d206a6502530826968134ac06a4d0352281e5a6bc2c20786e01c368761b0070d20386501c3100e184070c02181e01c090169881d4b406a3a024b10225780f2b407956044a901a4e80b25a0381d01c0c80e0540702204d6f026b70135b40b8de0ec6b0763381718c0b8be0fc5d0762d8671641d8af5d45502e2983f144094d612a6a0253481a99c1f4cc04a630253081a95c1f4ac0fa550352781292c0d48e04a4305cb581658c172b75c15902ca983e5441d2961a9430349581248c070de0386b01c3380e18c070be0385d01c2d80e164070ae0385501c2980e1440709e0384b01c2380e10c0705e0382b01c1380e08c0703e2181e01c0980e04813ade09d6b04eb382758c096de12b6e025b6812d9c096ca04b63025b1012d7c096b604b5a025ab86ad58096a604a6707d33012994094be19a5e0252d812968094ae1aa56025298129480947e04a3e0251e8265ac252c61a95b04ca98124ec092660492b0f49481248c092420386f01c3580e19c070c60385f01c2d80e15c070a60383f01c1e80e0ec0706e0383501c1980e0bc0705a0382b01c1480e09c0704a0382301c1080e07c3d03c0381301c090269a8134a406a3a024b50225780f2b407956044a90164e80d25a0383d01c1a80e0b4430582181e01c0e876070070320381501c0900e0440702004c5f01e2d80f15c078a612b5f04dad84ad5c136a609b4f04da5826d1c136860695f01cad80e55c072a60694f024a581250c0d27e0493b0349b8124cc250b6128590942987614413096128430d41d8260cc0d03604813026b78135b809ada09c6f0d63681b1ac1f8d206c6707e3282718c338c209c5f04e2d82715c138a606a6f07d3703e9b40d4be0fa5e0252d812964094a612a520252881a93c094961aa4a0352383e918094860696b07cb483e58eb22c20995b094a986a52c132860692b0249180e1bc1f0dc0386dac03600e1ac070d20386701c3280e18c070c40386101c3000e17c070b60385701c2980e13c070960384701c2180e0bc0705a0382b01c1380e094070460381f10c0f00e04c0702405d6e046b501f5980bac405c6e02e31013178098ba04a6a04d33012974094b204a550252881292409482079590f4a880e174070b20385501c2887a0780702405c5f0762d83b15c0b8a604a5f0252d812968094ae12a560252781292c0948e04a4302caf80e56c072ae0395308ca783a52c1d28e119430249780e4ac0724e0392305c2d81614c1d0961a8430241581208c230361d81908c098460440bade0ed6b076b381758c096de04b6d025b5812da8096ce12b66025b2812d7c096b604b57025a98129bc1f4dc04a6d0252f866978094b604a5a0252bd58958094a604a520251f8128f80947a0b96b02cb183a56c352a60493b024998124ac3d252049230249080e1bc070d60386701c3180e17c070b60385701c2980e0fc070760383701c1980e0bc0705a0382b01c1500e0a407050038270241300e096aa0480382301c1080e07c3d03c0381301c0902717c118b609c5704629866d7c136b609b570cda9812d3c0769603b4701da181a57c092b606957024a981252c0d28e0494301c9f80e4ec0d26e0393304c2d86a14c1b096088430cc1d8720e433066198310340d81204c13ade08d6b04eb382358c138de1ac6e0363583f1a8138ce12c660363183f188098be04c5e0262e81a9bc094d606a670253181296c334b404a590352b83e958094a604a510352383e9181f48a0996b0d4b183656c112a60d94b0e4a481a50c1f2820692b0249180e1bc070d60386701c3180e17c070b60385701c2980e13c0709a0384b01c2500e124070900384707c2300e116a60880384301c2080e0bc0705a0382b01c1380e094070460381f0e40f00e04c0702404d6e026b68171b40f8ca05c5d0462c81f1540b8a204a6a02534816998094c204a5d0252d012964094b005a560252a812944172d20596105cac816544070ba0385901c2a80e1441703c0381203e2f83b16c0f8ae0ec530252f81296c094b404a570d52b01294c0949e19a4e0252381290c094840e95f08cad84655c1d2a60394f01ca581e51c072860492f01c9580e49c072461a85b0742981e12c330860482b0241184606c3b0321181308c0881f5bc1dad607d67076b1812dbc096d604b6a025b386ad98096c604b5f0cdaf012d74096ae04b55025a9812d48094df5126e025358129a8094ce12a6602531812988094ae0fa560252a8128fc0947c04a3d0d4b583a58c0f2b6199530249d8124cc092561e92902491812484070de0386b01c3380e18c070be0385b01c2b80e14c0707e0383b01c1b80e0cc0705e0382d01c1580e0a8070520382801c138120980704b5002401c1180e0840703e1e81e01c0980e0480bada07d6502e370171b4118bc04c5a0262b0171480b4da05a6a02d3301a9940b49a05a4a025248169180d48a0fa440252082e5a40b2c20b94902ca080e134070940384901c240161180708a1d84401c2082e078070240ea6203d2d01a8e80b2dc0996a04cb3016588092b40693a0349680e074070320381501c0881b5bc1fadc0ed6b096b501b59c1facc0ed63a72b101f1bc1d8d607c670763181317c098bc04c5d035378129ac354d406a6707d3301298c0d4be0fa5e07d2e81a93c1f49c04a4b0252481290c3348404a410d4b583a58c0d2b60f95907ca9d345440f296199430349581248c070de0386b01c3380e18c070be0385d01c2d80e164070ae0385501c2980e1440709e0384b01c2380e10c0705e0382b01c1380e08c0703e2181e01c0980e04813ade08d6b04eb382358c096de04b6b025b3812d8c096be04b5d025ad812d68096ae19b56025aa8129bc354dc04a6b0253501299c254cc04a630253101297c1f4bc04a5d0251f8128f80947a0996b0d4b183656c112a60493b024998124ac39252049230249080e1bc070d60386701c3180e17c070b60385701c2980e0fc0707a0383b01c1b80e0d4070660382f01c1680e0ac070520382701c1280e08c070420381f0e40f00e04c0702409d6f04eb584b5a413ace09d630d6b082edbc136d609b6705db1826d7c356b61ab5704da984a988354b40995f0ccaf02656c252b4099570d4ab02654c252a40b93f0249f0264ec1f2740b93707c9b0264cc092641292d01c3780e1ac070ce0386301c2f80e16c070ae0385301c1f80e0ec0706e0383301c0f80e074070360381901c0b80e0540702603811046b501f5a40b8dc07c6902e3101f1840b8bc05c5d0352e8129640d4aa04a510d52681e914132d407952094a801e5080f0bc0385d0ec2e00e164070aa0385201c2880e1400709a038450949c0125300b27005930a402600e1000bade0ed6b0e6b483b59c0bac61cd6102db784adac256ce05b630d5af83ad6c1d6ae1ab530953506a9481d2be1995e02cadd105681d2af4915602ca98665483d27e0493e02c9d83e4ea8e26e0f93602c998124c82525a0386f01c3580e19c070c60385f01c2d80e15c070a60383f01c1d80e0dc070660381f01c0e80e06c070320381701c0a80e04c070220bd6e03eb68269a80f4b40796d03cb50265980f2ca0795a03c9681f5a40bac205a6a03d290165b80b2da0795602caa8124f80b27406936024990164b40703a0381901c0a80e0440fadf4556e06eb581f59c1bac61cd62075b786adac356ce0eb6306daf81ed6c0f6ae0db530d5350669481b2de1c96e03cb584a5a81b2ce1296603cb1d105881b27e0493e03c9d83e4e81b26e0f93603c998124c83325a0386f01c3580e19c070c60385f01c2d80e15c070a60383f01c1d80e0dc070660381f01c0e80e06c070320381701c0a80e04c0702209d6f0d6b70235ac13ace08d630ceb106adbc136d609b670d5b1822d7c336b619b57045a986a988334b40996f0d4b70225ac252d409967094b302258c332c41993f0249f0224ec1f2741993707c9b0224cc092641992d01c3780e1ac070ce0386301c2f80e16c070ae0385301c1f80e0ec0706e0383301c0f80e074070360381901c0b80e054070260381102cb601a5a0132c805960024925009c03d2f80697803cba01a5c0430f803870 18 262143 7 127 11 2047 21 2097151
def cc_37_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb09bd761eb7095b80adc05621ab1015880a985cf8aa476b03417160b8609a63ad300690134801a400d2006841b3e09990cb72b5350a0f18da5a5ca126108e29c50420050 0x7d6f02eb701f5ac13ad407d6703eb301f58c0bac407c6f03e3583b1a80f8ce07c6603e3181317c098bc04c5d075b783ad9c0f6be0cb5d03dab81ed540f69e11b4d03da381ed14094de04a6b0253381298c094be04a5d0252781292c0949204a43025208128ec0946e0386b01c3180e16c070b20385301c2880e12c070920384301c2080e0ee700741383601c1580e08c0b8d809c6804e320171800f8b008c50065b20231701d8b00cc54046280331f00f8f007c74bda385e85c0070e007c6804630017172f08b00cc5402e28032d50094b00fa54bb8ac00e162faadf7c56bbcab3dd958c198de05c6e066358271a8198ce09c6606631817188198be08c5e0662d81f168198ae07c5606629823148196cc04b4e025378129ac094ce04a630252f81296c094ae04a530251c8124a8070d60386301c2d80e14c070960384901c2180e1040705603823ceab7e655af0eacf8256308e3784719c238be11c57025b7812dac096ce04b63025af812d6c096ae04b53025a5812d1c094740496fc08b70125ac092d404967c00b301258c092c40495fbf8af01256c092b404957bf0ab01254c092a40494b024a501251eea28c0492d01c3580e18c070b60385301c25cdc1295c08c0383b01c1980e06c070320381301c088175bc33adc19d6d04e3584b1a8338d207c670963301718c338c207c570962b04b1540b4de09a6b04d3381698c0b4be0fa5d04d2d812964134ae0fa5502d298129441349e07a4b03d2382690c132d60596304cad86a5640b2a74415103ca5d14524132861a941a0895cf448c070de0386b01c3380e18c070be0385d01c2d80e164070ae0385501c2980e1440709e0384b01c2380e10c0705e0382b01c1380e08c0703f3601e01c0980e04813ade12d6e0ceb682759c25aca08d63096b102719c258cc12c650462f867178258ba0ea6f04d3582699c1d4c608a5f0752d83a95c114a608a4f07d2683a92c094920ea4707d2282290c094820996b094b483a58c392c20d95b044a983652c3929208943094a08724ac392460386f01c3580e19c070c60385f01c2d80e15c070a60384f01c2680e12c070920384701c2280e10c070820382f01c1580e09c070460381f0e40f00e04c070241282c01c0e02f5b81bad20bd6206eb08269a81d4c407a5a04d295008ea784640896a02cad0124f80d274069360249901e4b40705b3502c01c1080e082e203c0381d0ec0e00e0640702a0381201c0880e040070516f024b61a45ac0f0070600995c03caa04b178258b212c520ce2880e0780703a07c5f0962f02716c258b209c53096290671441d4be09a5b04d2b83a94c1349e07a4b03d2382690c132b609957074a981e52c0f28e09943b7097db44aed424f6912301c2f80e16c070ae0385301c2780e12c0708e0384301c1780e0ac0704e0382301c0fda0078070360381701c0980e048138be03c5b01e2b80f14c0f6be03b5b01dab80ed4c0f69e09b4b04da184a57c252b612957094a983a53c1329609947074a18264fc0f2760793704c9984a16c250b2128530ec2882612c1d0860783b04c1988606c4302609d6f096b704b5b40f8de12c6e0d63681f17c258bc09c5b0962c82714c258a419c510953783e9b40f4d604a6903d3383e994254c604a610752f82696c134ae0ea5304d2781e92c0f48e09a43094b701e5ac252d212963094b15c0586ce2c00995b074a981e52c132873f12b9d09180e1bc250dc0386db303600e1ac070d20386701c3280e18c070c40386101c3000e17c070b60385701c2980e13c070960384701c2180e0bc070560382701c1180e07e6803c0381301c0901717c118b609c5702daf822d3c0b4be09a5b04d2b81694c1149e0ea4b0752382290c1947e0ca3b0651b8328cc132b60595306ca582250c192760c93308c9584648c070be0385b01c2b80e14c0709e0384b01c2380e10c0707e0383b01c1d00e0cc0705e0382b01c1380e08c0703e1c81e01c0980e0480b8be08c5b04e2b81297c094b604a570252981293c0949604a470252182656c0b2a60d94b044a18124ac092460385f01c2d80e15c070a60384f01c2580e11c070860382f01c1580e09c070460381f0e40f00e04c0702405c5f0462d82715c0b6be09b5b035ab816d4c0d69e0eb4b035a3822d0c132b60595306ca582250c0d2760f93301c2f80e16c070ae0385301c2780e12c0708e0384301c1f80e0ec0706e0383301c0f872078070260381202e2f82316c138ae05a5f04d2d82695c0b4a608a4f0752583a91c114860595f04cad81654c1129e0d94b044a182e4bc392560b9270e49180e17c070b60385701c2980e13c070960384701c2180e0bc070560382701c1180e07c3903c0381b01c0b80e04c0702405c5f0462d82715c0b6be03b5b01dab80ed4c1169e03b4b01da380ed0c0b2be0995b04cab81654c1129e0e94b074a382250c3327e1993b0cc9b8664cc130b60585306c2582210c330761c8390cc198660c4390361c81302eb78675b411ad612d6a04eb384b59833aca05c6f0d6370671b4118be12c5e0962e866d1ac868805a6f04d3582699c0b4c608a5f0752d83a95c114a605a4f07d2686692c3349404a49b192406691c3348c0fa45b112201690c094820996b0d4b481658c392c20d95b0e4ac82254c332a20b94b0cca5072526c22901994602ca1866504392561c92301c3780e1ac070ce0386301c2f80e16c070ae0385301c2780e134070960384a01c2480e1200708e1984601c22d80110070860384101c1780e0ac0704e0382301c0f8720780702603812 17 131071 7 127 11 2047 21 2097151
def cc_37_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x87367c2c7b437b4079486d706a8b6a416a406983698068845fe35f425dc65dc0599158c358c056c8560355c1540746f542523b9b3b8036d328f81c330eb6003a 0x3b8adfd956be4ab3f1958f868dfc1467df22fef115c0d6de04b6b035b3812d8c0d6be04b5b035ab812d4c0969606b47db9250128c83d2dfb616e034b5ed45a83d2cfb4166034b1ecc5883d2bfb215e034adec45683d2afb0156034a9ebc5480d297a614a07ca3e7c5180925a0386b01c3180e16c070a60384b9f0252fc118070760383301c0d80e064070260381105f3f02f9f417af40dd7905ebb02f5c417acd9a56505e36847194096da04b69025b2812d84094740597e024bd0265d8092e40596e024b68165b0092d404969024b4026598092ca09964024b1012584092c00895e024ad01e558092a40494abe8a30124b4070d2038619e82505e1180703203811044ae01e5500d2499c270cd8be0125e00f2e804970044ae01e550070e00be7e06f3e8379d417ce59a57606eba82f5b817ada0dc5d08e2a812d74096b204b55025a88128e80b2fc0497a04cbb0125c8112dc0496d044b60125a80f2cc04965074b2012588112bc0495d044ae012568092b20495806cab0125541d2a804952024a8812540092957c1460249680e164070a21c84a5f02300e064070220de7c05ebe6445f0092f007974024b80265700f2a807924c683e6281c3280400985c03c2a01e093284680995c03caa01e49017adc0dd6905eb10375840947a04a3a0251b65c8d40b2dc0496a04cb3012588112bc0495d04cae0125680f2ac0495503caa012548092957a146cb0970124b409254079260249281a490092453c04a5e0236540bb260440381901c088171b0098c004e7c02e36013183222e18c07cc48380235b409ad204d65026b08171b4098d204c6502630832db4196ca04a65c78b10124a8070d2038619d81d2ec0d8130980784403c0a00f9f31a2e18c07c0243c01e1d0090e00984c03c220265700f2a807924026306289c3122f80497803cba0125c0132b80795406f3f0379f417afc0bd7d05eb70375a417ac40dd6108e3e8471d4096fa04b79025ba812dc7304e5922700251d6405f8092fb8e17c024bd0125e4092f007976024ba81e5d0092e404971024b80165b8092d409966024b1022578092ba0995c024ad01e558092aa07954024a901252af228c0492dc583f00e1e7100e40387101c384e81297408c0381901c0881a9280b2dc0496a04cb3012588112bc0495a03cab0125480d29c0494d0249d03e4d80925a0f83a07c1b00e0640702204a3d0251d0128d81746a0596e024b5026598092c40895e024ad01e558092a40494abb8a302e4b80925a0492a02c930124940b248049220e42505e1181705c0b82201c0c80e04417ad40bd6602e370131a8098cc04c620462f013168098ac04c52065a6832d140949b8414a0249500e124070821c83a0bc1b02f9f417cf40be7606f3a82f5f817afa0dd6e05eb682f174178b40bc5608e2a847150096ba04b5a025ac812d60176ac04b55c31aa012d44174b5852580251d0165f8092f409976024b90225b8092d407966024b1016578092ba0595c024ad012564092b00b956024aae0c550092a404951024a801252aec28c0492d05c2d00e164070b00b85601c288721282f08c0381901c088135bc09adc04d6d02e378171ac0b8ce05c6302e2f8171740b8b608c5902e2b81f1540b8a605c5102db7816db40b6ce11b6502daf816d740b6ae0cb55075a783ad1c094d604a690253381298c094c204a570252a81293c0949604a47025218128ec0946e0386b01c3180e16c070b20385301c2880e12c070860383b9c81d0560d80705603823026b78135b809ada09c6f03e368271ac118d209c6703e3282718c118c209c5f04e2d82715c138a609b6f065b6826d9c136ca09b5f08dae826d5c136aa09b4f04da38129bc094da04a5f0252d812964094a604a510252781292c0948e04a430251d8128dc130dc0386b01c3480e18c130c40386101c3000e16c070a60384b01c2180e0ec25074b103601c1580e08c11ade08d6b046b502359c13acc08d63046378171b8118d608c6a04633827198118c605c620262f813178098ba09b6f04db3822d7c116ba08b5708daa822d3c1169a08b47065a28129bc094d604a670253181296c094b204a57025298129440948e04a450251d8128dc070d60386301c2d80e164070a60385101c2582212807092038480442300e10c070820383b0cc1d2bc0d80705603823 16 65535 6 63 11 2047 21 2097151
def cc_37_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3aaa28497eb97c097c09685948887f37af46df461b1557149313cf12ff422f421462044200120001e861e021dc11b0b102c0f040e040e000c470c400a090028 0x5ebf0375eb7eaec0bd7206e330371580d6da06b65035ae836d68096b204b5806dab01ad540d6a804b510251903a5f8132f409976074b90225b80f2d407966044b10225781b2ba0895c06cad01a5640d2b00d95607caa87a550112a406951034a80124b4070b20385101c0c80e044132b806958074aa01a54017cfdbd67a08f3b02f9c8238ec0dc6e06e2f03edb80d6da06b6c025b481ad94236c404b61025b001ad740d6aa04a32074bf0265e8132ec0e97208cb703e5b43d2d80796a034b481a5a00f2cc0f96503cb203e5880d2c206960044af01e5680f2ac089520249680e1a4070c20381901c0887a9f00d4e01697c064b800e1c0198a804b58035aa01a9603d4a80c9580b4aa00e16376adfba56bdcab3ee158c0d6de04b6b035b3812d8c0d6be04b5b035ab812d4c096920fa6f0353583e99c0d4c60fa5f0352d83e95c0d4a60fa4508cb78325ac232ce0c96308caf83256c232ae0c9530249f8124f82327a0693707c9a8124cc092640492b0249500e1ac070c60385b01c2980e0ec070660382b01c11846078070360381308c090175bc0badc05d6d02e378171ac0b8ce05c6302e2f8171740b8b608c5902e2b81f1540b8a605c5102db7816d9c0b6be05b5d02dab832d541d69e0eb4702d378169b4094d605a670353281296c094b206a4f0252581a91c0948604a3b0351b80e1ac070c60385b02c2d00e164070b00585601c2980e144070960384301c1d87a0e82b06c0382b01c118275bc13ad609d6704eb18271bc138ce09c5f04e2b81adbc096d604b63035af812d6c0d6ae04b53025a581ad1c0d2ce09966034b281a57c112bc0695b034ad01a55c0f2ac06953034a901a52c0d29406947064a301a4dc0d26c069350349680e1ac070c60385b01c2980e12c1f0940f84601c1d80e0cc070360681a01c0c80e0600d02c0381301c0881b5bc0dadc06d6d04e3781f1b4138d608c6904e3381f194138c608c6104e2f82716c138ae09c5304db7832db4136ce09b6504daf826d5c1369e09b47025318129840d4be06a5d0352b81a954094a606a4f0252581a91c0948604a3b0351b80e1ac070d20386301c3080e16c070a60384b01c2180e0ec25074c103601c1580e08c0bade05d6b02eb381758c0b8de05c670762f83b15c096d605b67025b181ad7c096b606b57025a9812d2c0d68e0596f02cb70165b40b2be0895e02cad8165680b2ae0795602ca98165480b2960594a02ca38325180b26e0693602c9a8164b4070d60386301c2d80e14c070960f84a07c2300e0ec070660381b01c0c80e04c0702208d6f046b582359c11ac608c6f02e370231ac118d408c6704e3302318c0b8c406c5f0362f01b174136de09b67045af822d5c1169e08b4d045a3832d140d4de04a6b0353381298c0d4be06a5d0252d81a95c0d4aa04a4b025248128ec0d46e0386b01c3180e16c070a60384b01c2480e10c070820383b0cc1d3000d8070560382303eb781f5ac0face07d630763783b19c0f8be07c57035b7812dac0d6ce04b63035af812d6c096a604b4b035a381a5bc0b2dc0696b034b501a59c132cc0696302cb101a55c0f2ac06955034a581a5280d28e0c9460349b81a4d80d26a0692d01c3580e18c070b60385301c2583e1281f08c0383b01c1980e06c070320381301c0881f5bc0badc07d6b04eb501f59c0facc07d6302eb101f1bc0f8d607c6703e3181b17c0d8bc06c5d075b783ad9c0f6be0cb5d03dab81ed540f69e07b47035378129ac0d4ce04a63025298129440d49e06a4d0352381a9140948604a3b0351b80e1ac070c60785e01c2d80e164070a60785201c2880e140070960384301c1d87a0e82706c0382b01c118235bc11ad608d67046b18271bc138ce08c5f0462b81adbc096d606b67025b1812d6c0d6ae04b53025a581ad1c0d2de0596e034b581a5a80d2ce09966034b18165880d2be0895e034ae81a52c0d29406947064a301a4dc0d26c069350349680e1ac070c60385b01c2980e12c1f0940f84601c1d80e0cc070360681a01c0c80e0600d02c0381301c088165b00d2d00996402cb00225700f2a80895c034ac03a5500d2a007924d61386ac5f00d2f007974034b800e1c00f4a80592402524033150096b006b54d492c0225b00f2c80595c034ac6a05500b2a003858d72b7eb55af54acfa7563035b7812dac0d6ce04b63035af812d6c0d6ae04b53025a481a5bc0b2dc0696b034b501a59c132cc0696302cb101a57c112bc0695b034ad01a55c0f2ac06953034a901a5140d26e069360349a81a4b4070d60386301c2d80e14c070760383301c0d80e064070260381102e360271a0138c805c600462e03b160198a808c500663e01f1e00f8e80fc70065be68c5c0070e005c5c07e2c0331500b8a00cb540252c01a953422b003858d2ab7e915af44acfa0563066378171b8198d609c6a06633827198198c605c620662f823178198b607c5a0662b81f158198a608c52035a701a9bc094d606a670253181a97c094b606a570252981a8d4070d60386301c2d80e14c070960384901c2180e1040705603823 16 65535 6 63 11 2047 21 2097151
def cc_37_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xedd7a8cef76de81ba0d47b67c4cf809f013d06780c6e18d811712262448189010c1a160c2c0830ad4c97eaa89d34f26804c430e2a190c07ac0c08006 0x235bc08d6b02359c08d63026dbc09b6b026d9c09b63022d7c08b5b022d5c08b530225bc0596e0225ac0896a02259c0996602258c0596202257c0895e022574089450224fc0493e0224ec0693a0224dc069360224cc049320224b40386b00e18c0385b00e14c0383b00e0cc0381b00e0640381300e0460756f8115adf65677cd58df036f046dadee367046d8deb35f046d6de9357046d4de23496dc8e81696f05a5b80c96b7845a81696705a5980c9637805881695f05a5780c95b77c5681695705a5580c9537785481193f0124f80c93b6984e81193705a4d80c9330124c80386b00e18c0385b00e14c0383b00e0cc1681e00e06c0381900e04c1681200e0440381002f9f80be7d02f5e80dd7902f5d80bd7102f599da56502f1b411c6501adb404b6901ad9404b616ec92804a320165f80997a0265d8059720165b80b96d0165b00996a01a5a4069680265981e9650265900596201a584059600225780795a01e558089526b8529a51460124b40386900e1854104a05e1180381900e0440492476c9c01e97c01a5e00797401a5c00387002f9f80de7d0379d40be727695d80dd7502f5b80bd6d03717411c5501ad7404b5901ad5404b516e892804a320165f80997a0265d8059720225b80796a01e598089620225780d95d0225700d95a01a564069580365581e95503a5500895201a544069506b4529a41460124b40385900e1441c84a3141180381900e0440de7c02f5f1d227c01e9e007a746589c00492473c1f1cc07001e4900792402f5b80dd6902f5880dd610169b809a6a02699805a6202297807a5a01e95808a526b0929a32460325280c9460124f9d713d7584d40493201e4b40492a0124a40492601e494049246584854004a30c1180382900e085d501e75004806e7c7485c1ce07c07a1c19627007a5f01087c72c1c00481400f9f1cf1707381f00787801e1d010870012491cc27007a5f00797801e5d1cb1700379f80de7d02f5f80bd7d02f5b80dd6902f5880dd610471f411c7501adf404b7901add404b717609c9d32706e492804a327445f81e97d07a5f00797a01a5e40697801e5d81e97501e5d1d017201a5c4069700165b80996a026598059620225780795a01e558089526a8529a21460124b5cd07e00e1e5ca07200e1c4038704fc128c204600e06403811046d3811b4203292804a320165b80996a026598059620225780795a01e558089520465380c94a032518119420124b41184a0461180381900e04405a6e0269a809a6601698808a5e01e96807a56022949a924a6849180c94a02e5180493e02e4f40b9350124c80592d0124a804929012498059250124900b9210721281784600e0a40382102e0780b81202f9f40be7a02f9d80de7502f5f80bd7d0375b80bd6d02f1740bc5a02f15811c5572115006b5d02ed6804b59012d600bb5601ad5406b54012d440ba5a71c961b824a0128c80597e0265e8099760165c80896e01e5a8079660225880595e02e5740595c02e5680695901a5600b95607a5541e95401654806951016541a714a6805180492d02e1680385900e1600b85600e1441c84a05e1180381900e044049247149c01e97c01a5e00797401a5c00387002f5b40dd697115940bd6102f1d80bc6601adf406b7501adb40bb6a012da404b6802ed9806b6501ad9004b610128c80597e0265e8099760165c80596e02e5b40596c02e5a80696901a5a00b96603e5941e964016588069610165800995e03a5680e9560265480492d00e1a40386100e0640381101e5b00696802659006960026570079547095f40dd790475d40dd7102f1f80bc6e0471580fb7e01adf406b7c012de406b75046dc804b71012dc006b6d01ad9404a320465f80f97d07a5f00997a01a5e4069780265d80f9750265d00f97201a5c4069700165b80996a026598059620265780e95a03a558099520124b40387900e1c40381900e044049247009c01e97c01a5e00997401a5c003870 15 32767 6 63 11 2047 22 4194303
def cc_37_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a4099c292dc91c491818fc78f428d8781327c5376586878684066875aef59074c344bc14a463df23c8530713040304030012f042f002d08207315ab0aeb002b 0x1fe04404e0b00bd6e0375a40bd62037585e63490169b809a6a02699805a6202297807a5a01e95808a520128f9ac23a05a8d804a328045140693a01a4d80792d05a0b80382905a0880382100e081ff01e7f40481697c0321f01487000e0401296800f9f1fa17005a1f00787801e1d00c87004a1a01382c00e081f827005a5f00797801e5d01497004e070038100379f80de7d02f5f80bd7d02f5b80dd6902f5880dd6103edf404b7903edd404b71794d26032727f09c1b923a05a5f81697d05a5f00797a0325e40797801e5d81697501e5d1fb1720325c40c9700165b80996a026598059620225780795a01e558089520124f9aa13a05a4d8049327e41f8038797dc1c80387100e1c01681e00e0641681200e0440381003ed3806a4a0165b80996a026598059620225780795a01e5580895203e5380694a01a5180f94205a0780381905a0480381100e041e43490169b809a6a02699805a6202297807a5a01e95808a520128f9a923a05a8d804a3202e5140693a01a4d80592d05a0b80382905a0880382100e0800b81e02e0480be7d02f9e80be760379d40bd7e02f5f40dd6e02f5b40bc560331500bb5d02ed6804b59046d600bb5603ed55f5354012d45e334902e969f42586e08e80597e0265e8099760165c80896e01e5a8079660225880595e02e5740595c02e5680c9590325600b95605a554169540165480b9510165400493e69c4e8169360124c80b85a00e1640385802e1580385105a0780381905a0480381100e041f227005a5f00797801e5d00c97000e1c0038100139f804e7d02f5b40dd697c55940bd6102f1980cc6402ede804b7902edd804b7102ed980fb65012d2406a3a0165f80997a0265d8059720165b80b96d0165b00b96a0325a40c96802e5981196505a5900596202e584059600265780e95a03a558099520124f80693a01a4d80493200e1a403861046078038190460480381100e0400796c0265a00996401e5800995c01e550038100139f804e7d7bd5f40dd7903f5d40dd7103f1f80cc7c02edf80bb7d02edb804b6902ed8804b61046d680fb56012d2406a3a03e5f81197d05a5f00697a0325e40697801a5d80f97501a5d00f9720325c40c9700165b80996a026598059620265780e95a03a558099520124f80693a01a4d80493203e1f80387903e1c80387100e1c01181e00e0641181200e0440381000e081ed27005a5f0099780265d00c97000e0400bd7e0375e9ec57602f5c804d6e0135b40dc560331500db6a012da40db66012d840db5603ed5404b4901a8e80e97e0265e80997603a5c80896e01e5a8079660225880695e0365740695c0365680c9590325600d9560465541695401a5480c95101a5400493e01a4e8069360124c80d85a00e1640385803615803851046078038190460480381100e0400995c0325600e9540265400381002f9f9ea67a03f9d80be720135b804d6d03f1b80cc6c046de80fb76036db80db6d036d7804b59036d4804b51012d2406a3a03a5f80997a0265d80e97203e5b81196d05a5b00696a0325a40696801a5980f96501a5900f9620325840c9600225780795a01e558089520124f80693a01a4d80493200e1a403861046078038190460480381100e040069447989c01697c0325c0038700131600fc54012d600fb547909600c95805a550038587a15bde756b79559de35630131bc04c6b01319c04c6301317c04c5b01315c04c53012dbc04b6b012d9c04b63012d7c04b5b012d5c04b5301292804a3a0325bc0c96b03259c0c96303257c0c95b03255c0c95301253c0494d01252c0494a01251c049460325140493b0124e80386b00e18c0385b00e14c0384b00e10c0383b00e0cc0c81e00e06c0381303204809d6f0275ac09d6702758c09b6f026dac09b67026d8c09b5f026d6c09b57026d4c099670265980996502657c0895e02656c0795a02655c0795602654c089520265140993f0124f80993b01a4e80993701a4d8099330124c80992d00e1ac0386300e16c0385300e0ec0383300e06c0381900e04c038110175bc05d6b01759c05d63016dbc05b6b016d9c05b6303ad7c0eb5b03ad5c0eb530165bc0596e0165b40595f0225780595b0165680595701e55805953016548059450164fc0493e0164ec0593a0164dc069360164cc049320164b40386b00e18c0385b00e14c0383b00e0cc0381b00e0640381300e04407d6f01f5ac07d6701f58c0eb6f03adac0eb6703ad8c07b5f01ed6c07b5701ed4c0796f0165b80796b01e5a807967026598079630165880795701e5580795501e5140793f0124f80793b01a4e80793701a4d8079330124c80792d00e1ac0386300e16c0385300e0ec0383300e06c0381900e04c03811 16 65535 6 63 11 2047 22 4194303
def cc_37_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d008d0083a674bc73846c1e61e96103604354af53c353815341528351c350c445ec383738003800378229791b78102d0fc10e0702ed00c800c0008100800002 0x1717c05c5b01715c05b5f016d5c08b4f022d1c05a5f01696c05a5701694c08a4f02292c08a4702290e1e23b8748dc0595302250c0b93b02e4dc0b92f02e4ac0b92702e48c0385b00e14c0384b00e10c0383b0660e81583600e0ac0382302e0780381b00e04c0b8120175bc05d6b01759c05c6f01719c08c5f02315c05b6f016dac05b67016d8c08b5f022d6c08b57022d4e2334b884d1c0596f0165b80596d01657c0895e0165740594d01652c0594a01651c0c946016516201440164fc0493e0164f40493c0164ec0593a0164dc069360164d61f1340164cc049320164b61c12c00e1ac0386300e16c0385300e12c1984a0561180383b00e0cc0381b0160680381900e0600581600e04c038110125201193c01a4d0038480279f808e720275f809d7a0275d809d720271d808c6e02317a1a35d012d6612355012d4409a720229a80997e0225e8099760225c8089490225201193e0224ea0f1360224c80892d00e1640385100e064038110275bc08d6b02759c08d630331bc05c6e0271ac09c6a02719c09c6603318c05c62026d9808b5e022d3811a6f0269ac09a6704698c08a5f04696c11a5702294c0ca4f01a9340ca4b0129240ca4701a9140ca430129040386b00e18c0385b00e14c0384b00e1240384300e1040382b00e08c089580225400693401a5500c94400e16009e7e0239c804c7a0271d808c6e01318804c5a85d15809b7e012de809b76012dc807b66012d6a16356012d3804b4d0269c808a6a0265f80897a0265d80897202256811956012528089490225200494601250804941012500049360224d4069340224b41985a3c81580384900e1040483a00e0e4038380120d80383100e064038110325500493c3c41500384884c5700494c0224e00493001a560089500124f004b58032d2006a5c01294009e7e0239c809c7e0271e809c760271c804c6a85116a12456026de809b76022db808b62844d6a10356022d3808b4d0269c808a6a0265f80897a0265d80897202256a0f1560125380494d0125300493e01a4e80893901a4e0049320224c4089300224b41985a3c01580384900e1040383900e0c40381900e04409d6f0235ac09d6702358c0fc6f02719c08c5f03f15c06b6f016db806b6b026da806b6701ad9806b63016d8804b5b012d6806b4b032d2806b4701ad1806a6f0129ac09a6a01a99c06a6601298c06a5f01a97804a5b01294c08a5201292c0fa4a01a91c06a4601a8fc06a3e01a8f40386b00e18c0385b00e14c0384b03e1280f84600e0ec0383900e0cc0383100e0ac0382900e08c0382182c5700895001f5bc07d6e01f5ac07d6701f58c08d620271bc09c6701f17c07c57026dbc09b6b026d9c09b6301ed7c07b5b01ed5c07b53830d2e0a34701e9bc09a6e01e9ac07a6701e98c07a6201e92c07a4701e8fc07a3b01e8dc07a330225bc0896b0225a8089670265980896302252c089470224fc0893b0224dc0893300e1ac0386300e16c0385300e12c1984a04e1180383b00e0cc0382b00e08c0381b00e04c09d6f9955b808d6b02759c08d6399158a6146f02719c08c5f97d15e5c36f026dac09b67960d8c08b5f954d6e53357022d4e4f34b90cd1e3b2628249680996f8e05b80896b8d05a8099678905980896386c5880894b77852a1914786051a1513f0124f80893b6bc4ea0e1378344d8089330124ca0912d00e1ac0386300e16c0385300e12d4204a3bc1180383b00e0cc0381b00e0640381300e0440be7e02f9f40bd7a0375e40bd7602f5c40bd668155940bb6d012da40fb65012d85e83496ec8e80597e0265e8099760165c80596e02e5b40596c0265a80c9690265a00996605a594099640165880b9610165800895e01e568079560225480493e6b84e8169360124c80386900e1841681e00e0641681200e0440381000e0820627005a5f00797801e5d00c97000e1c00381002f9f80de7d0379d40be728155d80dd7502f5b80bd6d036d7404b5903ed5404b5179cd25ba23a0165f80997a0265d8059720225b80796a01e598089620225780d95d0225700d95a0325640c9580365581695503a55008952032544089500124f9ad13a05a4d80493200e1640385105a0780381905a0480381100e0400de7c02f5f016a7c01e9e007a747e81f1f807000e082023408001101282c 16 65535 6 63 11 2047 22 4194303
def cc_37_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf80cf01cd04a8c9a684a4848b338806878184866a35640c608760805d865d805d805d015d005d005b835b015b005a025902442a25bd210921001c890d1f001a 0x23e5608fd9c23d15c0225422e1240175bc05d6e0235ac08d6902759c05d6301758808d6190958005c6f02719c08c5f02715c05b6f026dac09b67016d8c08b5f026d6c09b57022d4e4034b8f0d1c08a5f02697405a5b01e96809a5701e9580ea5501694c05a4b03a91c0ea3f0168ec0ea370168cc0596f0265b40896b0265a8099670265980996501658c0894b02651c0993f0224ec099370224cc0592f01e4b40892b0264a80992703a498099258944900592300e1ac0386300e16c0385300e12c1a84a0621180383b00e0cc0382b00e08c0381b00e04c05a6c0129a009a6401298005c6c0271a006c6401718005d6f0175b805d6d0171ac08c6901719c05c6301718405c5701f15405b6f016db405b67026d9405b5f016d7405b57026d5408b4f026d1c05a6f0169ac05a6701698c05a5f01697405a5b01296405a5701a95405a5301294408a4f02692c09a4702290e3a23b8e48dc0386b00e18c0385b00e1640385300e1440384b00e10c0383b06a0e81583600e0ac03823012530069440124f00893803e4d00493000e1223615c01a560069540225400493c01a4d008d6f0275b808d6702358c08d620271bc09c6702317c08c57026dbc09b6b026d9c09b63022d7c08b5b022d5c08b538dcd2e3534702698808a5a02259c099660225940895f0225780895d02252c0894a02251c0c9460224fc0493e0224ec0693a0224dc069360224cc049320224b40386b00e18c0385b00e14c0384b04a128f604600e0ec0383300e06c0381900e04c038110275b80bd6d0171b808c5902314409b5601a9b406a650265880994a0261b8098620331f00fa7c0129e009a740129c22f17000e1c006c7c0271e006c748c51c22e17000e1c0038108b09322b24000e100038288a0d20038300225700595401717c05c5e01f16c07c5901714c05c5201f14405b5f026d5c07b4f01ed1c05a5f02696c09a5701694c07a4f01e92c07a4701e90e2f23b8b88dc0895b01652e2d13b8a84de2912f6584ae2712789848c0385b00e14c0384b00e10c0383b04a0e81383600e0ac0382304e0780381b00e04c128120235bc08d6e0235b409c6f0271b805c6d02717c09c5e02316c08c5902314c09c5202314409b6f032db409b67026d9409b5f8ccd7409b57026d5408b4f026d1c09a6f01a9b409a6b0129a409a6701a99409a6301298409a5f02696c09a5702694c08a4f02692c09a4702290e3223b8c08dc09962894580099520265280986e00e1ac0386900e18c0986200e1840386000e16c0385300e12c0384300e0ec1283a3d00d80382b00e08c0c954012530069440124f00593803e4d0049308784b0038188885700595801a550059500325100493c01a4d21d12c00e06005c5f01716c05c57016d7c05b57016d4c08b4f022d1c08b4301697c05a5b01695c05a5302293c08a4b02291c08a430328fc0ca3b0328dc0ca3300e16c0385300e12c0384300e0ec0c83a0320d80383300e0ac0382301717c05c5b01715c05b5f016d5c08b4f022d1c05a5f01696c05a5701694c06a4f01a92c06a4701a90c06a3b01a8dc0385b00e14c0384b00e10c0383b03e0e80f83600e0ac03823 16 65535 7 127 11 2047 22 4194303
def cc_37_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd68d936ac58d841ad8d465629944438022d6a9a61aaa95500a9055009f6b3d84780cec11cc339807204e401c803804613cbe10d2b026004000410002 0xf97c0225e00c9740225c00c94405e11004d6e0235a808d6601358805c6e01718805c5d02edb409b65032d740cb550269a809a6601a97404a5901a95404a510165880994a05e1780385906a1480385100e1401a83a05e0d804e7e0139f405d7e0175c807d6d0235a407d650235840bc7d0271d40bc6d97919409b7a012de409b76012dc409b66026d9405a720269680597e0265e8099760165c80596e0265b40596c0265a8089690225a00b9660265965d164016588089610165800994a0465180493e01a4e8069360124c80992d00e1a40386106a1281784600e0640381100e1225b15c0225600c9540225400c94400e16005d6e01758804b6a026d9805a6e0229a808a6601698804a5a0329280ca460128f804a3a0128d804a320165880995a06a1281784600e0a4038210179f805e720131f404c7a0271d804c75026df804b7d022db804b6a01ed9804b62012d6a5a356012d3804b4d0169c809a6a0165f80997a0265d805972026568119560125380494a012518049420124f80493d0124f00493a0224e4089380124d8099359644d0049320124c4049300264b41a85a05e1580483a00e0e4038380120d80383100e064038110325500c94400e16004b6a026d9807b5e012d4805a6e0269a809a660169880ca4a03291804a3a0265880795a0661281384600e0a40382101f9f808e720131e809c7601f1b804c6d01319404c62026df804b7a026dd804b7201ed9804b65012d6a57356012d3804b4d0269c807a6a0265f80897a0265d8089720225681195601252804946012508049360224d65613401e4b41985a04e1580483a00e0e4038380120d80383100e064038110325700c94404e11007e7e0279e807e760279c807d7e0235c804d6e0135b65446d01f19408c5d01f15409b7a026dd807b6e022db407b5e012d6407b52012d4409a7201e9680997e0225e8099760225c80796e0225b41e96c022528119460124f80693a0124c80792d00e1a4038610661281384600e064038119049c00493c9499fa516720131540bb7e012de809b76012dc808b6e012da807b66012d8804b559009ca0c26a8e85fa3717a8c85da231720125380494d0125300494a01251a1114503e510049420124f80493d0124f00493a0224e4089380124da5013503e4d0049320124c4049308304b40383900e0c40381900e0464a15c0225423f270924570089500231700384801a5520b12c00e1623e16000ed32470409295ba495620171b809c6a02719805c6201b15804a498f458a0b15a9201280384900e1224604600e1061315c0124f24e67e9359c80bd7e0275e809d7602f5c808d6e01f5a807d6602358804c5e012d263c2728289aa3917e8d45ea301768845ca4c15e92c5764515c01a5680895901a5600695684855406954910548089510225400493e85c4f40493c01a4e8069368404d4069340124ca0a12d00e1640385100e0640381101717c05c5a01715c05c56016d7c05b5b016d6805b57016d5805b53904d2e3f34701696c05a5a01692c05a470168fc05a3b0168dc05a3301656c0595a02252c089470224fc0893b0224dc089330164bc0592d0164ac0592a01649c059260224940385b0161680585600e14c0384b0661281584600e0ec0383300e0ac0382300e06c038139059c22f1248f857008950 15 32767 6 63 11 2047 22 4194303
def cc_37_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf805780abc015c049be4cd01e680133819803c50e2210f108086c33c4e5de08ed04699a340199f02cf8065c42c4d53a508334339c142b46c6a32871548050b4210e0021 0x9f99c21e1249f19c00b95c0265421d12401f5bc09d6e0275ac09d6901f59c09d6302758809d619fd58009c6f02719c09c5f01f15c09b6f026dac09b67026d8c09b5f01ed6c07b57026d4e7d34b9ecd1c09a6f0169b80da6d01e9ac09a6702699407a6301698807a4b03691c0da3f01e8ec0da3701e8cc0995f0225780995d01e56c07957026554099530225480994b02651c0993f0264ec099370264cc0792f0164b40992b0224a809927036498099258704900792300e1ac0386300e16c0385300e12c1a84a0621180383b00e0cc0382b00e08c0381b00e04c0cc640169b004a6803e99004a608785a00386800e16005c6c9e11a006c640171821d1689dc500038680175bc05d6e0175b405c6f0171b405c6b01719c07c6501716c08c59016dbc05b67016d7c05b5d016d5c0cb55026d3c07b470169bc05a6b01699c05a6301697c05a5d01696c04a5901695c06a5501694c04a5102693c07a4b01e91c09a439e48ee762370165a80595a8705600994200e1ac0386300e16c0585a00e164038580161580385300e1440384b00e10c0383b0720e81583600e0ac038230325500493c01e4e00f9340124c22f12c00e0627315c01a5600695401e5422e12c00e06007d6f01f5b807d6b01f5a407d6302758807d610271bc09c6701f17c07c57026dbc09b6b026d9c09b6301ed7c07b5b01ed5c07b539d0d2e7234701e59c0996601e5940795701e5580795501e52c0794a01e51c0c94601e4fc0493e01e4ec0693a01e4dc0693601e4cc0493201e4b62512c00e1ac0386300e16c0385300e12c1284a04e1180383b00e0cc0381b01e0680381900e0600781600e04c0381103a9f004a780269d004a7001b1f009c7801b1d00ec7001f5bc07d6e01f5b409c6302718805c6101f17c09c5e01f17407c5701f15409c5302714809b6f032db409b67026d9409b5f026d5c09b4f01ed1c09a6f01a9b409a6b0129a409a6701a99409a6301298409a5f02696c09a5702694c09a4f01e92c07a4702690e7023b9bc8dc0386b00e1a40386300e1840385b00e14c0384b00e10c0383b04a0e81883600e0ac03823012530069440124f00593803e4d00493001a4926c2509ac5700595801a550059500325100493c01a4d005d6b01f5a405d6701758c05d610171bc05c6701f17c07c57016dbc05b6b016d9c05b6301ed7c07b5b01ed5c07b539b4d2e6a3470169a807a520165bc0596e0165b40595701e5580595501652c0594a01651c0c9460164fc0493e0164ec0593a0164dc069360164cc049320164b40386b00e18c0385b00e14c0384b5101281384600e0ec0383300e06c0381900e04c0381101f5bc0dd6b01f59c0dd630331bc05c6e0331ac09c6a03319c09c6603318c05c6201ed5807b4e03a9bc11a6b04699c0ea6303697c07a5b01e95c0da5303293c06a4d03292c04a4903291c06a4503290c04a4100e1ac0386300e16c0385300e12c0384900e10c0384100e0ac0382301f5bc0dd6b01f59c0dd6303b1bc0fc6703717c07c5701adbc05b6e01adac09b6a01ad9c06b6601ad8c05b62012d4c04b5201ad2c0cb4a01ad1c06b4601a9bc04a6b01a99c04a6301296c07a5a01a95c06a5601294c04a4b01a91c06a3f01a8f806a3d00e1ac0386300e16c0385300e12c0f84a03e1180683e00e0ec0383900e0cc0683200e0c40383000e0ac0382301f5be9756e0375ac07d6703758e9656203b1be9446703717c07c5703adbe9136ba3cd9c0eb63036d7c07b5b01ed5c0db53a30d2e803479e89aa092520365be7516e01e5ae7116a03659e6e16601e58e6916201e52ddf14a03651e681460364fc0493e01e4edb113a0364de6713601e4cc049328244b40386b00e18c0385b00e14c0384b50c128f704600e0ec0383300e06c0381900e04c038110175bc08d6e0235b405c6f02719c05c5f02715c05b6f026dac09b67016d8c05b5f026d6c09b57016d4e5234b938d1c05a620169480896b0265a8099670265980596302655c099560265540894b02651c0993f0224ec099370224cc0792d00e1ac0386300e16c0385300e12c1a84a05e1180383b00e0cc0381b00e04c05d6f0275b808d6d0171bc09c6701717c08c5a02315c08c56016dbc09b6b026d9c05b63016d7c08b5b022d6808b57022d5805b53944d2e4d34701698a422600229680596f0225b40896b0225a8089670265980896502256c0895a02252c089470224fc0893b0224dc089330224b40386b00e18c0385b0221680885600e14c0384b0661281784600e0ec0383300e06c038130465b00696801a590089600124f00693400e18008d6a0171b805c6201717409b6601a97404a5901a95404a510165880994a05e1780385906a1480385100e14005d7e0175c807d6d0235a407d6502358409c760271980bb7d026dd40bb6d012da663365012d8405a720269680597e0265f40597c0265e8099760265d6331740165c80596e0265b40596c0265a8089690225a00b96602659662164016588089610165800493e0264e80f9360124c80992d00e1a40386100e0640381101a5b004968046590069600124f00693400e1a007e7e0279e807e760279c807d7e0235c809c7601f1b807c5e980db404b6901ed9404b61022d7407b550269c807a5a0265f80897a0265d80897201e5b80896d05a5b00493e0224e80f9360124c80792d00e1a40386100e06403811 17 131071 7 127 11 2047 22 4194303
def cc_37_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa343982d8a388a0089827b796d7861ee547652c6476e470145c538b5370628ba288028411ea71dc31cc41bc41bc01bc01b811b801b801694164115c20ba9002e 0x12530059380164c00ee790179c404c7a0271b80ec6a03b19809c62a9916aa4456016df805b7203ada80eb66a8cd6aa1356016d3805b4d0169e80ea6203a5b80596a03a5980596201656a9f1560125380494d0125300493e0164e8059390164e0049320164c4059300164b54705a0561581584e00e1269e04200e1040384000e064038110175bc0ed6b03b59c05d630171bc0fc6703f17c0ec57012dac04b6a01ad7c06b5e01ad6c07b5a01ad5c06b5601ad4c08b5201ad2c0cb4a01ad1c06b460169bc05a6e0129ac04a6301698806a5f01296c0ea5a01a95c06a5601294c04a4b03e92806a4701a91805a3f0168f805a3d00e1ac0386300e16c0385300e12c0f84a03e1180683e00e0ec0383900e0cc0683200e0c40383000e0ac0382302e97009a500175bc05d6b0275a405d6701758c05d610171bc05c6702717c09c57016dbc05b6b016d9c05b63026d7c09b5b026d5c09b53a6cd2e9a34702697c09a5e02696c09a5702694c09a5202692c09a470268fc09a3b0268dc09a3301657c0595b016568059570265580595301652c059470164fc0593b0164dc0593300e1ac0386300e16c0385300e12c1284a0561180383b00e0cc0382b00e08c0381b00e04c05d6f03b5aee456903b59c05d63b8d58405c6fb8519ede45f03b15c05b6fb6cdaed9367016d8ed635f03ad6c0eb57b44d4ecd34baf4d1e9926a8ec9480e95fae85780595b9a45680e957ac45580595386c5480594b78052aad147ab051aa713f0124f80593b6cc4ea9d137a704d8059330124ca9912d00e1ac0386300e16c0385300e12d4604a3e01180383b00e0cc0381b00e0640381300e04405d6f02f5b807d6d0171bc09c6701717c07c57016dbc09b6b026d9c05b63016d7c07b5b01ed5c05b53a38d2e8b3470269a807a5a0165bc0796d01e5ac0796a01e59c0996601e5940795b01e5680794b01e51c0793f01e4ec0793701e4cc0792d00e1ac0386300e16c0385300e12d4504a04e1180383b00e0cc0381b00e04c05d6f01f5b807d6d0171bc09c6701717c0bc5a02f15c0bc56016dbc09b6b026d9c05b63016d7c0bb5b02ed680bb5702ed5805b53a34d2e8a3470269aa7f26802e9680796b0265a80796902659c0996601658c0796102e55c0b9560365540794b03651c0d93f01e4ec0d93701e4cc0892d00e1ac0386300e16c0b85a02e1580385300e12c1c84a05e1180383b00e0cc0381b00e04c0697c01e5e00d97401a5c00493c01a4d009d7e01f5f407d7c0235e407d750275c808d710375c009d6e02758809c7e0271b807c56a54df404b79026dd404b7103adb409b650269a809a520265f80d97d0365f00997a01e5e4079780265d8099750265d00997201e5c4079700165b80996a026598059620124f80e93a03e4d8049320264b40387900e1c40381900e04408924a4c9400d95c01e5600c95401e54009e7e0279c809c7e0131f404c750131c804c6a01f19809b76012dd408b6e012db40db6c012da807b66012d9407b64012d8804b5aa48d5804b4e012d3409a7a0269880597e0265e8099760165c80e95a0465580494e012528049460125080493e0124f40493c0124e80793901e4e0049360364d40d9340124c8049310124c00992d06a1681885600e0e40383100e064038110325b00796803659007960032510038600139f804e7d0275f807d7d01f5f008d7901f5d409d720235c40dd700275b809d62a411f409c7503b1b409c65026df80bb7d026db804b69026d8804b6101ed6807b560269a809a520265f80d97d0365f00697a01e5e40697801a5d80997501a5d00997201e5c4079700165b80996a0265980596203a528119460124f80693a01a4d8049320264b40987e00e1e40987200e1c40387006a1281884600e064038119f89e28e67ea359c804c5502edf804b7a026dd804b72022db804b6a01ed9804b62012d567d27a83098a7917e9d05ea701769b45c80494e012528049460125080493e0124f40493c0124e80793901e4e0049360364d40d9340124c8049310124c20c12d00e0e40383100e06403811a209400d95c01e5427c278a189400d95c01e54004c5c01a96006a5401a49287154a215ba86562012d267726e9b098806a3a01a8d80996a0265980895ea14576841550225480692d0224a80892601a4940692400e0a40382101f1700d95c00e0628b67ea299c80bd7e0275e809d7602f5c808d6e01f5a807d6602358804c5e012d267b27a82898a89252a0c9427617e9c85ea6f1769a85ca8215e0365740d95c01a5680795901a5600695603655406954a045480795101e5400493e01a4e8069360124ca0a12d00e1640385100e0640381101717c09c5a02715c09c56016d7c09b5b026d6809b57026d5805b539f8d2e7c34702695c09a5603695407a4b03691c0da3f01e8ec0da3701e8cc099570265580995502652c099470264fc0993b0264dc099330164bc0892b01e48c0385b0261680985600e14c0384b06a1281784600e0ec0383300e0ac0382300e06c03813 16 65535 6 63 11 2047 22 4194303
def cc_37_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20d55be9e352468a6b14020c7418078aae825ce0b9426e129dfd341a6804a0c74809359240220a430480185aa098613002018343068008140e08007 0xb005b2bf164a94570049440124f003818b319e6cb6710175f809d7a0275d805d720275b80ed6a03b59809d6201317804b49a689ea3c262b2894ac4250aec5ba6a16aac859a21162b0c57ac215db045700695a0165640595801a55aa415501a552be15201654405950ab85140c9440124faaa13d0124f00693a01a4daa113501a4d004932a684b40385900e1440381900e04408a6c03a99008a5c0129600ea5401294008c6c03b19006c5c03b16006c5402314005d6f0175b808d6701758c05d6202319c07c6601717c05c5e01717405b6f026d9c08b5f022d7408b5703ad5408b4f022d3408b47032d1405a6f0269ac09a6701698c08a5f02297408a5b02295c0ea5502294c08a4f01a93408a4b01292408a4701a91408a43012906bc23baec8dc0386b00e18c0385b00e14c0384b00e1240384300e1040383b0660e81883600e0ac0382301f5a405c6e01718807c5e02717407b4601a97406a55026936b92450265a80795201e1780785201f5a405c6e01718807c5e0271740cb5d01ed5409b4dadcd1404a5901294407a4601e9140996a01e5480785e01e1480984a0261181a83a04e0d80cc6c03e9b004a6801e99004a6002697007a548bc58003860016d500894c00e14006c6c01f1a006c64ad118009c5c01f1522e160acc5000386001f5ac08d6a01f5a405c6f0171b807c6b01f1a405c6301718807c6101717c05c5e01717405b6f026d9c07b5f032d7407b5701ed5407b4fae0d3407b4701ed1405a6f0269ac09a6701698c07a5f01a97407a5b01296407a5701a95407a5301294407a4fad893407a4b01e91c07a4501e90eb523bac88dc0996a01e54a2515001e5080386b00e18c0785e00e16c0385900e14c0785200e1440385000e12c0384300e0ed4903a04e0d80382b00e08c049480464f006934013142af250016560059500464f2a013403b9e405e710275b80ed6a03b59809d620171f80ec6601717ab035d012d66a4355012d46ae3450169e80ea6203a5b80596a03a59805962016524059480464f80593aa7c4d8059320164b40385900e1441584400e064038110175bc0ed6b03b59c05d6303317c08c5e03316c07c5a03315c07c5603314c08c52016db80cb56016d3805a6f0469ac11a6701698c11a5f03a96c0ea5704694c0ca4f01a9340ca4b0129240ca4701a9140ca430129040ca3500e1ac0386300e16c0385300e12c0384900e10c038413e40d00382b00e08eab250016560059500465100693401a492a925001a5500c94403b9e405e710171f804c720131a80ec6601316aaa456016dd809b6e012da80eb66012d8804b5aaa0d5804b4e012d3405a7a03a9880e96e0165a80e9660165880595a0465580494a0165240594801251804942012504049400124d80593501a4d00592d07a1681585600e0e40383100e064038110325500493c00e0c009a50a9457003850012530059380124c2a225001656005950a805100493c012d0004b58032d2006a5c012942a024405611003830 15 32767 6 63 11 2047 22 4194303
def cc_37_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9db700eb8a4d67990706b1fc439d757f0ae055c02a0647345fbcbe017812e0431ac6008b04130c250448089001200230418b8282040400200000000 0x239e408e710175f809d7a0275d805d7202719809c56026db40eb65026d7404b59b80d5404b510269e808a620225b80996d0225b00796a01e5980e965ae0590089620225780995d0225700995a016564059580265580e955b7c55008952016544059500124f80e93a03e4d8049320264b40385900e1440381900e046a92500325500c944016db804b62012d6809b5602297807a5a01e95808a520329280ca460128e80596a0265481284a0561181582e00e0a41282200e084038200279e405e710171f804c7d0131d404c720131a809c66016dd804b75026db804b6a026d9804b62012d6add356012d3804b4d0169e809a620265b80596a026598059620165681195601252804946012508049360164d6dc1340164b41285a0561580383900e0c40381900e0440c96c032510038600139f804e7d0275f409d790275d409d710275a405d61b691f409c750171b409c65016df805b7d016db804b69016d8804b61026d6809b560169a809a520265f80597d07a5f00995e016568099560165480594a0465180493e0164e8049320164b40987e00e1e40987200e1c40387004a1281584600e0640381103e5b00596803259005960022572b7154032510038680235a408d6101b1a804c5e01716805c5601314809b5d03ad540cb4d032d1409a5a02695806a4d01292406a450129040996a0225480384900e1041a83a0620d808e790239c405d7e0275e809d760175c804d6e0135b409c6d03b19409c5db6115409b6a012da409b66012d8409b5603ad5409a7a0229880896e0265b40896c01e5a80796603a596b61640225880695e0265740695c026568059590165600995603a556d715401a548059510165400e94a0465180493e01a4e8069360124c80992d0261680385900e1600985600e1441a84a0621180381900e04409924b54942d415c0165600c9540165400c9440235a408d61012d7404b5a026d5804b550129a806a5e01696805a5601a9480ca4a03291804a3e0128e804a360128c80996a0225481a84a0621181882e00e0a41a82200e084038200239e408e710131b404c6a02719804c65016df804b7a026dd804b72026db804b6d012d6ad3356012d3804b4d0269e808a620225b80796a01e5980896203a568119560125380494a012518049420124f80493d0124f00493a0164e4059380124d80e935b484d0049320124c4049300264b41a85a0621580383900e0c40381900e046412700124f003830b419e6cf67101315405b7e012de809b76012dc809b6e012da80eb66012d8804b55a6c9ea40262af05ba6d16aad459a231620125380494d0125300494a01251aa314503e510049420124f80493d0124f00493a0164e4059380124dace13503e4d0049320124c404930a6c4b40383900e0c40381900e046c925003b5e008d708fc9c2c825001317006a5801a9500ca4401a8d0069240225b008960b19582c9569b2158404b499b096ab3256abc916ab23d01a8e806a36a888d6c716d0265a809966b145940895e0225480692d0264a80992601a4940692400e0a40382101717004b4c0269400695401b19808c5e01f16807c5602314804a4900e12403841 15 32767 6 63 11 2047 22 4194303
def cc_37_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xbceeaf76ad87a22ea0c592f8914683b78380834179a7798078c3784278016e676c876c806a885cb85b845a064d34432836f128f81dad10750ec606a104880012 0x8d6f0275b809d6d0231bc09c6702317c09c57022dbc09b6b026d9c08b63022d7c09b5b026d5c08b53bd8d2ef33470269a809a5a0225bc0996d0265ac0796a02659c079660265940995b01e5680994b02651c0993f0264ec099370264cc0992d00e1ac0386300e16c0385300e12c1284a3ec1180383b00e0cc0381b00e04c08d6f0275b809d6d0231bc09c6701717c09c5a02715c09c56022dbc09b6b026d9c08b63016d7c09b5b026d6809b57026d5805b53bd4d2ef23470269aa7f2680269680996b01e5a80996902659c0796602258c0996102655c099560265540994b02651c0993f0264ec099370264cc0592d00e1ac0386300e16c0985a0261580385300e12c1a84a05e1180383b00e0cc0381b00e04c0696c0265a00b96401a5800493c01a4d0038680179f809e7a0279e409e780279d805e7203b9c40be700275e409d710271d809c6e02717afc36d012da40eb65012d8409b5d03ad5409a7201e9680e96e0265b40b96c01e5a80996901e5a00796602659407964026588099610265800895e01e568079560225480493e0264e80f9360124c80992d00e1a40386100e0640381102e5700995802e5500995000e16009e790279c404c7a0271d809c6e0131b404c6501318805b7e012df40bb7c012de809b76012dd409b74012dc809b66012d9404b5abe8d5804b4e012d3409a7201e9a80896e01e5a8079660225880995a0465580494e012528049460125080493e0124f40493c0124e8099390264e0049360264d40b9340124c8049310124c00992d06a168188560120e80383900e0e00483600e0c40381900e0440b95c0265600b9540265400c94406211005e7e0279e809e790279e009e760179c80ee7102f9c009d790275c404d6e0135b6f846d03b19409c5d03b15409b7a026dd809b6e026db409b5e012d6409b52012d4409a7201e9680e96e0265b40b96c01a5a80996901a5a00696602659406964026588099610265800895e01e568079560225480994a0465180493e01a4e8069360124c80992d00e1a40386106a1281884600e064038119f89e2f6679bd59c404c55016df804b7a026dd804b72026db804b6a03ad9804b62012d569b2729f49aaee16e9d05aaea1668dc5880494e012528049460125080493e0124f40493c0124e8099390264e00493602e4d40b9340124c8049310124c29b12d00e0e40383100e0640381103b5e008d709f09e009c5c00e1200b95cbcd9e6f26710175f809d7a0275d805d720275b80ed6a03b59809d6201317804b49a689ca7b26abb05ba7216aba459a35162bc45780b95d02e5700695a0265640695801a5580b95501a552f0152026544099500124f80693a01a4d804932a684b40385900e1440381900e0440cc5402297004a5803e95004a508785600385803b1a008c6001b172ed45801b15008c50874560038580235bc08d6b0235a808d6702759808c6f0171b808c5f02317808c5d026dbc09b67022d7c08b57022d3c08b4d022d1c0cb450269bc09a6b02699c09a6302297c08a5b02295c08a5302293c06a4d02292c04a4902291c06a4502290c04a41bb88eeec2370265880895a02252a1c14800e1ac0386300e16c0385300e12c0884a00e124038480221180384300e1040383b0660e81783600e0ac038230269b004a6801e99004a6001b1b007c6801b19009c6001f16009c5001f58c05d6201f58407c6b0271a807c6901f19c07c6601f18c07c6101f17c07c5e01f17409b6f026d9c07b5f026d7407b5701ed5407b4f01ed1c09a6f0269ac09a6702698c07a5f01a97407a5b01296407a5701a95407a5301294407a4f01e92c07a4701e90eea23bba48dc0386b00e18c0385b00e1640385300e1440384b00e10c0383b06a0e81383600e0ac038230275bc09d6b02759c09d6302717c08c5e02f16c07c5a02f15c07c5602714c08c52026d9809b4e02e9bc09a6b02699c0ba6302697c11a5b04695c09a5302e93c06a4d02e92c04a4902e91c06a4502e90c04a4100e1ac0386300e16c0385300e12c0384900e10c0384100e0ac038230275bc09d6b02759c09d6302f1bc09c6702717c0fc57012d8c04b6201ad7c06b5e01ad6c07b5a01ad5c06b5601ad4c08b5201ad2c0cb4a01ad1c06b460129ac09a6a01a99c06a6601298c06a5f01296c06a5701294c04a4b01a91c06a3f01a8f806a3d00e1ac0386300e16c0385300e12c0f84a03e1180383b00e0e40383300e0c40382b00e08c09d6f0275aefe56902759c09d63bf55840bc6f02719c09c5fbed15c0bb6f026dac09b6702ed8c09b5fbe4d6ef7357026d4ef434bbbcd1e992629e89680995fbac5780995b9c456809957ba0558099538d05480994b7845280b947b9c5180b93f0124f80993b6d44e80b937b984d8099330124ca9912d00e1ac0386300e16c0385300e12d4a04a3e81180383b00e0cc0381b00e0640381300e04405d6f0175b805d6d0231bc0dc6702317c0dc57022dbc0db6b036d9c08b63022d7c0db5b036d5c08b53b40d2ecc34702298808a520165ac0796a03659c0796601658c0d9570365580e95501652c0e94703a4fc0593b03a4dc059330264b40386b00e18c0385b00e14c0384b0721281884600e0ec0383300e06c038130175bc0dd6e0175b408c6f03719c05c5f01716805c5701715808b6f036dac0db67022d8c05b5f016d6c05b5a016d5c05b56016d4ecf34bb2cd1c08a6290898005a5a0165bc0596d0165ac0596a01659c079660165940595b0165680594b01651c0593f0164ec059370164cc0592d00e1ac0386300e16c0585a0161580385300e12c1c84a0561180383b00e0cc0381b00e04c0697c0125e0119740165c00493c01a4d009d7d0275e409d750275c409d6901758405c7e0171b809c56b88df404b79026dd404b71016db409b650169a809a520265f80597d05a5f00995e016568099560165480493e0164e80f9360124c80592d00e1e40387100e064038110225b2b91640465700595801a550059500124f0069340235a408d610231a805c5a026d5809a5d03a95406a4d01292406a450129040996a0225481884e00e1241a84200e10403840 16 65535 6 63 11 2047 22 4194303
def cc_37_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc613141c30ae89b80adc1b40e98ea01a7c19f0268599065c28e263808d063018b062818029e477805d827019a866a01a02680188635b4035 0x225700795401a4900382009c040059540980831e270c745f00797801e5d31c1700225700795400e1c0240200164900382008c08008c50a1c5602201003315004b5801ad52c8270a189a31a25801e5a00896001657319158c605500595000e16020020b1c9c006a60c545e0059700265901f020c3c5931527c0269d31413c0164b01e030074082c62600700831257cc455c006a70b149800597c0265a30e16000e1c01a020c3c5b019020060080038200169f30e274c345b30c1640125500494cc2c4f00992c05c0c003818a149a006a58c205a00896001e550038580540830415401e55003820c209b007a64c1c4f00892c0500c00381801a9a2842580225b007958c0c54013020c10570120200229b3032640125330213c01e4b011030c855bf1f56bc6d59f1756301adbc04b6b01ad9c04b6301ad7c04b5b01ad5c04b53012d26c4262a0c96806a3ac585bc0596ec4c5ac0996ac4059c09966c2858c05962c2457c0895ec1856c0795ac1455c07956c0454c0895201a4b40386b00e18c0385b00e14c0383b00e0cc038210400800381b00e0640381300e047c756ff015af99567da158c06c6fd9d1bb6246bd811a806c67d6d19b56463d5518806c5fd4d17b4745bd1116806c57d0915b32453cc514804b4e01a9bc04a6b01a99c04a6301a97c04a5b01a95c04a530128e6ef16baf458e8015b90c54c0694b69852722143c005040692b01248c0386b00e18c0385b00e14c0384b00e1240384300e1040382b00e08c7501e00e04c0f012 14 16383 6 63 11 2047 22 4194303
def cc_37_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc27186c507140c503140bc26f00bc02dc5b40ec828d956b355153c64919105440104341010404100e873a00d453500c83137c2890904009 0x8c6ccfd19005b7cce8dd005b4c022d233b344016d00038480271e005c700171b009c6801b19005c6003ad7006d700171f007c7801b1d33b4700271a33a460ce45c003870cdcd7004b440128e33613800e0e006c6401adb003848c0894007950d059fb4067201b5f809d7a01b5db3e57201b5b806d6d01b5b33456a01b59806d6501b59004c5ecf4dfb3c37ace0ddb3537201adb806b6d01ad7b3435d01ed7006a6d01a99404a490128e406959cb4547331399104c40385900e1440383900e0c40c81e05204808d6f0275b808d6b02359c08d6302358808b6f016db808b6b022da808b67026d9808b63016d8806b5f01ad7806b5d01a9bc04a6b01a99c04a6301a97c06a5d01296c06a5701a95404a3b0128e40996b02658c0895b02254c0893b0364e4089330224c40692b01248c0386b00e18c0385b00e14c0383b00e0e40383300e0c40382b00e08c0d81e00e04c0d812c509232c17c0265d0059480520830b2480165f3281740265200384805208307248c985b00796402252003848052083022480225b32416401e52014820cb11e005c7001b1932a57cca55c005c7c0271a32846001a5c003870c991a008c6001b1500695800e16006c6c01f1632445001b5fb3057a01b5db2f57201b5bb2e56a01b59b2d56201317804c5c012d26ca272a249a806a5a01a96006a3acac5faf017ac9c5dabe172c945ba8116ac8c59a4416201a4b40385900e144038210520800381900e0466c260a209600596c0265a009964016580079580225402902001a492c9270c809600896c01e5900895c03a5600e95402254028020 14 16383 6 63 11 2047 22 4194303
def cc_37_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x861a80d5791f6a7b68c66746664465835c264f34475f39b73884374537403509350032c932c0320330472fc22e8524a824411f9312360e8e0271018300060000 0x2317c08c5b02315c08c5301a97c04a5b01294c06a4f01292c06a4701290c0995b02654c0894b02250c0692b01248c0385b00e14c0384b00e10c0382b00e08c0c81e00e04c0d8120269a809a6202696809a5201a8e804a320265a80895e01e568079560225480693a01a4b40c82c00e084128200320780381904a0480381100e04009c5f02716c09c5702714c06a5f01296c04a5301a93c04a4b01a91c04a4302656c0995702654c0994f02652c0994702650c0692b01a49c0492300e16c0385300e12c0384300e0ac038230320780381b00e04c1281201b5bc06d6e0275b406c6f01b1b807c6dd7d1b006c6b01b1a406c6701b19406c6301b18808c61d7918009c5f02716c09c5702714c06b6e01a9bc06a6e01a9b406a5f01296c04a5301a93c04a4b01a91c04a4301a5b80696b01a5a40696301a58b5d161d705800995b02654c0994b02650c0692b01248c0686e00e1ac0386900e18c0686200e1840386000e16c0385300e12c0384300e0ac038230320780381304a0480ec6802318006c5c03b16006c5402314006c6c01f1a006c64ced18007c58cfd14006c7401adf0128380320d30b250026540038100175f806d7d0175f35857a01b5d806d7501b5d006d6e03b5a806d66cf958804c5e01adf806b7dd68dbb4936ad64d9b3536201ad7b5835d026d7006a7d01a9d404a490128e406959cbc54757139af84c40385900e1441483a00e0e4038380320d803831032078148120175bc05d6b01759c05d63016dbc05b6e016db405b5f022d7805b5b016d6805b5701ed5805b53016d4805a6f0169b404a6b01699c06a6501a97c04a5b01a95c04a530128ec04a390165ac0596302e56c0b9530164ec0b9390164cc0593101a4ac0492300e1ac0386300e16c0385300e0ec0583a00e0e4038380160d80383300e0c40382b00e08c0b81e00e04c0b81202317c08c5b02315c08c5301a97c04a5b01a95c04a5301292c06a4701290c0995f02656c0995702654c0894f02252c0894301a4ac0692701248c0385b00e14c0384b00e10c0382b00e08c0c81e00e06c0381303604808d6f0235ac08d6702358c06c6f0171b806c6b01b1a806c6702719806c6301718806c5f02317806c5d01ad1806a6f0129ac06a6701298c04a5b01a95c04a5301a91c06a4601a9140996b02658c0895b02254c0694b01a5280d949d505200694601a50c0694101a4ac0492300e1ac0386300e16c0385300e12c0684a00e1240384801a1180384300e1040382b00e08c0c81e00e04c0d81201b5b006d6401ad9008b5c01b5b006d6403319008b5c01a9934e47c0271d35036c01ed9005b4c022d233734401ed0003848d391e005c700171b33746801b19005c60032d9004a6801a9933b35cd304e00383801b5f005c7c0231e006c7403b1c009c6803b18009b5c00e0e3072500225400493c01a4d003810d499fb5167201b5fb4f57a01b5d80ed7201b5b806d6d01b5b006d6601b59406d64cd158804c5ed34dfb4b37ad28ddb4937201ad9806b6501ad7b3435d022d7006a6d01a99404a490128e406959cb854748139a044c40385900e1441483a00e0e4038380320d8038310320781481204e0b007d6e03b5880ea6201e9680596e0265a8099660165880695a0124f80693a01a4d80493201e4b41381e00e0674601200e0440381001f5bc07d6e01f5ac07d6701f58c0ed6201edbc05b6e01edac07b6a01ed9c09b6601ed8c05b6201ad5c06b5601ad5406a6f0129ac06a6701298c06a5f01a97406a5701a95404a530128ec04a3903a5ac0e96301e56c0795301e4ef4513901e4cc0793101a4ac0492300e1ac0386300e16c0385300e0ec0783a00e0e40383801e0d80383300e0c40382b00e08c1381e00e04c2a01203a98807a5a01a8e80596e0265a8099660165880795a01a4e80692d00e0841482000e0640381101b5bc05d6e01b5ac09d6a01b59c06d6601b58c05d6201f1bc07c6b01f19c07c6301b17c06c5e01f17406b5e01a9bc04a6b01a99c04a6301a97c06a5e01a97406a4f01292c04a4303a5ac0e96301a56c0695901a54f4315101e52c0794301a4ac0492300e1ac0386300e16c0385900e14c0385100e12c0384300e0ac038230320780381305204806d6c01b59007b5c01b5b006d6403319006b6401ed7006a64 16 65535 6 63 11 2047 22 4194303
def cc_37_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xad01a78ba309a202a181a180a180a082979297809701958394828e8c8e808e018e00888b888088808782818c61c049314900438b40863e052ca3258e0d31001a 0xeb5803b1a008c6001717382458e0515005c50e00d537f258df89536e058dac151a9258c689400b95c01a56006954c645407802c0b40800381002257007954de00800b94cde050005c6e0271a809c6601718808c5e01f16807c5602314804b4e0128e40b94ddec5240b945de85040384900e1077901eddc04808c5003a96008a500129000ea580229421d45c03ada008b60016d3375348dd0d1005b40dcc9101e948dc85101e848da81100eb5803b1a008c600171737045805315005c50052d501ea58dbc9536e15807a5500ea5802294003c5c03ada008b60016d336c348032d1005b40032910119480425136b048da81139067de399eb95676e499d79157ee415f78f56ee395b405c7e0271e809c760171c808c6e01f1ab5146903b1a007c6602318b4046102318005c5e01b17405c5ce3516b8c459e291638945601b15406c5401714b3545101714387356032d5004b4e01a9778625a01296404a58e0c95806a5501a95004a510128e6f2179b2c5c68a1699345877d15adf056776158dc455a2115169c52717141db41680385900e1636905600e1440384900e1047701e0ac04805d6f0175b805d6d0171bc05c6b01719c05c6301717c05c5d01716c08c5901715c07c5501714c05c51016d5804a6b01699c04a6301695c05a5601a95406a4f01292c06a4701290c0596b01658c0595b02e564059530165440b94b02e50c0692b01248c0386b00e18c0385b00e1640385300e1440384b00e10c0382b00e08c0b81e00e04c0b812d411a008c6001b1733745801b15005c50032d5004a5801a9536615800e16006c6c0171a006c6402718007c58027143142500165400c9440124f00693401b5f806d7d01b5f006d7601b5d406d74d615c806d6ed3d5a806d6602758804c5e01add806b75d94dbb4b36ad90d9b3c36201ad7b5835d016d7006a7d01a9d404a490128e406959cc054763139bc04c40385900e1440383900e0c40c81e05204809a6a0269480696a0225780795a01e558089520124f80693a01a4d8049320264b40381900e04409d6f0275ac09d6702758c06b6701ad9806b65026d7c08b5e026d6c07b5a026d5c07b56026d4c08b5201a9bc06a6d01a99c06a6501298c06a5f01296c06a5701294c04a3b0128e40996b02658c0995b02654c0993bd844e4099330264c40692b01248c0386b00e18c0385b00e14c0383b00e0e40383300e0c40382b00e08c7601e00e04c1281201f17c07c5b01f15c07c5301a97c04a5b01294c06a4f01292c06a4701290c0995b02654c0794b01e50c0692b01248c0385b00e14c0384b00e10c0382b00e08c0c81e00e04c12812 16 65535 7 127 11 2047 22 4194303
def cc_37_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5027879e0278098199b2660198066018846201880600968658095045209249460d1413444ac92a0474d122c4410e0c0cb03000810008000 0x3e7c032df007b7801edd3a0370e7c1f39e0700531f007c7801f1d39c47007a5f39b170ef99fb8f67defd5fb9157defd5bbbe569e5558b92561ef51f806c7d01b1f007c7ad2d1e407c7801f1d806c7501b1d3bc472eed1c7b84700171b809c6a02719805c6202317807c5a01f15808c52012d3806a7d0129e406a750129c404a39ed45fa72179ec85cbb0171e845c1aa149c6c5079d07e00e1e79a07200e1c40387000e124038411e80782f012e615f007c78e5d1c396170e515f3931700171b009c6801b19005c6001f16008c5001f1a008c6001b1700ec5801b15008c5003b1a008c60e2115007b68022d8006b54e1495382158dd455370058db015004c5c016d7004b480124f005b6e01ada806b66016d8808b5e01ad6806b56022d4804b4901292404a39e2c4e71913100e0e4038311e40782e01201f5a008d60cdd1700cb4404692381148dd05101484803211007b5803ada008b60012d4005b4ce20d200cb44016d0011a48e1091380148dcc510148480321100ec6802318005c5c04715005c50046d5006a54dfc5601e95407a1601185401a9600ea5802294004a400131700eb68022d8005b4ce14d2005b40e109137e148dc85136f04804211008c5003ad6004b40 14 16383 6 63 11 2047 22 4194303
def cc_37_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01b65aa6a62a60a608328208207477407406485e348b4804804424403e3383380361360360360360360303018000000 0x3ae170ced9f3b717ced05c00c87c0521c3ba57c01adf3b617cecc5c3a007ce701c004c5c01ed73ba56ee5d58805b6e022da808b66016d8806b5e016d6805b5601ad4804a490128e7b9139c704c40383900e0c47c01e0cc04a2e67cedcdf007b7801edd3b6370e7c1f01e870eb99f3af57ced11f007c7801f1d3b3470e781f39b07001e520038480c8041ac258c78943b115c01a56006954c705400493c01a4d07b02c0c40800381000e123a50108a0d322c24c00e1000895c016553a4020ea4933a514ce90503a3034ebd5bbae569e5958b935610171b809c6a02719805c6202317807c5a01f15808c52012d3804a39eb4537ac149eac517aa141ea04b7a712500e12403841e9807ba2012 12 4095 5 31 11 2047 22 4194303
def cc_37_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d808d808b498b408b4088ca79bd6d7168d25bf44ef44b0f3ef13dc43cc43c813b063ac138892ea8213620c11fc413721283124110c60e0b0d820c4500ee0003 0xa62a004b587be6a80169700252c3de2540094a0f745600f4aa003c5c0196880129200852200594c009290086510024a03db0487b4088fd59f5f9b3d3fa6767eeceafd95f9faabebf456e7e6adafc91580662a004b5d0096b4012d64025ac3f03560096aa03ed50025a8804b4500b4fc0129e804d3b004a720114dc0129a803d33004a6200b4bc01297402d2e004a5a0094b2012961f712b004a5501f4a801294802528804a5000948abd45e5678b8a8d1694a22c2fa8569f48acbe41587c02ac88c544f18a4bcc129009242f7016801c2c8038587b20ac00e14401c1480382110003c0e0048026b7804d6e009ada0171bc02e35805c6700b8c601717c02e2e805c5b0118b201715c03e2a805c5300b8a20129ac02534804a670094c60129840252b804a5500949e01292c02523804a4300b2d601658c02cad80b95900b2a601654405ca580b94300925601248c01c358038630070b600e16401c2980385100709600e10c01c1580382301703c00e04c05c09009a6a0134a40128e8024b500895e00f2b401e558044a900493e0092740124d80249900992d04303c00e064094090038110070200135bc026b7004d6d0138de01f1b404e35808c690138ce01f19404e31808c610138be02716c04e2b809c530094de0129b40252f804a5b0094b201294c02528804a4f00949601291c0252180996b0132d202658deb0b080995b0132a602652c04ca180492b0092460261b801c358038690070c602618801c308038600070b600e14c01c2580384300705600e08c10c0f0038130250240235bc046b5808d67011ac60231bc02e37008c6b0118d402319c04e33008c6300b8c401317c0262f004c5d0094de0129ac02533804a630094b60129640252b804a530094a201291c0252280996b0132c602256c044a980894b01b29202250c044a080492b00924600e1ac01c3180385b0070a600e12c0442500384900709002211801c2180384100705600e08c06c0f00381301b02403a98803d2d004a3a00b2dc0265a804cb30059620092b40124f80249d00493600926401e4b401c0c80381100fade0175b803eb5809d6a00face01f59803eb1805d6200f8de01f1ac03e33807c630098be0131780262e804a6f0094d601299c02531804a5f0094ba01293c02525804a49009486012904074b580e96300f2b601e56403ca9bd315100f29601e50c024958049230070d600e18c01c2d8038590070a600e14401c2580384300705600e08c09c0f00381306e0240165b004cb400996400b2c0022570074ac00e9540112a0012491e793801e97c00f2f001e5d007cb8003870009248033150025ac00fb5479a4b001657007cac01e95400b2a000e161e8ab7bd056b79cacef3158c025b7804b6b0096ce012d8c025af804b5b0096ae012d4c0251900f96f00b2dc03e5ac04cb500f9670132cc03e58c02cb100f95f0112bc03e56c03cad00f95700f2ac03e54c044a900492d0070d600e18c01c2d80385300707600e0cc01c0d80381900702600e04610ab7c1b56b7faacef6158c025b7804b6b0096ce012d8c025af804b5b0096ae012d4c025a2804a6f7ae4dc0129ac02535004a677aa4cc01298c02531004a5f7a84bc01296c0252d004a577a44ac01294c02529004a455e82d6b3458d460ada4f1533c42920124ec0249980492b79625201248c0249080386b0070c600e16c01c2980383b00706600e0ac01c148038230070421fc07801c0983601200b6b802e570034ac0069540132a0f0d9f9c833ebc657a78aaf2efd5d9c82b8bbf566788aca0171f804e3d009c7600b8e40171b803636805c6c0138d4f251a404e34009c6600d8ca01b19002e3134946100b8c002317803e2d35245900f8b001f158046293414510138a0012d3803536804a6900d4ca0129840251cbc81694d42c2a2c565270a89ae14964228200e1a401c308038490070821f80781a80939856401d8b0023141ca2ba006c7c00f8f001b1d19da3822e1700070e001f1a004630005c5c66e8b001b15002e2800cb540094b001a9510e8ac0038580116b800e0e19012800d95c00d2b001a550074a83c667e78acfaef99d5c73393c457677caeaf0d5b9c72b6805c7e0138f40271d802e39008c6e00f8d401f19804631008c5e00d8ba01b1700762d3c245901d8b003b1580362a806c540118a4cf114404628004b4e00d4ba0129640352a804a51009472bcc5e5660b8bc115946a2a26b45258f8a08038590070a200e12401c2087d01e06802401f1e1dd2383af170 16 65535 6 63 11 2047 23 8388607
def cc_37_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x911d7355c017005a096805a0160254115005011400452d1013b24ec0341ccc13300cc02a247cb1e047801e007800b4c2810a002800028000 0x298f90009f00253c007a740094e007a5f1ff8b841967e7e8cfb0695f9fb2bec1a56e832ad2fe9589fbab0c1847e0198f8012df4025bc804b750096e2012d160b93f004a7d01f4f80129e80253c804a7800f4ec0129d403d3a004a720094e20129c002d37004a6a0134cc0129880452f004a5a00f4ac01294802522c1417e4e82f30445ca080b8c041703ca292f384a402490c0107e0070f2ff81c801c3880387000705200e0844100f03b0127f8af8fec5c1fcabe3f817000b4d80129a004d32004a600114b80129600752a004a50009690fc4d1002d2e005a4c009490fbc910025203ed1487c628805212006422005a4c0098b8fc4d1002d26004a48009480fb0521f10a23df048021088013171f79a2004a487d6290f84511ef02402184400b498fb5150025ac3ec35400b4b8012961f592a004a507ba0b0f6c150f212c3cd2380094600325600249e00f9380172680124c04081603a02000702002e4d0025a2805a6e0094d402699802531008a5e0094b401e95802529004a457d02920124b5f389480b92500924200e0a401c10be601e7ca0240165310f22e3e3344009490f8891002ca60049487c22880125000f4243da044 14 16383 6 63 11 2047 23 8388607
def cc_37_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x931e28986115ef56055414e1d24548052004020fc13f00d892934a4029009c2260498025048c223008422100840086420008000080000000 0x663e00fa7c0094f001e9d00253822f1700070e0033150025ac006b5400b4b801296007d2a004a5043c2b000e1600249e00e93801b2680124c21033f41f67d832ceafcd9ca0f2bb41957583aadcfcd5b4025ae804b590096aa012d44025a2805a7e0094f40269d802539008a6e0094d401e99802531008a5e0094ba0229700252d004a590094b003a9580252a80ea540094a401294402528004a455ec2f2b405c60e0aca371513ce292f404a4024908038590070a200e0a401c1088401e07c02503c5c2070b8004a7800f4e801e9920b0be4131700190f80521c00273e41517c8242e00861f20003800795445ecf9058df20a8be00497800f2e80125c20183e01e87000f4c90399f207abe41347c8244f80129e003d3a004a708040f8ffc1c0f312c3cf238009460032560024a600694400927803e4e007c9a0049301060580f408001c0840a24445026902c4e20591e40c23c8142908a092001c1040f56e81cad2fed589fc2b0804b4500b4dc0129a804d33004a620114bc01296803d2b004a5200948b0345240249ec0913500925b0204a60389280492100705200e0860300f405012007cf8032df010cbe00497800f2e80125c20183e402070 14 16383 6 63 11 2047 23 8388607
def cc_37_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x81ab5eeb0746e9bf2566d217f385b0996b815ae0169845962163845801d5f02578094532489190ea73ccdcce4a33408c1182673c76471c03056340eed41ac206210012f002040001 0x36b7809d6b00dace03b58c04e37808c6b0138ce02318c07e2f80fc5e0238ba01ed1803537804a6b0134d401a99c04d33004a6300d4be0229780452e806a4f00949601292402521804a410132d603a58c034ad80f95301b29602250c034958049230070d600e18c01c2d80385300709600e10c01c1580382302303c00e04c11c09007d6f00fad601f59c03eb1806c6f00f8d601b19c03e31804c5b0098b203ad9803daf007b4e00d4de0129ac07535006a6701d4cc01298c0352f807a5e0094b601296402529807a520094a201a93c03d2700fa4d01d2d603a58c03cad80795300d29601e50c034958049230070d600e18c01c2d80385300709600e10c01c1580382302303c00e04c11c09006d6f00badc0275ac036b3809d6300bac401f1bc04e35807c670138c601317c0262f004c5d0136de026d9c075af806b5701369e026d3403da380eb450094ce01a99802532804a5f01d4bc01297402527808a4e00949601291c02521804a420094760128dc04cb580996300d2b603a54c03ca58099430232760124ac0249180386b0070c600e16c01c2980384b00708600e0ec0d41d01883600705600e08c0c40f00381303502401717c02e2d805c5700b8a6016d7c025ad805b5700b6a601ad3c025a5806b4700d68601697c02d2b808a4f00f48e01a8fc0351b80595b00b2a601e52c044a180693b00d26602e4ac01c2d80385300709600e10c01c1d80383300705603e0a807c1300b81e00702602e048026b7804d6e009ada01b1bc02e37006c6b00d8d201b19c03631806c6200d8c30ed1800362f805c5e00d8b601b1640362b806c5300b8a401b144035b7806b6e00d6d601ada4035b3806b6300d6c4022d8403daf809b5b00f6ae026d4c025a7804b4e00969a01a9bc03533809a5f01d4ba02695c04d2a806a4f00d48e0268fc04d1e807a3701d46a01a5ac034b180995b0132a601a52c034a180793b01326603e4ac0343700386b0070c601a18801c2d80385300709600e10c01c1d80383300705603e0a807c1301081e00702606a048036b7806d6b00dace01b58c03e37807c6b00f8ce01f18c0262f804c5e0098ba01adbc035b5806b6a00d6ce026d98035b1804b5f00969e012d38025a6809a6f0134ce01a97c0352b807a4f01149a01e91c03d22806a3f00d46e0265ac04cb180695b00d2a601e52c03ca180693b00d2660364ac01c358038630070b600e14c01c2580384300707601a0e80341b00383300705603e0a807c1300d81e0070260360480373f00ee7a00dcec03b9c8026b7004d6d01f8da01b19407e2e807c5501d6f401add8035b7006b6d00d6bc012d6403da9004b5101d4e401a9a803534007a5a00d47403a5f804cbd00997601d2e401256807ca500f94600d27401a4b401c3480386101f09403e11801c0c80381100d24801255002ca20069340070310dc9c21b0be0099780132e90d45c002cb600996401928803a9f004d3a00e93c00b25801f5f00353800ea6000b2f80265a0074b00038700194a803e4f0035ae00c94800fade0375ac03eb380dd6301d8df0d119c06e2f807c5700d6de012dac035b3804b6300d6be012d6c025a9804b4b00d68e03a98803d2d006a3a01d2de0165ba198b580996a8642ce026598074b18059620092b601256a188a580c94a86028e0325180349d80693a00d25a00e1ac01c3180385b0070a600e12ca682510304600707600e0cc01c0d80381900702600e044036b7c4d56e01dad71315a8036b3c4856601dac711d58803e3780ec6b00f8ce03b18c0262f804c5e0098ba03adbe211b380fb5f8826ba01ad5da11aac3f34f87c69a01ed1e1e9a2806a6f0094d70f09a803533c3a2660094c601a97e1c92f42725d00d49f0e493802525804a490094870b090802520804a3b00d46ebdc5ac074b180695b3622b30e054e178a880794b4a62867a44ec034958049230070d600e18c01c2d8038590070a600e14401c258038430070765300e88101b00382b00704622007801c098420120138be02716c04e2b809c5300f6be01ed6c03dab807b5300969e012d2c025a3804b430134be02695c08d27811a4700f47e01e8dc04cad80995301b29603650c03c9d80793301b25600e16c01c2980384b03309404e11801c2180383b00706600e0ac0cc1501382601b03c00e04c06c09006d6f00fad601b59c03eb1807c6f00f8d601f19c03e31804c5f0098bc01317404db7809b6700f6be01ad5c03da7807b470094de0129ac02535004a670134cc01298c0252f807a5e0094bb0b497002527806a4e00949a0128ec0251b80996b0132c601a56c03ca980794b00f2860364ec024958049230070d600e18c01c2d80385300709600e10c01c1d81983a02706c00e0ac01c1180d81e007026036048026b7804d6e009ada0171bc02e35808c6900b8ce01718c02e30805c5f00b8ba01716c0462c805c5700f8aa01714c02e28805b6f00b6da016d9c04db2805b5f00b6ba016d5c04daa808b4f01368e0129bc02535804a690094ce01298c02530804a5f0094ba01296c0252c804a570094aa01294c02528804a4f00949601291c02521804a3b00946e0165ac02cb180595b0132b201654c02ca880994b01128602e4ec024958049230070d600e18c01c2d8038590070a600e14401c2580384300707606a0e80ac1b00382b00704602e07801c0980b81202505800e070046b4808d610134d40229480251d00496a0112bc01656802cab0089520192940325180249f00493a00926c0124c804c9681284a1fe08d0a807801c0c81281200702200e040026b7804d6e009ada0271bc02e36808c6b00d8d202719c03e32808c630118c202717c0462d808c590138ae02314c04628809b6f0196da026d9c04db2809b5f0236ba026d5c04daa808b4f01368e0129bc02536804a6b0094d201299c02532804a630094c201297c0252d804a590094ae01294c02528804a4f00949601292802523809a460094860128ec0251b80996b0132d202658e148b080995b0132a602652c044a181193b00925601248c04c3700386b0070d200e18c04c310038610070c000e16c01c2980384b00708600e0ec0941d0fe03600705600e08c4380f00381302502401f5bc046b5807d67011ac601b1bc02e37006c6b00d8d401b19c04e33006c6300b8c401317c0262f004c5d0136de026d9c045af808b5d00f6ae03ed54035a7806b4d00d68e032d1402537804a6b0094ce01298c0252d804a5a0094b201295c0352b004a530094a201291c03523004a450094760128dc04cb580996300f2b602254c034a580d94900d28601a50406c9d80492b00924600e1ac01c3180385b0070a600e12c0342500384900709001a11801c2180384100707603e0e807c1b00382b00704603607801c0980d812009692b5498806d2d00596e0132d402659802cb100895e00927c0324b401c0c803811013ade0235ac04eb3808d630198de0171b804e35809c6a0138ce02719806631805c620118be01b17804db3008b5e00969c0129bc02535804a670094c601297c0252e804a5b0094ae01295402525804a490094720265ad698b180d95b0112a603252c064a480c94384c2820124ac0249180386b0070c600e16c01c2980384b00709200e10c01c2080382b00704603207801c09814812013ade0235ac04eb3808d630238de02719c0462f80dc570096de012dac025b3804b630096be012d6c025ab804b4b00968e0269a804529011a4a0094640365bc02cb700996b0132d402659c04cb300d96300b2c402254c034a900d94b01929403651c064a30049330092640124b401c358038630070b600e14c01c2581c84a1fa08c00e0ec01c1980382108204000e06c01c0c8038130070220275bc046b5809d67011ac60471bc04e33808c5f0238ae012dbc025b5804b670096c6012d7c025ae804b5b0096b4012d5e161ab004b55009696012d1c02537c2b26e0094d60129a802533c282660094c60129880252fc2725e0094ba01292c02525004a4784a48c0128fc0251f004a3d0132d6b4458c06cad8089530232960124ec0249980492b84825201248c0249080386b0070c600e16c01c2980384b2960943f011801c1d80383300705600e0a401c1180382110c03c00e04c2000900493c01327002e4d00249841d67e7eacfb0815ea0fabcc1a5767eaae306959a0f2b2804b6d0096d2012d94025b0804b4500b4fc0129e804d3b004a7200b4dc0129b402d36004a6a0094d20129a004d33004a650134c801298802530804a600114bc01296803d2b004a5200948b0885a5368b0a8e1594a42a27a0525e88948049210070d200e18401c1480382110a03c0fc049fe2b23f9574 18 262143 7 127 11 2047 23 8388607
def cc_37_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0e06c380b021aa635a0d1a673890f1e24be81cedded16e331b10f63919868f5aed950b64b51d0f3c3a928d52a3265cb4aa24d0c6a521a6045b1d16c00560a0f2cc22b405e58002f 0xb2491789a002cb645d16801b2c801658001c08009d6f011ad602759c046b1c5c46f0138ce02317c06e2b806b6f0096d601ad9c025b1804b5b00d6ae012d4c025a5806b470134d40229480351d00d96f00b2dc0265ac04cb50099670132cc03658c02cb10049530092a403652c064a500d94701928c01a4ec0349d00692d0070d600e18c01c2d8038530070960721288482300383b00706603607801c0d80381900702603604801c08803810011ade0235ac046b3808d6300d8de0271b803635806c6a00d8ce02719803631806c620098be0131780262e809b6f0136ce022d7c045ae808b5701f6aa01ad3c035a6806b4701f68a01a9bc02535806a670094c601296c0452d004a5900d4ae01a95802529804a5100d48e01a91803522804a3b00d46e0265ac04cb180895b0112a601a52c06ca480694300d2820364ec034958049230070de00e1ac01c338038630070be00e16c01c2980383b00707400e0dc07c1b00382b00704e00e08c01c0f80d81e00702600e048046b7808d6b011ace02358c035b7809b6e00d6d601ada8035b3809b6600d6c601ad88025af804b5e0096ba00ed3401da6009a6f0134ce02297c0452e808a5701f4aa03e9340351f806a3d00d46e0328d4034b780496b00d2ce01258c024ad80895a0092b201a55c034ab0049530092a201a4dc0349b00693500925601a49c04c358098630110b602214c06c2080683b01b07201a0cc0341880d82b00d03601204c04eb7808d6b013ace02358c04e37c6e46e00d8d71b51a804e33c6b46600d8c71a11880262f804c5e0098bb190dbc04db3808b5f8c66bb184d5e301aa806b4f6a669a03ed1e2f9a2806a6f0094d601a99c02531804a5b8ac4b40129640352bc392560094a601294403523c392468a448a0128ec0351b80996b5ac2c603656c044a980d94b8b629201a50cd78a09eb13b00d25601248c01c358038630070b600e14c01c25c5a04a00709200e1222c82300384300708200e0eca901d10803600705600e08c4580f00381308c0240135bc026b7004d6d00f8de01b1ac04634806c670138c602318403e2f809c5b00f8ae02714c04db7806b670136be03ad7404dab809b5501369e01ed1c02537809a6e0094da01297c02d2f004a5b0094ae01294c02529004a4700d48c0129140251d804a3700d2d602658c04cad80995300f29602650c08c9d80492b0092460261b801c358038630130c400e16c01c2980384b00708600e0ec0d41d0188360070560120a80241300382303103c00e04c0d409007d6f00fad601f59c03eb1808c6f00d8d60231a804633809c6600d8c601317c0262f004c5d0136de026d9c03daf807b5700d69e022d1c02537804a6b0094ce01298c0252b806a560094aa01291c04523004a4585a4880128ec0251b80996b0132c601e56c03ca980894b00d2860364ec024958049230070d600e18c01c2d803853007096022128044230038430070760660e809c1b00382b00905401209801c1180d81e007026036048026b7804d6e009ada0171bc02e36805c6b00b8ce01f19402e31805c5f00b8ba01716c0462c805c5700f8aa01714c02e28805b6f00b6da016d9c08db2805b5f00b6ba016d5c065aa809b4f00f68e0129bc02535804a6a0094d201299c02d33004a630094c201297c0252e804a5b0094b40129640252c004a5700b4ac01295402529804a5100949e01292c02523804a430094760128dc02cb580b96900b2c601658402cad80b95900b2a601654403ca58099430172760124ac0249180386b0070c600e16c01c2c8038530070a200e12c01c2180383b2a20740560d801c1580382301703c00e04c05c09004d6f009adc0135b403e37807c6d0138d60231a403e33806c650138c601718403e2f807c5d0138b601f15c03e2a809c530136de032db404db3809b650136be03ad7404dab809b5501369e01ed1c02537804a6d0094d60129a402533804a650094c60129840252f804a5b0094b201295c02529804a5100949e01292c02523804a430094760128dc04cb58099690132c603a58404cad8099590132a603a54403ca58099430232760124ac0249180386b0070d200e18c01c3080385b0070a600e12c01c2180383b0250740620d801c1580382303103c00e04c0940900ea6200f4b40128e802cb700996a0132cc016588064a500c94600927401a4b407c2500f84600703200e044036b7805d6e00dad60275a8036b3806d6600dac601758803e37807c6b00f8ce01f18c0262f804c5e0098ba03adbc04db3806b5f0196ba01ad5c035aa807b4f01f69a01ed1c03da2804a6f0094d60129a802533806a660094c601297c0352f004a5d00949e01a93802525804a4900948601290802520804a3b00946e0265ac074b180695b00d2b201a54e298a880794b00f28603e4ec024958049230070d600e18c01c2d8038590070a600e14401c2580384300707603e0e807c1b00382b00704604207801c098450120096920165b804cb500996600b2c401e5580249f00c92d0070420520800a40d00381900703003205801c08807d6f01dad601f59c076b180cc6f00b8dc0331ac04e3500cc670138cc03318c02e31007c5700d8ac01ed58025a7004a6f0094d601299c02531804a5f0094ba01295c0252a804a530094960129240251cafa16b01d2c601e56d2b8a980c94b01929203250e288a080492b00924600e1ac01c3180385b0070a600e12c0642500384900709003211801c2180384100705600e08c0640f00381302902401f5bc06eb5807d6701bac603b1bc08e3380dc5f00f8ae012dbc025b5804b670096c6012d7c025ab804b53009696012d1c07531007a5a0234940128c8074b780596e03d2d60265a80f4b380996601d2c601658803cad80695a02329603252808ca380c9460092660124c80249680386b0070c600e16c01c2980384b03d09441811801c1d80383303d03c00e06c01c0c80381303d02400e04401c08007d6f01dad601f59c076b180ec6f0238ce04717c03e2b804b6f0096d6012da8025b3c573660096c6012d7e2b1af004b5d0096ae012d54025a9804b52009696012d1c02537c5526e0094d60129a802533c542660094c60129880252bc522560094aa01292c02525004a478a048c0128fc0251f004a3d5f22d603a58c03cada551530232960124ec0249980492b89e25201248c0249080386b0070c600e16c01c2980384b29e09441411801c1d8038330070560120a801c1480382800904c00e08c01c1088901e00702610c04802eb7805d6e00bada0171bc02e35805c6700b8c601715c02e2b007c5500b6de016d9c02daf805b5d00b6ae032d5403da7807b4700b4de0129ac02d35005a6700b4cc01298c02d2b805a5600d4aa01a93c02525806a470094860128ec0351b80596b00b2c601656c05cac80595300b2a201e52c03ca180b93b00d25601248c01c358038630070b600e16401c2980385100709600e10c01c1d80f83a01f06c00e0ac01c1180b81e00702602e04803eb7807d6d013ad601f59c03eb2809d6300d8ce01b19803632809c5f00b8bc01316c0262d007c570098ac02714c04629009b6f0136ce026d7c03dab809b4f01369a026d1c065a2806a6f00d4da0129ac03533806a650094c601a97c0252d806a570094a601a93c03526804a4b00949201a91c03522804a430094820128ec0351b80996b0132d202658c074b080795b0132a602652c074a48099430132827a84ec034958049230070d600e18c01c2d80385300709600e12401c2180384100707604a0e80c41b00382b00704606207801c098128120138be02715c04e29807b5f00f6ae01ed4c03da7807b4b00f68e01ed0c0352f806a570094a601a93c02525806a4700948601a8fc0251d806a3700946603256c064a980994b01328601e4ec03c9980692b00924603217801c2d8038530190a400e12c01c2180383b00706600e0ac01c1180c81e00702604a04804d35009a6200f4b401e94807d25006a3a0094640265a803cad00c94a01928c01a4e80349680f84a01f08c0420b001c1081282002103c00e0640940900381100702001f17c03e2d807c5700f8a6026d7c04dab807b4f00f68e01a97c0252d806a570094a601a93c02525806a470094860128ec0351b80995b0132ae02654c03ca580794700f28603e4ec07c9b80692b00d24e01248c01c2d80385300709600e10c01c1d80f83a01f06c00e0ac01c1181081e00703600e04c09409006d6f00dadc0275b403637806c6e00f8da01f17c03e2d807c5700f8a601adbc035b700cb6d8966d801ad9c035b2806b620136be026d5c03da7807b4700d4de01a9b803536806a5f0094b601a95c02529806a4f00949601a91c02521804a3b00d46e01a5b8034b580696900d2c601a58a250b0c491600132b602654c03ca580794301f27601a4ac0249180686e0070d600e1a401c318068620070c200e18001c2d80385300709600e10c01c1d80f83a01f06c00e0ac01c1181081e00702604a04802eb7805d6d00bad601759c03eb2805d6300b8de0171b802e36805c5f0118bc01316c0262d005c570098ac01714c02e29005b6f00b6ce026d7c03dab805b4f00b69a016d1c065a2805a6f00b4da0129ac02d35005a6700b4cc01a99402531806a5f0094b601a95c02529805a4f00b49a01292c02d25004a4900b48e01691803522c3b2440094860129040251d806a3700b2d602e5a402cb180596100f2b602654c02ca580b94900b28601650405c9d80692b00924600e1ac01c3180385b0070a600e12c02c2500384900709001611801c218038410070765380e80ac1b00382b00704602e07801c0980b8120070200171b80462f004c5a0098ac02314804db7007b5601d6a801a9b404d35009a6600d4ca0269780252c809a520094a201a93402524806a450094831185261a8a081a84a00709200e12008c2300384102303c06a04a1b93044416c00d2d001a5921a8b000895c00f2a80124f00349a01a820013afc01b5f4036be009d7a013af20275e004ebb006d7500dae80275c8076b8c4557000badc0275a804eb3005d6200f8fa0231e403e3a808c710098bc01317404dbf009b6e00f68c03ad100353e804a7900d4ea0129c403536809a6a0134cc01a99404d32009a5e0134ba02693802524809a420094820265e6218b880e9598682a200e1e401c388038590070a20460780d409007d6f01dad601f59c076b180cc6f00b8dc0331ac04e3500cc670138cc03318c02e31004c5b0098b4032db803dab006b4600d4de0129ac03533804a6300d4be01296c02529806a4f00d49a01a8d57c0b580e96300f2b695054c064a580f9490192860325040649c80692b00924600e1ac01c3180385b0070a600e12c01c248038430070824100d001c1580382301903c00e04c0a409007d6e011ac401f15802db7009b6a0136cc016d8804d35009a6600f4bc01a97403d29004a3901b2720364c40cc1d0038390070700460d801c1880d81e01b02401f9f804f3d007e76013ce401f5f8046bd007d76011ae40135b8026b6809c7e0118f40271d804639007c6e0118db1011b003dab007b5400f68c0269e804d3b007a6e0114da01e9780352e808a5c0094b201e94802528806a4d00949201290403cb480d96100f2b202254406ca48089410070d200e18401c2c80385100709200e10406c0f00d812 18 262143 7 127 11 2047 23 8388607
def cc_37_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3ed6c790aaaeaa2909fb225a4991a9e293b81d11e24a75e55b1cc6a83d8eb75ced951454b5210dbf40660dcca31ea8b2aa24310908021a5083861acc453af12a48323106cb80036 0x13ade0275ac04eb3809d630178de02719c04e2fc8645700d6de012dac025b1806b5f0096b601ad5c025a9804b4b00d68e0269a804d29006a3a0092d60125a804caf80895e90a2b601e56a420ab8079560132a602254a418a580c94a90428e0325180349d80593a00d25a00e1ac01c3180385b0070a600e12cac82511004600707600e0ce4080f00381b00703200e04e3f80900381100702003ed94094b400995a01328401a4a801c348038680090b402613804c250098460130840320e80641b00582a00d03a00f5b801eb6004c6f0098dc0131b4035b7809b6d00d6d601ada4035b3806b6500d6c6026d8404da7809b4b01368e026d0c0353780ca6d00d4ce01a99407d2a809a4f01f49a02691c04d22809a3f01346e01a5bc034b700696d00d29e01a538024a5804949009286026508024a080693f0092760264e80349b8069360092660124ac0349380686b00d0d201a18e3e83081285901309602610c04c1d80983301f05601a06c02409809a6a0134a401a8e8024b500995e0132b402655804ca900f94a01f28c0164e80349680384a01f08c00e0b408416004d6f009adc0135b403637809c6d00d8d601b1a403633806c6500d8c602718404e2f809c5b0138ae02714c035b780fb6d00d6ce01ad9404daf80fb5d0136ae026d5404da7809b4700d4de01a9b803536806a5f00d4bc01296c0252c804a530134a401294403527804a4b01349401a91c03523004a4300947601a8dc034b580696900d2c71ec58404cad80995301329602650c07c9d80692b00924600e16c01c2b80385300709e00e12c01c2380384300707600e0e801c1b80f83600705600e09c01c1180381f02103c00e04c01c09004d6f009adc0135b404e37c9746d00d8d71b51a403633c484650138c725918404e2f809c5b0138ae02714c07db7c9536d00d6ced6cd96499afc9235d0136af244d5404da7c8c34700d4df22c9ba3b136806a5f9164bc01296c0252c804a538ee4a401294403527804a4b8ae49401a91e1d123004a4300947601a8dc034b59b51699142c71f858404cadad915351e29602650cf709d80692b0092471f01b801c358038690070c71e818801c308038600070b600e14c01c2580384300707655c0e88781b00382b00704624007801c0984b0120098be01316c0262b804c530136be026d6c04dab809b5300b69e016d2c02da3805b430234be04695c02d27805a4701347e0268dc05cad80b95300b29601650c04c9d80993301725605617801c2d8038530250a400e12c01c2180383b00706600e0ac0941501582601703c00e04c05c09004d6f009adc0135b404e37806c6b00d8ce02718c02e2f805c5b00b8ae01714c04db7806b6700b6be016d5c04da7809b470094de0269b802536c7826c0094be0169780252e804a4f00949601292802523809a460094860128ec0251b80696b0132c601656c02ca980994b01328602e4ec024958049230130dc00e1ac01c318098620070b600e14c01c2580384300707604a0e80ac1b00382b00905401209801c1180b81e00702602e048026b7804d6e009ada0171bc02e35805c6700b8c601717c02e2e805c5b0118b201715c03e2a805c5300b8a2016dbc02db6805b6701f6ca016d7c02dae805b570196aa026d3c075a3804a6b0094d40129a402533805a660094c60129840252b805a560094aa01293c02525804a470094860128ec0251b80596b00b2c601656c05cac80595300b2a202e52c04ca180b93b00925601248c01c358038630070b600e16401c2980385100709600e10c01c1d80f83a01f06c00e0ac01c1180b81e00702602e04802eb7805d6e011ad602359c02eb1805d6200b8de0171b804635808c6a0118ce01f19802e31805c620098be0131780262e805b6f0136ce022d7c045ae808b5701d6aa022d3c045a6808b4701968a0129bc02535804a670094c601297c0252d804a590094ae01294c02528804a4f00949a01292c02524804a4700948a01290c02520804a3b00946e0265ac02cb180895b0112a602252c06ca48089430112820364ec024958049230070d600e18c01c2d80385300709600e12401c218038410070760660e80c41b00382b00704603607801c0980d81200badc01758802d31007a5a0094740165b8044b500896600b2c4012568064a500c94600927c0124e80249b00493200f25a07a12809c230038190070220175bc02eb7007d6b011ad401f59c03eb3005d6300bac40171bc02e37007c6b00f8ce01718c02e31004c5f0098bc01317402db7809b6700f6be032d7403dab807b5500f69e046d3403da3807b450094de0129ac02535004a670134cc01298c0252f804a5d0094b60129640252b804a550094a601294402527804a4b00949201291c02521804a410094760128dc04cb580596300f2b601e56403ca9c7415100f29601e50c08c9d80492b00924600e1ac01c3180385b0070b200e14c01c2880384b00708600e0ecab01d01383600705600e08c09c0f003813094024012d2402cb700895e00f2b401e558044a900493e01925a00e0840a41001481a00703200e0600640b00381100bade03b5ac076b3805d6300b8de0171b80662f808c5e0198b601f1680662b807c560198a602314802db700cb5600969c0129bc02536804a6b0094ce0129940252f804a5b0094ae01294c02525804a4900947202e5ac02cb180e95b4b42a603252c064a480c9438e42820124ac0249180386b0070c600e16c01c2980384b01909400e12401c2400c84600708600e10401c1580382301903c00e04c0a409005d6f017ad602f59c02eb1805c6f0178ce04717c0762b804b6f0096d6012d9c025af804b5b0096ae012d4c025a5804b4700b4c403a96808d25004a3200b2c601658805caf80895e0172b601e56805cab8079560172a602254805ca580c94a01728e02e5180249980493200925a00e1ac01c3180385b0070a600e12c0f42501784600707600e0cc05c0f00381b00703200e04c05c090038110070200175bc076b580ed6700bac60171bc08e33811c5f01d8ae012dbc025b6804b6b0096d4012d9e3b9b3004b650096be012d6c025ab804b53009696012d1c02537c7626e0094da01297e3a92f004a5b0094b401295e3992b004a530094a401292c02525004a478e248c0128fc0251f004a3d0172d601658c074ada581530232960124ec0249980492b8e025201248c0249080386b0070c600e16c01c2980384b2a809443411801c1d8038330070560120a801c1480382800904c00e08c01c1088e01e00702612004802eb7805d6e00bada0171bc02e35808c6900b8ce01718c02e30805c5f00b8ba01716c0262c805c5700f8aa01314c02628805b6f00b6ce016d7c02dae805b570136aa022d3c04da3805a6f00b4da0129ac02d33806a650094c601697c02d2e804a5b0094b201695c0352a804a530094a201a93c02525806a470094860128ec0351b80596b00b2c601656c04cac80595300b2a202652c044a180b93b00d25601248c01c358038630070b600e16401c2980385100709600e10c01c1d81a83a02b06c00e0ac01c1180b81e00702602e048046b7808d6b011ace02358c03633809c6600d8ca01b17c0462f006c5d0136de026d9c045af808b5700d69e01ad34035a380cb4500d4de0129ac03533804a6300d4be01296c0452d006a5700d4ac01294c03523806a4600d48a0128ec0351b80996b0132c602256c044a980694b01b29201a50c034a080d93b00d25601248c01c358038630070b600e14c01c2580684a00709200e1200342300384300708200e0ec07c1d00f83600705600e08c06c0f00381301b0240235a4046b0809a6a0114a47b49280251900696a0112bc01656802cab0089520192940325180249f00693a00d26c0124c804c9681284a21808c00e0840941000381900702201b5bc036b7006d6d0138de0171b402635804c690138ce01f19404631804c610138be02316c0462c809c570118a602314404db780cb6d0136ce026d9404daf809b5701169e026d1c03537806a6d0094d60129a403533806a650094c60129840352f806a5d0094b601a95c0352a804a5300d49e01292c04d25006a4701348c01290c0251d806a370132d60265a404cb1c6c1610132b602654c04ca58089433d827601a4ac0249180386b0070d200e18c01c3080385b0070a600e12c01c2180383b02507442c0d801c1580382311a03c00e04c09409005c5f00b8b601715c02e29805b5f00b6ae016d4c045a7808b4701168601697c0252d805a570094a601a93c02525806a4700948601a8fc0251d806a3700b2b601654c044a580894301727602e4cc034958049230070b600e14c01c258038430070760320e80641b00383300705600e08c05c0f00381301702401717c02e2d805c5700b8a6016d7c02dab808b4f01168e01697c0252d805a570094a601a93c02525806a470094860128ec0351b80595f00b2b601654c044a780894b01128602e4ec05c9b80692b00d24e01248c01c2d80385300709600e10c01c1d80f83a01f06c00e0ac01c1180b81e00703600e04c05c09005d6f00bad601759c02eb1805c6f00b8dc0171b402e2f808c5e00b8ba016dbc02db3808b5f0116ae016d3c02da6805b4a00b68e016d18065a2c6a34400b4de0129ac02d33804a6300d4be01296c0352b804a5300b48e01691803522c3b24400947601a8dc02cb58059630112b602254c02ca580594a0172931a452002ca300594300b28202e4ec034958049230070d600e18c01c2d80385300709601612801c2480384800b08c00e10c01c2080383b01f07403e0d801c1580382301703c00e04c05c09006d6d00b8da0131a402e32804c610136ac01a9b402534806a650094c201a9740352a809a4a01348d1745a6338b08038690070c20460780d40945e25800d2b917456005caa0069500070b001f5b4046b4807d65011ac20171f804e3d009c7600b8e40171b804e36805c6c0138d401b1a40363400ec660138cb19919002e31006c6100b8c00131780262e809b760136cc01a9f40353a806a6d0094d201a99402530809a5a0094b202695802528809a4601d48b1945a4074b0c5c14901328200e1a401c3080984a00709200e12004c2300384102303c06a048046b7806d6b011ace01b58c04637808c6b0118ce02318c0262d804c5a0116ac022d1803537804a6b00d4ce01298c0352b808a5601f4aa01292c04525004a4900d48e02291802521804a410132d602658c044ad80695301129602250c034958049230070d600e18c01c2d80885a0110ac00e14c01c2580384300705600e08c06c0f00381301b02401f5b8046b1009c6600f8bc016db804db5009b6600b6c401e96803d2b006a550094720364e406c9880383900706203607806c09007e7e013cf401f9d804f39007d7e011af401f5d8046b9009c7e0118f40271d804639007c6e0118db1891b00262f004c5d0136ec01edb803daf008b5c0094d201a99402530807a5a0094b201e9580352a807a540094a201e91803d2280796901b2c201e564044a880d94901128200e1a401c308038590070a202212801c2480384801108c00e10406c0f00d81200fade0275ac03eb380ed630138de01b1ac04e33806c6301f8be04717807e2e809b660116bc01a9bc02535806a670094c601296c0252c806a570094a601294403523807a4600f48a0265ac074b180795b0232a603652c034a180692b00924600e1ac01c3180385b0070a600e12c07c2500f84600708600e0ac01c1181181e00702608e048066b7805d6e013ad60275a804eb3809d66019ac601758804e37808c6b0138ce02318c0262d804c590136cc01ad78045a7006a6f0094d601a99c02531806a5700d4aa01292c03523804a4300d46a0265ad6c0b180c95b0192b203254c07ca880d94b0112860324e4034958049230070d600e18c01c2d80c85a0070b200e1600642b0038530070a200e12c01c2180382b00704603207801c09814812 18 262143 7 127 11 2047 23 8388607
def cc_37_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xf464ef75b2d9d908cbb99d72d6758915ca7727b4cd99522b1b24d17a04c9020075183a801c420ac6c3a3811d688c04450222010f0406c182d12140508c28264012020012 0x26b7804d6e009ada01b1bc03e36806c6b00d8d201b19c03632806c630118c201717c04e2d809c5700b8a601adbc065b6806b6700d6ca016d7c07dae809b570136aa026d3c04da3804a6f00b4dc0129b40252f805a5e0094b601296402529804a520094a201293c02525804a4a00948e01a91802521804a3b00946e01a5ac034b480696393e2c202656c02ca980994b01328603e4ec0249580492300d0dc00e1ac01c3480386300d0c400e18401c3000385b0070a600e12c01c2180383b01f07403e0d801c1580382302103c00e04c09409008d6f011ad60235a8046b3809d66011ac60231bc02e37008c6b00d8d402319c04e33008c6300b8c401317c0262f004c5d0136de026d9c045af808b5d0116ae046d54045a7808b4d01168e032d1402537804a6b0094ce01298c0252f804a5b0094b40129640252b808a560094a601294402527804a4d00949601292802524804a4800948e02291802522804a430094820128ec0251b80996b0132c602256c06cac8089530112a202252c06ca48089430112820364ec024958049230070d600e18c01c2d8038590070a600e14401c2580884a00709200e1200442300384300708200e0ec0cc1d11603600705600e08c06c0f00381301b02401f5bc02eb7007d6b013ad401f59c036b3007d6300bac401f1bc03e35809c6a00f8ce01f19803e31804c5f0098bc01317404db7809b6700f6be026d7403dab807b5500f69e026d3403da3807b450094de0129ac02533804a630094be0129740252d804a590094ae01295402529804a5100949e01292c02524804a470094860129040251d804a370132d602658c03cad80795900f2a602654403ca580794900f28602650408c9d80492b00924600e1ac01c3180385b0070b200e14c01c2880384b00709200e10c01c2080383b03507404e0d801c1580382302703c00e04c0d409004b495524c4a4c96804cb300895e00f2b401e558044a900493e01925a00e06401c08809d6f013ad602759c04eb1809c6700d8cc02717c0462f00cc5b00f8b403315c03e2b009c530118a4026d98025a7004a6f0094da01299c02532804a630094be01296c0252b804a530094960129240251c80996b5ba2c6a4856c04ca980c94b01929203250e4d8a080492b00924600e1ac01c3180385b0070a600e12c01c2480384300708200e0ac01c1180c81e00702605204804eb7809d6b013ace02758c05e37809c670138be04715c025b7804b670096c6012d7c025ad804b570096a6012d2c025a3809a6a0134a40469280251900996b00d2d402657c044af01e95b00f2b407a55c03cab0099530112a404652c064a501194701928c0124cc0249900492d0070d600e18c01c2d80385300709607a1288a82300383b00706600e0842701000381b00703200e04c01c08809d6f013ad602759c04eb1811c6f0138ce02717c08e2b804b6f9406dc012db4025b3804b650096c6012d88025af804b5b0096b4012d5e1e1ab004b53009696012d1c02533c9e2660094ca01297e4e92f004a5b0094b401295e4e12b004a530094a401292c02525004a4793448c0128fc0251f004a3d0132d6b6c58d488ad8099530232960124ec0249980492b93225201248c0249080386b0070c600e16c01c2980384b2b409445011801c1d80383300705600e0a401c1180382112403c00e04c26809007d6f00badc0135ac026b5007d67009acc01f58c02eb1007c6f00f8d60271a803e33807c6600f8c601b15c0362b006c550136de026d9c03daf807b5d00f6ae026d5403da7807b4700d4de0129ac03533804a6300d4be0169740252d804a5900d4ae01a95402529804a5100d49e01a93402525806a4700d48a01290c0251d806a370132d602658c03cad80995900f2a601e54403ca580794900f286026504f789d80692b00924600e1ac01c3180385b0070b200e14c01c2880384b00708600e0ec0d41d01383600705600e08c09c0f0038130350240235bc046b5808d6a011ace027598046b1808c6f00b8dc0131ac02635008c670098cc02318c02e31006c5f00d8bc01b17404db7809b670116be022d5c045a7808b4d01168e032d1403537804a6b00d4ce01298c0352f806a5d0094b60229680352b808a5600d4aa01294c03527805a4d00949602292802524806a4701148c01a9161d922004a430094820128ec0351b80996b0132c602256c06cac8089530112a202252c06ca48089430112820364ec034958049230070d600e18c01c2d80385300709600e12401c218038410070760660e88981b00382b00704603607801c0980d812009ad60135a804e37809c6b0138ce02718c0662f807c5d0138b60231640662b807c550138a602314404db3006b5601369c01a9bc02535804a6300d4be01697403527804a4b00d48e01290c0351a80996b5b42c603256c07cac80c9530192a2a4052c04ca180c93900d25601248c01c358038630190bc00e16c01c2c8038530190a400e14401c2800384b00708600e0ac01c1180c81e00702605204802e33008b5e00f6b401ed58045a9005a6e00b4da01698804d2d009a5600947202e4e405c9880383900706202e07805c09004e7e009cfa0275f802ebec9457c0138fa0271e404e3a809c7100b8da0271a404e32805c6100b8ba02716404e2a805c5100b6cc026d9002dab005a7e00b4fa0169b802d36805a6c0094d201698802530805a5d0094b201294404d25009a460132f202e5c404cb48059610172b201654404c3f0038790130e400e1c401c380038690070c200e16401c2880b81e01702403f5bc07eb7011d6d0138de01b1ac03633809c6300b8be02716c0762b805c530136ac0169bc02d37005a6d00b4be01296c0252c804a530094a201a93c0252580ea4a00d48e03a9180252180696b01f2c602e56c02ca980e94b01328601a4ac0249180f86e0070d600e18c07c3100385b0070a600e12c01c2180382b00704604607801c09823812009ad60135a404e37809c6b0138ce02718c04e2f806c5b00d8ae02714c04db7009b5e01368c01a9bc04d37004a6b0094d201298c04d31004a6100d4be02697807d2e806a4f00949602692803523809a460094860265ac04cb180695b0132a602652c04ca180692b00924600e1ac01c3180985e0070b600e14c04c2900384b00708600e0ac01c1181181e00702604a04802e37004c6a0098cc0171880362f009b660136bc0269b804d31006a5d00f4b401e9580352a80ea5400b49a01292402d22804a4192029321c50401c2480384102303c06a04a4493848e17c00d2f001a5d2438b800493c00d26800e1c00273f004e7d013afc01f5f403ebe006d7a013af201b5e0036bb007d7500dae80275c8076b8c8f57000badc0275a804eb3005d6200f8fa0231e403e3a808c710136cc026d9004daf009b4e0134fc03a9f404d37004a690134c40129840352e804a5900d4aa01294403526807a4a00f48c01a9140752200997990c2e203a566468a880987e0070f20261c801c388038700070b200e14408c0f01a812009ade0135b8026b6804c6f0098be0131780262e806b6f00d6d601ad9c035b1805b5f00b6b6016d5c02da9805b4f00b69a016d2c02da3809b4500b68601a9bc03533805a5f00b4ba01695c04d2a805a4f00b48e0268fc04d1b80696b00d2c601656c02ca980594b00b2860264ec04c9980b92b00d0dc00e1ac01c318068620070b600e14c01c2580384300707600e0cc01c1580f82a01f04c02e07801c0980b812009cfc0139f404ebe806d7900daea0275c407e3e806c7501f8da027194035bf006b7d00d6dc012da404db1004b610136b401ad580353d006a780134d40269480351d00496a0132bc02656804cab00995201f29403e51802c9d00692d00d0fd1f41f001c3c8068720070e31ec1c007c2500f84602103c00e0640940900381100702001a49001c2c0059349124c12205b003cb400796490e2c002257003caa0038100134d801e99004c9e00892c02705806a08004f3c006a600134a00225b003cac0099500070c004e0700d40800ca5401f2780320b00a41000381000d6b803252001c2800c81c0290200269a804d29006a3a0092d402657809cad0139560132a4032528064a300693a00d25a0861180941600381e0070380320e004d35009a5200d4740125a804caf01a95a0352ac0265480a4a501494600d27401a4b401c2548004600707a00e0d401c1681082c 17 131071 7 127 11 2047 23 8388607
def cc_37_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xffdcfb29b9191ad37c89c6087b00097c87bd02de012c75347b891e448c062d32f04d6cd6b404d725ca32c449a22204fa2e7a06319718a04c4025f85235909310126e0012 0xbade0175b402eb5805d6700faca0171bc02e37005c6d00b8be02317802db3005b4697a6880169bc02d35805a6700b4c602697c03d2d807a570134a601693c02d26805a4b00949201691c03522805a430094820165ac05cb480596300b2c201e56c04ca980594b01729201650c02ca080b92b01724600e1ac01c3180385b0070a600e12c02c2500384900709001611801c2180384100705600e08c05c0f00381301702401717c02e2d805c5700b6be022d3c02d2f805a5b00b4ae01694c04527807a4b00f48e02290c0651f80ca3b01946e0328cc02cad80595300f29602250c05c9d80b93301725602e48c01c2d80385300709600e10c01c1d80c83a01906c00e0cc01c1580382301703c00e04c05c09007c6f00b8dc0271ac04634807c670138c602718806630cbd46000f8be01717804e2d809c5900f8ae02714c02e2900cc5100f6de026db804db5808b6900f6ce026d8c04db1008b6100f6be026d6c03dab809b530134de0269ac04d33809a630134be03a97404d2d809a570134aa02694c06527807a4b00f48e03290c04d1f809a3d00f47601e8dc0751a809a330132d602658c04cad80995300f29603250c03c9d80993302325604648c01c358038630070b600e14c01c2580384300707600e0cc01c1580382301903c00e04c0a409007d6f00fad601f59c03eb1807c6f00f8d601f19c03e31808b6f0116d6022da8045b3809b660116c60269bc04d35809a670134c601e97c03d2d807a5700f4a601e93c04526807a4b00f48e01e91403d21808a3f0114760228dc0451980996b0132c601e56c03ca980794b00f2860224ec0449980d92b01b24600e1ac01c3180385b0070a600e12c01c2180383b00706600e0ac01c1180c81e007026036048036b7805d6e00dad601b5a8036b3809d6600dac601758803e3780ec6b00f8ce03b18c0262d804c5900d4de01a9b802535806a670094c603a9880352b806a5600d4aa01292c03d25006a4700d48c01290d7e0b580e96300d2b6046564034a980695100f29698050c0349580692900924604648401c358038630070b601a16801c2c80385800d0ac00e14c01c2880384b00708600e0ac01c1181081e00702608e04803f3f00ee7a00fcec03b9c80663b007c6e00f8bc046db403db4807b650236c2046d7403daa80ea7200f4d401e9a003d2d00e97e0132f40265d8074b900493e01f27403e4d80249900792d0070d200e18401c0c80381101d4f80269d00749e00592c00faf801e9c00753000597c0132d003a58001c38011a4c00d4880464f0024960038180198b00125300349c01193000fade0375ac03eb380dd6301d6de046dae469b380eb6301b6be01ed6c03dab80db5301d4c401e968074b780596e9702d60265aa5b8b380996601d2c601658808c9f80493e96c27601a4ea5a89b8069360232660124c803c9680386b0070c600e16c01c2980383b00706600e06c01c0c80381300702201f5be622b700ed6b986ad401f59e5fab300ed6397cac401f1bc07635807c6701d8c72f0d9a5d9af4bb34e01d4de0469ae4613380ea630234bf2e897403d2d804a5900f4aed0895408d29804a518c249f18093403d25807a4787a48a04690d7d8b580e96300f2b677c5665c8a9cb415100f29697c50cde0958119230070d600e18c01c2d8038590070a600e14401c2580384300705600e08c4a00f0038130a20240175bc02eb7008d6b011ace01758c02eb1005c6f0098dc0231ac04635008c6700f8cc01318c02631005c5f00b8bc01717402db7809b670116be022d5c045a7808b4d01168e032d1402d37804a6b00d4ce01298c0352f806a5d0094b601a95c0352a804a5300d49e01a93402525804a4900d48e01a91402521804a4100947601a8dc04cb58059630112b602254c044a580d94901128602250406c9d80692b00924600e1ac01c3180385b0070a600e12c01c2480384300708200e0ec0cc1d01883600705600e08c06c0f00381301b02404e0b002eb7005d6200b4c401e968f9125004a3200b2dc0225a8044b300596200b2b4032528064a300493e00d27401a4d80249900792d2bc09404e11809c0f00381996202400e04401c08007d6f011ada0135ac026b4807d6700faca01758c026b0805c6f00b8dc0171b402e2f805c5e00f8b601f15c02e29805c5200f6de032db403db3807b6500b6be026d5c03da7807b4700d4de01a9b402535804a6900d4ce01a99402531804a6100b4be01296c04d2d006a570134ac01294c03527806a4d00949601a91c03522804a4300947601a8dc03cb580796900f2c72c058404cad80595300f29601e50cf889d80692b00924601e1b801c358038690070c601e18801c308038600070b600e14c01c258038430070765740e809c1b00382b00704604e07801c09850012009ad60135a802e37805c6b00b8ce01718c02e2f805c5b00b8ae01714c02db3005b5600b4ce01699807d32804a5b00b4b401296402d2b805a560094a601294403527804a4b00d48e01290c02cb580596300b2b601654c05ca580b94300d25601248c01c358038630070b600e14c01c2580384300705600e08c05c0f0038130170240171b804e2b008b5e00f6b401ed58045a9005a6a00b4cc01a9940251c80b93901726204a0e801c1c80383802306c00e0c405c0f00b812013afc0175f656abe004d6e009ada0271f404e3c809c750138e20171b404e34809c6500b8c201717404e2c809c5500b8a2016df802db7005b6c01368c0129e40353a804a7100b4d40129a402d33006a650134c801298402d2b009a550132f202e5c404cb48059610172b201654401c3c8038710070d200e18401c2c80385101703c02e04807eb7811d6e01fada0271bc04e35809c670138c601717c04e2d80ec5700b8a6016db8075a3004a6b0094d201a99c02531804a6100d4ae02695804d2a806a4f00949601a91c0252180996b0232c602e56c02ca980e94b01328601a4ac0249180386b0070c600e16c01c2980384b00708600e0ac01c1181181e00702608e048026b5804d690198de01f1b406635808c690198ce01f19406631808c6100b8be03b16c0762b805c5300b6dc016d78065a3006a6700d4ca01296c0352b804a5300d49e01292c03523804a4300d46a0325ac064b480c96301f2c202e56c02ca980e94b4bc2860324e4034958049230070d600e1a401c318038610070b600e14c01c2580384323206800e0ac01c1180c81e00702605204801c08008d6d009ad2023594026b0805c6d01368c01a9b402534806a650094c202696804d2b006a4d00d48b2905a6548b081186e0070d206a18801c3080386002303c06a04a5293400596c9482d003659002cb001a820009cfc0139f403eb6808d6900faca02358402e3f009c7a0138ec0171c802e37009c6d00b8d80271a804634808c6801d8cc02719654232005c620118c201718004dab009b460134f40129e404d3b004a710134cc0269940352e806a5500d49a01292403522804a419462d203a586538a48099410070d200e18401c2480384102303c06a04802c9200381894a4b0022572520ac00b9540112a00175bc05eb580bd6700bac60171bc05e33ca345f01d8ae012dac035b3804b6300d6be012d6c035ab804b5300969601ad1c02d3100ea5a00d47401258c024b100b95f0112bc02e56c03cad00b95700f2ac02e54c044a900b94b01929402e51c05ca300693b00d2740164b401c358038630070b600e14c01c2595c04a02f08c00e0ec01c1980381b00703200e04c01c08804d6f009adc0135b402e3780ec6b01d8ce01718c02e2fc4d45d01d8b72c91640762bcaf45500b8a71a114402db7cae36d9586cf2acd9402dafb6735d01f6af2a8d56531a780eb470094d72809a802534806a679164cc01298c02530806a579164ad27895403527804a4b00d48e01290c0251d806a370172d601658c05cadca215900b2a66cc544074a5a5c1433e027601a4ac0249180386b0070c600e16c01c2c8038530070a200e12c01c2180383b2b60744600d801c1580382312603c00e04c27809004d6f009adc0135b402e37805c6b00b8ce01718c02e2f805c5d00b8b601715c04e2a805c5300b6de016d9c02daf805b5701369e026d1c02533805a660094ca01295c02d2b004a558f04a801293c02525804a470094860128ec0251b80596b00b2c601656c02ca980994b01328602e4ec024958049230070d600e18c01c2d80385300709600e10c01c1d81283a02b06c00e0ac01c1180b81e00702602e04804d35009a5200947402257803cad0079560112a4032528064a300493a00d25a03e12807c2301081e00703204a04801c08803810 17 131071 7 127 11 2047 23 8388607
def cc_37_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x989ac8ce231d30b377ebbbb8f5c0eed2b76530b24158e10c5c561e42e3b155f09eb149192460919287f753c6d1c47cc478547724b60eedc5e6422730ded05a541dbe003b 0x7d6f011ada0171bc02e37005c6d00b8be01717803e2d805c5300b8a4026d5803d37806a6d00f4d60129a403d33806a6500f4c601298402d2f809a5b0134ae01694c03d27807a4b00f48e01e90c03cb580796900f2c737c58404cad80595300f29601e50ce209581192300f0dc00e1ac01c3480386300f0c400e18401c3000385b0070a600e12c01c2180382b00704604e07801c09857012009ad60135a802e3780ec6b01d8ce01718c0362f807c5d00d8b601b1640362b806c5500d8a602314402d37805a6e0094d601298c02d31005a5f00b4bc01697403527804a4b01d49401a91c03523004a430172d601658c034ad80695900d2a6046544074a5a6314300d25601a4a4024918119210070d600e18c0342f00385b0070b200e14c034290038510070a000e12c01c2180382b00704604207801c0982381200bade02f5ac05eb3805d6300b6de02edac05db3805b638ca6be03ad6c075ab811b5300b4c403a96805caf80895e0172b601e56805cab8079560172a602254805c9f80493e01727601a4e805c9b8069360172660124c802c9680386b0070c600e16c01c2980383b00706600e06c01c0c8038130070220171bc0763580ec6700b8c601717e6222e80ec5b9c28b203b15e6f22a805c539908a3360d9a6c1ab005a6f95c4da0469ae49933c9226500b4c601697db392e811a5b0094b204695e6e92a805a530094a319093c0752580ea4702348602e5ac02cb180b95b9b82b201654cf00a880e94b4c228670c4ac08c9180386b0070c600e16c01c2c8038530070a200e12c01c2180382b00704626007801c0985601200fade0175b803e35809c6a00f8ce01f19803e31807c5700f8ac01f15404d37809a6b0134ce02698c03d2f806a5d00f4b601296403d2b806a5500f4a601294403d27807a4b00f49201e91c03d21809a410132d602658c03cad80995900f2a601e54403ca580794900f286026504e10958119230070d600e18c01c2d8038590070a600e14401c2580384900708600e10401c1580382302703c00e04c0d409008d6f011ad60235a8046b3809d660118de0171b80462f808c5e0118ba022d58045a34bd3440134de0269ac04d33809a630114be02296c08d2c808a570114a602294404527806a4d01149601292404523806a4501148601290404cb58099630112b6036564044a9808951011296036524044a180894101b25603648c01c358038630070b600e16401c2980385100709602212801c2480384801108c00e10c01c2080382b00704603607801c0980d8120136de026dac04db3809b6300b6be016d6c02dab805b5300b69e016d3402da5805b4701368a016d0c04d37809a6b0134ce02698c02d2f805a5d00b4b601695c04d2a805a5300b49e01692c02d23805a4301347e0268ec04d1b809a330132d602658c02cad80595300b29601650c04c9d80993301725602e48c01c358038630070b600e14c01c2580384300707600e0cc01c1580382301703c00e04c05c09004d6b009ad201b1bc03636806c6b0118d201b19c03e32806c6300d8c202717c04e2d809c570138a601a99c03533006a650094b60269680352b806a560094a601a93c03527004a4b00d48e01290c04d2100696b0232d201a58c034b080995b5c42a6a5452c04ca180692b00d25201248c08c9080386b0070d200e18c01c3080385b0070a600e12c01c2180382b00705200e08c01c1081081e00702608e04804ebe809d79013aea0275c404e3f009c6e0138ac046df404dbc809b750236e2046db404db2809a7a0134f00269a804d29011a320132bc02656804cab00995200927c03e4e807c9b00493201325a00e1e401c3880382102504000e06401c08809a6c00f4c80264f00449601a830013cf002698004d2800896c00f2b002654001c3001a82002349801a91008c9e00492c04706003316004d20011a3000929801a4e008c980038400470400275bc04eb5809d67013ac602edbc04db5809b670176c6026d7c08dadc433570136a60269a804d29011a320132be02257a6a8ad80795a9a82ae01e55804ca980895202327e0124fa6989d80693a9a426e01a4d808c9980493201325a00e1ac01c3180385b0070a600e0ec01c198038210aa04000e06c01c0c8038130070220271be6d236809c6b99c8d202719e5fa32809c639b28c202717c04e2d809c570138a7360dba6c1af4bc3460234df35c9b404d35804a690134ced6c99408d31804a619584bf2ac97404d2d809a579224aa04694c04d27811a4b88448e02690c04cb59e11699ac2c734458404cadae115352829602650ce08958119230070d600e1a401c318038610070b600e14c01c2580384300705600e08c4b80f0038130a80240175bc02eb7005d6d00b8d60231a402e33805c6300b8c201715c03e2a805a6f00b4d601699c02d31805a5f00b4ba01696c0252c805a5700d4aa01694c02528808a4f01349602691c0452180596b00b2c601656c04cac80595300b2a202652c044a180b92b01724600e1ac01c3180385b0070b200e14c01c2880384b00708600e0ac01c1180b81e00702602e048046b7808d67011ac602319c04e33008c650118be0231780462e808b5601168c0269bc04d35809a670134c602297c0452d808a570114a602293c03526808a4b00949202291c03522808a430094820265ac04cb180895b0112a602252c06ca48089430112820364ac06c9180386b0070c600e16c01c2980384b00709200e10c01c2080382b00704603207801c0980d81202505800e070046b4808d610134d4022948e011d00896a0112bc01656802cab00895200927c01a4e80349b00493201325b33407801c0c81281200702200e040046b7808d6e011ada0271bc02e36809c5f0118b602316404629808c5101368c0269bc03536809a6b0094d202699c03532809a630094c202697c04d2d809a570134a602293c04d25809a470114860265ac04cb48099639982c202656c04ca980994b0112866fc4ac08c9180986e0070d600e1a401c318098620070c200e18001c2d80385300709600e10c01c1580382312c03c00e04c09409005c5f00b8b601715c02daf805b5b00b6ae016d4c035a7806b4b00d68e01ad0c02cad80595301129602250c0349d8069330070b600e14c01c2580384300707600e0cc05c0f00381301702401717c02e2d805c5700b4be01696c02d2b805a5301149e02292c04523808a4300b2be01656c02ca980894f01129602250c05c9780b92b01724e02e48c01c2d80385300709600e10c01c1580382301703c00e06c01c0980b81200bade0175ac02eb3805c6f00b8dc0171b402e2f808c5e00b8ba016d1a5e9a2005a6f00b4d601699c02d31808a5f0114b602295c04529805a4f00b49a01692c02d25004a4900949001691c02d23006a4599448801690c0252080596b00b2c602256c044a980594b00b29402e526648a400594600b28601650405c9580b9230070d600e18c01c2d80385300709601612801c2480384800b08c00e10c01c2080382b00704602e07801c0980b812013ade0235ac04eb3808d6300d8de0171b803635809c6a00d8ce01b19803631805c620098b601316803537804a6b0134d401a99c03533004a6300d4be01a9780252d804a530114a401a93c03527006a4d0132d6b8058c06cad80895300d29601a524034a181194100d25601a4a4024918119210070d600e18c01c2d80385300709600e12401c2180384100705600e0a401c1180382102103c00e04c11c09009d6f011ad602759c046b1ca736f0136d6026d9c08db1808b5f01b6b6036d5c045a9809a6a0114a40468c806cb780596e0132d60265a804cb380996601b2c601658806c9f80493e01b27601a4e806c9b80693601b2660124c80449680386b0070c600e16c01c2980383b00706600e0842981000381b00703200e04c01c08809d6f011ad602759c046b1809c6f99e8dc0231ae67235009c679968cc02318e642314bb35697668d2989bc04d35809a670234c602297e3192e811a5b87e4af0f895404529808a4f6a649a04692c02524811a4798e48a02290c0252080996b5bc2c603656c044a980d94b98c29202250cef0a09be12b02324600e1ac01c3180385b0070a600e12c01c2480384300708200e0ac01c1189501e00702614804802eb7805d6e00bada0171ac02e33805c6300b8ae01715803e2a805b6600b6ac0169bc02d35805a6700b4c601697c02d2e805a5b0094b201695c0352a805a530094a201e93c03d25807a4700f4860165ac02cb180595b0172b201654c02ca880794b00f28602e4ac05c9180386b0070c600e16c01c2c8038530070a200e12c01c2180382b00704602e07801c0980b81200fade01f5b403eb3807d65013ac601f19c03e33007c650138be01717804d37809a6b0134ce02698c04d2f807a5b00f4ae02694c04d27806a4d01349601292404d23806a4501348601290404cb58099690132c603a58403cad80995301329603a52404ca180994137a25604648c01c358038630070b600e14c01c2580384900708600e10401c1580382303103c00e04c09409006c5f00d8b601b15c03629806b5f00d6b601ad5c035a9807b4f00f69601ed0c034ad80695301329602650c03c9d8079330070b600e14c01c2580384300707600e0cc0640f0038130250240269a804d31007a5a00f4a40468e808d1900996a00f2b40124f80349d00693600926401e4b40641600382102504003207801c0c81281200702200e04003e2f807c5b00f8a602697c04d2d809a570134a601e93c03d25807a4700f48602656c04cab80995300f29601e51c03ca181192f02325604649c08c9180385b0070a600e12c01c2180382b00704603207801c0d80381302502401f5bc03eb7009d6d00f8de01f1b803e36807c5f00f8b601f14c03db7007a6f00f4dc01a9b661136007a6b0094d201e99c03532807a6300f4c401298402530009a5f0134b602695c04d29807a4f00f49601e91c03d2180796e00f2d601e5a403cb18079629822c330058004cad80995300f29601e50c08c9581192300f0dc00e1ac01c3480386300f0c400e18401c3000385b0070a600e12c01c2180382b00704603207801c09812812 17 131071 6 63 11 2047 23 8388607
def cc_37_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xe841742039d09bd23d80d6c003423da100d00164872e285619fa517cd4aa454b228090c1432a9ea5ee59f5dea2ca49463e961a448d1e67cdf284cc611a982ac414020014 0x3b1600462800596c0112b93f44f001c0c005c5f00b8ba01716c02e2d005c5700b8ac02315402daf805b5700b6a6022d3c045a3808b4300b2be01656c02cab80595301129e02252c044a3808943a0027f3fc4ee7f09bcfc1330070b600e14c01c258038430070760660e80ac1b00383300703600e04c02e2f805c5b00b8ae01697c02d2b808a4f01148e01657c024ad8059570092a602253c024a58089470092860124ac0f49380385b0070a600e12c01c2180382b03305405609801c0d80381300bad401759802e37004c6a00b8cc0171880462f004c5a00f8ac02314a7c926b7424500b2dc0165a802cb30059620112bc022568044ab00895200b29c016535f109537212600709200e1040cc1501582600703200e0440762c008c5000b8be01716c02e2d005c5700b8ac016d7c02dad805b5700b6a6022d3c045a5808b4701168601657c02cab80894f01128f3dc4fe7b09b80385b0070a600e12c01c2180383b00706600e06c0cc0d01581600bade0175b402eb5805d6a00bace017598046b2805b6f00b6dc016db402daf808b5e00b6ba016d350e1a6005a6f00b4ce02297c0452b805a3f00b47a0168e80b51c005a3700b46d4048d67d91a00596f00b2d601659c02cb180895f0112b602255c044a980593f00b27a0164ec02c9d01e9399f42700164dc02c9b4f81359ea2680164cc02c98be012b6e224e00e1ac01c3180385b0070a600e0ec02c1d0038399d60700160da7201a00383300706200e0ac0cc1501582600703600e04c02e2f805c5b00b8ae01697c02d2d805a5700b4a602293c04525808a4701148601656c02ca980894b01128602e4ac05c9180385f0070b600e14c01c2780384b00708600e0bc01c1580382700704600e07c05c0f00381300702401717c02e2d805c570078a6016d7c02dab805b5301169e022d1c045a1805a5f00b4b601695c02d29808a4f01149602291c04521814a3f0294760528dc0a51980595b00b2a602252c044a180b93b01726602e4ac05c9180385f0070b600e14c01c2780384b00708600e0fc01c1d80383a00705e00e0ac01c1380382300703e02e07801c0980381200b8be01716c02e2b803c5300b6be016d5c045a7808b4700b4be01296c02d2b804a5301149e01292c04523804a4300947607a8dc02cad80595301129602250c05c9d80b92b00924600e17c01c2d80385300709e00e12c01c2180383b00707400e0dc08c1b00382b00704e00e08c01c0f80b81e00702600e04802e37004c6a00b8cc0171880462f004c5a00f8ac0231480a5a6814b4500b4dc0169a802d33005a620114bc0229680452b008a5200b49c016935ef91d36f23601729202e50405c9480b92100709a00e12401c2080383a02b06c00e0b401c1480382500704202e07801c0900ec580118a001717c02e2d805c570078a6016d7c02dad805b5700b6a6022d3c045a5808b4701168601697c02d2b808a4f01148f3bc8fe7711b80595b00b2a602252c044a180b93b01726602e4ac01c2f80385b0070a600e13c01c2580384300707e00e0ec01c1980382b00705400e09c0ac1300381f01703c00e04c01c09005c5f00b8b601715c01e29805b5f00b6ae022d3c045a3805a5f00b4b601695c02d29808a4f01149602291c04521bdd23b6dc46e01657c02cad80595301129e02252c044a180b93b01726e02e4bc05c9580b92701724600e17c01c2d80385300709e00e12c01c2180383b00707400e0dc0ac1b00382f00705600e09c01c1180381700702600e04802e2f805c5b00b8ae01697c02d2b808a4f01148e01657c02cad80595700b2a602253c044a580894701128607a4ac0f49380385f0070b600e14c01c2780384b00708600e0ac01c1500382702b04c00e07c01c0d8038170070260175bc02eb6805d6b00bad401759c02eb3008d6500b8de0171b802e36805c5f0118bc01717402db7805b670116be022d5c02da7805b4d00b6953ccd2002da3805b4602968b3c8d1002d37805a6b00b4ce01698c0452f808a5b0114ae02294c02d27805a4d00b4960169280f524cf124800b48e01691a78122ced24400b486016905ee11db6d23700b2d60265a402cb18059610112b602e564044a980895100b29601652805ca4cec14800b28d3ac51002ca180594101727602e4ac05c9180386f0070d600e18c01c2f80385b0070a600e0ec01c1d00383702b06c00e0bc01c1580382700704600e07c05c0f00381300702401717c02e2d805c5700b2be01656c02cab80595301129e02252c044a380894300b0b601614c0442580884301706202e06c05c09805c5f00b8b601715c02daf805b5700b6a6022d3c045a3808b4300747401657c02cad80595700b2a602253c044a58089470112860324fc0649d80c93701926601616c02c2980884b01108602e0ec05c1980b82101703602e04c02e2f805c5b00b8ae01697c02d2b808a4f01148e0468f402caf80495b00b2ae01254c044a780494b01128e01250c0249581192700b0b601614c0442580884301706202e0ac05c0d80481300b8be01716c02e2b805b5f00b6b6016d5c02da9808b4f011696022d1c045a180595f00b2ae02253c044a381093f02126e0664b402c2d80585301109602210c05c1d80b83301704202e06c02e2f805c5b00b8ae01697c02d2b808a4f01148e0668f402caf80595b00b2ae01654c044a780894b01128e02250ded895b6b12700b0be01616c02c2980884f01109602210c01c1880b82b01704e02e07c05c0d80b81701702601717c02e2d805c5a00b8ae01715802caf80595701129e02251c0cc9680585f00b0b601615c02c2980884f01109602211c04421bda01b6d402e0175bc02eb6805d6b00bad401759c02eb3008d6500b6de016db802db6805b5f0116bc016d7401da6803b4c00b4de01699c0452f808a5703349a0168fc02d1e805a3a9d24700168dc02d1b00ca359d04680165bc02cb580596700b2c602257c044ad8089570112a60164fc02c9e80593b00b2740464e67389c00593700b26c0424d67309a00593300b262f644adb489380586b0130d201618c02c3080885b0170b202214c0442880b84100b0760160e805c1cce503800b06d3900d002c1980583101705602e06c05c09805d6faa6ada0235aea8ab5009d67ac2acd55559402e37d5446eaa68da02317ea922f55145d00b6de026d9c045af80eb5700b69f320d36a81a554e347a9068d518d16a11a2005a6f0134d602699c02d31808a5f01d4b603a95c04529805a4f8d049b4fc92e9d925004a49a744914c891e92923523245a4248801690c02520bd823b6d046e0265ad7e8b48059635c62c203656d4b0ac8089534c82a202e52e870a550d149a062913d051802ca1a1b1413e62767184acc109180386b0070c600e16c01c2980384b9d409400e12401c244e304600708600e10401c1d95f03a23406c00e0ac01c1189901e00702616004802eb7805d6e011ace01758c02eb1008c6700f8cc01717c02e2f005c5d00b4de0269ac04d33805a630114be02296c0452b808a5301149e01a93404525804a4901148e01a91404521804a410132d601658c044ad808953011296036524044a180894101b25603648c01c358038630070b600e14c01c2580384900708600e10401c1580382301b03c00e04c06c0901382c00badc01758802d31007a5a38a4740165b8044b500896600b2c40165680249f00693a00d26c0124c803c9681381e00703338004801c08803810 17 131071 7 127 11 2047 23 8388607
def cc_37_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x920cc8e0647012282914048016106108007ad2bd601c154e0806712b38019a04b82a472a1c0f0de046318318018c00ac345600250c0ea7c475c0e2b06810026400020000 0x5c6e0118bc016db802db3008b5e0116ac016d3a8f926804a4970248a012905f691cb8023501727202e4d40cc2500384900709005611801c208038390330700560d005c0f00b81200707003b16004628005a6c0114b94684a005c9200382800b8be01716c02e2b805c5300b6be016d5c02da9808b4f01168e022d0c02d2f805a5b00b4ae01694c04527808a4b01148e02290e8e91fd1c23ba3646f4648cc02caf80595b00b2a602253c044a580894301727e02e4ec05c9780b92b01724e02e48c01c2d80385300709600e10c01c1d81983a02b06c00e0cc01c1580382301703c00e06c01c0980b81200b6dc012da802db3004b620116bc012d68045ab004b52009694dfcd1802d37004a6a00b4cc0129880452f004a5a00f4ac0129480252551724600947c0128f40249e80b93901726a0124c405c9480b9250092420661280ac2300383900706200e0a401c1080b81e01702401717c02e2d805c5700b8a6016d7c02dab808b4f01168e01697c0252d805a570094a602293c02525808a470094860128ee8a91b80595f00b2b601654c044a780894b01128602e4ec05c9b80b92b01724e01248c01c2d80385300709600e10c01c1d81983a02b06c00e0ac01c1180b81e00703600e04c05c09005c6e0098d401719802e31008c5e0098b401f1580462951334d70268a0169b802d35005a6600b4c40229780452d008a560114a401693802d26bec23a6fc46c02e53405ca480494101725a02e4a405c9280b92100709200e1040cc1d01583600705200e08405c0f00b81201d8b002314002e2f805c5b00b8ae01714c02daf805b5b00b6ae016d4c045a7808b4b01168e022d0c02d2f805a5701149e02291e8891fd1023700b2be01656c02ca980894f01129602250c05c9f80b93b01726602e4ac05c9380385b0070a600e12c01c2180383b00706600e0ac0cc1501582601703c00e06c01c0980b81200bade0175b402eb5805d6a00bace017598046b2805c6f00b8dc0171b402e2f808c5e00b8ba016dbc02db3808b5f0116ae016d3c02da6805b4aa40690016d1c02da351e345a306880169bc02d35805a6700b4c602297c0452d808a570114a601693c02d26805a4b00b4954589268a124005a4700b48d44891687922005a4300b482fa88edbe91b80596f00b2d60265a402cb18059610112be02256c05cac8089530112a202e4ec05c9b80b92f01725602e49c05c9180386b0070c600e16c01c2980384b00b09400e126760240058469ca08800e10c01c2080383b0330740560d801c1580382301703c00e06c01c0980b81200bade0235ac04eb3805c6f0138ce02317c06e2b805b6f0136d6026d9c02db1808b5f01b6b6036d5c045a9be934b6f868e0269a802d3100da5a0114a47d0928e391d18523200b2c6016588044a980895201729603252805ca380b94601727e0124f805c9d80693a01726e01a4d805c9980493200b25a00e1ac01c3180385b0070a600e12c0e42501784600707600e0cc4d8160038210b404002e07801c0d80381900702602e04801c0880381001769000e0c1f41a480ba45a1447402e8d802cb700996a0132cc016588044af00795a00f2ac02254805ca280493e6f62754304d80249900b82e01704405e07801c0c81c81200702200e0428512500ba4600947c02e8f405d1a804a3200b2dc0265a804cb30059620112bc01e56803cab0089526f629542451805c9b00b93500925c0124b40e42501784601705c02e08801c0c80381100947a0128e80251b00ba3500b2dc0125a804cb30049620112bc01256803cab00495200929541c5180249f00493d01725c0124b40e42501784601705c02e08801c0c80381100b8be02316c04e2b805b5f0136ae022d3c06da3805a5f0134b602695c02d29808a4f01b49603691c04521be623b6f246e01657c04cad80595301129e02e52c044a180b93b01726e02e4bc05c9580b9270172460720d801c0f005c5f0118b602715c01e29805b5f0136ae022d3c06da3805a5f0134b602695c02d29808a4f01b49603691c04521be523b6ee46e01657c04cad80595301129e02e52c044a180b93b01726e02e4bc05c9580b92701724600e17c01c2d8038570070a600e13c01c2580384700708600e0ec01c1d00383702f06c00e0bc01c1580382700704601717c0462d809c5700b8a6016d7c04dab808b4f01d68e01697c04d2d809a5700b4a602293c0752580ea47011486f908edbb11b80595f0132b601654c044a780d94b01128742c4ec05c9b80b92fa1025602e49e8309180385b0070a600e12c01c2180383b2c207446c0d801c15803823a0a03c00e06c01c09d0401200b48800e12002eb6805d6a00bacc02359402e37008c5e00b4dc0169980452f008a5600b49d408534024a4b74145009282f8c4a5b989281984a00709200e1200ac230038410070520660a00ac12003838 17 131071 7 127 11 2047 23 8388607
def cc_37_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xbacd582aab813354e9152c7c1e331718828c00c60022c08ffad6ce6364058854c0875e04abc695e009f9f4fc027a093d009c8441d917338a8222b52118804294023e0002 0x5c5f00b8b601715c02d2f804a5b00b4ae01294c04527804a4b01148e01290c02cad80595301129602250c05c958049230070b600e14c01c2580384300705600e08c05c0f00381301702401717c02e2d805c5700b8a6016d7c02dab805b5301169e022d1c045a1805a5f0094b601695c02529808a4f00949602291c02521811a3f0094760468dc02cad80595301129602250c05c9d80b93301725601248c01c2d80385300709600e10c01c1d81183a02306c00e0cc01c1580382301703c00e04c05c0900ec680118c004715008daa531254a2a2b007a5500f42c01185400bade0175b402eb5805d6a00bace017598046b2805c6f00b8dc0171b402e2f808c5e00b8ba016dbc02db3808b5f0116ae016d3c02da6805b4aa7c690016d1c02da3011b45a7a6880169bc02535805a670094c602297c0252d808a570094a601691c02d235302458764880128ee9e11b80596b0132d201658c02cb080895b0172b202254c044a880594b00b29402e5268a0a40059469f428801650c02ca080b93b01725601248c01c358038630070b600e14c01c2580584a0070933c412002c234e704400708600e10401c1d81983a02b06c00e0ac01c1180b81e00702602e04802e2f808c5b0138ae01714c02daf809b5701169e03ad1c0252f804a5b0094ae01294c02527804a4b00948e01290c0251d804a370132b601654c06ca58089430232760124ac0249180385b0070a600e12c01c2180383b2c60744740d801c1580382313a03c00e04c2e809004c580196a8046962898ac4f91540290b00321500262c00cb4c01968801a9700252c004a507e2470e108d001c2c01983802b0694684e001c1c00383800b4d80229729a89400382800bada0175a802eb3008d6500b6dc012da802db3005b620116bc012d6803dab008b52009694032d1a9b9a1005a6e00b4d401699802d31008a5e0114b40229580452953624ea544954a491a9a121005a3e00b47a0265a402cb080b9590112a202e4e405c9880b9290172420661280ac2300383900706200e0a401c1080b81e0170240179f402f3d005e76011cea0175f8026bd005d7600bae40235b8026b5007d66011ac40171f802e3e808c6e00b8da0131780262e804c5ca726bae24d5402da6805b4a01f690016d1a9c1a2d3334400b4fc0169e802d3b005a720114dc0229a804533008a6200b4bc01697402d27005a4d00b49801692802524d3024800b48401290402d203f023a70646c0265e402cb880b9690112c202e56405ca880594a01729344852002ca34f814400b28202e4a405c908038590070a201612801c24cf004800b08c04211001c2081983a02b06c00e0a401c1080b81e01702401ad6002eb6805d6a00bacc02359402e37004c6a0098cc0131880462f004c5a0098ac01314808da6811b4500b4dc0129a802d33004a620114bc0129680352b004a5200b49c0129340251d5312360132d201658405cac80895101729202e50405c9480492100709200e1040cc1d01583600705200e08405c0f00b8120238b8012d22961225111489ee2893bc1200842200ed68011ac0e14d7008da6529234a202713d84d27701c01083400b8be01716c02e2b805b5f00b6b6016d5c02da9808b4f011696022d1c045a180595b00b2a602252c044a180b93b01726600e16c01c2980384b00708600e0ec01c1980b81e00702602e04802eb6805d6a00bacc02359402e37008c5e0096920169b802d33008a5e0114ac01693a9611f5292360132d201658405cac80895101729202e50405c9481984a00709200e1200ac230038410070520660a00ac1200b81e01702403b16004628005a6c0114b94a04a001c14005c5f00b8ba01716c02e2d005c5700b8ac02315402e29805b5f00b6ae016d4c045a7808b4701168601697c02d2d805a5700b4a602293c04525808a470114874a88ee9491bd2723300b2b602656402ca980595101129602e524044a180894101727602e4cc05c9580b9230070b600e14c01c258038430070760660e80ac1b00383300705600e08c05c0f0038130170240175bc02eb6805d6b00bad401759c02eb3008d6500b8de0171ac02e33805c630118be02316c0462b808c5300b6de016db802db6805b5f0116bc016d7402da7d3034e00b69a012d3002d37805a670114be02295e97927d2e24700b47e0168f402d1d52d23800b46e0168da9591ad2623400b2d60265a402cb18059610112b602e564044a980895101729602e50c02c9d80593a01727343c4e002c9b4f513400b2660164c405c9580386b0070c600e16c01c2980384b00708600e0ec02c1d0038399da0700160da7301a00383300706200e0ac0cc1501582601703c00e04c05c09006a3a00b2dc0125a8024b30059620112bc012568024ab00895201929403251802c9d00692d01f09403e11801c0c80381100bade0235ac04eb3805d6300b8de0171b802635804c6a00d8ce01319802e31805c6200d8be01b1780262d804c5a00d8ae01315803629808c5200b6de026d9c045af80eb5700d69e032d34035a3806b4500b4de0169b802535809a6a00d4ce01a99802531805a6200d4be01a9780252d80ea5a00d4ae01a95802529808a5200b49e01693802d26804a3b01f47401a8dc0351b00996b00b2c603656c044a980694b00d29201a50e920a080f93b00d25601a4a4024919861210070d600e18c01c2d80385300709600e12401c2180384100707603e0e807c1b00382b00705200e08c01c1081081e0070261700480352500596e0092d402659802cb100895e0092b401e558044a900f93a01f26c01a4b407c1d00f83600703200e04402e2f808c5b0138ae01714c02daf809b5b00d6ae016d4c035a780eb4b00d68e022d0c02d2f809a5701149e03a91c07d1f806a370132b601654c06ca580894300d2774884ccfa89580385b0070a600e12c01c2180383b00706600e0acb101511c02613803c00e04c2d809005c5f00b8b601715c02d2f805a5b00b4ae01694c04527808a4b01148e02290c02caf80595b00b2a602253c044a580894301725e02e4ac05c9380b9230070b600e14c01c2580384300705600e08c05c0f00381b00702602e04802da2003848 17 131071 7 127 11 2047 23 8388607
def cc_37_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xf7c07be03db09ec82f6407b203d607eb00e81b6b12314896abfa4624a4fe0c8d010a719e37829b50ed60969833323545a89c0d3f1e1d24cbb5c4e1f1c558aa704c12004c 0x1f1a2af12655d24000708001e99001c14007b68ab269000e0c003e2f807c5e0118ba01ed7c045ae807b5700f6aa016d3c045a5008b4701168c01e97c03d2d807a5700f4a601693c04525808a4a01148e02291802d21bf823b72646e01656c02cac80795700f2a6022544044a580894a01128e02251802ca1d5f13bab826f56c4bead095d58127aae24600e16c01c2980384b01109402211801c2180383b03307404e0d801c1580382302703c00e06c01c0981981200bade0175b802eb6807c6f00f8dc0231b6b0236007c5f00f8bc02317403db7807b6700f6be022d7403dab807b5500b69e022d28045a3808b4600f4de01e9ac03d33807a6300f4be01e96c03d2b807a5300b49e02292c04525008a4701148c01690dfb91db9223700f2dc01e5ac03cb480796300f2c4036586ab0b000795b00f2b201e54c044a880894b01129402251802ca180d93b01b25603648c03c3700386b0070c601e18801c2d803853007096022128044230038430070760660e809c1b00382b00704603607801c0980d81200bade0175b802eb6805c6b00b8d401f1a402e33805c6600b8c601718402e2b805c5600f8aa016dbc02db3805b5f00b6ba016d5c04daa807b4f00f68e0169bc02d35805a6700b4c601697c02d2e805a5b0094b201695c0352a805a530094a201e93c03d25807a4700f486fd88edc891b80596b00b2c601656c04cac80595300b2a201e52c03ca480794301328202e4ec05c9580b9230070d600e18c01c2d8038590070a600e14401c2580384300707606a0e809c1b00382b00704602e07801c0980b81200bace01759803eb2805c6700b8cc01717c03e2f005c5d00b6de016d9c03daf807b5700b69e016d2802da3805b4600b4de0169ac02d33805a6300f4be01e96c03d2b807a5300b49e01692c02d25005a4700b48c01690dfa91db9023700b2d60265a402cb180596100f2b601e56403ca980895100b29601652802ca300594301727602e4ac05c9180386b0070c600e16c01c2980384b00b09401611801c2180383b03307404e0d801c1580382301703c00e04c05c09005d6f00badc01f5b403eb3807d6500bac601758803e33807c6600f8ca01717c02e2f005c5d00b6de026d9c045af807b5701169e022d34045a380cb4500b4de0269ac04d33805a630114be01e96c03d2b808a5301149e01a93404525804a4901148e01a91404521804a417e8476e3c8dc04cb580996900b2c603658403cad808953011296036524044a180894101b2760364ac06c9180386b0070c600e16c01c2980384b00709200e10c01c2080383b0250740620d801c1580382301b03c00e04c06c09005d6700bacc02359402e37805c6e00b8da01715c0462b005b6f00b6ce022d7c045ab805b4f00b694016d1c02da3005a6f00b4d601699c02d31808a5f0114b602295c04529805a4f00b49601692802d23805a4600b486fcc8edc711b80596b0132d201658c02cb080895b0172b202254c044a880594b00b29401651802ca180b93b01725602e48c01c358038630070b600e14c01c2580584a00b08c00e10c01c1d81283a02b06c00e0ac01c1180b81e00702602e04802eb7805d6d00bad60175a802eb3805d66011aca0171bc02e37005c6d00b8be02317802e2e805b4697a6880169bc02d35805a6700b4c602297c0452d808a570114a601693c02d26805a4b00b4955049269f124005a4700b48c03e91696922005a4300b4820165ac04cb480596300b2c202256c05cac8089530112a201652c02ca500b949a402900165180b4a200594300b28202e4ac05c9180386b0070c600e16c01c2980384b00b09400e126798240058469d208800e10c01c2080382b00704602e07801c0980b8120098b0016d50065a2011a4800d48947c522810a200385802909003211002f3e805e7a00bcec0239d402ebf008d6e00b8fc0171f404637005c6d00b6fc016dd8045b7008b6600b6bc016d3802da654f25d0094b2e2495402528805a4d00b49404692408d24005a46a7048b4ac91002d20bf223970e46a0265e402cb880b9690112c202e56405ca880594a01729347852002ca350114400b28202e4e40cc2d0038590070b005615801c2880584a00709205212002c2300c84400708200e0e40cc1c01583401703c02e048025a4011b4400b6800468e29b11a51d138a0026800e1200a41c00c8340096914a8d11f792251c1489fe2880521200642200ed68011ac0e20d7008d1c529234a362713f84d00a41c00c8340094714d48d28d09c0169340290700320d0025a453434400b4f80229b002d265372440094814645227e0a254a12802909003211001c14005d6f00bada0175ac02eb5005d6700bacc02359402e37805c6700b8c602317c0462b808c5300b6de016db802db6805b5f0116bc016d7402d37805a6b00b4ce01698c0452f808a5b0114ae02294ea6927d4c24ba9648f52490c02d1f805a3d00b4760168e808d1cd3d23800b46e0168da9991ad2623400b4660168c402cb580996900b2c6016584044ad80b9590112a602254405ca580b94300b2760164e805c9cd1813800b26d3ec4d002c9980593101725602e48c01c358038630070b600e14c01c2581984a02b08c00e10c01c1d80583a0070733c80e002c1b4e803400706600e0c401c1580382301703c00e04c05c0900cb4900b2dc0225780249f00693a00d26c0124c80649681481a00703200e0600640b00381100bade0235ac04eb3805c6f00b8dc02317c0462f005b6e0136cc022d78065ab005b4e00b4de0269ac04d33805a630114be03a96c0752b808a5301949e01a93406525804a4901948e01a91406521804a410194720328d404cb580596301b2b602254c064a580c94901928751c5040649c81192b02324600e1ac01c3180385b0070a600e12c0642500384900709003211801c218038410070725900e08f01a00382b00704603207801c09814812019692046d040652500596e00b2c4022578044a900493e0232740464d80249900c92d0190940321180a40d00381900703003205801c08805c5f0118b602715c01e29805b5f0136ae016d4c045a780cb4701168601697c04d2d809a5700b4a602293c0752580ea470114860328fc0651d80ca3701946602656c02ca980d94b0112860324ec0649981192b02324600e17c01c2d8038570070a600e13c01c2580384700708600e0bc01c1580382700704600e07c0e40f00381300702401717c0462d809c5700b4be02695c02d29808a4f01948e02290c01d1e80595f0132b602655c02ca980894f01d29603a51c044a180c92f01925603249c0649180985b00b0a603612c0442181783101905603208c08c0d81181300b8be02316c04e2b805c5300b6be026d5c02da9808b4f01968e022d0c02d2f809a5b0134ae01694c0452780ea4b01d48e02290c08d1f80ca3b01946e0468cc04cad80595301b29602250c0649dd4513339025604648c01c2d80385300709600e10c01c1dd4403aa8606c00e0cc01c1580382313c03c00e04c2f009005b6e0096d4016d98025b1008b5e0096b4022d58025a9005a6e0094d401699802531008a5e0094b401e95802529004a3e00947a02e4e40249880b92900924200e0e401c1880382900704202e07805c09007c680118c001b150065aa531254a2e2b007a5500a42c00c85400bcfa0179e802f3b008e7500bafc0175f4046b7005d6d00b8ba01716aa0a2c005c560238aa04715002dbf004b7a00b6ec012dc8045b7004b6a0116cc012d8802daf004b5d00b6b8016d58025aad303540096a4012d44025a8004b4a70c68c0169f80253d005a760094e40229b802535007a660094c40169580252a806a540094955009180251f004a3d0132f20165c405cb480896100b2b402e5668b0ac00595603d2a801654405c9c80493101725201248402c2d00385903d0b001615808c2a00385103309405611801c1c80383100705200e08405c0f00b812 17 131071 7 127 11 2047 23 8388607
def cc_37_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf69de71fe583d89ad801d800d800d604d502d500d500d383d282b933954871485ca95b035b005b005a8158845782578057805603560055023a36164801a90003 0x46b6804d69013aca01758402e36804c6900f8ca01f18403e2f009c520296da052d9403d33007a650134b402695803d25007a46afe2d272c58401c348038650070c200e0e809c1b00382d00704a04e07801c09007b4f00f69601ed0c04d27809a4700f47e01e8dc04ca780994b01328e02650c03c9f80793b00f26e01e4cc0f49581e92700709600e11c01c2180383b00706e00e0cc01c1580382a00704e04e09801c0f80381b00702e00e04c0a5a400793002307801f5b803eb4809d6200fac20269a804d31007a5a00f4a47e0928e611d18a2320112d40165680a4a501494600927c72c4eabe09b00493200f25a00e12809c2300382d02705800e08401c10003810af24995e090009c2600384000705004e092ba1a401383c00706002657003caa007c5f00f8bc01f16c03e2c803c5700f8a602714803e28809b5f0136ae01ed3c03da3809a5f0134b602695c04d29807a4f00f49601e91c03d21bff23b73646e02656c04cab80995300f29601e51c03ca1d7a13baee26f5d84beba895d73127ae424600e16c01c2b80385300709600e11c01c2180383b00707400e0dc09c1b00382f00705600e09c01c1180381700702600e04803eb7807d6e013ada01f1bc03e37007c6d00f8be01f17803e2d807c5900f8a602714803e28807b6f0296da01ed9c03db2809b5f0136ae01ed3c03da3807a6fafc4da01e9ac03d34807a6700f4ca01e98c0f530809a5f0134b602695c04d29807a4f00f49601e91c03d21bfe23b73446e01e5babe8b600796b00f2d201e58c03cb157b161ae22c002656c04ca980794b00f2867dc4ece50959881230070b600e15c01c2980384b00708e00e10c01c1d80383a00706e04e0d801c1780382b00704e00e08c01c0f81381e00702600e04804eb7e3856eaa4ada01f1bf1ca3755446d00f8bf8e517804e2de384590138a758514aaaa28e3536fc666da01ed9e5f9b280eb5f0136ae026d3c03da3e2f26fc5a4da01e9ac02534807a678904cb8a898c0253080ea5f0134b602695c07529809a4f00f49601e91c04d21bfd23b73246f8945b803cb5a71169c382c781458af78b0d8d1600132b603a54c03ca58099433ec2767244acc3891d8006e0070d600e1a401c31d700620070c200e18001c2d80385300709600e10c01c1d96503a24006c00e0ac01c1189f01e00702617c04802e2f805c5b00b8ae01714c04daf809b5700b69e016d1c04d2f809a5b0134ae02694c02d27805a4b00b48e01690dfe11db982370132bc02656c04ca980995200b29601650c05c9d80b92b01724602617801c2d8038530130a400e12c01c2180383b0250740560d801c1580382301703c00e04c05c0900896800b2c000e042b5922009c68ad84995a890001c20009a64007050026da2b31a400383000b2b959055002e2f805c5e00b8ba016d7c02dae805b570136aa016d3c02da5005b4700b68c01697c02d2d805a5700b4a601693c02d25805a4a00b48e01691802d21bfb23b72c46e01656c044ac80595700b2a601654402ca580594a00b28e01651802ca1d6d13bad226f5a04beb3895d65127ac624600e16c01c2980384b00b09401611801c2180383b0250740560d801c1580382302b03c00e06c01c0981281200bade0235b802eb6805c6f0138dc0171b6b7236005c5f00b8bc01717404db7807b6700b6be016d7402dab809b5500b69e016d2802da3805b460134de01e9ac03d33809a6300b4be01696c02d2b805a5300b49e01692c02d25005a4700b48c01690dfd11db952370132dc01e5ac04cb48099630132c402e586b10b000595b0132b201654c02ca880594b00b29401651802ca180b93b01725602e48c04c3700386b0070c602618801c2d80385300709601612802c2300384300707604a0e80ac1b00382b00704602e07801c0980b81200b8be01716c03e2b807c530136be026d5c03da7807b470134be02696c04d2b809a5300f49e01e92c03d23807a437f2476e508dc04caf00995b0132a602654803ca580794301b2760364ac06c9180985e0070b600e14c04c2900384b00708600e0ec0cc1d01383600705600e08c06c0f00381301b0240165a0044b0003810 16 65535 7 127 11 2047 23 8388607
def cc_37_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x844707060e041c08381040e08040c18181030206040038000fd0dfa03d09606891bcfe919d833026600cc018c331026200c4018022f043b8c03d0001 0x1f17c09e2f009c5b0278b202714c0ae29013c5101d6be026d5c04da7807b4701d4be02696c04d2b80ea5301349e01e92c03d23809a4380c476e988dc04cad80995701d2a601e52c03ca3809943b542776984ded2897da412bb4424f68448ecf81b00381eb20089670932cd92059a04cb30049654d22c909059403cb2446802657003caa012c5e0258b204b1480ce28809a5601349c00e8f9d1892d9002900f8be04b17804e2d812c590078ae02714c09629019c5101d6be026d5c04da7807b4701d4be02696c04d2b80ea5301349e01e92c03d23809a4380a476e888dc04cad80995701d2a601e52c03ca3809943b3a2776644decb897d9612bb2624f64448c01c2f80385b0070ae00e14c01c2780384d00709600e11c01c2280384300707600e0e801c1bd8f03600705e00e0ac01c1380382300f8bf7b917804e2dded45900f8ae02714eb122955645101d6be026d5c04da7807b4701d4be02696c04d2b80ea5301349e01e92c03d23809a43808476e848dc04cad80995701d2a601e52c03ca3809943bca2777444dee6897dc612bb6224f6ac48c01c2d80385300709600e10c01c1d96703a24206c00e0ac01c11d9e01e00703600e04ec7009007a3f00f47601e8cc094aa80993f01326e01e4bc03c9380983f0130760260dc04c1980782f00f05601e09c03c11c0301b73e02e01f17803e2c809c5200f8a204ad94094b400995a0132a401e52803ca11fa13a39e25463448801c348038680110b40161280641d00c83600905c0420a80841300482200f03a00e1a0095b458913cb1026004a5900953458423801309801e11003da7807b4e00f69601ed2403da1809b4200f68204a95404d27809a4700f47e01e8dc04ca780994b01328e02650c03c9f80793b00f26e01e4ce01095b9e1270070b202612c04c2380984300f07601e0dc03c19d8a02bb0e04f61807ec280dd83017b0402600f5b801eb6007c6f00f8dc0271b403db7807b6e00f6da01ed3c03da7007b4b00f69201ed0c04da1007b4100f4de0329b403d33807a650254aa02693c04d23807a3f00f46e01e5bc084b680796b00f2d201e59c03cb28079630232c202653c04ca580994701328601e4fc03c9d80793700f2670044adce89380786eb180d801e1ac03c3480786300f0c562c186c083001285901309602610c03c1d8078333f205673406cc580980495c 15 32767 6 63 11 2047 23 8388607
def cc_37_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6063231817c4bc0de02f01780bc05b0ed816c0b213789a84cc266031098024201c10e007003801618a045002801010608300006 0x170517ae022cd66452ab28a36fc0badf0115a301eb2a0256f0d31141265b604cb66081028922db9a45b63400074796d0d22d99a05c556eb88ad359558aac2b0809b6a0136cc01ed6803dab5c334ab846936f4d21d59a35bb341812494e9c91adc11f19623db742956e45180249f00493d00925d6e04a4024915ad1212d409449411ada81f003839b6406400e0c401c185a201eb2602401657004caa00896c00f2c96b84f2c9010123034b60add6bd5a6b1ab155756100947a0128e80251b5ad23500b2dc0125a804cb30049620112bc01257404cae00495a00f2ac01255403caa0049520092956b05180249f00493d32c25c0124b4b4825122046b4205d64408801c0c803811b4028800e062d49265a8240b4e099650092d19a459803c0130b801e15009e2f013c5902b8a404f14401c1cda0029 13 8191 6 63 11 2047 23 8388607
def cc_37_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xf06e84e80e80d4ad40d21d20d20cc3cc0cc0c8293b9018e18c153d5205205205014e14e013e0e20a2043002000000000 0x2f022f5df459ad88a5579146d480f59c012bb26988b0932eb0265d3040bb88bd76d166b522955d45100949a012916ec89c80492ab5003d66c04aec9a0003b4cbae299758502ea1265d3240bc8add78d5a6b4ab155c5610138d402719803e2d007c56bb069d78893af0926dde24c009492eac916ee921004a41bb44817604e6e48955b9126baa09c00e126e902100384100708169807acc80900382800705000e122e82b75cf569ad0ac556d584025a53a83460094d40269980252d007a560094957389180251f004a3d0092757204e40249b00493100924c89c494b702512904600905400e0a401c1400482600704369407acb809004a40b5c2697315bae5ab4d67562ab4ac372892ae4923004a3eb9047b6e08d40251900596e0112d402659802cb100895e00b2b401e558044a93ac14ab8e28c89c4dadc09a80492e00925a5b4128940235a402eb2c04400e06401c08dc1348007061700d2001c1816c04824c08800e082db8265b4040 12 4095 5 31 11 2047 23 8388607
def cc_37_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x930192028e088c04858d8580848284807f8a7d84719871806f846e03611a41402c2a172a1681160115021500138313801282049c030301830003000000000000 0x17e44d00252e007a54bfc49801a912fe89e00492c14a0781980c0084165f30201480581940800640e014810bf68b001e92003d201d623832e4600125300349c5f813000708028c0b03201001081cbe40217e44f031810004a4cbf04880265b003cb25f713c00d2582880f03101801182c03d04004a5210009c00384801907002f5b806eb480bd6201bac20269a807531007a5a0134a47fc928ea91d1952320132d401e568064a500c94602327c0424e80849b01193200f25b7d41180941600381e007038052d2003c9819412002307804e520ff09c00c838017adc0375a405eb100dd610134d403a98803d2d009a523fa4947508e8c991900996a00f2b40525280a4a301e93ebe62757c84d80f49900792d0070ba00e15401c255f104600705a04e0b003eb780bd6e013ad60375a404eb180bd6201bac202f1bc04e33809c5f00f8ae02edbc04db5809b670176c6026d7c03dad807b570136a7040d2dd81a3809a6a01d4c401e96804d291fc24a3a64746488c804cb580896a00f2b601656b018a580c94ac0028e03251aff89f80493ebf827601a4eafd09b806936bec2660124c803c9680386b0070c600e16c01c2980384b2e00944b411801c1d80383314205800e084308105f401e00703600e06401c09df001200702200e04002e2f805c5e00b8ba016d7c02dab805b4f00b68e01697c02d2d805a5700b4a601693c02d25805a4700b48703c8edd791b80595b00b2ae01654c02ca580594700b2877b04eef209bdd012fb9825771449ed809180385b0070a600e12c01c2180383b02507404e0d801c1580382302703c00e06c01c0981281200f8be01f1780462e807b5f00f6ae022d3c045a3807a5f00f4b601e95c03d29808a4f01149602291c04521c0e23b75c46e01e56c03cab80795301129602251c044a1deb13bbc626f73c4bee5895dc4127b5e24600e16c01c2980384b00708600e0ec0941d01383600705600e08c09c0f00381b00702604a04801c0800381045069000e0c2d00225e902c007039640112f38165ec56ebd6ad35b558aafab0c0d349bb048b7288eadd11b00596e0112d402659802cb100895e00b2b401e558044a95d814500927ceb04eaf509b004932b5405d67408af400f003819bcc02400e04401c085e024cbb848000e102ef9265db240007080012932eb8265d4040 16 65535 7 127 11 2047 23 8388607
def cc_37_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2009d8984b2838278967880691f6900599f568656015404540051854d884d804d01480a458545014304430043003d8b3a07154a138310070e040b06060a000c 0x96f187cd200353e61e27044e2e001e4c00843e57c07000706001f9f804f3e80de7c00fafc01f5f405ebe007d6e00fad202758803eb0e2447d00f8eb88cdf403dbc807b75c446e201e9e803d3c009a6a0134c401e96803d2920324a3b04746608c8044b500595a3f62958805180249f1d013ac3a26c0124c803c9680787eb160f800e1e403c39003871af60e004a12809c2301382c00704204a08009c0f00381902502400e04401c08007b6c0070c00235b402e36807c5e00f8b202714803e28807b660136ac01ed19da136804a69c364ca0129860991ce141350270dc00e1a4094310038610070c004e07809409008d6d009ad202759402eb0805c6d0098d201f19403e30807c5e00f8b202714803e28bb436dc326ca01e99803d32809a5a0134ac01e92803d23004969c1c2ca65858707896e091250070d200e1840941d01383602703c04a04803eb7007d69013ac401f584025b5009b660096b401ed5802d37004a6a0134cc01298803d2f004a5a00f4ac0129480252561724600947c0128f40249ee0813532c25382c4940249081284a02708c00e0a401c1081381e0250257ad9f2f62be01697cb140f95e81c001c08612230bbead97811b2c4836579060bb6ad97711b3091b658806caf00c178d9f2f22be61437cc26499844902c383e57707000708000e182e7b3e5d057cc1e6f8012dc30713e004a7800f4e96181f2bb038003828b96cf97315f0e90be58507caea0e000e082e02b65c146cb080d95d0182e233e5c557c0096f001edd3059b860a348c124f98209c2c183e5730700070616bd9f2d82be19117c0132b801e552c103e57207000fade01f5b804eb6ded56c00f8de01f1b803e36dee46c00f8be01f17803e2d807c5900f8a602714803e28807b6fc346da01ed9c03db2809b5f0136ae01ed3c03da3807a6fc304da01e9ac03d34807a6700f4ca01e98f0b130809a5f0134b602695c04d29807a4f00f49601e91c03d21c1123b76446e02656c04cab80995300f29601e51c03ca1e1513bc2026f8344bf06095e07127c0c24601e1bac083600386b0070d200e18c03c31003861ae20c000e16c01c2980384b00708600e0ec0941d01383600705600e08c09c0f00381b00702604a04804d32007a540070500329530209e0aa03c0d60600320b00a4100038101520581a80800640e01481040449003252054016069020019038052043011ae60135000f4b0804920064a400385014e0581a00800640e0148103ae49001290003d1c004a30bfc2900125000349a00383814c05819c08008c0e01e810 16 65535 7 127 11 2047 23 8388607
def cc_37_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xc998e264ecb914c339522436e5e272ec8974c334cb5991ab23557c2ab219530c8db8428898520bc0c5c04201c0fc086f1e378016ca042e81b0c098802c401208030c0003 0x275bc04eb3808d630138ce01f1980462f805c5e0136cc022d78045a700ea6f0134d602699c07531808a5f01d4b603a95c0452980ca4f00d49a03292c0252480ca4700d48a03290c0252080996b01d2c603656c044a980c94b01929203250f1f8a081192b02324600e1ac01c3180385b0070a600e12c01c2480384300708200e0ac01c1180c81e0070260520480753100da5a00d4740125b804cb50099660092c4022578024ad0049560112a4032528064a300693a00d25a03e12807c230038190070220275bc046b5809d67011ac601b1bc02637006c6b0138d401b19c03633004c630098c401b17c02e2f004c5b0098b401b15c0262b006c530118a403adbc04db3808b5f01d6ae01ad3c065a6806b4700d68a01a9bc02535809a6a00d4ce01a99802531806a5f00d4bc01296c0352b804a530114a401a93c03527006a4d00947601a8dc04cb580e96301b2b602254c034a580694900d2878f450407c9d80692b00924600e1ac01c3180385b0070a600e12c01c2480384300708200e0ec07c1d00f83600705600e08c0840f0038130dc0240275bc05eb7009d67011ac602f58805e37809c670118be03715c05db7809b6b0136ce02ed8c045af80db5b01b6ae022d4e0e1a5bc13470134d402294804cb580796a0112a601654806ca580c94a01b28e03251806c9f80493e01b27601a4e806c9b80693601b2660124c80449680386b0070c600e16c01c2980384b03909406211801c1d80383300703600e06401c09803811013adf9115bb21ab6809d67c70aca02358ea8ab1009c67c828cd8e11940462fe4045eaa28ba03adbc04db3808b5f01d6ae022d3e671a680eb47c7c68a03a9bc04d35809a6701d4c602297c0752d80ea570114a602293e3692680ea4b00949203a91f1e122808a4300948306c8ede011b80996b5fc2d203a58d720b080d95b0112a603652f1d8a48089434682828104ecec8959991230070d600e18c01c2d80385300709600e12401c218038410070765c80e89801b00382b0070462ac07801c0986d01200bade01f5b802eb6805c6f00b8be01717802e2e807b6f00f6ce016d7c02dab805b4f00b68e01e9bc03d35807a6700f4c601697c02d2d805a5700b4a601693c02d25805a4700b4870688eddf91b80796e00f2d601e5a403cb18079620172c37b858002cad80595300b29601650c05c9d80b92b01724601e1b801c3580386300f0c400e16c01c2980384b00708600e0ec0941d01383600705600e08c05c0f00381301702401f5bc03eb7007d6d00f8de01f17c03e2f008c5d00f6de01ed9c03daf807b5701169e022d1c03d37807a6b00f4ce01e98c03d2f807a5b00f4ae01e94c04527808a4b01148e02290e0c91dbbe23700f2dc01e5ac03cb480796300f2c4036586f68b000795b00f2a602252c044a180d93b01b25603648c03c3700386b0070c601e18801c2d80385300709600e10c01c1d81283a02706c00e0ac01c1180d81e0070260360480273c007b6c00d4f80469c3148be61b1700190f80521c001c306042700132c801e5500643e01487000703001f5f804ebe808d6d00f8fc01f1f402e36807c5e00f8b202714803e28807b7600f6e801ed9804dab007b46c644fa01e9e403d3a811a7177a4da0129a71b932804a6183047201e5fb140be00797900f2e58905c70d0b86361693f62c201e1f80643e00387900f0e400e1c40a43801386e0070d204a18801c3080386002703c04a048065a480996600f2ac0124f80349d0069360092640324b40a40d00381900703003205801c08809d6f011ada01f1bc02e36807c5f0138b602714c03db3009b5600f68c0329bc0353680ca6b0094d203299c0353280ca630094c203a97c04d2d809a5701d4a602693c03d25807a470134860328e4064b5e341690192c603258404cad80e95300f29602650c08c958119230190dc00e1ac01c348038630190c400e18401c3000385b0070a600e12c01c2180382b00704603207801c09814812009cf0032dd002534006a640070c00139e0065b662716cc322c00321b00a4305fd2700092e001257003caa01087cafe0e00139f80273e804e7c00fafc0275f4046b6804d69013aca01758403e3f007c7d00b8da0131a403e32807c6100f8bc01f16404e29007c51c646fa01edd5de9b6e3136500f4f40129e403d3c007a7600d4ea01a9d002538807a6600f4ca02696804d2b007a4a00f48c01e5fb130be00797900f2e588c5c70c0b86301693a02c201e1f80843e00387900f0e400e1c6bf0380038690070c204a0e809c1b01381e02502401a8e8024b700996a0132cc012588024af00795a00f2ac012548064a500c94600d27401a4b407c2500f84600703200e044036b7806d6d009ad60135a4036b3809d6500dac601358403637805c6d0098d60131a403633807c6500d8c601318403e2f809c5b00f8ae02714c035b7806b6d00d6ce032d94075af809b5701369e01ed1c03533806a6600d4ca01a97c0252d809a5a00d4ae01a95802529806a4f00949601e92803523806a460094860128ec0351b80696bc5c2d201a58c034b080995b01d2a601e52c04ca180f93b00d25601248c01c358038690070c600e18401c2d80385300709600e10c01c1d80f83a01f06c00e0ac01c1181081e0070261b00480363e00cb7c03d2f985c5c00643e014870bee4e001a5c008c3e01e87000fcfc0279f403ebf007d7d00fadc01f5a404eb1007d610238fa01f1d4025be804b7a0096f2012de003dbb004b7500f6e8012da804db3004b5a00f6ac01e9f80253e806a7c00b4dc0129a804d33004a6200f4bc01296803d2b004a520094958b09180251f004a3d00f2fc07a5f003cbc807972c442e38585c31589480492100f0fc0461f001c3c8078720070e207a1c00942501384600705200e08409c0f01281200f4b800e1400462e805b5d00f4ac02691803d1b3b715d0092b38a4554024a8c161290270bc00e164094290038510070a00231740262c809c5500b8a2016d74025ac807b5500f6a2edc9771392a80795600f2aa02652804ca300793a00f26c00e16401c2881282a02704c01f5b912ab6007c6f00f8dc0271b403db7807b6e00f6da01ed3c03da7007b4b00f69201ed0c04da1007b4100f4df8a09b403d33807a6501349e02691c03d1f807a3700f2df8985b403cb580796900f2ce01e59403cb181e96101329e02652c04ca380994300f27e01e4ec03c9b807933828256ed449c03c3758c06c0070d600e1a401c318078620070c35f418001c2580384300707600e0cc01c1581282a02704c00e06c01c09e0427801928800e1c009c160128200070217f49e0cb13800497800927801a4d009c160128200070217dc8e00251800494cc3c28801a4e009c160128200070200321b00a43000cb7cc424980129000643e0148700070808a058006436014860 17 131071 7 127 11 2047 23 8388607
def cc_37_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e47410c5f22cd3cb5d19a6110f96e6137298e0bd200ba6000b 0x269a804d29011a3200b2dc01e5580249f00693a00d26c0124c804c9680382102904000e06401c08805d6f00badc0271ac03e33805c6300f8ae01f15402db7005b5e00f68c0169bc04d35809a6700b4c602697c0352e809a5b0094b202695c0352a809a530094a202693c03d25807a470134860265ac02cb180995b0132b202654f250a880794b0132860464ac08c9180386b0070c600e16c01c2c8038530070a200e12c01c2180382b00704603207801c098148120134d40269480351d00596e0092d401259802cb100495e00f2b401e558024a900c94a01928c0164e80349680f84a01f08c04207801c0c81a81200702200e04002eb7805d6e009ad60135a8036b3804d6600bac601758802e37809c6b00f8ce01718c0362f807c5d00d8b60131640362b806c550098a601314402db7809b6700d6be032d74035ab806b5501369e01ed1c02d37805a6e0094d601a99c02531805a6200b4be01697802d2e806a4f00949601e92803523806a460094860128ec0351b80996b00b2c601a56c034ac806953c902a201e52c04ca180f93b00d25601248c01c3580386300d0bc00e16c01c2c80385300d0a400e14401c2800384b00708600e0ec07c1d00f83600705600e08c0840f0038130350240275ac04eb4807d6700bac602758402e37809c670138be01f15c02db7809b6b0136ce016d8c04daf807b5b00f6ae026d4e111a5bc834700b4c401e96802cb180596200f2b601e56804ca580994a01328e02e51804c9f80493e01327601a4e804c9b8069360132660124c802c9680386b0070c600e16c01c2980384b03509405e11801c1d80383300703600e06401c0980381100badf9015baa9ab6809c6bc888d590d1a403e33e3946600b8c754d18403e2be39456c828aa016dbc04db3805b5f9886ba026d5f249aa809b4f00f68e0169bc04d35809a6700b4c601697e2692e809a5b0094b202695f2392a805a530094a202693c03d25807a470134870848ede391b80996b00b2c602656f230ac8059534d22a201e52d4b8a48099434ca28281c4ecee09599d1230070d600e18c01c2d8038590070a600e14401c258038430070765cc0e89881b00382b0070462b007801c0986f01200bade0175b802eb6805c6700b8cc01f19402e2b805c560138ab5b915002db7805b6700b6be016d5c045a7809b4700b4de0169ac02d33805a6300b4be01696c02d2b805a5301149e02692c04d23808a43840476f188dc02cb580596300b2b601654c04ca580b94901128602650405c9d80b92b01724600e1ac01c3180385b0070a600e12c01c2180383b0250740560d801c1580382301703c00e04c05c09007d6700facc01f59403e33807c660118cb58119002e2f805c5e00b8ba016dbc03db3807b5f00f6ae022d3c045a3805a6f00f4d601e99c02d31807a5f00f4b601e95c03d29808a4f01149602291c04521c1f23b78a46e01e5ac04cb480596300f2c201e56c03ca980894b0112860364ec06c9580d9230070d600e18c01c2d80385300709600e10c01c1d81983a02706c00e0ac01c1180d81e00702603604802eb7005d6200fac20269a802d31007a5a00f4a4818928ed91d19c23200b2b4032528064a300493e00d27401a4d80249900792d02509404e11809c1600382102504004e07801c0c81281200702200e04003eb7807d6e011ada0171bc02e37005c6d00b8be01717803e2d807c5900b8a601714803e28807b6f0196da01ed9c03db2805b5f0136ae01ed3c03da3807a6f00d4da01e9ac02534807a6700d4ca01e98c02530805a5f0134b602695c02d29807a4f00f49601e91c03d21c1e23b78846e01e5b803cb580796900f2c601e58b210b0a251600132b601654c03ca580794340a2767684accd09180786e0070d600e1a401c318078620070c200e18001c2d80385300709600e10c01c1d81283a02706c00e0ac01c1181381e00702604a04802eb7805d6d00bad60175a802eb3805d6600faca0171bc02e37005c6d00b8be02317802e2e805b6f00b6ce022d7c03dab805b4f00b69a016d2802da3805b4601968b2f4d1002d37805a6b00b4ce01698c0452f807a5b00f4ae02294c02d27805a4d00b49601692802524804a4800b48e01691803522c3b24400b4860129060e91dbc323700b2d60265a402cb180596100f2b602e564044a980895100b29601652805ca4a1c14800b28c01650c02ca080b93b01725602e48c01c358038630070b600e14c01c2580584a00709200e12002c2300384300708200e0ec0cc1d01583600705600e08c05c0f00381301702403a98806d2d0099660112bc0124f80349d0069360092640324b401c0c803811 17 131071 7 127 11 2047 23 8388607
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_50 (Nat.sub p 1600)) (cc_37_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_37_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_37_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_37_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_37_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_37_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_37_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_37_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_37_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_37_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_37_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_37_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_37_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_37_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_37_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_37_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_37_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_37_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_37_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_37_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_37_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_37_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_37_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_37_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_37_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_37_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_37_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_37_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_37_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_37_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_37_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_37_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_37_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_37_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_37_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_37_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_37_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_37_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_37_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_37_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_37_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0x325151c8cd5724151c8c9572315900317f1dd6ec775b721161c7719b1dc5ec7e5071db45c7a5071da45c7652400c5bae117ab8459c6c9971b169ae0dbf1a169ae0db71837dc60d9718169ae09bf17169ae09b715a46c564a6b8263c525571326dc4e9571316dae05bb0ec7dc3adf70eb71c429330e946c3cd230f270c3a4dab8163c369970336dc32d970326dc2e91b03261c0c4ef08b7cc229330936cc2290303137c1cdf30727cc0c4bf0312bc10dc304348c109f304270c0c49f03123ae058b0213cbe052f00b5cc02d42f8147be04fefea4cbfa4f2f813bbf7162f8137bf24f2fba44bee4f2f8133bea11af801ebe24eaf8936be211af8012ae0586c745eb1d166f356ebcd5a6f3136bd20b2f301ebce0b2f3012b1c4eee956eba55a6e924eba4936efc5ebbf166e924cba490aedc5ebb7166e9240bb2d02e9139bac532eb140ba413ae9a4cba6902e9042b1c4dee756eb9d5a6e7246b1c4bee3d6eb8f5a6e3a4ab8e91ae3a3db8e51ac712bb655bad9569b64d2ad9349b7d17adf459b7c0badf022b64d22de34cb64d06d914ab6451ad9129b6cd22db340b640fad9b48b66d02d9032b1c49ed656eb595a6d713cb588d6d6146b1c48ecf93bb4e932d3a40b4e132cf937b3e4becf92bb46d22cf927b3e48ed0029b3e0dac701eb1e4eecd24cb34902cd04cb1e4decc024b1e4bec792bb28d22ca03cb1e49ec9234b1e48ec8029b1e0dac7012ae0582c086cb02186c102bb104f2c4130b0409ec101fb0406ec2238b0405ec1013b02182b806eafe5a6b8a6dae25b2be136ae2586b913baf0932bc240ae44deb912fae44aeba348ae449eb9123ae2582b806200315eb146cac64eeb524cad6912b5240ac64deb192fac64aeb3348ac649eb2154ac648eb11609c759aab46caae4eeaea4caba902ab937aae4beab92bab2d22ab927aae48eab1609c759671c6e9c71b671c5e9c717671b4aa9e97671b47a9293ea4a4ba9291ea5128a9290e71b46a8e50671b45a864cea183aa860da71b44a81162a02469c692e9e348a78d129e2379c692a71a48a66d7699b45a68d0a9a24ea6a4a29a242a66d1271a47a628da9334ea4c93e93247a4c8e29623ea4c8d693a3ba4e8de94128a4e8ce932349c691a921419c6916911339c691287b48a3e93687b45a328fe8ca3ba328de8d128a328ce87b44a2e91a87a49a2a8de87a48a26d3687a45a208fe88237a1e9127194a9c652686136a084ee84a4aa1251a8212ba0e51a82123a0807a820129c65228114d9ea8d67e13f9f84ee7e1379fa4f27e1339ea8d27a9389f29367a9359ec4fe7b1379ea4d2719469d6d2275b449d692275a459dc8fe772379d6912759489d65127184a9c88e2722349c84e2721349c80e2720349c611800c539b9166700129be5866e4559b89566e159002d7e68c6d9a318668b5e9a29b6689639a456e691579a44ee691379a258400b5798d1ba6346a99a07a6616198d19a64a449925226346298c91663149002d3e5a56e9695aa6026c9805866016096959a5a56297b1825a366968d3a5a25d96854e5a96b96a59e5a93b96a4de5a151002d1e5145996204a581619451565136d95b5f251367944d965135595258653c6494e5265134f9489625215894717e5115900297e4cb6e93e5864ca6693297a4ca569365064ca469324a400a5b8f51b63d4618f4db64a57c8f4d7e3d35d8f4d564814991b5c24717c91a5463d3478f497a3d16390e9824396c90e5823fc578fe56e3f9578fe52e3f9478fe07a400468fe04a3d1618fa1863d06e8f65863d06200295e3c26c8e0d9a3826e8e097a3a1518e095a391418e091a3812900294e2cc6e8b31aa361618b319a34b448d25222cc628ce58632c648ca5a62cb6f8b2d763146c8b2d5e2cb558b2d162ea688ba5a22e46f8b25262c84a8b211800a4f89ed9a27b5e89e9ba27a668a654627a568a250627a4689e4a400a4b85f5ba17d6a892db22496189258217d6685f58a231498875c22216c8865c617b6785ed762046c85ed3e17b4d85ed1617a6a87718217a6685e93a1795386a9c21a97c86a5c2184678605ae1816786052e1814785e54400a4785a972123568489ba1501e8525861226684897a1314184891a1212900290e111697975be0e67e8399f60e5768395ba0e1597975adff56e7fd5a5ff47e7fc9fa0ab7c82a5f1ff17e8251f20927c7fc5c9ff17180b5ba02d6980a5260523c8168f20514880a4d60292980a4960281e80a049ff1708041f2010707fc1f9ffa7c7fe5c1ff07279759dfdd7c7f65c1ece767f15f1fc1707b39d5ecd7e7b35f5ecd6e7b35b5ecc567e2d11ecb567ded11eca567d7151f5b547d6951ec95a7b2565f29497ca4a5f281e7ca049ec9587c2d11f0a447c2511ec9567bad51eea547ba561ec85a7b4121ed0447b2159e5d637969b9eb161796999e5a5e7a6545e5a567995bde656b79e9c1e656779a961e65637964a400a3b7911a5e41696015bde0e7e7839f5e0d767835b9e0c597825658056b7355b9cd5697351f9cd4727351c5dcd6e7724e5cd47076cdf1db3707345f9d9c7c7671c1cd172762571cd1717455b9d1569744535d1149744515d1141752931d112d744495d101e746531d19407460d1d10127345c1cf37073c1f1cf0707341f9cdc707365c1cd07260159dcb57c72d1c1cb1706d39d9c9d7c7265c1b4e756d35f9b4d7d6d35b9b4d6d6d3169b4c597164e5b4c586d3159c43486d2d59b4a5a708d21c22446d2959bf4586fd151bf3546fc961bf2546d2569b49596ee525bb9416ee079bc1406ee049b49586e4d21b93446e4911b91446d2559b74586dc951b71586d2169b53486d4121b50446d2159805636011b9b31586c6db9b1b666c64e58046b6c24e58046a6b91b1ae4606b8585ae160601199abb6e6aed99abb5d6ae4e580463601189aa148601179a467e6919c9a836c6915e9a7478690df9a6138690de9a4376690dc9a413960116da301268a4e58045a686545804566679f999e7267f19199d72666df999b7a6731c19cc606725c199b7666cd719b138666dc999b5d6664e58045360114991d7a6475c991d6a647589964786465f99457c6515c1944606465d9934686465b992450646599801436035bd902586035ad8e2706385f18e17060359d8c2586305618c15460358d8096f6289f18a13c6025ad88d7c6235c18096761e5b185a746165b1859646164f18096360257d83a6c60e4f18095b60255d8215c6049918113c60254d801410028dd735695cd5857e36d5cd15d7d3565ccd6d7c46d5ccd5d7ae795eb9c57334b5e19e5786715e0579781525ccd1d7623b5db161762375cc57974a3b5d28dd731565cc5197313600256d4cd695335857137d53319d6fb555be5514cc5f5b8d596e134532dad6d47d532d9d6bc555ae5514cb5f5a89416a15c5a4d5969134532d4d6767959d9c567135532d2d5f67957d9c55f25258b5a562d6158a5b56356058a5955f25057c5795f15d57c5715f96c57e5915f152532d1d5da3b5768dd4c95e5729155934d56ed155924d5648ed59c60566501592375325595735d55e9415734553251d4c94655694154456552941543565324fd4f45a54a5714f45653cd695125053cd595024453c5594f0425324dd4c936534d2d4d3475324b4009534cf5b933d6252adf533c67526941493564cedad4847d4ced9d46e7e51b9c933b4b5039f940e725029494256e50e55142562508575421555029414095e50254933b474f75813f6704f6d2d3e6704f6d1d33a6a4ec8ed3bc684ee5013b2374ce5b93934b4e6571393474ce5a937a3b4de8dd339664d4d2d35a504d6571353474ce589339464ce4d80094b4135b904d624c4d95311644131bd3036d41315d2ec654ba59104b6f4b65712cb564b24d104b634acd592b134412d6d2a46d412d5d2867e4a19c928135412d2d2267e4899c92215e4885752356e48d5892304a48e1012304648857122152412d1d1e5604839c11e34b47b9c11f56047a5711e3474129891ca3b4728dd0496e46ad2d1b15c46ad1d0496a44ad7512a3b4631c112a3744c8ed1323744c4ed15a4c4569011313744c4bd1434844c49d1312344a58104966438d2d1115c438d1d0e1444384d10ea3b43a8dd0e12c4125890d35d41251d0494642d1590b3564124fd07c5a42657107c5641ed6907b5641e559049374124d90534b416571053474124b4009433bd5bd0327040b5d8ef56b3ee9c9013403fa515000443fa078ff0443fa048fba703ee5c8fd1703ee1f8fc2703ee1c8ef5673e8d50fa2583bd58cf92703e3594ef36f3df5f4ef3673da9c0f65763bcd7cf567a3bcd5cf1d6f3c75acf32703c759cf22583c758cef3493bc5a8ef1623bc568ef1520024eccfd6f3b69c0ed57633f5ace52723a84f4ea1353a8078ea0123949c0e91703945f8e517239c5c0e707c3941f8e5a703965c0e507233f59ce3c5438e960cfd6338a9c0e256533f1bce157d33f19ce027037f5d8cfc5f37b9e8cfc573715bcdc56b37159cdc56333e928cf96e33e5a8cf96633e588cf95e33e568cf95633e548d3d6f34f5acd5a703565f0d3d67350960d415434f58ccf94a3415bcd056b3465c0d0567342560d056333e5180092b2eb5bccda703365f0cd5762eb5acc42723268d4c992e3260b8ca234326088c42703225c0c417e31e588c417c3185c0c607c3101f8c4a703125f0c40722eb59cc1b54306960c214a306550bad632ea5b8ba9662ea578ba9562ed5bcbb56b2f51c0bd1702ed59cbbc582ee560bb5632ea5180092326717c99c5b2e2078b31612de090b412f2d04acb5b482d60f0b41272d048cb401e2cc580b306c26715cb03442c0920b02442c0520b004426714caf1612b9154ae15926697c99a5b2b0584ac06c26695caaa562aa09099a532a611099a4f2a09b8a802426692ca6d6229a54499a4726690c9995b28e558a404c28e4dc999532895b8a216226652c9994327f5bca027027f59c9992b2715bc9da702765f09c5672705b89c15626648c9a45f26a5809a4572660780083a15d17c5745b242d8097041242184910312545309504024407c9101b24c9009323824405c919402460d09101324218057457236d208da442365208d944236120574532329505715f22ed208a95e22a0645715b221184883602221048806115c55c8714c15c54c8606121319884b482121245714f20c5308301915c52c81a5c206144571472020a47fb601fe1847e9661fa064571431f75a45705b1f20d05705315c12c7806a1ead80780661e69707802f1e2d207802715c10c63c5b1d85807606018f15c7512818e96c739601ce18063a571ca58070c661c2520708491c212063a4f1bc0a46f02818e92c6d35c1b45406d05118e91c6b9601ae1806a2661a84a06a02918e90c6913418e5486394a19e0b06384b18e10c65a5a1965486382b1909686415a18e08c570311815ac61c701865c0605671801986005e15c06c57d6b1771c05d9701761f057d6716916c5b96016e1b05a45716852c5a14315e5005936015e1985834815e178570130020d838c5f0e316c5103b150930542401440dc5102f1440ac5234814409c510231405805006c0e315c4d3441349204d2441345204d0440e314c38b5f0e2d5c4b4660e2d3c38b470e297c38a5b1221b038a5711e09038a53119198460440e293c450240e292c38a4710e99838a431015bc4056b1065c040567102560405630e28ec3b56f0ed5ac3dc700f65c03b5670f11603c1580ed58c3b46a0e28dc3945f0e6180394570e20d80081e00517c3724500516c3026d0c44ec34a4c0d2900311370c44bc3112b0cad20311270c68d0311230c05803006c00515c2cb440b29202ca450b29102c9480b2110014530af1540135f0aa580013570a65200134f004d1c2845500497c2712800496c2606c00495c24a560920900125308e1100124f0889582202400492c012470824a00124306f5bc1bd6b0785c01e07c06f59c1c9580721501bd6306e9580123b0215bc0856b0611c01914c0605c01807c02159c164580585601605402158c0845a02317c08c5b04a5b01296004a1b008c570425201094404211008c5302257c0895b0371b00dc600361b0089570305700c15402254c0b04402253c0894b02251c0925402250c081400048dc01c5b018d800606000715c01b4b006d0c01a5600ed800195700ad200194f00651c010360020480003f 11 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 fullMask g_37 ep_37 1611 bds_37 (dagTraceF fullMask rootStock 10 f_37) (cur_37 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_50 : treeBlockF 1600 1611 (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nj_37_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_9 (fun _ h1 h2 => treeBlockF_at nb_37_10 h1 h2)
theorem nj_37_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_10 (fun _ h1 h2 => treeBlockF_at nb_37_11 h1 h2)
theorem nj_37_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_11 (fun _ h1 h2 => treeBlockF_at nb_37_12 h1 h2)
theorem nj_37_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_12 (fun _ h1 h2 => treeBlockF_at nb_37_13 h1 h2)
theorem nj_37_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_13 (fun _ h1 h2 => treeBlockF_at nb_37_14 h1 h2)
theorem nj_37_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_14 (fun _ h1 h2 => treeBlockF_at nb_37_15 h1 h2)
theorem nj_37_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_15 (fun _ h1 h2 => treeBlockF_at nb_37_16 h1 h2)
theorem nj_37_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_16 (fun _ h1 h2 => treeBlockF_at nb_37_17 h1 h2)
theorem nj_37_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_17 (fun _ h1 h2 => treeBlockF_at nb_37_18 h1 h2)
theorem nj_37_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_18 (fun _ h1 h2 => treeBlockF_at nb_37_19 h1 h2)
theorem nj_37_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_19 (fun _ h1 h2 => treeBlockF_at nb_37_20 h1 h2)
theorem nj_37_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_20 (fun _ h1 h2 => treeBlockF_at nb_37_21 h1 h2)
theorem nj_37_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_21 (fun _ h1 h2 => treeBlockF_at nb_37_22 h1 h2)
theorem nj_37_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_22 (fun _ h1 h2 => treeBlockF_at nb_37_23 h1 h2)
theorem nj_37_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_23 (fun _ h1 h2 => treeBlockF_at nb_37_24 h1 h2)
theorem nj_37_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_24 (fun _ h1 h2 => treeBlockF_at nb_37_25 h1 h2)
theorem nj_37_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_25 (fun _ h1 h2 => treeBlockF_at nb_37_26 h1 h2)
theorem nj_37_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_26 (fun _ h1 h2 => treeBlockF_at nb_37_27 h1 h2)
theorem nj_37_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_27 (fun _ h1 h2 => treeBlockF_at nb_37_28 h1 h2)
theorem nj_37_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_28 (fun _ h1 h2 => treeBlockF_at nb_37_29 h1 h2)
theorem nj_37_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_29 (fun _ h1 h2 => treeBlockF_at nb_37_30 h1 h2)
theorem nj_37_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_30 (fun _ h1 h2 => treeBlockF_at nb_37_31 h1 h2)
theorem nj_37_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_31 (fun _ h1 h2 => treeBlockF_at nb_37_32 h1 h2)
theorem nj_37_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_32 (fun _ h1 h2 => treeBlockF_at nb_37_33 h1 h2)
theorem nj_37_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_33 (fun _ h1 h2 => treeBlockF_at nb_37_34 h1 h2)
theorem nj_37_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_34 (fun _ h1 h2 => treeBlockF_at nb_37_35 h1 h2)
theorem nj_37_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_35 (fun _ h1 h2 => treeBlockF_at nb_37_36 h1 h2)
theorem nj_37_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_36 (fun _ h1 h2 => treeBlockF_at nb_37_37 h1 h2)
theorem nj_37_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_37 (fun _ h1 h2 => treeBlockF_at nb_37_38 h1 h2)
theorem nj_37_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_38 (fun _ h1 h2 => treeBlockF_at nb_37_39 h1 h2)
theorem nj_37_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_39 (fun _ h1 h2 => treeBlockF_at nb_37_40 h1 h2)
theorem nj_37_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_40 (fun _ h1 h2 => treeBlockF_at nb_37_41 h1 h2)
theorem nj_37_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_41 (fun _ h1 h2 => treeBlockF_at nb_37_42 h1 h2)
theorem nj_37_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_42 (fun _ h1 h2 => treeBlockF_at nb_37_43 h1 h2)
theorem nj_37_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_43 (fun _ h1 h2 => treeBlockF_at nb_37_44 h1 h2)
theorem nj_37_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_44 (fun _ h1 h2 => treeBlockF_at nb_37_45 h1 h2)
theorem nj_37_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_45 (fun _ h1 h2 => treeBlockF_at nb_37_46 h1 h2)
theorem nj_37_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_46 (fun _ h1 h2 => treeBlockF_at nb_37_47 h1 h2)
theorem nj_37_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_47 (fun _ h1 h2 => treeBlockF_at nb_37_48 h1 h2)
theorem nj_37_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_48 (fun _ h1 h2 => treeBlockF_at nb_37_49 h1 h2)
theorem nj_37_50 : ∀ i, 0 ≤ i → i < 1611 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := block_join nj_37_49 (fun _ h1 h2 => treeBlockF_at nb_37_50 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 1611 → (dagCheckNodeV4 fullMask g_37 ep_37 bds_37 1611 (dagTraceF fullMask rootStock 10 f_37) cur_37) i = true := nj_37_50
theorem lb_37 : LowerBin fullMask rootStock g_37 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def wg : List Gate := [⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [16, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007700608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 4007700608)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 4007700608) = g_37 by decide]
  exact lb_37

end PEqualNP.Outside.L_meta_88055

theorem PEqualNP.Outside.L_meta_88055 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4007700608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4007700608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88055.table2_from_lowerBin (4007717024 * 2 ^ 32 + 4007700608) 12 PEqualNP.Outside.L_meta_88055.root_lb PEqualNP.Outside.L_meta_88055.wg 17 rfl PEqualNP.Outside.L_meta_88055.wfits PEqualNP.Outside.L_meta_88055.weval
