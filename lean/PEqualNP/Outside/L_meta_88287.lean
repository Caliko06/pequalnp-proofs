import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88287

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

def m_0 : Nat := 0x4400440044004400
def s_0 : List Nat := [0x400040004000400, 0x440000004400, 0x44004400]
def g_0 : Nat := 0x40004004400
def ep_0 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4400440044004400 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4400440044004400 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xc0c00000c0c0000
def s_1 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_1 : Nat := 0x40000040c0000
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xc0c0c0c00000000
def s_2 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_2 : Nat := 0x4040c00000000
def ep_2 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_2 : ep_2 = edgePack 0xc0c0c0c00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa00aa00000000
def s_3 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_3 : Nat := 0x2002a00000000
def ep_3 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa00aa00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f0
def s_4 : List Nat := [0x500050, 0x300030, 0xf0]
def g_4 : Nat := 0x100070
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_4 : ep_4 = edgePack 0xf000f0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf0f000000000000
def s_5 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_5 : Nat := 0x107000000000000
def ep_5 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_5 : ep_5 = edgePack 0xf0f000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0x4444444444444444
def s_7 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_7 : Nat := 0x4040404044444
def ep_7 : Nat := 0x400404000000400000040400004000000000000000404040404000000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444444444444 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c
def s_8 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_8 : Nat := 0x4040c040c040c
def ep_8 : Nat := 0x408000000000408000000000004000800080008000000000000000000000000000000000004040004000400
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaa00aa00aa00aa
def s_9 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_9 : Nat := 0x2002a000a002a
def ep_9 : Nat := 0x800000000002800000020000000000000000000020008000a000800020020000000200000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x5500550055005500
def s_10 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_10 : Nat := 0x1100150015005500
def ep_10 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x5500550055005500 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc00cc00cc
def s_11 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_11 : Nat := 0x4000c000c004c
def ep_11 : Nat := 0x80040000000080000004000000000000000000004000c000c000800000000000000000004000000000040
theorem epk_11 : ep_11 = edgePack 0xcc00cc00cc00cc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_11_2 (Nat.sub p 64)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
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

def m_12 : Nat := 0xcc00cc00cc00cc00
def s_12 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_12 : Nat := 0x40004004400
def ep_12 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_12 : ep_12 = edgePack 0xcc00cc00cc00cc00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f0
def s_13 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_13 : Nat := 0x10003000100070
def ep_13 : Nat := 0x4000000020000000600000000000000000000000000000000000100030001000200010000000100040
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc0000
def s_14 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_14 : Nat := 0x40000040c0000
def ep_14 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0000
def s_15 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_15 : Nat := 0x1070000050f0000
def ep_15 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_5
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff0000
def s_16 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_16 : Nat := 0x170000001f0000
def ep_16 : Nat := 0x800000000000000000000000000000000000000060000000e000000120000001000000014000000100000
theorem epk_16 : ep_16 = edgePack 0xff000000ff0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa00000000
def s_17 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_17 : Nat := 0x2002a00000000
def ep_17 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_18 : Nat := 0x4040c00000000
def ep_18 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_18 : ep_18 = edgePack 0xcccccccc00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f0
def s_19 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_19 : Nat := 0x10105070
def ep_19 : Nat := 0x40600000000000000020000000000000000000000000101000200000000010105040
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f00000000
def s_20 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_20 : Nat := 0x107050f00000000
def ep_20 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff
def s_21 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_21 : Nat := 0x1f007f
def ep_21 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_21 : ep_21 = edgePack 0xff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00000000
def s_22 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_22 : Nat := 0x17003f00000000
def ep_22 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_22 : ep_22 = edgePack 0xff00ff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff000000000000
def s_23 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_23 : Nat := 0x1117000000000000
def ep_23 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_23 : ep_23 = edgePack 0xffff000000000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_6
theorem sub_23 : ∀ b ∈ bds_23, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5555555555555555
def s_24 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_24 : Nat := 0x1115151515155555
def ep_24 : Nat := 0x400404000000400000040400004000000000000000404040404000011101010101000000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_10
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0x2002a000a002a
def ep_25 : Nat := 0x8000000000028000000200002002a000a002a00020008000a000800020020000000200000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_17
  · exact lb_3
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0x4040c040c444c
def ep_26 : Nat := 0x4084040000004080000404000040008000800080004040c040c000800000000000000000004040004004440
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_8, s_8, 5, g_8), (m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_8
  · exact lb_7
  · exact lb_14
  · exact lb_18
  · exact lb_1
  · exact lb_12
  · exact lb_0
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7058e031c06301c40588030c0e003bf037c06f805c85b9017202dc15b80b20b6402c40d880b101561a192c30086010c021803e0a633247000510001 0x382807c0901c1300744a01b1240641100705c00e0600501404850011140016d701635005494010140050170123400449001025403c4f00605c0100700381003409005a3e0168c80a04e0101080381e00e07405b4f016d2c05b47016d0c1e24b06890c05a3e0168ec05a330168c81814f05c52c1314703850c0593f0164f80593b0164dc059330164c80c12f02c48c0384f00c1380384b00e11c0384300e1080383f00e0ec0383700e0cc0382f00e08c0381f0240780381d00ed3803b4d0164b80592201c124060410140e4040310160b80582200f17803c5d016d2405b4101a92406a410168f805a3200e5640395100e524039410164f80393201216404851012124048410160f80483200e0740381a00e0580481500c05005c5f01716c05c5701714c2435b080d4c05b4e016d2c05b43016d0803a5f00e96c03a5700e94c03a4f01693803a4b00e91c03a4300e90803a3f00e8cc0495f01256c0495701254c0494f0165380494b01251c049430125080493f0124cc0392f00e4b40392b00e4a80392700e498049250204900385f0081780385b00e15c0385300e1480384f0161380384b00e11c0384300e1080383f01a0f80383300e0c80382f00e0b80382d00e07c0481e00e0765034f928d2e443478ecd0e3124b88c90e2023e8788ee192338348c9f814f7d052ded1477a450ddd13f7544edbe13766c4cd9612f65048d7004f5b012d5b04754410d3c03f4d00ed1d0373a00ccdb02f36408cc701f2d006c2601700404c0001f 15 32767 7 127 11 2047 22 4194303
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21142067c14f809f013c06740cd03990330066004b81802f00020003f81780eee05d80ba817402b6656412a0510881e042c20501090212000048000 0x412603125c03a50039583f154048600481804810038483813003848038480393838230039480481403b440384803b5c04c5e04c5d3d23e3c2323b1593a15103949039413913e371320692e069223605e350523404a038490384833046038410883a088360481e0481d038483126c03a60302502f16c039602b06c048100384803810038480381808c5908c5108b4e08b4208a4e08a4206a3e06a322d15e2c1520894a089460492e0492d2b05e0485d0483d048352a02e0482d0381e04819038120481103810069200383006a4003a3003938281340481005c5faf45b05c57aa453a535ba1353a034e05b4b9a343923429125f8825e8525b822577c2536b2526a24f6724e05a4b05a47652435a2425923f06a3e5823306a325415f4a15e0395b4715703953441520594f0394b0894a0594708946039434213f039330492f0492e0492d3e05f3205e0485b2e05704853290520884f0484b0584a0584705846048432703f048330382f0382e0382d0381f0381e0481b04819038130381204811080101f0141e1240684c03838250341b1241b12403a382323404938221341a1240683c038382103403830 15 32767 7 127 11 2047 20 1048575
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x850614081120015e8968458095c157015424d213014a092804a01241480514345011012d5cb402c0494724048c10a6420203140810200002 0x2f9185d3400d278124901c0a058200b8bd911482da705b490b6858cd0701a04d25e0b4a4169342d22de15eb82a41653ad8a68693e0d264124a824930892509248dc17844290884d0b08a0e0b824148382209042160801c0e858160702a0e050352028134860683004035a60b020ac0a9585401c2057260624b8129401cb004858aa0a80e0701c08048489c260121202424048389c460121201c0a04b4c078bc0f176991f52232a22b34054424a4849419e27d344c83497069226c0bcb414a602504849090912c11824208583a0b06c0e0781c0e83858624d81298249284616c900d8121801c080484807030171642e2885b4e0b684169382d2106a3e0d465185781cae8393d0726b144b81c96b505e580a4161282c230382e0705a0e078240c83812070220e0403498038200d480128c0241c43034070210095200a003850 14 16383 6 63 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe04de1caaca0ca0ca0c43c40c40c40c21c20c20ba4b62b41b40b40b028377477217204954232ea283261241221011000 0x81450803507f15c100200f0107036c7e3645026c7d14c04928039203a06c0e0200381c04810733507a2447904475134734505d1400693c72134402545605406a306d3400693c7b4597845177359763517434e713425725d492553115e7015d6f14e5c1420693e6e13d0693c6c135069320492a049264105d300550381d0381505a585b250089440492c058440382c0581006a486935e6835205b4e5b34d05a4e05a4206a3906a314f15e0595208936059353905e0885205836058350381e0481903812048110581004a3c0383c05820664505b35c05b5408a5404a3c04924058540383c058200381405a5008850058200582004830039304e24e05a4205a3a622365f14e5d142089253804e088420883a610360382e0482903822048210582005816 12 4095 5 31 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0da1d43ce3b6cb60aa6aa0aa0a81a049845de5255015005004e14c14c04a14a032c3012e11c9182142048021001000 0x9e2500693004920048200693003920038206325006a4c06a4006a3c9f2389d23406a30039389c134048389b0340581073250992485d24005950088500581096350621400493006920048306114003930069200383005c5e984528d25e7125205a4e05a4905a42662416024006a3e9723a9523606a325215e059520593a941360492e0492d3c05e088520883a930360382e0382d0381e0481903812048110581087268702603f15455054180108e2408e3484034c5635c8645e7045d903496834106a4906a418f23e8d2328c1468b1458a046890457f1540693c8736c5126c8613c0392c049243b06c1702004818038148125016010802501501005c6c84460833603126c7e2502f16c4806c130101202011020 12 4095 5 31 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd701a21b4406684cc037842f005e00a62d1a65320a5814b0094052409f8a3e027a04e819b83291c5004a00138126023a247008d811904241c0090000 0x3a50be16c049608b06c04860b705c04938bc1340684c0683c04b4c04c5e04c5d08a3e08a3203949039410893e08932ba046048450883e048320682e048222b0160481504c5e04c5d08b5908b5108b4908b4106a4906a4108a3e08a32b815db71553114d8b1450893e08932048590485103849038410481d0481505b4e05b423125e8625205a4e05a4206a3e06a324615e039520394a059460492e0392d2b05e048520484a058460382e0382d0381e0481903812038110381005c5f08c5b05c5708c53c435bc135308b4e05b4b08b4308b42bf25f03a5bbd25703a5305a4f08a4e03a4b05a4703a4308a42bb23f03a330495fb915e0495b0495704953049520494f0494b0494a0494705946049430493f049330392f0392e0492d049270492503923039220485fb605e0485b0485704853048520484f0884e0484b0484704843048420483f0683e048330483204827b5026048250381f0381e0381d0693c04830038307b260b3248b22440596003948b11440886004848b0044058109934006a307a15004930048307915003930038309835078260642506824cae248ad2445c2400596003948ac1440886004848ab044058100693c04820038207726006a4ca9238a823403938a713404838a60341e0101d0201c010a32401b0107626006a4006a3ca4238a223406a301a01005b4e8f25e7425205a4e05a425315e059520492e0492d3d05e088520382e0382d0381e04819038120481105810 15 32767 7 127 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d808d0184916bb263904b314b004b00488548804801450644813c903196318031802e862e802e802b862b802984094109000900068506010600030603000006 0xde01407b5e07b52e134ee034206a5a06a420795a07956df14edd1420693e0693d0785e0785203831c901d2801507c5f07c5b07c5707c5306b5a06b4206a5f07a5e06a5b06a5706a5306a5206a4fe624e06a4b06a4706a4306a4204a3d0795f0795b0795707953e514f0894b08947e21430692f0692d0692b0392906927dc12506923039210785f0785e0485b0785704853078520884f0484b088470484304831c801f0481b270170481306b4207a5e07a5208a4e08a420795e079520894a089460492e0492d0785e048520382d048190481107c5f07c5b07c5707c5306b4207a5f07a5b07a5707a5308a4f08a4b08a4708a430495f0795e0495b0495704953049520494f0494b04947049430493d0492f0492b04927049230485f0785e0485b0485704853048520484f0884e0484b0484704843048420483d0482f0382e0482b0482a04827da026048230382203a38d82340694c03938d71340682c0693c03938d51340393004838d403403b4c03c5e03c5d05a3e05a32d2146039450593e039320692e0392204849048410583e05832038164601503c5e03c5d05b5905b5105b4905b4106a4906a4105a3e05a3203959039510394903941ce05dcb0553104d890450583e058320381a0381603a58cf254ce16c3115c039502b014cc26c03a608916c03960cb15c0485003a38c92340694c0693c05c5f05c5b05c5705c53d635bd335305b4e05b4b05b4305b4203a5fd125e03a5b03a5703a5303a5203a4f03a4b03a4a03a4705a4603a4303a3f03a330395fd015e0395b0395703953039520394f0594e0394b0394703943039420393f0693e03933039320392f0392e0392dcd05f0485bca057048530584f0584e0484b058470484305842c803f048330382b0382a04829038270382603823038210381703816b501504938c61340684c04838c50340682c03a38c32340683c04838c20340483004958c0154b806c3105c0485046024 16 65535 7 127 11 2047 20 1048575
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x95024c293024c092063c38e063418d022448902240870a1c082160808106040810204079216de22e488011442c60b0024201200400004000 0x48287f0123ec111d80b80481802c0a3d0501e6280f83507b9283c8501ec0b8f4340799203c8951e2278eb05c01c0e012041de04804b4e025a68224b811244ec049758208160e40706208b4b045a1bf492df848608a3e045198228c9f429ef914b7a8a3bc050c1127e0893377097bb448c0909eea04e0242581211c09086048420241f8120cc0905e048230240f8160780902e048130240902316c118a71a35b8c1a9822d381168608b428a92f81696e224ae05a5302d2781690e1c47e05a33024afc30578092b604957024a98125480929e0494d024a28124fc092660492f02c970124ac0924e049230249101217e140bc0485b0242b81214c090a40484f044270121340907e0683e024198120c80905e0382e02416c1c0b0090560482a02413bfc0980904ae90240241180e0880f6bc07b52035a701ad340d4b406a42035200128c9c227a039397389a80e4c40f0bc078520442682211409042e124c02d240169100d480039286f89200e4a1bc24803a386e91a01a4f007270e413401c98012061c602803828 14 16383 6 63 11 2047 21 2097151
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb35251f93064c08c1e300861a1418405ec97b01e817905c877105c406921a40584560048412004800b9a2e00ac32908a4025108c2200c020 0x48492e3e4860394f01ca580e51c072860392f01c9182213c0909608847024218220bc090460381f01c0d80e0680702e0381601c09ccd162648a52e4509592dc9894c0d4832524002caf81656c0b2ae0595302ca6c88530072831e14002c9781648c110be0485b0442b81214c1109a048310441781208c0b03e0481b02c0d01605c0b02c048137f00a0124e2382680684c0241c46c0d212058fd0240341e0120e23206804830840163f0091f602803948024ac45c5500b2590605c0242c458150090a00382c820123d8050072a114460898b6012582240d80486001c16408091de028049388809a01a0f0090710f0340241800e0b20204804c5e0262e8228f8114640394901ca0c341180908a0883e0241e81a0b8090440481d0240d4000580902aea0140262f013174116b208b51045a4822d040d49206a410451f0228ca0c29a03949858a280e504090b20485102da5816d0e124970824302d1f0168cc0b4640394f01ca580e51c072860393f01c9980e4bc072460484f0242581211c090860483f024198120bc090460381f01c0d80e05e064a80693c02492012121f608804950818a03d8170090a00482877812016520070900384002da7016d0a0c4bd0525202d270169080d47c06a32820af01656a042ac0595202ca701650a0227c05932024970124b6000bc0485201c1700e0b40704a0482201c0f0120740b038048190240a80e0480902204810 14 16383 6 63 11 2047 21 2097151
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07b10b7d6dc0b50ad01b402bc5a13a2976f6d9c853514c053014423d50f403d00e053608d803600cc32b20517140050002480800200002 0x4c5c0262f0131767c69408b460452e8229540947c04a3d0449f0224c80d2520692101c2480e1047205a088250462d82314c116be08b5e045ad822d5c116a74d352025a7812d380969b4a25ba41298229381148608a420451d81a8e41146606a31a28af81656e842ae0595302ca781650c1127e6713d02c9d80e4e41126e0893502c9980e4c67e25e059230442fcf4178090b608857024298221480909204843024208220bc090460581f02c0f01206c1102e0481302c0901a132760680683c0249c4e44d00d0980683c9c01a01a9240d4820595902ca8816534072920594501ca0812164090a204849024208120680b02c06a4f0352581a91c0d4860594f02ca581651c0b2860592f02c9581649c0b2460484f0242581211c090860482f0241581208c0903e0481b0240b81204e746b73735302d2f81696c0b4ae05a5302d1f8168cc092be0495b024ab81254c0929a0493f024998124bc092560492a02493816498092473605e0341f4d40f00705c058260240f0164bc0b2460782f0241181607c090360581702409cb4966544a206a39035188165740b2b20595502ca88164f4072720593501c98822174090b208855024288220f41106a0581a02c0b0120a2600493123b979198164fc0b2760593702c998164bc0b2460883f0241d8220dc090660882f0241181607c090360581a02c0b816058090272d560035a84b0972482b921150024144a0092508a006940900204a95800d6a12925c0352848c5723e2a0048289381201a93c0d49606a470352181653c0b2960594702ca18164bc0b2560592702c9181e13c09096078470242181a0bc0d04e0482302c0f81206c0b02e0481302d2781692c0b48e05a43920a5c8c50c0b256059230442781212c1108e0484302c178120ac0b04e048230440f81204c0905120024 14 16383 6 63 11 2047 21 2097151
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7038c4dc1f09ac202e0ab802b4b9b49ee07a05e806848b3c2c00b002c007101c0070017145c013104c013002890a0028006101800600006 0x57c570072a003850af020589182c24d803a60b00b600e580090315d014b51a881a946d247c07a3b03d1981e8cacc2ba03951b189f8224ec1126f5c13303c9781e48eac0ba048410441f8120ec1106e0483303c1781208d9403e0481b1700b81204c092b15a154168920c4170070b0038540242801e0f0070595402403d260b04d0092515812403c2600e0f2a60680382c024142180900704004c5d045a4822d040d49206a410451f01e8c86229a03949458a280e504090a20883e0241901e0b8090440481a1580b01ed3c0f68606a4f0352181a8fc1147c06a3b0351b81a8cc0d4640794f03ca18224fc11276089370449981a4bc0d256069270349181213c090860483f0241d8120dc090660482f0241581207c0903604817024098121201169c08b421892f2189481149c08a420351f01a8caa82bd53152044a50225180925c0492d01c1680e09409032048110462f823164118a608c5103da9822d380f69607b43045a156497eae4a608a4f0452582291c1148607a3f03d1981257c092ba04955024a78225380929604947024a18125080927e0793e024998124c80925e0492b0249501249c5224c049230242fd58178090ba0484f0442701212c0908e04843024210120fc0d07c0483daa81e0120d409066048320241780e0b8090560482a02413d480980904603822045af022d741169d5034d045270229080d47206a313409e80e4e69e26a039310242c8121469c06c08835035a05309301148804828a58125249300d49008a4403520022d728e6b008b54341a813c4f00726004858a302a016070116d944360a18360121828249806a480452201a9000905140024 14 16383 6 63 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf4b7c0de07741d71b5c0d703389cd07340cc07300ca0b0498addd5561513543074bc11d485c616045800640180060008402000410004000 0x4c5902628de4d67066a206a5903528e088fb024648c15e188aee0053afe2857813ebb09900e164070a2cf01d1f80adf45700729003a58be12a3385b0622b80793cbd80a016d72f26b005b54341a800e562f02a83903c02418022062e60280385801ca45cc510074b176254ba8ae00e562e82a80395004414012062e402804c5f0262f013174116bf93353045a7e48d2f1e69208b47c69a1d34d040f4a607a4b0352481e90c0d4838c23e03d1d81e8cf164658a15fc48a9e1c53d1029b8514b01ca4e1051efc28b7a14301ca0ddc4fc1127608937b889981e4bc0f24604859024298121441107f3d03e0241d8220dc090670c03203c1781e0b809046078226680f81206d720343e0171900b01204c0b68205a3e02d1d8168cc0b4640393f01c9d80e4dc072660392f01c918120fc0907604837024198120bc090460381f01c0d80e05c0702608b4e03da10229381148406a3e035190225381129408946044a101e4f80f2640382d0241480e094090420481d0240c8120540902208a3e03d1d81e8cc0f4640893f0449d8224dc112660792f03c918120fc0907604837024198120bc090460481f0240d81205c0902608c51045a701ed2c0f68607b420452782292c1148e08a4303d1f81e8cc092ba0494f024a581251c092860493f024998124bc0925604927024918221380d07c0382eb78165b809ada0480481e035180229380f49207a4203d2081e9000d47206a31044a4d88506ca27a03939b589a80e4c4090a20884d044228220f41106a08b5103d1f59c574072a20885d0242080e0e2d0693653410352481a906ce47c07a32b209f5844c80f25c079221882680e1251208a038416600e8bc0540b6d965360b20b600e582be02803840 14 16383 6 63 11 2047 21 2097151
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xad835b027af41398200f345e40b85157e49f40dd899c7310a6200c40141228004b1478789180d9211282200305058206140228001000000000000000 0x6f092016d2c0b687ad24bd61218168f80b46605a3201ca7eac538072960394701ca180e5080727e0393301c9780e48f5409fa804bd2823e7c10c0b07e05833cf017e7408c070360881901c0b80e04c0702205c5b02e29eecd6f726a605b4e02da1816d08074bfb725e01d2d80e95c074a603a5201d2780e9340748a03a3f01d1980e57f6a2bc0395b01cab80e54c072a40394f02ca700e5340727e0693e01c9980e4cae20be0885bae02b82214c0b09e058437101f8220cc0705e0382b0441480e09c070460382101c0f80e074070360381a0240cec80600702e03816d780ae70050070260381103daf01ed480b69c06b4d0352d0169080d48003a3203caf0165480b29a0594501c90d040f4090739a0350241880e4a00d6b406b4203d2f01e94a8249d9824203caf01e548072420785a03c2b50013a200840682e03416af00688602c05c5f03e2d81715c0f8a606b5a035a101a97c0f4bc06a5b0352b81a94c0d4a406a4fcc92701692c0b48e06a430352100e8f40f2be0795e01cad81e55c072a60795202ca780e52c0b28e0394301c9881e17c0f0b60785703c29cfc13c0b096058478702181a0bc0d05a0682b0241481a09f2e04a068230241080e07d760364201701c09816d080f4bc03a5203caf01e5480b29c0594201c9501e1780f0a40584a02c2300e0b8070440381e01c0e81717c0b8b605c5702e29816d08074be07a5e01d2d80e95c074a603a5201d2780e92c0748e03a4301d1e80e57c0f2bc0395b01cab80e54c072a40394f02ca700e52c0728e0394301ca100e4f40f0be0785b03c2b81e14c0b09e0584b02c2381610c0705e0382b01c1380e08c0703e0381d01c0d8120640702f9501501c0980e04409ad991458025ac022d400f48004838c701a0135b0118b9504509f0260120c0118bd91452025af012d481169d5034d045270229080d47206a31bc89e80e4e72026a039310242c8121441109a08845026b6541160118a808b6cc701a013178098ba08b49045a081e8f91e29a03949c10a280e504090b2048510441f0220c8110343d0160262f0131740f6bc07b52045a4822d040f4ba07a5503d2681a9240f48a06a41468a680e5270228a039410242c8121441107c088320341701a088110343c01601e2e013160078a83145001cac60055009091880441b00a00e962fe4a83115c01cac012550072a00793c1a812012062f60284146c01e2e618561182a988044be8a2618970074a08b1541a012012060078d88c14cbe0a00121a06602803838 15 32767 6 63 11 2047 21 2097151
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a7e24189020878201f067c01ad16b016d05b016c04168f833b0c6e01b00642190044810044000d0c3010b041c407001c007001420500005 0x1d4458e9a2973d143984b7c725303520f189000b2be0395b02cab80e54c0b29a0393102c9780e48c110be0885b0442b82214c1109bc304c02420efc1001105e0882301c0f8160740b036058170440a80e04f5c02803a38de91a01a53007271bc134da00c6b40500d27803938dd09a00e4c366031ac01401e2f00f1740b47c05a32dc0a300e5140b27c0393d0349700e488090920484101c0e80e0680702db1015d580a00f178078ba05b5902da8816d240b68206a49035208168f80b4640395901ca8dd413409093b604502420816d2c0b687b424bd99218168f80b46605a3201ca780e52c0728e0394301c9f80e4cc0725e039230242781212c0908e048430241f8120cc0905e0482301c0f80e06c0702e08948024240121000d2795e05401c0a016d380b685b125e01d295d457b602a40594e02ca101a4f80d2640392a0249480e498072437205e0442d574158110a40584e02c2138c0f8110640382e01c150120a4110500382601c1100e084070400381e01c0e80e4a35c24803b4e01da68164b80b245a9049d20208220e40906373144d492e00e0b011049a3040d102069cd434c4a15f15cd082068cd0344481a425cd08aa6800f00905003820 14 16383 6 63 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8020cbd596032426402c801862ad4e4f2e836cf6419d433806700ca1145428805100982928225004a008e18fc8142e280050005920b0016002810014 0x1e2f00f177be69405b4602d2e8169540747c03a3d02c9f0164c80b25206921024248121049e05a0582502e2d81714c0b6be05b5e02dad816d5c0b6a7e535201da780ed380769be225bf01298169380b48605a4202d1d8168e40b46606a3102caff78578072b60595701ca9816548072920394301ca08164bc072477705f0442dd8c15c110a60584f02c218160fcce07a0583b0241c8160dc0b06a0583302418b940bc110460381f02c0d8220640b02e0381302c0881a533b82680693c01d1c7688d00d2980693cec89a01a9240d4820395901ca880e52407282088590442882213409092088450242080e0741102a06a4f0352581a91c0d4860394f01ca580e51c072860392f01c9580e48c0f09e0784b03c2381e10c0d05e0682b0341381a08c0703e0381b01c0b80e04fb66b7d835301d2f80e96c074ae03a5301d2680e8fc07467d715e0349f7584f00725c0885f0442d82215c110a60883f0441980e0bc0705a0382b01c1382209407046048190440a8164bc072460782f03c1180e07c0b0360581701c09f38967964a206a3903518816574072b20595501ca88164f40b26a0885d0442c822154110a20883d0241c8220d4090620581d0440a80e4a3a2249d223be81198164fc072760593701c998164bc072460883f0441d8220dc110660882f0441180e07c0b03a0581b02c0b82205407027ce560035a87349738a0b9c205001c94724493928a006940e082072d5800d6a1ca25c0352800e4a390249c405ce002801a93c0d49606a470352181653c072960594701ca18164bc0b24e0392303c2781e12c0f08e078430341781a0ac0d04e0682301c0f81606c0b02e03813045a7822d2c1168e08b43e28a5f1050c112760893302c2780e12c0b08e0384302c1f80e0ec0b06e0383302c0f80e04c07251c1124e1125f0090c0b29e0394b02ca380e50c0b25e039230242781212c0908e048430241781208c0703e0481d0240d81205c0902a03813 15 32767 6 63 11 2047 21 2097151
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4018802ec95d80ba836f1a71bc8d587a8fb51bceb74165a4c519880b1005a209a691091a202b241af034006800d000a401400280028a05000220001 0xf17803c5251cd25ff34101a92406a417f88f9fd23200e524039416201795a0522281383104d5180f917032300068550167ec130049587e8550b806c0c41700783c55009003c5f00f17803c5d016d7e0c353016d3e0b34b820d2405b47818d0de534101e94c07a4b01a92407a4301a9060523e0168ec07a338108c80395900e54c039510164fdde13e00e4ec0593700e4cdb713201e4bc0792e00e48c0792262817d5905380c13c8804d80412c0484980011dfc0457e410c048415140fc0583b0160dd1503301e0bc0782300e07cd101d2fc06c5401712805403813016d0405a3e0168ec05a330168c80393f00e4ec0393700e4cc0392f00e48c0483f0120ec048370120cc0482f01208c0381f00e06c0381700e04c05b4e016d080594e0165080693e01a4c80392e00e4a80392600e4880584e016128058460161080783e01e0c80382e00e0a80382600e08805a3e0168ec05a330168c80393f00e4ec0393700e4cc0392f00e48c0583f0160ec058370160cc0782f01e08c0381f00e06c0381700e04c05c51016d3805b4b016d0c05b4200e97403a4f00e92c03a4700e90c03a3f00e8cc0594e01a4f80392e01613c0584b01611c0584301e0fc0783300e0bc0382b00e09c03823012065f70187d8055f501401a8c005a4e01692405a4201e90407a4001a8e406a3100e5440594d0165140593d0164d4058494501054403d0120e5f30350120c405b510168f80595d00e505ef05d012144039387c0d654435101a96406a517bc8f807a320c45740395922c5540395150c0f91303201e0b8078222f8068480167c8d4406a517c48f805a3b01e8cc07a327b0574039410164fc0393b0164dc0393301e4bc039237b8174048515080fc0583b0160dd1103301e0bc0782300e07cbd01b11c05c0381300f17405b49016d0406a4901a90405a3e0168c8039510164f80393201e4b8039220c4134048492241140484100e07446015016d3c05b4301a93c06a430168fc05a3e0168ec05a370168cc05a3200e53c0394300e4fc0393b00e4dc0393300e4bc0392b01e13c078430160fc0583b0160dc0583301a0bc0682b01a09c0682300e07c0381b00e05c03813016d3805b420c4578861520165380594201a4f80693200e4a8039265ec179580520161280584600e0b80382200e0780381d01717c05c5901714c05c5101ed4c05b4e016d2c05b43016d0803a5f00e97403a5500e93c05a4e00e92c03a4700e90c03a4200e8fc07a3e00e8cc03a3200e57dec15e00e5740394f0165380394b00e51c0394300e5080393f01a4f80393d7ac4f00393500e4cc0393262417d5705301613c0584b01611c0584301e0fc0783300e0bc0382d00e0ac038271100940382300e07c0381d00e06c0481900e05dea01500e04c03811016d7805b5d016d39e834d01693805a4201a8e406a3100e5640395179c4d8059351a00f4048397980d40483101ad01e424c0169100392878c491e124c01692005a4401a90003c5c 15 32767 6 63 11 2047 22 4194303
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7274e027894f009524fac1cca34d36902d0099e0b34255c4ab0126c24c03db05b80a8393c527804f007a90f401c0a293c22c0305058206140228001 0x7c5201e97a1f23c01657c0595b01655c0595300e4a40592501e17c0785b01e15c078530120a40882501607c0581b01605c0581301ad6805b4201e97807a520168c40595a01e5580594e0165080393101a4b80592d8740b404829274094048210160749c01501ad6806b4201e97807a5201a8c61b12d00e4a49d12500e4840785a01e1580884e0221080483101a0b80682d0220689b01601f17807c5b01f14c07c5201ad6806b5201a97c07a5e01a96c06a5701a94c06a5201e57c0595b01e55c0595301653c0594301a4f40593101a4bc0692d0164ac0392901a49e1c12501648c0392101e17c0785b01e15c0785302213c0884301a0f40683101a0bc0682d01a0ac0482901a09e1a02501a08c0482101607c0881b26805c0581301ed3807a4f01a90c07a3501653c059430164bc0592b01649c0592301e13c0784301a0bc0782b01e09c0682301607c0581b01605c0581301e97407a5501a8c4059590165440594d0165040593d00e4e40593500e4c4078590221440884d0221040883d0120e4088350120c405b5c01654005930022d70088500220c007a4f01e93407a4501a90c07a3701a8cc0794f016524059430165061613f0164ee151370164cc0692f0164ac0792701648c0784f01e124078430221061403f0220ee130370220cc0682f01e0ac0782701a08c0581f02206c9801701604c05c5e01f14807b5e01ed4806a5a01e95803a3e00e8f40595a01e5580594e0165080693e0164f40692e00e4a40592200e4861103d0120e4950350120c40581d25005407c5e01f14807b5e01ed4806a5a01e95804a3e0128f60f13d00e4e49513500e4c40785a01e1580884e0221080683e01a0f40682e0120a4068220120840881a24c05a1834e01ed2e17343848d0807a4f01a92c07a4701a90e0414f01652c0794701650c0593f0164cc0692f0164ae1012701648d8b04f01e12c0784702210c0883f0220cc0682f0220ae0e02701a08c0581f02206c9201701604c03d6c82916003b58016d4007a4000e4e20713400f5b005c5c7a1141df14c00e4c005c5e82914803b5e00ed4805b4e7a0d3405a4e01690806a3901a8c40395900e5440594d0165154703d0120e6090350120c403d6c7a116005c54016db20713400f17803c5d016d2405b410168f80395900e5440593e0164c88f04d012125fe0450121040581d14c05403c5e00f17405b5e01ed4805b49016d0407a5d01e95407a4d01a92407a4501a9040395900e5440593e0164c80692e0164888d04d012125fd0450121040581d1480545746c013171801448081608a0547ec1120215c0125404c1242241500382c01317003958228131fa04012c05003938 15 32767 6 63 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d0b1a020ca35ef6b80d701946b2806500bf2d7e02fc05a16a05140027824f009c091c7238045868a04f679ec03c067704d078fe91c8c2c343298019 0x4b4c84c940088605380f008830012d6408b5102293808a4201a8e406a318f44f4039392b44d4039316381780485902214804851022138088425380f80883d022068ab01601e94e2124e01e92407a4385c90807a4184890007a3b01a8e407a3301a8c60c15f016564059530165440594f01650e4313f7944f40593b00e4e6421379004d40593300e4c40792f01648d9305f022164088530221440884f02210e3f03f5340f40883b0120e63e0378f00d4088330120c40782f01e08c0581f02206caa01701604c06a4201a90006a327904f4039398e84d40393101a4b54c03d0120e6390350120c40682d01ad09e424e8dc909e314e6f450a3602d0120a4a8025012084d801d29c05406b4253093a342428cc4b4039292a04940392152c1391c042318068a601601ad0a3824e78853ddb14b73051dbb14301a4f4039298d44954a04f4e812d2b04746810c0683d0120a63202535807cc401b29405c240138c00f0048308b84f00393001f17807c5201ad3806b4d01a90806a407844f4039398bc4d4039315240f4048398b40d40483101a490048288ac0900692401ad09e124e8a89080795e01e549da14a7205180692e01a4b62902d0120a4a2025012084c301908c0440392889c4900682401a09006b4252493a262428944b4039292884940392101e178078524e41292704601a0b80682d3500782201201f17c07c5301ad0806a4f8b093806a4b01a91c06a4301a9080795f01e54de014f76052dc71476e450c0692f01a4b40692b00e4a4069278a04940692300e4840785f01e14d4804f4dc12d2604746010c0682f01a0b40682b0120a40682789009406823012084d301f30406ca101708004c0595100e4a4059250221440482902209407b4c016564059510164b40392901649403921022164088510220b40482902209404821888d2e2134387c8fa0514f01652df114701650c0593f0164cd8c04f02212d6904702210c0883f0220cc0581f02206ca001701604c07b4201a93c06a4b01a91c06a4301653c0594b01651c059430164bc0592b01649c0592301e13c0784b01e11c0784301a0bc0682b01a09c0682301607c0581b01605c05813 15 32767 6 63 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x614ab2d3ce9e0464a300f5263babb13d08e83f41ba09643e61a28d001a8006 0x1a93c06a4301653c059430164bc0592b01649c0592301e13c0784301a0bc0682b01a09c0682301607c0581b01605c0581393d17807a5301a9265124801e8c61823001657c0595300e524059450164bc0592302217c088530121240884501e0bc0782301607c0581b01605c0581301e90407a4001a8e406a310165440593d00e4e40593500e4c4088510220f4048390220d40483100ed4405b4e016d0805a4e01690806a3901a8c4039510165380594201e4b8059229380f4048392c80d404831016074b1015012d4408b4e022d0808a4e01e90806a3901a8c64c13d00e4e4b213500e4c4048510221380884201e0b807822022068b001693cd3a2224e01e90c07a4201a8e40595101653c0594300e4e64d13501e4bc059230221440884f02210c0483992c0d40782f01e08c0581f02206caf01701604c0592f0164ac0592701648c0682f01a0ac0682701a08c0581f01606c0581701604c0594b01650c0584f01612c0584701610c0781f01e04c0392f00e48c0782f01e08c0381f00e06c0381700e04c0794b01e50c0584f01612c0584701610c0581f01604c0592f01648c0482f01208c0481f01206c0481701204c06a519249400595d9205700395191c5400592f01648c0885d918170048519141400782f01e08c0581f01606c0581701604c05b6c828d7003b4c8589400594879c51003b4c8549400596079c4f00593000ed6405b5101693805a4201a8e406a3181c57803959016548039510165380594279c4f80593d9040f4048392b40d404831016074ac015022db19135c012d32142500221214e044 13 8191 5 31 11 2047 22 4194303
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_18 (Nat.sub p 576)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x25149000b4f92da749c0f64b26b2613d92c1a802d2e454a12295c914a848a172450a000b478f09fc784de4107b1e1358f01fc780de3d27b1e035005a1c724d63906b1924e8d92146c0b63224b19a428cc96c64094014971803c8b49ac5c4f22d06b1224e8ac1245290a2905b1212589c9244a90a2525b1202500521c42d2e2168600a3e87d1e0028ee1d05b0d12586c96c34094014670734e839a1c264fe1326f0983f84c1bc1cd0a1107b0712783c9ec1c09c01464fcb537e5a5c1314a0906afcb4981c9a3f2d0df947cfca327e427c04571f9096fc8477f5a0bfa8f9fd464fc8457ec263f4551f90860094f7d40c3ea055f50280094b7cc1abdcd45ee47cf7b597bd1f3dc1740128ef515e7a89e3d405401286f334d7989b3cc0d5de6a4f1a4c78c923bc96de1498ef25377da53bc5780127eee134759adbb28d1d9268eb353758af3ac4f001276dfc586fe293a08edd1248e82336fe2839b581cd4b8dfa5b722b0390971c98a0e41246fd29b7e901c4296e21436fc2638092dc1248e02436fc200024ddbc468de134671adb744d19c6a6dc1466712f36c1159c2bcd9a4b6cd21b38061b04bcd81526700ab5c4919d496cea43674a733a13da94b8ce84b699a834c9419d08ed025c689a0344901a02a8d003c67421b3a0bd9d046ce01400499b340d59749ccc24265c128024bd9502a009235c5a9ae2d2d908a4c81355c5a4b1c0d171686b8a3e5c5192e257d712a6c40445c4a7b0c97171296b89475fda8afe8f97f464bf94e5fca12e25157d2b8bda545ec0a2e250d786b0bc1545c49fae4951722b8b91545cca22e4051712660084f5b4162da0996d0480084b5ac9aab8d455c47cb3b4959d1f2b8575646c0b216c5709fabb1815d4d8ae96c578ae2bc1015d028ae13300423ab4551524beac12454929aa417952078a995e54ca92a409801086a734d5389aa9c0d93d6a4a5a4c52c1227a96d494989ea53519ac28c1513d2bea1b6050c3627a55d40498a00244f497a7cd293d0bc0083f4ec1a26ad6d382689c0344d5a9a6a179350780083b47a2c23d1492f476980244bd19a3d1412cac09625c4792da4f581274b89445049c1223c94d1e4809194b48ca1a3c5311f4969002447d21a3c5000106e8d93446c1a1d2d6d1906874b53458aa22c150e94be89460448b62241b0e94ae8793443c1a1d28fd0d08c7495e42ca29d217908496842433a416200979004a48015e40ca02005590027c8005e3a4131fc090ea496752433ec221d453cea2967b3503d9281ec170ea28e79b403cd201e2950f1278751433bc121d44bcea246758493ac209d4138e90480083339c9a9b8938dc29e7193438c0a1b850cdd69c6eb42374a71bc050dd2846e125004179b4098010466ba3435c9a190d6cd42686a034321a99a4518c84bc6415e3392a19c5b0c80be65a6c32cae19015cc94686403f0040f98a4d0c50685ab5b3091a1840d0b56a6601542d52f97c5b0b54ae5e1342d51f974118b52bc5b95d2dcaa96a178b504c0081b2c124160910b02885804409e2d956920ab488559442ac2204f14ca6470532342989a14c0d0276b65123828d201448d0276a613b4e26d1c13c9409b4684d93426c1a04ed0c9949049c5224d1d12cd409346c4993624c1b04ed08274be44b492251f11cd208946444946224a29121188908a13a5e219b610c4f0274b641c6020db004e95c7f8a03fb501fcae0fad907d29813a531b22c8f291079088364511b1ac8d8d44752683634e1ca280e44d06c6843615d1b0a70d84f46d6803613509d2904e93c686bc3435209d270cd140274862dc5216da08c28d86106c2db4017d180b65785d6802d95216ca684e9082747e13a33155300ac540550a81395f12d1f0968c84b2b22595112c9f09c8c04b2642584a12c2304e578484a02406c09cab88a5784525c1395210c1a04e4fc3f4c0201400fcaa04e17c3347c19a320ccac8665443327c1c2300cc99066178330a41984a0cc2304e1782f4d817a500bcb604e15c2a2bc151520a82f0540b8270a41413409c1f80205c250680135b0851a0424d0210680135307c1201292c1b2500e13006c9201290c190880494f024a5828d40144a00a05c024a3822d001148007a5403c9e01250c0d0480492f024918141380903c0112401024808104040720203100c0a004178010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 594 bds_26 (dagTraceF m_26 s_26 8 f_26) (cur_26 0) s_26 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 594 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := nj_26_18
theorem lb_26 : LowerBin m_26 s_26 g_26 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f
def s_27 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_27 : Nat := 0x107050f050f050f
def ep_27 : Nat := 0x408000000000408000000000006000a000a000a000000000000000001020000000000000104050005000500
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_15
  · exact lb_20
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f0
def s_28 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_28 : Nat := 0x1010103010105070
def ep_28 : Nat := 0x404000000020000040600000002000000020000000000000000010101030101000201010100010105040
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f0 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_19
  · exact lb_4
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff
def s_29 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_29 : Nat := 0x17003f001f007f
def ep_29 : Nat := 0x80040000000280000006000000000000000000006000c000e000800120030001000200014000000100040
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_22, s_22, 5, g_22), (m_16, s_16, 5, g_16), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_9
  · exact lb_13
  · exact lb_22
  · exact lb_16
  · exact lb_21
  · exact lb_4
  · exact lb_3
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e64060244e4404403e33c11d002d001 0xa15d4959315549517145685e585d585c385958557852385138505845495038504c5e825d325572454949492a2126585d385958553851384938193811435c585c38503820535a33564a3e495a21564929683e583d583c38395835883238313830481d58159247494b6147492b1127384b5847382b5827481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_29 : Nat → Nat × Nat := unpackForestF 0x295d191de5d79145472d6935c2d58956149c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 11 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 11 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff00
def s_30 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_30 : Nat := 0x1100150015005500
def ep_30 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff00 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_0
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff0000ffff0000
def s_31 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_31 : Nat := 0x11170000151f0000
def ep_31 : Nat := 0x4080000000000000000000000060000000a000000060000040e000011120000101000001114000015100000
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff0000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_15
  · exact lb_16
  · exact lb_23
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_31 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 1 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 1 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff
def s_32 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_32 : Nat := 0x151f557f
def ep_32 : Nat := 0x406000000000000a002a00000000040e000800000000101000200000000015105540
theorem epk_32 : ep_32 = edgePack 0xffffffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_4
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x88220882117c9f07c1f07c1b46c1b0685a0681a0645725c1705c1704d1304c12144510404e207401 0xe024e85cd850ca34c138b838b03499487a34835c7350604c58445034482c20301824183421441034fb4ff34bd347ab43a14a904f884b68474043383f303b28370833001f 10 1023 4 15 10 1023 16 65535
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x8148 2 3 1 1 9 511 16 65535
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x8148074f074b6c5c70246c5007475a345938583858340743054a4d48044f044b3b5c3e343b500447244c24442434242c0443043f043b043709440c3408340433001f 6 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 33 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 33 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := nj_32_1
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x1117153f00000000
def ep_33 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_23
  · exact lb_3
  · exact lb_2
  · exact lb_5
  · exact lb_6
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c04b14a04a04a044344028e033001 0x6a596a51395d595939555951d05d4859305548516b4a6a4a6a46392d592939255921782d4829782548215a5a3a563a45595a59563945693e6932881d4819881548116b4a5a5a3a563a3d595a5956694a6946393d483138294821781d4819781548114c5e835d33557a597a51395d59593955595139454849483a2036782e4822381a38165250395c4150645a34564b4e6a496a41394d894939458941485a20564839881e4812c347b24b6a3b594b3947a13b3937392f9123484b7047483b1037782f4823881f381b38174813001f 12 4095 5 31 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 14 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 14 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x1117153f151f557f
def ep_34 : Nat := 0x408404000000428000040600006002a000a002a0006040c040e000811121030101000201114150015105540
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 9, g_26), (m_29, s_29, 8, g_29), (m_33, s_33, 8, g_33), (m_31, s_31, 7, g_31), (m_25, s_25, 6, g_25), (m_32, s_32, 7, g_32), (m_27, s_27, 6, g_27), (m_24, s_24, 6, g_24), (m_30, s_30, 6, g_30), (m_28, s_28, 6, g_28), (m_19, s_19, 5, g_19), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20), (m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17), (m_6, s_6, 4, g_6), (m_5, s_5, 4, g_5), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_22, s_22, 5, g_22), (m_12, s_12, 5, g_12), (m_21, s_21, 5, g_21), (m_1, s_1, 4, g_1), (m_8, s_8, 5, g_8), (m_2, s_2, 4, g_2)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_29
  · exact lb_33
  · exact lb_31
  · exact lb_25
  · exact lb_32
  · exact lb_27
  · exact lb_24
  · exact lb_30
  · exact lb_28
  · exact lb_19
  · exact lb_9
  · exact lb_10
  · exact lb_15
  · exact lb_20
  · exact lb_13
  · exact lb_17
  · exact lb_6
  · exact lb_5
  · exact lb_14
  · exact lb_16
  · exact lb_23
  · exact lb_4
  · exact lb_3
  · exact lb_22
  · exact lb_12
  · exact lb_21
  · exact lb_1
  · exact lb_8
  · exact lb_2
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd909cfe5c6e4bd66b464aaa7a0a898df8e2b83aa7aa470e76b5661a7582657c15781578057805606560054c54b663f7037602d6823e61b2311a606ac00590001 0x10b6a00e9a809a4e01a92806a460269080394a05a5180392d0431e80ab5e036d680db5602ad4810b4d00e96816a5600e8f403a3900e8d403a310125f80397a01e5d80397203e5780395a05a558039520124f80393d0124f00393a00e4e4039380424d8039350784d00393200e4c403930016178058360160d00382600e05806c6f0371ac06c6703718c06b6f02adac06b6702ad8c03b4f00ed3803b4d05a9ac16a6303693806a4b03690c0da4201a8ec0aa3300e5bc0396b00e59c0396300e53c0d94e00e5340393f0264f80393b00e4cc0393200e4bc039230161380583e00e05803d6f00f5b803d6d012dbc04b6b012d9c04b63012d7c04b5d012d6c09b59012d5c06b55012d4c04b510129ac04a6301296c08a5901294c04a5102e8ec0aa3300e5ac0396900e59c0396300e5840395700e5540393f00e4ec0393700e4cc0392f00e48c0583e00e05803d6f00f5b803d6d01edbc06b6d01edac07b6901ed9c06b6501ed8c09b6101ed7c07b5b01ed5c07b5301e9ac07a6901e98c08a6101e96c07a530328ec0aa3300e5bc0396d00e57c0395b00e5640395300e5440393f00e4ec0393700e4cc0392f00e48c09c6f0271ac09c6702718c09b6f012db809b6b01eda809b6701ed9809b63012d8803b4f00ed3803b4d03e9ac0fa6302692c09a430268ec08a390268cc08a3100e5bc0396b00e59c0396300e52c0394a00e524039470265180394300e504039370264d80393500e4bc0392301b1bc04c6e01b1ac07c6a01b19c06c6601b18c04c6201adbc06b6b01ad9c06b6300ed3c03b4e00ed3416a6b05a98c06a4b01a92406a4302290406a3b01a8cc0396f00e5ac0396700e58c0394f00e5340393f00e4ec0393900e4cc0393100e4bc039230161380584c0160f8038160331bc0ac6b03319c0ac63022da808a6f0129b808a6b01e9a808a6701e99808a6301298808a4f02693808a4b01a92808a4701a91808a4302290803a3d00e5bc0396b00e59c0396300e53c0394b00e51c0394300e4c40dc6f02b1ac0dc6702b18c1f36b074d8c0db4b02ad0c03a6f00e9ac03a6700e98c03a4f00e92c03a4a00e91c1c24600e90c03a3f00e8cc0396f06c5b80396b00e5a8039670685980396300e5880394f0645380394b00e528039470605180394300e5080393f05c4f80393300e4c80584e00e098038160431c80ac5202ad780db5a036d580ab52042d3404a7e01e9e805a760129c805a5e04696805a5603e94805a4d01693005a3e0168f405a3c02e8e805a3902e8e005a360168d405a3401e8c805a3101e8c01195a05a5581194d0464f4039390464d4039310161f8058560160d80583400e0b80381e0431e80ab5e036d680db5602ad4810b4d0129f807a7a0169d804a7201697811a5a0169580fa520128f805a3d0128f010a3a0168e411a380168d805a350168d004a320168c404a30046568169560424f4039390464d4039310121f80585600e0b80381e01f1bc07c6b01f19c07c6301edac07b63032d2c0ab4301e9bc11a6d01e99c07a6500e98c0aa4f00e92c11a4700e90c0ca3f00e8cc059670165980596501e53c0994e01e52c0694a01e51c0694601e50c0794201e4fc0893e01e4cc0793200e4bc0392e0161b80581600e05004b5f012d6c04b57012d4c04a5f01296c04a530228fc08a3b0228dc08a3301257c0395b01255c0a93f00e4ec1193700e4cc0892f00e4ac0892700e48c04c6f0131ac04c6701318c04b6b012d8c0bb4b02ad0c04a6f0129b403a6b01299c11a6502a93c03a4b04691c03a4302e8fc03a330125bc0496e0125b40494f0265380494b0125280494701a518049430125080493f0224f80493d0484f0049350124cc0493200e4bc0392e01b1bc06c6b01b19c06c63046dac11b6301ad2c06b4901ad0c0ab410369bc03a6b03699c03a6301a93c0aa4d01a91c06a4500e90c0da3f00e8cc0696f0125b80696b01a5a80696701e59806963012588059470165180594501a4fc0893e01a4cc0693200e4bc0392e01617005844036db005b600349800c16c00e5800586c026d200a24800e5201d9440161100f45f03916c0b45702514c09b5f026d6c09b57026d4c05b4b03e96c0fa5303e92c0fa430268ec0fa390268cc09a3104657c0395b04655c0395304653c0394b04651c039430264fc0993d00e4ec0993a0264dc099360464d40f92f00e48c0585e0161180583600e07809c6f0271ac09c6702718c0fb6b03ed8c09b4b03ed2409b43026d0411a6f00e9ac11a6700e98c09a4f02693403a4b02692809a4702691811a4503e8fc03a330265bc0496e0265ac0796a02659c0796602658c049620265540815401653c0594e0165340993f0224f8099330224c80392f00e4b80992d0161b80584600e0b80581600e0500cc6f02b1ac0cc6702b18c08b420329bc03a6b03299c03a6302a93c03a4b04691c03a430228f40896f0125b80896b01e5a80896701e598089630125880894f0265380894b01a5280894701a518089430225080593d0161b803e7e00f9f40dc6d02b1a40dc6502b18411b69042d8407a7a0169e411a780169d804a720169c404a7001699805a6501699005a4e03692805a4604690805a3e0328c80397a00e5e41097600e5c41096600e5940394a04a5181193e00e4c80487e016198058640161180382e00e07803e7e00f9f40dc7d02b1e40dc7502b1c411b79046dc404a7e0169f404a7c0129b807a6a0169a407a6801298805a6104698005a4e03692805a4604690805a3e0328c81097e00e5f41096e00e5a40396200e5840394a04a5180587e0161f00586e0161180382e00e07806c6f02b1ac06c6702b18c11b6b046d8c06b4b02ad0c05a6f0169ac05a6701698c05a4f01693805a4701690c09a420168fc05a3300e5bc0396b00e59c0396300e51c0a94600e5140393f00e4cc0392f0164b80392d0161b80584600e0b80381e01b1bc0ec6b01b19c0ec6301adbc0ab6b01ad9c0ab6300ed3c03b4e00ed3416a6b05a98c0ea4e01a92c0ea4303a90806a3b02a8cc0596f0165ac0596701658c0594f0165380593f0164f80593b0164e4059330264c8059310164bc059230161b80584e0160d80381e04b1bc0ac6b04b19c0ac63054dac1436304ad2c0ab430169bc05a6e0169ac1326a01699c05a6601698c1126201693c05a4e01692c1024a01691c05a4601690c072420168fc05a3e0168cc062320145bc0396b01059c0396302a53c0394b00c52812947008518039430464fc039330161b80584600e0b80381e918d7e3c35b8ccd5e2035386896df22537a48edd123370c57dba15b6ac55d9d1536244fd6e13b34c4dca91332184bc7c12319417c5d0571280fc290370800bc1601f00405c0003f 16 65535 6 63 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x99d18fa98ec38b8d8b8089887eeb7cc87cc07c817b067b00774f6d686c056c006a866a806a4167ca5de853a948eb406237e22fa127df26851c2a136309e60027 0x76dc16da82db303b620969c228e445188d96a212cc1e4f41c9c85935072625e4b86c910584e0b02c0f9f81f3e84c7e0f8f4171d8263904c6e0b8da131b0863505c697c8d0171982e3285c64098c417184263006b6d136d21ad944db097a69214c21692465208d97a072f2425d81cb8909661b2ca365341ca485945072825e4b86c910584e0b07c160582dbe0493c0726012db81db503b66096c41ed38451c88a310927a0e4e4249a839310b09c1605845a83a25c0b4b01695045283315c072a0160901f3f03e7d0b8fc171f42e3e07c7a0b8f21f1e02e3b05c750b8e8f11c82e38bb470098dc1f1a82e3304c620d6fa26de435ba89b715c4f2e49c42d248ca41212fc365f484b7039691b2c40e5842ca70d94d642980e5242ca285942072820e5002c270583e0b02c22d005d2607a48174881e901689e2c12c07240124e1b12604a481b488129001c943512407adc0f5b435b686b65094dc169b4253605a65094c4129786d2e8da55094a4b05a598b086c6f158d61b19c56318db6f096dc36dac3db50db670f6cc36d8c25b103b4f0769cdc9ada13186a4b15486368ec451c8da3311462365bc1cb58d96a1b2cec85981cb18394b0d2941a51c34a3039430b26e164d82c9a8d92f5625c0e48c6c9111b5c116a00e8d168ae039505e4b8169602d2a07a50582b80e5402c9a04b6e096c4b49a86d1d2c16a232cc1a52834a30593a0725a175f866bd05d7617ae4c0de8853f2e27a234ec429c82d2f11a5d234b8169682d2c85a580b4ac169542d2a05a52114a2229404d2706a4a0d48c269081d1e9797e1b2e4165786caeab15c072b2165542ca903951072a00e4c42c2f0584e0b02c171bc2e3705c6b908d41719c2e3305c638c8c41adbc55b586b67156c7149ae013185a4b0b4921690df92086a3b15466f45bc6cb5b81671b2c61653d88a68594b072921651c2ca285943072822a4fc349d8693715266a84bc6c918584e0b07c160585e3787c6b0f8ce2b18c2db784b6e0b6da16d9c2db285b63096c416d3cbda705b4b0b68e16d0c2da108a4f0f4962291c3d2185a3f0947a2e5bc3cb587967172c62a53c8ca5a314715286164fc2c9e8593b0b26e5e4d42c998792f112562249c3c918586e0b04c135bc26b704d6d096de12dac25b384b63096be12d7425ad89b59096ae1ad5425a984b51094d4125bc24b68496b092ce3259424b18495f092ba1256c1cac84957192aa1254c1ca88a93f23276464dc549985d6f0badc175b43db786b6d0f6d61eda43db386b650f6c626d843daf87b5b0f6ae1ed4c3cb79196d0f2d60e5a43cb3879650f2c60e5843caf9195d0f2b61e55c3caa879531527e464ec8c9b8a9330b0bc271bc4e3589c67138c626dbc25b709b6b0f6d426d9c3db309b63096c416d3c2da705b4d2f4d4465bc64b58c967232c62653c4ca58994713286264fc4c9e8993b07272264dc8c9a8993307262161b8363784c6e0d8d61f1a8363386c660d8c61318835b786b6b0d6ce1ad8c2da785b4e0b69a365bc64b58c9671b2c61a53c54a68694b072921a51c34a286943072821a4fc349d869370d26646d702da80ba5c0f4a0161705ebf0cd7a19aec2f5c81e2f03c5d466f43ad4845a811a7e0b4f4469d82d390ea5e0b4ba469702d2d05a590b4b01a9582d2a86a540b4a4169442d2809a4e0b4941a9182d210a95e152ba2a5381ca48a94207282164b41c949192507242161f82c2f0585c258de2b1ac66338ac63236de12db865b587b6a196ce1ed988db184b621569e26d388da586b4a2368e1ad1855a189b422f4d4465bc1cb58c96a192ce325981cb18a94f072964651c1ca18593f0b27c164f42c3717c6f158d63319c5631a836a0b4de9c9b82d3585a6a0b4ce989982d3185a620b49e949382d2585a4a0b48e909182d2185a422f2de325ac64b3919631529e4652d10a38a9430b25e164b42c95839290b24e844942c91839210b0dc431c856290ab5e1b6b436d5855a910b4d074b45a9581d2683a3d074720e8d41d188497e072f41e5d81cb90f95e072b45a5581ca90394d112981e4f81c9e8793c072740e4e41c9c0b9360726a2e4d01c990393107260161781c1303816 16 65535 6 63 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb22ba828a29698e78f27852883477ae2731f682c67045caa5ac75ac05a8158c74ea94d844c4542a7382a34102b24278e1e2614e5148112c7128110c708230020 0x171f8363e86c7c0b8f4171e42e3c05c760b8ea171d02e390ec71218e0131b83e3507c66098c41adf42dbc85b75136e20ed381da685a792d4e23a93865248ea42194823290094be839790b2ea0e5c454a70a94d1527c0e4e45499039310b0fc161b82c270584c0b6df90db42db585b690b6ce16d942db1e2361216be1ed6c3dab8ab530b4d6169a42d31e12610f4b63294c651d8aa330b2df805b42cb5839690b2ce165942cb183961212be1e56c3cab909531527f7c4eef09b8a9331925e3248c2c370585e096b612d5c25a984a5f094b61294c451f88a3b1146e228cc24af8495b092ae1254c4c9f8e93b1d26e264cc44978892b1124e2248c26b784d6e09ada12dac4db484b67096c612d8425ab86b55094d61298c252d84a5a114b370960252b04a53094a22e8ec4d198496f092d61259c24b18495f092ba1256c1cac84957252aa1254c1ca88993f1d2763a4dc4c998b92f17246175bc2eb705d6d0f6de12db43daf87b5b0f6b21ed4c4da887a6b0f4d21e98c453087a5b0f4a6328ec4d198796f252da1e5ac1cb4879670f2ca1e58c1cb08795f0f2b61e55c3ca98993f1d2763a4dc4c998c92f19246161b82c360585e098fc171e83e3b04c72216e426d482da105b40134bc1a968352b09a520b49c169342d2605a4a0f4921e9202d230ba4517488169082d2085a402147a165341ca4d214507283344f66096839292f24a0e4842c3f058560b08c160982c120581e0b4983a920752205a4007291405102c1604c7e0b8f41f1d8263910b7a134bc1a968352b09a520b49c169342d2605a4a09492129202d2310a451d48816908252084a402147a165341ca4cf14507282424b41c94d812507242121f82c2b058460b03c331bc4e358cc67138c622d08453784a6e114d61e9a8453387a66114c6129882d1e8c96f192d63259c64b18994f1d2963a51c4ca18892f1125a224ac1c94889271f24a2248c1c908586e07cfc0f9f4363689c690d8ca2718425bf05b7a0f6ec12dc825b705b6d096d816da82db485b68216cc16d9475b204b620b6c212d80bd3490a6119472168c484bd03979212ec0e5c484b3129650b27a0e4e4949a839312f25c4a488243f058660b0c8161182c1b0381e0b49822920752205a4007cfc0f9f4363e89c790d8ea271c495bf05b7d1d6f816de82dbc85b780f6ec16dd43dba05b720b6e216dc025b705b6a0f6cc12d8a613cd427119472168c484bf1097d212dc0e5a484b1039610b27a0e4e4949a839310b0fc161f02c37058460b06c0e07845a80ba5c0f4b02e9503d280585c0b04812502892e04a581d4a8129401c94501240b0b83b1bc26370ec6b0f8d43b19c3e330ec63098c436dbc4db58db67136c60ed3c1da6d226b9e4c63a92c45248ea4311482368ec4d199296f072d64a59c1cb18594f0b29c165344c9f8993e072760e4cc4c991192f07246161b82c270584c0b06c0e0782da605b4007468160d02d2607a481d488169002c120bc7e0b8f4331d82e394d37a214fd309e88d3b10a72134bc1a968352b09a520b49c169342d2605a4a11492229202d2311a451d488169082d2085a400747a5e5f88cb90594d07292465141ca0839310b0fc161582c23058260b0480e078763789c6b1d8ce2718c2db7db36e0b6d616da82db3da3660b6c616d8ac935d72631d4962690c2d1dd62390b466168c6a8b79296ba62ce4a58c4ca78e94b1d28e2650c2c9f8593d0b2760e4e42c9bce1350b2660e4c65897929230b0dc161182c1b0581e076dc16da82db303b620969c1ad2835a304b4211472228c43cb5079660f27c1e4f464970c9220d8de1b1b4363386c650f8c616d9c2db305b650f69e12d383d3587a630d4962a90c3d1d88a390f4661e8c43cb78796b0f2ce1e58c54a78694b0d28e2a50c3c9f8793d0f2760e4e43c9bc91350f2660e4c464978c923096dc0eda81db304b620f69c1ad2835a307b4211472228c424b7049620927c124f4263784c6d098d61319c363284b6f096dc12db425a787b4e094d61298c35258aa4309476228e4251984a31092de125ac24b3849631529e1a52c34a38a9430927e124f4249d839390926f1c4d42499839311725e2e48c2c270581609afc1f5e82ebb04d72216e416d4845a80ab420b4bc2e9745d2e05a5a0b4b2169602d2b05a550b4a8169483d2887a501349c1a928352309a422147adc5741cac85955072a2c04f57096839292f24a0e4842c2f0584e0b02c160f02db304b4e214d4d84f41c9cc41350726216091b12e05a580b4a908941a8ae039500b048135f83ebd05d7609ae442de82d2f10a5d864b816968252c84a580b4ac169542d2a05a52094a2129404d2706a4a0d48c26908851eb415d072b2165541ca89092d07253044941c908585e0b09c160982c12058160d8de2b1ac36338ac63116d41ad28453784a6e114d61e9a8453387a66114c6129882d1e8c96f192d63259c64b18a94f0d2961a51c54a1889311125e224b44495839291124e5a494449183921 16 65535 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd759cda7c2ebbf4eb721b253a9649f68976093ce8ba18b808988816180c28081772673cd68ec64135fd1542f49e9474a3da732eb296624d21b27135f09a70026 0x6b5f06b5b06b5706b5308a5f08a5b08a5708a5303a3b0395f0395b03957039530393f0393b039330392f0a85f0a8570683f068370882f088270381f0381706c6f04c6e06c6b07c6a06c6706c6606c6304c6206b6f06b6b06b6706b6303b4f03b4e03b4d06a427e24006a320396f0396b03967039630394f0394d0393f0393b0393903933039310e86f0c8670684f0584d06847058450683f068370381f038170dc6f0cc6b0cc67844638334203a6f8226e03a6b03a6703a6303a6203a4f03a4b03a4703a4303a3d0396f8116e0396b0396a039678016603963039620394f7f14e0394b0394a039477d14603943039420393d6606f0c8671284f0d8470382f038270381f0381d038170581504c6e04c6204b4e08a3908a311293d039391293503931048660584e0583e0582e0581607e7e04e7d07d7e04d7d7b57c04b7e04b7d04b6e07b6904b6204b6104b5d09b5904b5107a790ba710ba5904a511297d0397907975039710495d0395912955039510587e0587c04866048560583e0582e0581604b6e06b6a06b6604b6204b4e03b4a03b4604b4208a3908a311296a731660994e099420993e0993d0f92e0f9220583e04c6f04c6e09c6704c6304c6209b6706b6604b4f04b4e04b4d0ba6b04a6309a4b09a4309a3b08a3909a3308a310496f1296b72167049630994f0994b09947099430993f0993d0993b03939099377913509933039310f92f0f92306d6f07d6d04b6f04b6e04b6d04b5f04b5e06b5b04b5304b5206a6b06a6906a6308a610ba5b04a5306a3b06a330696f0a96d0696b03969069670696506963039610495f0d95b0d957049530693f0693b06937069330d92f0d9230586e0586c0583e0581604c6f0ac6b0bc6704c6304b6208b4208a4f09a4e08a4b06a4a08a4706a4608a4308a4204a3d0496f0b96b0b967049630a94f1194b169470a9430893d0892f0892d0892b03929089270b925089230392106b6d09b6906b6509b6108a6908a610396d0495e0395205866048560583e0582e0381604c6d12c690dc6504c610bb6904b6104a7e03a7d03a7503a7203a6d03a6503a6104976039750496603965751640a94e0394a0e946039420b93e039320392e0392d04876048660584e0583e0382603816058140ec7c09c700eb7c07b7806b7409b70039387313403e7e03e7d07d7e04d7d11d7c0eb7d07b7907b750ab7104b5d723590db5504b5107a790ba710ba5904a510497e0497d0496e0396904962039610495d0395903951058760587404866048560583e0582e0581608b700b92408b7803d6f03d6d12b6f06b6d0ab6b09b6912b6706b650ab6309b6104b5f0ab5b12b5704b537026b08a696f26308a610ba5b04a5312a3b0aa330496f0496e0496d0495f0495e0395b03953049520a93f0a93e0393b12937039330a9321192f0392303d6d05b6d04b6906b6504b6108a6908a610396d0396903965039610a93e0393205c6d09c6906c6505c6111b6905b6103a6d03a6903a6503a610aa4e03a4d03a4503a420497e0397a07976039720496e0396d0496c0396a039690396805966039656d1640396203961039600a946039450c93e039320392e0392d05876058660584e0583e0382605824038160581406b6604b4e03b4a03b4604b4208a3908a310a94e0a9420993d039390593503931058660584e0583e0582e058160581405b5d09b5906b5505b5105a5d08a590ca5505a510595d03959129550395105866058560583e0582e0581604c7e07c7a07c7604c7204c6e05c6d04c6c05c6a0ec696b46805c6606c6506c6404c6205c6104c6005b6d09b6906b6505b6103b4e03b4d16a6905a610ea4e0ca490ea420ca416a2400596d0396912965039610a94e0a94d0a93e039390a9320393105876058660584e0584c0583e0582e058160581405c6d0fc690dc6505c610bb7a05b6a08b6804a7e07a7a07a7604a7204a6e05a6d04a6c05a6a08a6908a6805a660ca6511a6404a6205a6104a600aa4e0ca4a0ea460aa4203a3d0497e049720596d0396911965039610393105876058660584e0582e0582c0581603d6d06b6d09b6906b6509b610aa320396d0495e039520392d05c6d0fc690dc6505c610ab4204a7e03a7203a6d03a6903a6503a6103a3d0497e0397a07976039720496e0396d0496c0396a03969039680596603965671640396203961039600a94e0394a0e946039420393d05876058660584e03826038160581404b6f0ab6b7a36704b6304b5f05b5d05b5b7835905b577735504b5305b510ba6b04a6305a5b7625904a5305a5116a3b0aa330496f7416b71167049630495f0595d0595b03959059576e15504953039510a93f6c13b691370a9336812f6612305866058560583e0582e0581606d6f04d6e06b6b07b6a06b6706b6606b6305b5705b5605b5507a6b0ca6306a5b08a5906a5306a5106a3b06a3906a330aa310d96f0796b079670d9630695f0695d0695b03959069570a95506953039510693f0693b06937069330c92f0c92304b6e07b6a07b6604b6205b4e03b4a03b4605b4208a3908a311096e109620994e099420993e0993d0586e0583e09c6f07c6b07c6a07c6707c6609b6f04b6e05b4f05b4e05b4d07a6b0ca6309a4b0ca4909a4309a4109a3b08a3909a3308a311096f0796b07967109630994f0994b09947099430993f0993d0993b03939099376313509933039310c92f0c9230586e0bc6f07c6b07c670ac6307b6a08a4f09a4e08a4b06a4a08a4706a4608a4308a4205a3d0b96f0796b079670b9630a94f1194b169470a9430892f0892d0892b03929089271692508923039210586e03d6f03d6e10b6f07b6b07b670ab6310b5f06b5d0ab5b09b5910b5706b550ab5309b5107a6b0ca630ca5b08a590ca5308a510ca3b0aa330396b0796a0796707966039630595705956059550a93f0393b12937039330c92f0c92e039230c9220586e06c7d05c7905c7509c7105b7911b7103a7d03a7903a7503a710aa4e03a4d03a4503a420597e0397d1097c0397a03979039780597603975059740397203971039700496e0396a07966039620a946039450c93e039320392e0392d0587e0586e 16 65535 6 63 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0e6a6e89de499d09066856c7ca37422730471866fc76f0365e56407620861c15f4a5e055dc15dc05d425d4059504eab43eb3f91352a25fd1da11426092c0024 0x9c6f09c6b09c6709c6309b6f04b6e09b6b07b6a09b6707b6609b6304b6208b4f08b4e08b4d9f26a1196f0396b0c967039630994f0994d0394b09947119450393b03939039210a86f0a8670984f098470983f0583d09837058350381f0a81706c6f06c6b06c6706c6306a6f04a6e06a6b06a6a06a6707a6606a6304a6206a4706a4606a4506a3d7e23c0c96f0396b0c967039630694f0394b0394306927069260d9250c86f0c8670684f068470682f0582d0682a068270682605825058240381f0d81706c6f04c6e06c6b07c6a06c6706c6606c6304c6206b6f06b6b06b6706b6306b4f06b4e06b4d0d96f0396b0c9670396303943039410693f0d93d0693706935039330e86f0c8670684f0584d06847058450683f068370381f0d81708b6a04a6e07a6a07a6604a6203a4a03a3103a300396a0c96603942039310582d058250381d0a81509c6f09c6b09c6709c6308b6a08a6f04a6e08a6b07a6a08a6707a6608a6304a6208a4f09a4e08a4d08a3d0c96f0396b0c967039630394b09947039430393108927089269b1250a86f0a8670984f098470882f0582d08827058250381f0a81703e7e03e7d0bc6d0fc690dc650bc610bb7a0bb6a08b6804a7e0ba7d04a7c07a7a07a760ca7511a7407a6a08a6907a6811a4e0ca4a0da460ca4203a3d0397a039790b9760397203971039700b966039659314e0394a8d1460394203931039300586d058650582d058250381d1181503d6f03d6e03d6d04b6f0bb6b0bb6704b6304b5f0bb5b0bb5704b530ba6a0ba5a0496f0b96d0896b0796a0b967079660c9650895b0795a0c93f0893b0c937089330392d0486f0b8670485f0b8571783f178370881f0c81704c6f0bc6b0bc6704c630bb6a08a6b07a6a0ba6707a6604a630ca4f08a4b0ca4708a4303a3d0396f0b96e0396d0394f0394b03947039430393d039270c926039250486f0b8671184f0d8470882f0c8270381f0381709b5c07a480ba4403a3409a5c06a5409a4c06a4806a4407a4009a5c06a5409a4c04a4806a4404a400582404b7c0cb6408a380bc7e0cc7a0cc760bc7203c5e03c5d9637a0db4a08b4811a7e9527a11a769427209a5e0fa5d09a5c06a5a06a560da550da5406a4a08a4906a4803a3d9317e039720395a039590d956039510d94603945039310584d058450582d0582508b5011b4c0ba5c07a5003a34039408c05c08b5009a5c06a5806a5407a5009a4c06a448b05c0494008b5009a5c04a5806a5404a5009a4c06a448f1248a05c0582404c700cc680fb6808a408904c039240594c0e9448c26a1196e8b16a119668a1620594e0594a05946059420993e06936099320392d8906e03862038210bd7e0cd7a0cd760bd7203c5e03c5d9137a0db5208b5011a7e9027a11a768e27209a5208a5108a5009a4e11a4d11a4c06a460da4506a4409a4203a3d8d17e039720d95e0395d0d94e03949039420394103940039310d85e0585d8805c058550d8520582d058250381d11815a846f0cc6b0cc67a6463a536a0ca6fa426e08a6ba326a0ca67a226608a63a026211a4f9e24e08a4b9d24a11a479c24608a439a24203a3d9916f9816e0396b0c96703963971629214f0394b8714703943039316806f0c8674b04f2a0470882f0582d11827058250381f118170bc6d0cc6504b6e03b6a03b6603b6207b4e03b4a03b4603b4209a420496e039620393d0392d0583d058350bd7d0bd7a0bd760cd750bc7e0bc7d0cc5e0bc5d09b520cb5004a7e03a7203a4d03a4903a4503a4103a3d0497e0397a07976039720995e0395a06956039520494e0394d0494c0394a03949039480b94603945851440394203941039400393d0584d058450381d058150cc6f0cc6e09c6b0cc6709c630cc6208b6f08b6b08b6708b6303a6f0ca6e03a6b03a6703a6303a6203a4f03a4b03a4703a4303a3f03a3d03a3b03a3a03a3708a3603a3503a330396f0396b0396a039670c966039630394f0394d0394b0394a039470694603945039430393f0393d0393b0393a0393708936039357e134039330a86f0a8670984f0a8470883f088370382f038270381f0381703d6f03d6e03d6d04b6f0bb6b0bb6704b6304b5f0bb5b0bb5704b530ca320396b0396a039670796603963039570b956039550393f0393b03937039330392d0486f0b8670485f0b8571283f0d8370381f0381703d6f03d6e03d6d04b6f04b6d04b6b04b670cb6504b6304b5f04b5d04b5b09b5904b5706b5504b5304b510396b0396903967039630396103957039550393f0393b03937039330486f048670485f0485d04857058551083f0d8370381f0381703d6f03d6e03d6d07b6f06b6d07b6b07b6907b6706b6507b6309b6107b5f0db5d07b5b07b5707b5507b530ca320396f0796e0396d0395f0795e0395b03959039530395203951039500393f0393b03937039330392d0786f0586d07867058650785f078571283f0d8370381f0381709c6f09c6b09c6709c6309b6f04b6e09b6b07b6a09b6707b6609b6304b6203b4f03b4e03b4d0396f0396b03967039630394b0394903947039430394103937039350a86f0a8670984f098470983f0583d09837058350381f03817 16 65535 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2c0bd56bd40bd01bcc1bcc0bc42bc01bc00b5d9ab2ba39e986d8e68832d79e57513750071106863609f52f7482b47823ceb2dbd23e71a660fea0d0b0328000c 0xbe36a13a5eb625abf25613a5209a4e06a4a06a4609a42be23d0394d0394a0f946039450392d0392903925039211185a168560582d0582513a3413a5803928b91240586cbc56e13d62bb36a13b52ba26eb826ab7266b626209a4e06a4a06a4609a4213a3d0394d0394a0f946039450392d0392903925039211185a138560582d058251bc5f13c5b1bc5713c5306b5f06b5b06b5706b5306b4b06a5f06a5b06a5706a5306a4b09a4a03a3f03a3e03a3d0f95b0f9530f94b0f9430693e0693b06933069320692b0692906923099210a85f0a8570a84f0e84a0a8470a8460683f0683e06837068320682f068270a81f13c5f13c5b13c5713c530db5f09b5b0db5709b5309b4b11a5b11a5311a4b11a430da3b09a330395f0395b03957039530394b0393f0393d0393b0393a039370e936039350392f039230a84605c5f0ac5b05c570ac5313b5f13b5b13b5713b530aa5f09a5b0aa5709a530aa4f05a4b05a4709a4309a3b1695b169530594b0a9431393b139330a92b099230385f0385b03857038530384f0a84e0384b0384703843038420383b0382f0382d0382b0382a038270a826038250381f03813c745f13c5bc245713c530db5f09b5b0db5709b5309b4bc025bbd253b524b13a430da3b09a330395f0395b03957039530394b0393f0393d0393b0393a03937b4136039350392f039230a85f0a8570a84fb304a0a847b20460983f0a8370a82f0381f0381706c6f09c6b06c6709c6309b6f04b6e09b6b07b6a09b6707b6609b6304b620fa6b0fa6306a4b09a4309a3b08a3909a3308a310396f0396b03967039630394b0394a0394903947069460393706936039350392f039230a86f0a8670984f068470983f0583d09837058350a82f0381f038170cc6f09c6b0cc6709c6308b6a08b4208a6f04a6e08a6b07a6a08a6707a6608a6304a6208a4308a4203a3d0396f0396b03967039630394f0394b039470393103923039210a86f0a8670984f0a8470882f0582d08827058250381f03817ad36209b4209a4e06a4a06a4609a42ad23d0394a0f9460393d0392d0392903925039210583d0582d058290582505821ad36a09a4e06a4a06a4609a42ad23d0394a0f9460392d0392903925039210582d05829058250582106b5f06b5b06b5706b5306a5f06a5b06a5706a5303a3f03a3e03a3d0f95b0f9530693e0693b06933069320692b0692906923099210585f0585b05857058530583f0583e0583705833068320582f05827058230581f058130db5f09b5b0db5709b53ae25bac2530da3b09a330395f0395b03957039530393f0393b0393a03937ab1360392f039230585f0585b05857058530583f05837058330582f058230381f03817038130dc6f09c6b0dc6709c63d236bcd3630db4b09b4303a6f03a6b03a6703a6303a4f03a4d03a4b03a4a03a47cb24603a4503a3f03a330396fca16e0396b0396a03967c9166039630396203955b11540394fb014e0394d0393faf13e03933039320392f0392e0392d0a86f0a8670984f0a8470a83f0382f038270381f0381d0381a038170381605815aa0140be7e0be7d0bc7a0cc790bc760bc710bc660cc650bb7a0bb6a08b6804a7e07a7a07a7604a7204a6e0ba6d04a6c0ba6a08a6908a680ba660ca6511a6404a6208a6104a6009a4e06a4a06a4609a4203a3d0497e049720b96d039690d96503961039310586d058650582d0582508b4004a400bd7d0bd7a0bd760cd750bc7e0bc7d0cc5e0bc5d0bb7a0bb4a08b4804a7e07a7a07a7604a7209a5e06a5a06a5609a5204a4e0ba4d04a4c0ba4a08a4908a480ba460ca4511a4404a4208a4104a4003a3d0497e049720b94d03949a714503941039310584d058450582d058250bc6f07c6b07c670bc6308b6f04b6e08b6d07b6b07b6708b6508b6304b6208b4f9f34e08b4b08b4708b4308b4208a4f07a4b08a4707a4308a3f04a3d03a3b03a3a08a3703a3608a3503a3407a330b96f0b96e0396b07967039630b9629614f0394b91147039430792f0392b0892a03929089270892603923039210b86f078674d04f300470883f0583d08837058350782f088270381f1181704d6f04d6e04d6d04b6f04b6b04b6704b6304b5f04b5d04b5b09b5904b5706b5504b5304b5104a6a04a5a03a580496f0496d0396b049670c9650395b039591193f0393b11937039330486f048670485f0485d04857058551083f108370381f1081707c6f07c6b07c6707c6307a6707a6607a6507a4f09a4e07a4b06a4a07a4706a4607a4307a4207a3d0796f0796e0396b03963079629514f0394b901470394307927079260b9250786f078674c04f2e0470782f0582d07827058250381f1181707d6f07d6e07d6d07b6f06b6d07b6b07b6907b6706b6507b6309b6107b5f07b5b07b5707b530396307962039610795f0795e1195d079570795503953079521193f0393b11937039330786f0786e0586d0586c0786705865078620785f078571183f118370381f1181704b6a03a6a09a4e06a4a06a4609a42039620394a8f1460582d0582504c6f04c6b04c6704c6304b6a04a6f04a6e04a6d04a4f09a4e04a4b04a4a04a4706a4604a4304a4204a3d0396b04967039639414f0394b8e147039430492704926a11250486f048671084f108470482f0482d0482a048270482605825058240381f1081704b6e04b6208b4e08b4d08a3d08a350994d1194503929039210583d05835 16 65535 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8251824082408240824082408144814080c27a996f6d60fa54f053c4534253404fce452b3ed931f42437167716400f5c0f400f400f010e04069e0680001a0000 0x1ca6d4e3362035a501ad08214dce226a6f9330429880749406a3d034a700e5240d2840394106c9e80e4c41325adb46c035b63685b1b20d8039286b89201ad7c0d6b606b57035a9b7497db84b6d82576b12980e8ec0d46e06a3306caf80e56c1b2ae039530349f81a4f8072760393901c9981a4c8072620d92f06c9380e48c0d8de06c6e03635bad1a80d8ce06c66036318431880d6de06b6b035b381ad8c0769e03b4e01da6ba89adce4c606a4e7312601a92c0d49206a4303521378905aa48006a3b035198365bc072d60d96701cb181a53c0d29c0d94d0349f81a4f8072760393901c9981a4c8072620d92f01c9181a1380b09806c6fb62375a91aed28d406c67b323358d18ec48c406b6fb01b581ad9ebc6c603b4f01da700ed36b64d74b263a492701a92d3a4933d243969214b09065048006a3b91919c6c5bc072d71316701cb183653e2429cb014d06c9fc484f8072760393901c99b2c4c8072628712f01c919a41bcbc0ce0e84f7c027016135da0980684702c22b501081d07e068371101780e07c3803a128170100ab451c8138a409b5e035ad01ad58136a4d134d01d2e80e9681f4ac03a5501d2680e8f40747203a3501d188125f8072f40797601cb900e595802c80f95e01cae80e534112980793e01c9e81e4f0072740393901c9c02e4d80726a0b93401c9900e4c4072600392e01c9682a1340b07a0583501c0e80e0680702c058155700a2f859009278cf1345680a33c93007478cf36a01d350269380949404a4604d2100e5281f28c0392d01c9480e494072420582d02c12b451e8136bc06b5a035ab026d49a269a03a5d01d2d03e958074aa03a3d01d1c80e8d4074620497e01cbd01e5d8072e4039655e8b203e578072ba0493e01c9e8124f0072740393901c9c3404d80726ace13401c9900e4c4072600392e01c968160f40b06a0381d01c0d00e0580b02aac01406daf836d6c1b6ae0db530352f81a96c0d4ae06a5301d1f80e8cc1f2b60f95306c9d8364cc0d256069230542f82a15c1507e0a83e0541b8360c80d05e068270540f81b1bc0d8d606c670363181adbc0d6d606b67035b180ed3c0769c03b4d07d3583e98c0d49c06a4b0352181a9080d47606a39035198268c4072de0396b01cb380e58c072aab415401ca781a5380729acc14c01c9f81a4f80727a0392f01c9182a1bc150ce0684f0342701a11c0d0840683f0341b82a0bc0703e0381d01c0d00e05c0702c058155580a00f5bc07adc03d6d025b7812dac136d204b67025b1812d84096be04b5d025ad826d64096ae06b55025a9812d44094d604a630252d822964094a604a5105d1d8268cc072de0396b01cb480e59c072c60396101caf80e574072b60395901cab80e554072a60395101c9f80e4ec0726e0392f01c918121bc090ce0485f0242e81215c0b0aa0983f0541b82a0bc0703e0381701eb780f5b807ada07b6f025b681edac0f6d207b67035b281ed8c136c207b5f03dad81ed640f6ae07b5304da881e9ac0f4d207a630453081e96c0f4a60ca3b04d1980e5bc072da0396b01cb480e59c072ca0396301cb080e57c072b60395901cab80e54c072a20393f01c9d80e4dc0725e0392303c378161b40f0ce0586503c2f81e15c1307e0a8370541780e07c0702e13d6e09eb684f1a8278d2c646609e30b19158278aa06b5d04dac81ad54136a2c82595b128af0924274820395d01cac80e554072a20393d01c9d06e4d80726a0585d02c2a84e1282708c03d6c0352e81a954270741383609eb704f5b58c8dc13c6d6322f04f164278a413c51035b6826da40d6ca09b615c134b14985882dc0396d618b600e5a4072ca0396201cb080e5800727a0393a0dc9b00e4d40b0da0586509c2504e1197c6c4bb35a04da104e979704b4c125609d290269380d49406a4604d212f88f40729a0394a07ca300e5140727a0392d01c9480e494072421185a0b42b02a0f40b05a05825 16 65535 6 63 11 2047 21 2097151
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf903e40f903d05f20b46198e660087461c08701e4e790195465019405348d9d35048d21d187011a08488072c18106000c303000c00300003 0xfd46c075b6016d800d4d8fc06c01c0c02a0501d6be05b5b075ab816d4c0d4be06a5b0352b81a94c0747e06a3702d19bfc57dfc2b6fb1577d0a983a4dc0b2660392b0349381a48c1b0be0385b06c2b80e14c0b07e0d83701c1981a0bc07056038230540f83605c0702606c6f0363701b1ae208d406c670363301b18e1c8c40eb6f02db583ad9c0b6c606a6f0353581a99c0d4c603a4f01d2700e9340747e06a3702d19c305ae122c60694e840a601a52c0d29206943034a1400505f22800e93b02c9981a4ac0d2460d86f01c3583619c070c60684f0342702a1340b07e0583e06c1b80e0cc0b0640682f0341700e0ac07052038230341100e0841b03e038137a931016908154640594e02ca50165180b2840993e0349d01a4d813264f512d46016a2c07407032f701501c08bd49a80b29c0594a02ca30165081327c0693a0349b0264c9ea25a8a01d01c0cbd00540702203d6e01eb6816d740b6b205b5502da881a974134b206a5504d28bc8565142a20386a01c34bbc198070c2ef05601c2aa240780702403d6e01eb6816db40b6d205b6502db081a9b4134d206a6504d30a2c5a5e02c2ef06e01c36bbc178070b20385201c28816d7c0b6b605b5702da981a97c154b606a570552980e8fc0b46e05a337b0adbcc54c0b276059330349582a48de20be0385b7702b80e14c0b07e0583701c1982a0bc07056038234400f80e04c0725006c6d0363281ad980d6ca06b4e01da500ed180d684ec239711188365b41b2ca0694e034a10264f4072720d93501c98b94d402f4b806a580352a3889400b0b80393072120026501c66a0e925c0352c01a950214a003928740920161700d6be06b5b035ab81ad4c1b2be0395b06cab80e54c0d27e0393b01c9981a8d00d468039387209a3851b00d4c0e006c 14 16383 6 63 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1215c1a88c41be8108f049d0438c56a1ece19903233c31d263009ca93801caa39006828d0019822c1c2ea85810a04130426004c008060f040078000 0x98dc04c6206da7026d341b49c0da4204ca700e534072720393107c9700e4881509c0d84201c0e82a054116a00ba5c0352c01a950114a0f205c01eb700f5b40d6ba09b59035aa826d44194ba08a590652a822944072d403969064b300e584192ac0395506c9f00e4c81125c0392202c2e8161540703a1281501f3f00f9f4098fc07c7a06e3cc891e00f8ec04c7206e388131c0098dc06c6d026364851a81b8d32046803e3301b1940d8c804c6204e308131800d6db1f36a04db4c78da01b6cc06b65035b2026d840769c03b4d8e934a389841b49c0ca4906d21032906384800397a01cbcc505d8072e31416601cb28365380729a0d93e01c9c80e4c8072628d12e01c910161b40b0ca0d84e02c26bc41300b08a0d84201c0e84a054096f803b6801db00125f0096dc03b6a01db101ed380769403b420451c8228c4092dc0396204ca700e5080927c0393d02c1e8160d40703a0a8150363681b1941b6dc04b6d024b700e5b4072720393103e3c01f1d00f8d006b7c0652001f1a80f8cc0db4e04da6836938194920da42065208329001329c0394d01c9c80e4c41509c0d842045a803e970094b006a54045283c0170096e007b68025b001ed6019260ef03c01f3f00f9f4098fc06c7d0263e01f1e8138f207c7803e3b01b1d40d8e91a47206e38c651c0098dc07c6a06e3481f1a00f8cc04c6206e30c611801b6fc06b7d035be026de40d6eb1737204db8c58dc00769c03b4d4813cc549c41b49c0ca4906d21032904194811417e01cbec505b8072d20396201cb08365380729a0d93e01c9c80e4c8072620587d02c3a8361380b09aee04c02c228361080703a128150363781b1ac0d8ce06c63035b781adac0d6ce06b6301da780ed380769a09a6f04d3582699c134c603a3f01d1f00e8f41f2d60f963034a701a52c0d286069420349d81a4cc13256099230543782a19c0d09e0684e0342381a1080d07e0683704c178160b41304e058250540f83b1b41d8ca06b6d035b281a9980d4ca05a4e075230169080d47c03a3a01d1b01a8ca222530412106c368361941305a038290541280e0841d8da0ec65035b681ad940d4dc06a6d02d2703a9180b48406a3e01d1d00e8d80d4650f129808908361b41b0ca0982d01c1482a0940704307250868ae01a5600d2a90415004c20418942162b806958034aa404540070310a014075af816d6c1d6ae05b530352f81a96c0d4ae06a5301d1f81a8dc0b4660d85f01c2d83615c070a60583f06c1b80e0cc0d05e0382b01c1181a4900d24803828034ac40d1b01d6d80696004c0a41c9aa0c4c40ea4a02d2101a8e80d4650516e820b540859a022c40393a034968360b4070420981d 15 32767 6 63 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc18b5d9a84dd0809d8f3b02701cd829a83330a6604c039705232e440c8028d8ae2e5734a91549248630d2e98c62d1259049c5892a0e10181008a0004 0x9f92e00e4a0132490105c0842801b5f819af406d76a42b900f178078bb4737aa29b901ad680d6b006b4a035a15109fa864f5402769f13900e9280d47a0695e06cae81a538072920694201ca08364f4072620992d0342f03a176000b806855034293781401d07a0582d02c128360741d02a06c6d0363281adb80d6da06b4e01da500ed180d6853b26d9a9328228e66c46a08a3106cb68365940d29c03949034a100e5041327a0393906c9a80e4c40b07a0583506c0e83a054198f13b470036360331a00d8c8ff04c6e8204e4971fc0b8dc0507e82636c1000b07806c6c9a0b64d0d41f8078da03008db4016d826eaf806c7c0363a4d91c0198d135460035be4cc5f2640f8fb04c6c02000e4c015098d70409812e00e4a25e248fa05c6b02801b1bc0d8dc06c6b0663501b19c0d8cc06c639e23101adbc0d6d606b67035b180ed3c0769c03b4d9d137ce09ae624cf2e26301d1d81a8dc0d4660d96f01cb583659c072c60694f034a70365340d27e0693e01c9d80e4e4072660693201c988364bc1b24e039230743783a19c0d09e0684e07426be41300d08e06845034213541000d07e068370741783a09c0703e0d81d06c0b83a0540d8de0cc6b0363383318c116d408b62035a5022d08114de04a6e0453581e9a8114ce07a66045318129880749603a4a0351e8325bc072d60c96701cb183653c07296039430449e80e4c41125e0892d0643783219c1d09e068470441e8220bc0b05a0882702c1280e07c2302e06c6d04e3501b1980d8ca06b6e035b681ad381369a03a49045208228e41946a08a3101ca480e5041327a0393906c9a80e4c40b07a05835065b7032da8196cc0cb6201da50229a8194cc0396a064b3026538072840893e01c9e8224b80b07a0583501c0e82a0540b6dc0cb6a02db3032d880d69405b46045350329982527a0593502c1f0160b80d6be0cb5b035abcacd4c194be08a5b0652b82294c0747606a3704519c7057c072b60c95701ca98364fc072760393304497ca849c072466a05f0642b83a0fc0d06e0882f9481380e07c2502e0bb5c03da80469700d468099400542e0331e0098e004c6c0663401b190098c006a680452002a1301126004c7c03e3c01b1d0178e007c6805e300229024a2f80397002c3e02a1300dafc0cd7a036bb02f5c80d8fc09c7201e2f00f1764e6f406b52045a801ad2a4c4fc09a7a9213b0269c80d4bc09a5d08d2e01a8f40d2bc0995d034a700e5240d2840394104ca000e4c41325a0392901c9081a1780b0ba0a85c02c2a81a1481309a0684502c168160941503a0a8150363681b1941b6cc07b6503cb300e594072720393101dbc00edc00d6c80796401db501ad98076c404b4e01da500ed081147208a3101cb501e5981329c0394203c9f00e4f41925c0392202c1e8160d40703a0a815026380131b0098c006b64 15 32767 6 63 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x905b1c1228439306f0cdb0db60338d6586cb018a330445d8cb2256012c005800af053899af12da02cbc4e288070f0415241e3030305040a000050000 0x4d7e03ebd01b5d809ae406c7d04e3d01b1d80d8ea03c5e01e2e81adf80d6fa06b5e04daed7cd700d69c09b4d0352f01a9640d4a40ca519592801a924134820fa3904d1881a578132ba0694e01ca481a508072820993d01c9c8364d4072620685e02c2e82a1700b0aa0685202c1e8160d41503a0a81503dae4e49421a0b817850045a80269700d4b006a5403d2801a92013480f705c026bf01f5e80faec04d7201e2f00f176a86e547352045a849cd0aba4bc0ba5d05d2e01a9680f4b206a580352b02e9540d4a94325203d2881e9401349c06a4a0352302690aa847a0f95e07cae83e538072920f94201ca0a444f52025a03929ae09280e486180bc0585d7b02e016155d40a42303d02c168160942d03a16815025ae4c094013278039308582e3a41400f68006a44aa91e01ad980969c03b4a01da3012d0aaa4d55823204c9e80e4e41326a0393102c1e8160d40f6a13f25c02c2e02ed700f6a15525c02528540491ea0b808b500252c0129411e24808b5002528012560092a15013c01c96022d40134b804a580352a0129400d49009a4001ca43d01701749804940a70aa0131b8098c403b4e01da6d409aa8c4840994e024a4826508092820494004c9f53c4e4132654d131850273a01080b03a05815026bf01f5e80faec04d7201e2f00f176a86f545352045a856897ab24bb5725c0352d012964094b006a56ab12a81a9527c4a404a51025280269380d49406a4604d215508f41f2bc0f95d07ca700e5241f2840394147096d4c4a80725203928a909354449698248039218482f016175e60b805855738290160b40b04a1681d0b40a81b1b40d8ca06a660353281a9380749403a46035210365b41b2ca0992d01c94836494072420582d02c1281b1bc0d8dc06c6ba523501b19c0d8cc06c6305e3101adbc0d6d606b67035b180ed3c0769c03b4d035271f89301b2de0396b06cb380e58c0d29e0694e06ca681a4fc0d27c0393b01c9c80e4cc0d264039310743783a19c0d09e0684e07426c201300d08e06845034213981000d07e0683701c0f8360741b02e0e815045a4022d00094f94127403d244e4d700d6b006b54045a801a8d20e0b8e505004520390102606b806b58035aa022d400d46803938a309a418171c60a00cc780263801b1900d4d10504c0842002e972080b8e20508182638410284af804c7c03e345051800d6f806a70928be0161f204098df040 15 32767 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe50cda2cd8c5d707d700d4c9d4c0d0d0c7e4bda9aff7a237a0869e88917588257b34741c686f66c65a724cb744613d5c313130822f84233215771054052d0014 0xbf9b500e9a80949c06a4a035230129080725a0392901c9280e4840b05a05825c2a3d026d780d6b406b5604da9614d341f4bc03a5d01d2a80e9480747a03a3a01d1c80e8e30846c03a35c091a00e8c4092fc0397a03cbb00e5cae22ac039550249f00e4f4092780393a01c9c80e4e30026c03935bf09a00e4c8072620393001c9700e4b40b07a0583501c168460940703a058150362a01ad100729003940bc09a01ada0092f80c974024b600e5a0192c803960bd13e00e9c0172f80397803cba00e5c0172d80796402c3e5e0da80d69404a6e03d3501e998094c403a3101d1801a538072840393101c968160b40b04a0381d0540a81b5f813ae57c47a0362d5ecdf8136f57937604db901ad340d4bc03a5d01d2a80e9480748203a3d01d1a80e8c4172fc0397a064bb00e5c80d2ac0395501ca080e5001326c03935bb89a00e4b80725a0583d02c1a80e0b41504a0381d02c0a81b1bc0d8d606c6703631826dbc136d609b6704db180ed3c0769c03b4d07d3583e98c0d49606a4304d1d8268cc072de0396b01cb380e58c0728e0694601ca280e4dc1326c039356609a00e4bc072460a86f0543381a13c0d08e0983f02c1e8260dc0b06a0a82f01c0f80e05c07ade03d6e01eb6812dbc096da04b6b025b381ad94096c604b5f025ae812d6c0f6b204b57035aa812d4c096a204a6b0253181296c114b204a530252881a8ec174660396f01cb580e5a4072ce0396301cb080e57c072ba0395b01cac80e55c072aa0395301ca880e4fc0726e0393301c9780e48c090de048670242f812174090ae058550741f81a0dc1705e0381f01c0b80f5bc07adc03d6d035b781adb40f6d607b69035b381ad940f6c604b61035af81ad740f6b606b57035aa81ed4c0f4d607a6903d318229840f4b607a530351d8328cc072de0396d01cb580e5a4072ce0396501cb180e584072be0395b01cac80e55c072a60395101c9f80e4dc072660392f01c9181e1bc0b0da0786702c3281e17c0f0ae0e83f0341b8320bc0703e03817045a802e9700d4b006a5403d28016170116a13f25c0252c01a950094a003928478920161700d8de04c6e0363581f1a80d8ce06c66036318131880d6de06b6b035b381ad8ee44d7712630352701a92c0d49206a4303521022904fc48006a3b0351980e5bc072d60396701cb180e53c0d29c0394d01c9f81a4f8072660393201c9880e4bc072460a86f0543381a13c0d09c0584d02c2601a11c0b08a068420341f81a0dc1505e0381f01c0e80e05c1502a06c6f0663581b19c198c608b6a035a50229bc094dc08a6b03d3502299c0f4cc08a630253101a92c0d49403a3d01cb780e5ac072ce0396301ca780e51c072860393101c9180e484190de0c8670742781a11c1105e0582d044138160940703e0381703637e211ac0d8cf87463c31b5df4d8c0d6977634301d3780e9ac074ce03a6301d27dd49380749a03a4701d2280e90c0748403a3f01d1980e5bee82dc0396b01cb500e59ee62cc0396301cb100e51ee028c0394501c9fdbc4f8072660393201c9780e4b80725a6c06f2f83383a13c0d08e1183f01c1780e0b40704e0302501c0f80e0740702e05815025af812d6c096ae04b530252f81296c094a606a3b0351b81a8cc092be0395b024ab80e54c0d27e0393b01c998224bc1124e039230242f81215c0d07e068370441782209c0703e0d817026b78135b809ada04b6f025b5812d9c096c604b57025ab01ad54094d604a630252d812968114b36d2580252b01294c094a206a3b035198125bc072d60496701cb181255c092ac0d9550349f80e4ec072660b92f01c918121bc090ce0485f0242e812168090ae0485602c2a8161500d07e0683705c1780e07c1b02e08b500252800e4a01f2491105c7602801b5f80dafa06d7c036bb01b5d40dae9655720363e81b1d4078bc03c5d035bb01add40d6bd6535d025ae01ad380769403b46035a101a97a944b806a5903529032944194a16b239a19188365f41b2ea0695e06cae81a538072920694201ca08264f4072720d93501c9881a1781d0bb1005c0342a81a149d60a00583d02c1a8360741d02a06c6f0363681f1ac0d8ce06c6503e3181ad9c0d6cc06b6503da7812d380769603b4a035a380ed180f68607b4203d3581e98c0d4960ca4303d1d8228e40f46607a3103cb7c885b4072d60796703cb280e58c1b29e0394b01ca181e4fc0f27a0393b01c9c81e4de4026a0393301c988324bc072460786f03c3383a13c0d08e0783f02c1e81e0dc0b06a0c82f01c0f84a05c0f8b606b5f035ad81ad5c0d6a606b4f03d2d81e94c194960ca430351d81a8cc0f2be0395b03cab80e54c1b29e0693f01c9d80e4cc1925e0392303c2f81e15c1d09e1b84e0742383a1080d07e068370641780e07c1b02e06b5f035ad81ad5c0d6a607a5b03d2b81e94c0d47606a370351981e57c072b60795701ca981a4fc07276039330449782249c072460785f03c2b81a0fc0d06e0882f0441380e07c1b02e06d6f036b701f5b40d8dd6846c035b781adb80d6da06b5f035ad81ad5c0d6a606a6e0353581a9a40d4c606a6204530d9c9800f4b607a530351d81a8cc0d2de0696e06cb681e57c072b60795701ca981a4fc07276039330649780e48c0d0de0686e02c368161b00d0ce058650343101e17c0f0ae0683f0341b8320bc0703e0d8170363a01adf0116a007a508782e04214009afc06d7d026be5955e80daec06d75036ba01b1f40d8ea03c5e01e2e81adf80d6fa06b5eb29ae81ed700d69c03b4a01da301ad080d4bc0ba5c0352c81a94a904a33c250b211ccf88c41b2fa0d975034af0365740d29c03949034a100e5041327a0393906c9a80e4c40d0bc0e85d8702e01a1540d0a41085002c1e8160d41b03a0e815026378131b4098d604c670363281318c096de04b6e025b6812d3c0f69c03b4b01da5012d1c0768c04b43025a10129ac094c606a4b05d218128ec1147204a33025188125bc092da0396b024b3c60594072c60d94f01ca580e50c0927e0493d01c9d80e4e40926f1913501c9980e4c41725e039230243781219c1d09e068470241f8120f40906e0583505c1780e07c2102e06c6d03632812db8076d403b66025b100ed280968408a390451881a5380d2840493d01c9c8124d4072620583d02c1a82a0741502a04d7e03ebd01b5d809ae406c7e0363e81b1d4138e403c5e01e2e81add80d6ea06b5e04daed84d700d69c09b4d0352f01a9640d4a40ca510652803e8e4134620695e04cae81a538072920694201ca08264f4072720d93501c9881a1780b0ba0a85c02c2a81a1481309a0684502c1e8160d41503a0a8150363681b194076dc06b6a035b300ed880769404b420451c8228c40d29c0694203c9e80e4e40f26a0393102c1e8160d41503a0a815 16 65535 6 63 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7ddaa37a29e943a89e97b7a71296f8664eb64816402624758e64fe44ec44d8540363f043dc53cc42ff423721a251067052d0443034403400340008b00020000 0x25af832d6c196ae04b530252f82296c094a60ba3f0451d82e8dc114660395f01cad80e55c0727e0393b01c9b80e4cc0725e0392b01c9181217c190ae1283f06c1b8220bc1704e0381f01c0b8131bf528d60dc670263182edac096c60db4bd39a180e9bc074da03a6b01d3500e99f464cc03a6501d2780e92c0748e03a4301d1fa5c8f80746603a3201cb7e885b8072da0394fd08a700e52c0729403947d00a300e50c072840393fcf89f00e4f73c2780393501c9980e4c80725e0392e01c968121bc210ce1284f06c238460fc0705e0382701c0f80e0740702e05815025af812d6c096ae04b530252f81296c094a608a3f0451d8228dc114660495f01cad81255c072a60393b06c9b80e4cc1125e0392b0449380e48c090be0485704c1f82a0dc1105e0882701c0f82a05c09ade04d6e026b6812dbc096d609b69025b3812d8c096c204b5f025ae812d6c076b204b57035aa80ed4c076a204a6b0253181296c094b408a59ce12c012958094a604a5105d1d8268cc092de0496d01cb581259c1b2ca03963024af812574072b603959024ab836554072a60395101c9d8364dc072660b92f01c918121bc090ce0485f0242e81215c0b0aa0983f0541b82a0bc0703e0a81703e3781f1ac0f8ce07c6303db381ed980f6ca07b4f04da701ed340f4d607a6304d2582690c0f47608a3903d1981e8c40f2de0396b03cb380e58c072960994701ca181e4dc0f26d201350649780e48c0f0de0786704c2782611c0f07e0583d03c1b8160d41505e0381f0540b81f5bc0fadc07d6d03db7812db4076d603b6903db381ad940f6c603b6103daf81ed6c0f6b207b5703da9826d440f4d607a6903d318229840f4b607a530651d8268cc0f2de0d96d01cb580e5a40f2ce0696501cb180e5840f2be0d95d01cad81e55c0f2aa0395301c9d8364dc072660c92f01c9181e1bc0f0dc0586d02c3601e19c0b0ca0786203c2f81e15c1307e0a8370541780e07c1502e04c6f0263581319c098c604b6f025b7012db40969e09b4e025a68129ac094c609a4b04d218128ec1147204a33025188125bc072d60496701cb180e52c1328e039430249b8124da3226a0b92f01c918121bc090ce0984f04c238120fc0907a0483702c1a82a0bc0703e0a8170352c0269401349806a480352201e900098fc07c7a03e3b0131c8078bc03c5dca1b9026d481368408b4004d2f01a9680d4ac09a5204d2702e934134980da4a03d2481e9201b48c0ba4505d220269080f48207a40ca11e83e568072b20f95601ca883e51ae428a9613d4a89680e4a72e24a0392102c268161141507a0582d02c128269701f49804a400352c0269401349804a48035220129011e28804c7e03e3d01f1d8098e403c5e01e2ee50de8134bc06a5a0352b0269481349c0fa4d04d260369280949204a4806d236549141b48809a42025208129032847a0f95a01cac83e558072a20f946b88a2a504b4072539312501c908161340b08a0582d02c128331bc138d60cc6704e31822d08114de04a6e0453581e9a8114ce07a66045318129880748603a420451e8325bc072d60c96701cb180e52c1b28e039430449e8224bc0d25a0a86f0543382613c1508e0882f02c1682209c0b04a0381f0540b8131f0098d804c60035b2022d001349808a4805d2201e90007cfc03e7d03636e411a8138d209c6806e3301b1941b8c809c61025bf036df4096f807b7a03dbb036dd41b6e804b72025b701adb4096d807b6a04db481eda01b6cc0db6506db2012d88136c204b6001da700ed371e4d2942610651c8328c4072f403979c58bb00e5c7162cc0396501ca500e5241b28c0394106c9b00e4d52625c0392202c368161940b07a0583503e3c01f1d00f8c806b7c045a0026930114900da44025200129f0094d807a6403d2a00f9f807cfa0dc7e0363e8371f0138f206c75c6a390271c4138e00db7e06dbe836df00f6f409b7903dbc01edd80d6ea06b74025b9026dc4096e004b6e06db6836db00f6d407b6606db281ed90096c403b4e01da6a549e7184e20ca3906518e2c5f8072fb8b16e01cb480e588072c20394a01ca4836518072820d93601c9a8161f40b0ea0583d02c1a8371bc138d60dc6704e31836dbf366dc09b6bcd1b5036d9f326cc09b63cc1b100ed3c0769c03b4dcb135e4898c1b49609a4306d1de448e4134669a231c70b780e5af142ce0396301ca5dd4528072920d947890a300e50c072820d9378909b5c04d52425e039230543782a19c1309e0a84704c1f8160f41506e058350541780e07c1502e06d7e036be81b5d413ae406c760363a81b178138ba0fb4904da081a978074ba03a5501d2900e9340749203a4501d208125f8072f40797601cb901a558072aa0994601ca2d7c5101927c0393201c9700e4b40b09a0584501c1682a0940703a05815036be8275e80daec06d750363f01b1f40d8bc09c5d035ac826d441f69209b410352f00e974074aa03a5201d2680e9240748a03a41024bf00e5e80f2ec03972034ab00e5541328c03945b08a20324f8072640392e01c968161340b08a0382d0541280e0740b02b85472be229026d780d6b406b5604da9614d341f4bc03a5d01d2a80e9480749a03a3d01d1c80e8d4074620497e01cbd01e5d8072e57215601caa80e534112980793e01c9e81e4f0072740393901c9c02e4d80726a0b93401c9900e4c4072600392e01c968461340b07a0583501c168460940703a05815c191a0124f2fe2698324c01d1e0124b0072418336a04d27026908092dc03962478a300e5170425c0392d02c16816096fe49803a3c 16 65535 6 63 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x874f3fef1ec4ceedd70dab5ca991f2be6a581caac51425097e54713a311d150e81a43c329dd10e03a63b22f4a152a09e2c43ed21e010f007c2e336b13d7865e414f80029 0x35af81ad6c0d6ae06b530452f81e96c0f4ae08a5301d1d80e8dc074660395f01cab80e54c0727e0393b01c9b80e4cc0725e0392b01c9380e48c190be078570341f81a0dc1105e0882701c0f80e05c0d8de04c6e0363581f1a80d8ce06c66036318131880d6de06b6b03db501ad9c0d6cc06b6301da780ed380769a07a6b0653181a9380d49606a490352181a90811483be2400351d81a8e40d4660ca3101cb780e59c072c60394f01ca680e52c072920394701ca280e50c072820393f01c9d80e4e40726e0393301c9880e4bc072460e86f03c3381a13c0b09a0684702c2281a0fc0d06e0c82f01c0f80e05c178de07c6b03e3382f18c0f6d407a6b03d3502293c1349c08a4b0352502291c0d48c08a430452100e8f4072de0b96e01cb380e58c072c40394f01ca580e51c072860393101c9180e484170de0786708c2783611c1105e0582d044138160940703e0381706daf81ed6c0f6ae0ab5303d2d83294c194760aa3301caf80e55c072a60393f01c9d80e4dc072660392f01c9181617c0b0b60585702c1f8160ec0b06e0583302c1781608c0703e0381701c098371bc0f8d607c67e123181edac196c60cb4b065a180e9bf824dc03a6d01d3380e994074c603a6201d2780e92c0748e03a4301d1f80e8cc072cfc016601cb280e53f7e29c0394b01ca500e51f7a28c0394301ca100e4ff7827c0393301c9900e4bc0725c0392d3a03781e19c2509e0d8470641f80e0bc0704e0381f01c0e80e0680702e0381602c0aeec05007cfc03e7d03ebf0375f413af804d6e01eb500f59809ac407b7a03dbc81ede00f6ec06b75035ba036dc40f6d407b6603dab01ed540f4f20ca710652c832944194720ca3103cbf0365f40f2dc0396903cb100e584092ba0395906caa80e5441b27a0d9350943e81e1d40b0ba05855036b78135b807ad603d6a036b380f5980dac604d62035b781adac0f6d406b67035b301ad8c0d6ae06b56035aa81e9ac194c606a5b0452c81a94c0d4a206a3b0351c81a8cc194620d96f01cb580e58c0d2be0495d01cad80e5640d2ae0d95501ca980e5440d27e0d93d01c9d81a4dc0d26a039330649780e48c1d0de078670342f8161740d0ae058550341f81a0dc1905e0381f06c0b80f9f807cfa0dc7d03e3d01f1e40f8f007c7603e3a81f1d00f8d407c6603dbf036df40d6f804b6e01db500ed98096c407b4e03da681e9e4194e20ca49065208328e4194620797ed88be81e5b8072d20796201cb0e345362e28a0493d01c9cc684d4072620a87d03c3a8160f40b06a09c6f03e3581f1a80f8ce07c6604e31826dbc096dc03b6b01db501ed9c076cc09b63025b101ed3c0f69c07b4d03d3583298c134960ca4904d218269041347608a3904d198228c7622de0396b01cb182653c1329a0394b04ca3c58514072860993f0249e80e4ec07272099378c89a80e4cc072620c92f01c9182a1bc0f0ce0984f04c238260fc0b07a0983702c1a82a0bc0703e0a81702635013198076d404b6203da700ed280768c07b4205d2482e9041147208a31024b70125880927a039390249a80e4c40b07a0583501f3f00f9f40fafc04d7ddaabe0135b809ada06b7d03dbc81add4136e204b6a03db4812d98096c204b5603daa81e9e4174e204a5a05d2c832960094ac04a5105d1c82e8c4092fc0497d024b700e5a4092c403961024ae80e5641b2aa0395102c3e8161d4090ba0585501f3f00f9f40d8fa07c790363a8271c4098da04c6a0263301f1940f6fc04b7d06dbe012db8096da07b4e025a681e9e4174e20ba4905d2082e8e4094620497e024be8125b8072d20496201cb08124f4072731a13501c988161f40b0ea0483d02c1a82f1bc0f8d607c6705e3181eda81168403a6b01d3502293c1349c08a4b0352502291c0d48c08a430452101e8f4172de0b96e01cb580e58c172c58c14f01ca5c5451c072860893d044978124b4170de078672a0278e411c1105e0582d044138160940703e1181704e34037190096d803b6801db200ed80092680dc7c04e3800edf0076f006b7401db801e4d007cfc03e7d01f3e00f5b807ada03d6c06dbe81ede40f6ebb1371025aeec0d641b6aa04b5103d3c82e9c4174b204a5101cb500e5a4072d00396201cb080e5831627c0393a8a09b00e4c81725c0392202c3e8161d4090ba0585501c0e84205407ade03d6e01eb680f17c078bc03c5d03d3781e9ac0f4ce07a630252f81296c094ae04a530252781292c0948e04a4303cb581e5a40f2c60b961024ad81254c092960494305c9582e48c0f0de078670242f81215c0909e048470841784209c1703e12c7c04e3801add0e626803d7e01ebe80f5b4256fa07b7903dba82adc40b6dbad36906db2816d840f4f20ca71065348169840f2fc1097d024b681e578072b20795201ca88161d80b0e80586602c2b0160f80b05c0581601eb780f5b807adbb936fdc1b681edaf346d207b67b31b2edcd8f6c6c3b435f03dad81ed5f666a607a6b5193483298f644c207a5b065298328ec19467af16fd70b76885b75e2bfae15e01cad80e564072a7a315201ca8e284fc072771313701c998324bc07247ac06f02c3681e19c0b0ca7105f03c2b94c0fc7006e0c82f01c0f81005c098dc04c6201db7012d980969c03b4a01da300ed081147208a3101cb50125980727a0393901c9a80e4c41725c0392202c1e8160d409afc04d7d03eba8135c8098ec07c750262f0131741769207b4101d3e80e9e8094ec03a7501d2680e9240748a03a4105d1f00e8c8092fc0397d04caf00e5680d2ac0395203ca300e517542880b93e01c9e8324f00726a0393201c9700e4b40b09a0584501c0e816054098dc04c6205db5032d28094dc07a6a03d33012988074940ca3d01cb680e5a8172cc0396501c9880e4c00725a0392901c9280e4840b05a05825026bf0135c8178f40cc5a025bf01ede80f6ec04b72065a680e9f4074f40ba7601d3a80e9040748003a3d01d1c80e8d4074620b97e01cbe826578072b40695601ca900e534112980893e01c9e8224f0072740393901c9c0324d80726ba813401c9900e4c4072600392e01c968160f40b06a0381d02c0a80f17c078a60da5fd312d83695f4a4a604a4f0252581291c094860b95b05ca981252c092860b92b05c9184217c210ae0484f024238420bc1b04e0b81f01eb780f5b807ada07b6f03db581ed9c0f6c604b5f025ad812d5c096a607a6b03d3481e98c174c204a5b0252982e8ec174660396f03cb700e5b7482d80395f024af00e5740727e0393b01c9b80e4cc0725e0392d01c9280e48c0f0de078670242f81215c2107e0d83705c1780e07c0702e04b6f025b5812d9c096c604b5f025ae812d6c136b204b57035aa812d4c096a204a6b0253181296c114b204a530252882e8ec174660396b01cb500e5a4072ce0496601cab812558072aa0393f01c9d80e4dc072660392f05c9700e48c072440486f0243381217c090ba0485702c2a8420fc1b06e0b82f01c0f80e05c098de04c6e04e3582719c098c604c62025b7812db8136d607b6a04db381ad98096c604b6201da780ed380769a0ba6b0253182692c1348609a3b0451c8268cc114620396f01cb580e59c0729e0394b01ca480e51c072860394101c9f80e4f4072760393901c9b80e4d4072660393101c9780e48c090de0a86704c278261341308e0a84504c1f8160f41306e058350541780e07c0702e04c6f0263701b1ac0f8d406c670363301318c098c404b6f025b701adac0d6ce04b63025b100ed3c0769c03b4d05d3581298c0d49606a49035218229040d47606a3301cb780e5ac072ce0394f01ca680e52c072920394701ca280e50c072820393f01c9d80e4e40726e0393301c9880e4bc072460486f0743381a13c0d09c0584d02c2601a11c0b08a068420341f83a0f40d06e068350741780e07c0702e04c6f05e3582f19c098c608b6a025b1022d281168404a630253102293c1349c08a4b0352502291c0d48c08a430452100e8f4072de0396b01cb380e53c072960394701ca180e4f4072620392301c908121bc170ce1184f06c238220f41105e0582d044138160940703e03817 17 131071 6 63 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x839740071f4aef5d2753737db1aad0cb6865a031951898cc2c85bf62b3b1474a9ed34a74229a8f96e722a323b96b98a1d04d8d24e791e2476e22e741234066ac1cda0039 0xfade07d6e03eb681edbc0f6dc04b6d03daf81ed780f6b607b5903da981ed48136a20796fef8b681e5ac072d20796703cb281e58c072c20795fe38ae81e56c0f2ae0795503ca98264fef22772413704c9981e1bc0f0dc0586d02c3601e19c0b0ca0786203c2f82a1740f0ae0785504c1f82a0dc1503e0a8170262f812d7c096b604b5704da5812968092be0495b024ab81254c3329e1994b0cca386650c1327e0993b04c9b8264cc090be04857054278421281508e0a84604c1f8260dc1503e0a817025b50129b8074d403a66025310269380749403a4604d210125b8092d404966024b1026538132940994604ca10124b80925a0582d02c1282a0741502a04b5f025ad812d5c094b40495f024ad81255c092a60993f04c9d8264dc132660485f0242b8260fc1306e0a81f0540b8131bc098d604c67025b50129bc094dc04a6d0252af749500949e09a4e025268128f4092de0496b024b381258c1329e0994b04ca382650c0925e0492d024958124a807252039280249381249bb824bdb1240249180e484090de0486704c2782611c0905e0482d0241501209c0904c0582502c1202a07c1502e06c6f0363701b1ac0d8ce06c6304e3101adbc0d6d606b6a035b3832d980d6c608a6f0453582299c114c60c96f064b583259c192c60694f034a581a51c0d2860693f0349d80e4e40d26e0693301c988224bc11256089270449182a1bc150ce0684f0342381a0fc0d06e0882f0441382a07c1502e0cd7e04eb90231e8118b40cb7e045bd032dd8116e408b4d01d3d0329d8134bc03a5201d2080e9001147c03a3d0451e00e8d40746403a3101d1802e5f8072f40c97601cb901a55807282039400449b00e4d5362680392e01c968220f41506a0382d0541280e0740b02a0cd7e04eb90231e8118b40bb7e065bd032dd8176e403b5a045a0822d00194fc08a7a0653b0229c81149a03a3e01d1e80e8f0192f40c97604caf02654807282089400449f0224f41125c0892d0449600e4a41124403921044900160f40b06a0882d0541282a0741502a04a6e025310228ebac47208a360451881e5a80f2cc0994e04ca101e4f8072720793201c988224b81125a0582d02c1282a0741502a08b680653c0129c00f4c80ca30064b2012df0196e80cb400452601e8f0192e803928044920371bc138d60cc6704e31f54daba84de04a6e0653581e9a8194ce07a66e99318129880749603a4a951189f88c38a2de0396b064b503259c192cc0396304ca7826538072960394304ca100e4c41125e0892e0449682a1bc150ce0984f0542382a0bc0b05a0a82702c1280e07c1503a0a8170540af9d1bfcc8dc09c6b0663382718fca8c5e436aec9a50329bfc44dc08a6bf013503299fbc4cc08a63ed1317648f7882de0c96b064b3e9c58c1329f7614b918a382650d062620892f4d096f604ac07253d7127e909282248c072420a86f0543382613c1508e0882f02c1682a09c0b04a0a81f0540b80f9f807cfa04c7e0263e81f1d4098e404c6d04e3481b194098c204b7603dba812d980f6ca0db64025a7012d34174d204a6105d1c81e8c4092f403979024bb00e5c4092cc0796503c9e80e4e64226a0393105c9702e488090da0586502c1e8160d40b8dc05c660263100f178078ba04a4d04d2481a914094820b949024a0812168070b20485601c288121180f08a0b81e05c0901f9f809cfa07d7e026beea95f007adc03d6d025bf012df4096dc07b69025b1012d84096ba09b59035aa812d440f4f20ba7105d2c8129441b2fa0397903cba80e5c4092d403969024b300e584092ac0795505c9702e4880f0fc0587de783e0161d40f0e40485d02c2a80f9f807cfa04c7e026390131b8098da04c6c06e32813188098c204c6001dbf012de8096ec03b72025b3036d940d6c804b4e025a682e9a4094c20ba3905d188125e8072f20497601cb881259b602cb9014d8f8a281e4f4072732113501c9882e4b8172440486d054328160f40b06a04c6f026370271ac138ce04c6302631012dbc076dc09b6b03db5026d9c0d6cc03b6301db1012d3c0969c04b4d05d3581298c1349609a4304d1d8228e41346608a3101cb5ec059c072c60994f04ca680e52c1328f1e14501ca18264fc0f27a0393b01c9c8264de4026a0393301c9883e4bc072460486f0543382613c1308e0983f02c1e8260dc0b06a0a82f01c0f82a05c09cfa03e790273a80f9c41bafc04d7d04ebe00f5b807ada04b7e025be812db8096c404b5e025ae812d701b6b204b52025a8812d40174f20ba7105d2c8129441b2fa0397903cba80e5c4092d403969024b300e584092ac0d95506c9e8364d41725c0b92202c3e8161d4090ba10855036b781f5b407ad603d69036b381b59409ac603d61025b7812db8096da04b5f025af01ad6c0d6ae04b53025a901a9ac0d4d206a630453082e96c094a606a3b0351981a5bc1b2da0396b01cb481a59c0d2ca0396301cb080e56c1b2ae039530349f8364f407276069370349a80e4cc1b25e03923034378161b40d0ce058650242f83a15c0d07e068370741780e07c1b02e04c6f05e3582f19c098c604b62045a100e98c074c408a4f04d2702292c0d49408a470352302290c1148404a3d01cb582e59c072c78f14f01ca5c7451c072860893d0449781e4b4090de0b8670bc2785e11c1107a0882f02c1682209c0b04a0381f08c0b80f9f807cfa04c7e0263901b1b4138d206c6504e30832d08094fc07a7a03d3b0129c8094dc0ba6d0253602e9a80d4d206a6805d330329941f4c804a62035308129801947a0b97a01cbc82e5d8072e20b966064b28324b4072520d92501c908161b40b0ca0582d02c1281f5b817ada04b6e04dac826d44072d20396103cab01e5540f0dc0786202c2e8161540fada03d6903eb280f584096da04b5e025a901e5b4072d20796501cb082e568172ac0586d02c32822da00f4f004a700253601e9a00f4c804a6001d1803259007cfc03e7d0263f0131c80d8da09c6903632827184176f40bb6a045b4032d28094fc0ba7d0253e01e9e80f4ec0ca75e393a0129c8094dc0ba6d0253602e9a8114d208a6805d330329978c4c804a62045308129801947a0b97a01cbc82e5d8072e20b966064b280e4c4192600c92d01c94f14494072420586d02c328160b40b04a03d6f01eb700f5b4096dfd036be71b3812d8c096bf6c35de69adf30d67966afca355025a9e60d44174d604a6305d2df24964094a6a0251e411df108cc072d7c116a01cb4ebc59f5c2cc0396301cb0ebc55f5c2adc0155c709f80e4ee3626e039334c897a604b807246821220243784219c090be0585d0842b816154aa07e3d0370bc1780e07c0a02e04d7d026bd0135d80faea04c7e0263e81f178098ba0bb5905da882ed240968204a7e01d3e80e9d4074e403a4d01d2480e914074820497601cba826578072b40695601ca90125180728bb514405c9f00e4c80725c0392d024268161140703a0381a01c0b0160541502803d6f01eb700f5b4096de04b6b025b3812d8c096be04b5b025ab812d4c094d604a630252d81294c174760ba3301cb3812598072ca03957024ab00e557482a80393f01c9d80e4dc072660392f05c9700e48c072440486f0243381217c090ae1083f06c1b82e0bc0703e0381a01c0b80e0580f6de06b6d03db581eda40f6ce06b6503db1826d84096be07b5b03dab812d4c0f4d607a6903d318229840f4b604a530651d8328cc072de0496e01cb680e57c092bc0395301ca900e5440727e0393b01c9b80e4cc0725e0392303c378161b40f0ce058650242f81e15c2507e0d8370641780e07c0702e09c6f03e3581f1a80f8ce07c6604e31826dbc096dc07b6b03db501ed9c0f6cc09b63025b100ed3c0769c03b4d03d3583298c134960ca4904d218269041347608a3904d198228c4072de0396701cb180e53c072960394901ca380e50c072820393f01c9e80e4ec072720393701c9a80e4cc072620392f01c9182a1bc0f0ce0984f04c238260fc0b07a0983702c1a82a0bc0703e03817 17 131071 6 63 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbac0bac0b946b940b8c2b8c0b803b800b608b5c1b542aba7a1a89922912088247daa79126f2865e55ce4526a4ece44a93be332e4233f1cd9122b0d9204260010 0x8b5002697006a487e8901fe15c7f4171f92547ec93009a4c7e49114e144026d71fa3547e099006a3c53455003928012491f70240160d01093c0160b004c6f0331ac0cc6701318e0336a00e9ac03a6a80493c09a4e7fc92c06a4a7f091c06a467d890c09a420125bc0496e00e5ac039630125899314f00e52d8114a54451d4c14600e50c0492f0124b80492d0121bc0c86716013c410477d40bc0582d7d009c0582500e07c118170131bc0cc6b03319c04c63838daa1824f85093804a4b7ac92a1224784491804a4376890a0e23d0125bc0c96b03259c0496364853d7d14b52c51ccd1430124bca012d8244ac0392981049df312501248c039210121bc0c86715c13c400470120bc0582d04209c0582507407c140170135bc0bd6e01b5b406b5a0129bc06a6d01a9ac06a6a01a99c07a6601a99406a5b01a96806a3d0125bc0b96b02e59c0496301257c0695b01a55c0495301a4bc0692b01a49c069230121bc0b86701217c0685701a0bc0682703607c0d8170131bc06c6e01b1b406a6b01e9a80ba6701e99804a6302e91c0ba4603291409a3d0125bc0b96b02e59c0496301253c0b94b02e51c0494301a4bc0c92b03249c069230121bc0a86701213c0a84701a0bc0a82702a07c0a8170135bc04d6e0135b404b6f012db404b6b012d9c06b65012d6c07b590125bc0496b01259c0496301257c0495d01256c0395901255c0c95501254c039510364fc0693b01a4dc0d9330121bc0486701217c0485d01215c0585503a0fc0683703607c1081701b1bc06c6e01b1ac06c6301f18806b4201a99c07a6601a99406a4701a91806a4501a8f40796f01e5ac0796701e58c0694f01a52c0694701a50c0692f01a4b40692b00e4a4069270364940692300e4840786f01e19c0684f01a11c0682f0160b40682a01a09c068260160940582403607c0d81701b5b403d6901b59403d6101adb404b6901ad9404b6101e5980796501e568079560364f80d9320161b4058650360741281501b5bc06d6e01b5b407b6301ed8804b6101ad7c07b5e01ad7406b5701ad5407b5301ed480ca3201e5bded16d01e5ac0396901e59c0796501e58c0396101e57c0795b01e55c079530364fc0693b01a4dc0d93301e1bc0586d01e19c0586501e17c0785703a0fc0683703607c128170131ac04c6701318c04a6f0129b804a6d01291c06a4601291404a3d78c8f00496f0125ac0496701258c0694f01a52c0694701a50c0492f0124b40492b00e4a4049270364940492300e4840486f01219c0684f01a11c0482f0120b4048270160940d81f03605c06c6f0331ac06c6703718c0da6f0129b80ca6b01e9a80ca6701e9980da6301298803a4300e9080d96f00e5ac0c96700e58c0394b01a5280694701a5180394301a4bc0692e01a4b41286f03219c0d84f01a11c0d82f0160b40d8270160940381f03605c06c6f7c51b80cc6b01b19c0fc637c1189d93420329bdef26e01a9adee26a03299dec26601a98deb2627648f5c816f0325ac0c96703658c0d94f01a52c0694703650c0692f2744b40d92b00e4a40d9277a84940692300e4841686f03219c0e84f01a11c0682f0160b40e8270160940d81f04a05c07d6a01ada404b6201ad840ba6a01a96806a3a03657403959036554039510324840585d01615409e7e01b9f409c7a01b1e406c760131c806c710271c006c6601b1940bb7a01ada808b6801ad2806b4801e9e807a760129c806a66026995e826401a8f40696d00e5a40d96500e5840994d01a524069450265040c9310264b403929036494039210161b405865026134068450160b4058250135bc09d6e0275b40bb6a02ed6808a6b01e9a80ba6701e99804a6302e95c0ba5603295406a3d0125bc0b96b02e59c0496301257c0b95b02e55c049530324c40892f0324ac0c92702248c0486f02a19c0485f02a15c0882f02a09c0a81f02a05c04c6f02f1b809c6d02eda809b4a0129bc09a6d0229ac07a6a02699c07a6602699408a4b01e92809a3d0125bc0b96b02e59c0496301253c0994b02651c049430324c40892f0264ac0992702248c0486f02a19c0484f02611c0882f02609c0a81f02a05c0bc6f02f1b807c6b01f19c09c6302f18808b4f022d3407b4b01ad2808b4701ad1808b4501ed0c08a6f0129b808a6d01e9ac07a6702299408a6301298807a3f01a8f408a3b0128e808a370228d808a3578c8d007a3302e5bc0796b01e59c0b96302653d7c14b49c51c0994301e4fc0893b00e4e40893701e4cc039310224bc0892d0224ac089277544940892302a1bc0786702613c0a84701e0fc088370220bc0582d02209c0582502a07c0a817012d6c04b57012d4c04a5301a8ec0495f01256c0495701254c0693f01a4ec0693701a4cc0892f0224ac0892702248c0485f01215c0683f01a0dc0882f02209c0a81f02a05c04d6f0135b804d6d012dac09b69012d9c04b63012d8404b5701ad5404a6a012969e32580125bc0496d0125ac049670325940496301257c0495d01256c0395901255c0c95501254c039510264fd7b13b4984dc099330121bc0486d01219c0a86501217c0485d01215c058550260fc0a83702a07c0a81700e9b807a6a01e99803a6202693803a4a00e91809a4201e5a8079660265380994201e4b80792d0160b40582502a0740a81501f1bc07c6e01f19c07c6301f18807a6701e99807a6501e93c09a4e01e93407a3d01e5bc0796b01e59c0796302653c0994b02651c0994301e4bc0792d01e4ac0392901e49de112501e48c0392101e1bc0786702613c0984701e0bc0582d01e09c0582502a07c0a81701f5b403d6901f59403d61012db409b69012d9409b6101e5980796501e568079565e84e9251360161b405865 16 65535 6 63 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc27d4935b3e264af5755266ef4d819a832055f72bd466c3ab4916412a0a3e587c00e841cc1360e4d7c8e311c01f9037202f002cc058007100c08006 0x4b6e01eda807b66012d8807b4e00ed2803b4601ed0a1f23202e5b80b962026538099420264f80993d0160f40583502a0740a8150271bc07c6b01f1a807c6701f19809b6f012db807b4f01ed3807b4d02e5bc0796b01e59c0b96302653c0994b02651c099430264fc0993d0264ec039390264de1e1350264cc0393102a1bc0786702613c098470260fc0583d0260dc0583502a07c0a81701b18c04c6201adac07b6a01ad9c06b6601ad8c06b4f01ad3806b4d01a909e324001a8c80b96f01e5ac0796702e58c0694f0365340694b00e5240694701a5140694300e5040693f01a4ec0693701a4cc0b86f01e19c0684f016134068470161140683f01a0dc0d81f03605c0bc6f01f1ac07c6702f18c03a6300e9880ba4f0269380ba4b01a9280ba4701a9180ba430269080396b01e5a80796701e5980396365c53c0394b57051c0394301e4bc0792e01e4b40b86f01e19c1784f05e11c0b82f0160b40b8270160940381f04605c0bc6f01f1ac07c6702f18e0e362790d080ba4f87493807a4b7b89280ba4787091807a4378090a0e23d02e5bc0796b01e59c0b96365853d8614b56c51cd21432944f40792f28c4b40b92b00e4a40b92786c4940792300e4840b86f01e19c5904f11411c2803d01e0bc0582d02e09c0582507c07c15017022d013f24c01292006a4400e9021023c8344a20212401613004d7e0135c804c7601317804c5d012de804a5a01296404a5803e95804a5201294404a5003e91804a4501a91004a3d83c8f00f94d00e5261914500e5040492d8304a6061250124840584d0161140482d02a0940a83c0160f004b6e01ada806b66012d8804b4e00ed2803b46012d0a1026a85c8c80994e0265080993e0264f40a83e0160f40583c0160d61603202a0740a8150131bc04c6e02719c04c6301318809b6701ad9804b4f012d3804b4d83c9a80496f0325ac0c96701258c0994f02652c0994702650c0993f0264f40993b00e4e4099378544d40993300e4c40486f02a19c0984f02611c0983f0160f4098370160d40a81f02a05c09a5c00e9600da540129400d9287f849004d7a0131f804c7201317804c5d012de80fa5e01297409a5c03e93804a4a01292404a4801290804a4101290004a3d84c57403959558554039510124b40d92981449404921016174058550120b41082501b1ac07c6a012dbc04b6e01adac04b63012d8804b4f012d3804b4d0125bc0c96b03259c0496301a53c0d94d01a52c0394901a51c0694501a50c0394101a4fc0693b01a4dc069330121bc0c86701a13c0584d01a11c0584501a0fc0683703607c0d81702e8f00583c0131b804c62012d3804b4d01e93407a4503e4f6101350160f4058350131bc04c6b01319c04c6301ed3c07b4b01ed1c07b4301293e0f24e01292c04a4701290c04a420125bc0496b01259c0496365053d8514b55051cd114301e4fc0793b01e4dc079330124bc0492d0124ac0492780c494049230121bc0486704213c1084701e0fc078370120bc0482d01209c1082504207c1081700e9220d2440265720b154026530039484fc5100394002290008b504fc97004a5801a95004a5082c93006a440131ea0c35e012d680db56012d4804b4d0129f803a7200e969532560128f803a3d0128f003a3500e8c803a3100e8c00497603e5780395a828558039520124d8039352844d00392e00e4b40483d0420d40381d0160560735c01ad5004a3c00e8e011a340128c20725802694009a4c04692006a4400e9000394880851009a5c00e96006a5403e94006a4803e901fe15c00e54004c7a00ede80fb5e820d695635603ed4a0625e01296a0525601294804a4d80c93003a3e00e8f403a3c0125f804972610569521560124f80493d0124b80492d0124b003929012488039210124800583d0160d40482d04209409a4e0269080496e0125898314a5405180793a01e4d80492e0124b40582d0160960025802694006a44808511fb244800d7006b540268f14f1540124b003920 15 32767 6 63 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x88d640bedece4ec297172b8129ad4ec8795dd9ad17554529cf549f221bd10d8086c0408b9d9ace12e66692cf91409c89da3ba5191309cb038581b820da0834e400680000 0x1f5f809d7d01f5d407d720131f807c7a01b1d803c7201317803c5a01b15809c5201edd807b75026d7807b5d00ed3803b4d00ed300ca490329040ca3901e8c40797a01e5d80995e0265480794e01e5340793e01e4f40793c00e4e40793200e4c4079300324b80c9220161340584501e0f40a83502a0740a8150371bc07c6702718d2136f00edb807b6b01eda807b6701ad9803b6300ed8809b4f012d3803b4b00ed280db4700ed1809b43026d0807a6b03298c0ca4b02690c0ca3b0228e40ca330228c52116f00e5ac0796a01e59c0796600e58c0994f0265380394b03651c039430265080793f01e4f80793d0324bc0c92e00e48c0c92202a1bc0786702613c0a84702a0fc0583d02a0dc0583502a0bc0381f02a0740a81702a0564546f9111ba4346d01f19e3a46502718e2746201ed9e423668e8d9409b4f904d3a2734d01e9ac0ca6303292c09a430328ee4023901e8cde02317405bc0796b01e59da916302653d8814b58051c0994301e4fd9a13d8fc4ec039398f84de3d13501e4cc039310324bc0c92302a1bc0786702613c0a84701e0fc0583d02a0dc0583502a0bc0a81f02a05c04d6f01b5b804d6d01317c04c5e01317406a6b01a9a406a6302e98404a5b01294c04a4b01292804a4601290c0696f01a5ac0696701a58c0495f01256c0495701254c0494f01252c0494701250c0b92f02e48c0686f01a1b80686701a1880485f01215c0484f01211c0b82f03607c0d81701b1bc06c6e01b1b406b4f01ad3807b4d01a9ac06a6301a92c06a4301e8ec07a3301a5bc0696b01a59c0696301a53c0694b01a51c0694301e4fc0793b01e4dc079330324bc0c92301a1bc0686e01a19c0686201a13c0684701e0fc0783702a0bc0a81f02a05c07b6a01e9a806a4a0228c406a3000e4c40892e0224b40582d01609406c6f02f1b807c6b02f18c0bc6201eda806b4a01e9ac07a6a01a92c04a4a01a8f40b96f01e5ac0796702e58c0d94f01a52c0694703650c089310224bc0892d0224ac0392902249e3912502248c0392102e1bc0786703a13c068470220bc0582d02209c0582503607c1281701f5bc07d6d00f5ac03d6901f59c07d6503758c03d6101adbc04b6d00edac03b6901ad9c06b65036d8c03b6101ad7c07b5b036d4c0ca6b0229a40ca6302298407a5b03294c06a3b0328cc0696701a5980696503657c0395b01e5680795701e558039530364fc0393b01a4e80693701a4d8039330324bc0c92e00e48c0c9220361bc0586d03619c0586504a17c078570360fc068370320bc0381f03605c06c6f01b1b807c6d01717c07c5701714c06a6f01a9b806a6d01697c06a5701694c06a4f01a93806a4b01a92406a4301e90806a4101a5ac0696901a58c0c96103256c0595301e52c0794301a4ac0692301a1bc0d86d01a1ac0686901a19c0686501a18c0d86101617c0d85b03615c0585301e13c0784b01e11c0784301a0bc0682b01a09c0682303207c0c81301717c05c5701714c05a5f01695c05a5301a93c07a4b02a90c0595b01654c0794b03250c0692b02a48c0585f01616c0585701614dcf04f01e12c0784703610c0a82f01a0ac0682702a08c0c81f03204c06d6f01b5b807d6d01adbc06b6e01adb406b5f01ad7806b5b01ad6406b5301ed4806b5101a9ac06a6901a98c0ca6101e96c07a5301a8ec06a3301a5bc0d96d01a5ac0696901a59c0696501a58c0d96101e57c0795b01e55c0795301a4fc0693b01a4dc069330324bc0c92301a1b80586c01f5be3a56e8a15b406b6f8ecdba2a36d01ad7e3b35e01ed6e3a3598c4d4e2d3528acd4406a6b7b89a40ca638e098407a5b03294c06a3b0328cc0d96f8dc5b40696b00e5a4069675985940d96300e585ce15f01e56c0795703654c0d93f01a4ec069370364cc0c92f03248c0e86f8d81b80586d8d41b006867016196340621e817c0785703a0fc068370320bc0d81f04a05c06d6e0135b404d6201358404b6e012db404b62012d8404b5e012d7404b5a01ad6408a6902298407a5901294406a390268c40d96d00e5a40d96500e5840495d01e564079550125440993d01a4e4069350264c40586d0161940485d01e1540983d01a0d406e7e0139f404c7e0131f404c6e0131b404c6c0131a806c6901f1a006b7e012df63237c012db804b6d01ad3804b4d01a9e40ba7101e9a404a6101a92409a4102e8e404a310365f40397901a5d4039710125b40796901e594049610265340694901a514099410124f4039390364d40393101a1f80587d02a1f00587501a1c80486d01e1940984d01a1140483d0160d404c5f01314c0ba5b02e94c04a4b01290e3015f03656e2f15703654c0494f01252c0494701250c0b92f02e48c0a85f02a15c0484f01211c0a82f02a07c0a8170135bc07d6e0135b404b6f01edb804b6d8b8db004b5f012d7804b5d01a9ac07a6901e98c0ba6101296c04a530128ec04a3301e5bc0696b01a59c0796301257c0495b01255c049530124fc0493b0124dc0493302e4bc0b92301e1bc0786e01a19c0786201217c048570120fc0483702a0bc0a81f02a05c04b5f01ad4c0ca5b03294c06a3b01a8cc0d95f03656c0d95703654c0693f01a4ec0693701a4cc0c92f03248c0a85f02a15c0683f01a0dc0a82f02a07c0a8170131bc04c6e0131b406b6f01adb809b6d8b0db006b4f01ad3807b4d01a9ac06a6301a92c06a430268ec04a3301a5bc0696b01a59c0696301a53c0694b01a51c069430124fc0993b0264dc049330324bc0c92301a1bc0686e01a19c0686201a13c068470120fc0983702a0bc0a81f02a05c04b6b012da806b69012d9c04b66012d5c04b5601ad5404a6b01298c04a5b01296808a5978c96004a5601294c04a5101a8ec06a3901a8cc0ba310125bc0496b01259c0496301257c0495d01256c0395901255c0d95501254c0395101a4fc0693b01a4dc0693302e4bc0b9230121bc0486701217c0485d01215c0585501a0fc0683702a0bc0a81f02a05c04c6701319806c65012d3c06b4e012d3404a6b0129a804a6601298c06a4b01a92406a4302690404a3b0128cc0496f0125ac0496701258c0694f01a52c0694701a50c0493f0124ec049370124cc0b92f02e48c0486f01219c0684f01a11c0483f0120dc0a82f02a07c0a8170131bc04c6e01b1b406c6701b19406b6701ad9806b6501e9ac04a6301a92c09a4301e8ec08a3901e8cc07a310125bc0796b01e59c0496302653c0694b01a51c0994301e4fc0793d01e4ec0393901e4dd2013501e4cc039310324bc0c9230121bc0786702613c0684701e0fc0583d01e0dc0583502a0bc0a81f02a05c04c6701319807c65012dbc04b6e012db404a6b01298c07a4b02e92407a4301e90404a3b0128cc0496f0125ac0496701258c0794f01e52c0794701e50c0493f0124ec049370124cc0b92f02e48c0486f01219c0784f01e11c0483f0120dc0a82f02a07c0a8170131bc09c6b02f19c04b62022d0804a6301298808a4301e90804a3d0125bc0b96b02e59c0496302653c0f94b03e51c099430224f40892f0224b40892b00e4a40892702e4940892300e4840486f02a19c0984f02a11c0883d0220bc0582d02209c0582502a07c0a8170135f404d7a0135d809d750131f804c7d02717804c5d02ed6409b5102ed2404b410129f803a7202697803a5201293803a4d01293003a4500e90803a4100e9000497e00e5e80497600e5c80995e00e5680695600e5480494600e5151914402e4f80393200e4b80392d0121340a84500e0b40a82500e074058150135f404d7a0135d809d750131f803c7a0131d804c7201f17803c5a01b15809c52012df804b7d026d7804b5d00ed3803b4d00ed300ba590269440ba4902e9040ba390128c40497e0125c80995e0265480494e0125340493e0124f40493c00e4e40493200e4c404930016134058450120f40a83502a0740a815022d000b924022d2004c6f0271ac0dc67012dbc04b6e00edac03b6a468d9c03b66012d8c04b62026d3c07b4e00ed2c03b4a036d1c03b46026d0c09b4202e9ac04a6303692c09a4388c8ec08a398888cc08a310125bc0496e00e5ad1a16700e58c0496202653c0994e00e52c0d94700e50c099420124fc0493e0124f4a712f00e48c0486f02a19c0984f02a11c0a83f0160f40a8370160d40a82f00e07c0a81d02a05c0a8150131be2946d0271ae2746a8c519e2d4668ad19404b6f8a8dba2936d026d3e2834e89cd340ba6b01298c0fa4b7c092409a437949040ba3b8988e404a337688c40496f7085adb316701258c0994f61c52d5e14702650c0493f6604f62513b00e4e6241378844d40493300e4c4a612f21048c0486f02a19c0984f02a11c0483f0160f40a8370160d40a82f02a07c0a817 17 131071 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x85b57b69741d69e95c374e77417436ab2c69207014af0b26002c 0x4d6f0135b804d6d012dac04b6a01ada404b67012d9804b63012d8404b57012d5806b550129bc04a6b01298c06a3b01a8e406a3701a8cc0ba310125bc0496b01259c0496301257c0495d01256c0d95901255c0d95501254c0495101a4fc0693b01a4dc0693302e4bc0b92b02e49c0b9230121bc0486701217c0485d01215c0e85501a0fc0683702e0bc0b82703607c0d81702f1ac06c6701318c08b6a012d8806b4a022d0804a6301298806a4b01a92804a3d0125bc0b96b02e59c0496303653c0694b01a51c0d9430224f4089310224bc0892d0224ac0392902249c0b92502248c039210121bc0b86703a13c068470220f40882f0160b4088270160940d81f04a05c0cb5b01ad5c04b5301297c08a5b01294c06a3b01a8dc08a3301257c0c95b03255c049530364fc0693b01a4dc0d9330224bc0b92b02e49c0892301217c0c85703a0fc068370220bc0b82703607c128170131bc04c6e0131b404c5d78d17004a6b0129a806a6901299c04a6601298c04a6101291c04a4601a9140496f0125ac0496701258c0494f0125340494b03652404947036514049430125040692f01a4ac0692701a48c0486f01219c0484f0121340484703a1140682f01a09c0d81f03605c04d6f0135b803d6b00f5a80dd6700f59804d630135880db6b01ad9c04b6301ad7c06b5d036d6c03b5901ad5c06b5500ed4c03b5102e9ac04a6303696c08a5903694c08a5101a8ec0da330125bc0496e00e5ac0d96700e58c0496201257c0495e0125740d93f00e4ec0693a01a4dc0693600e4cc0d92f00e48c0486f04219c0d85f0161740d8570161540d83f01a0dc1282f00e07c0d8170135be4156e8a55b64536b910daa4336901ad9e3b366012d8e2936101ad5e3b356908d540ba6b01298c0ba5b92c96a4a2599249624825601294deb25101a8edf123979c8cde62310125bc0d96b6d059c0496301257d6c15d03656c0395903655e4715501254c039510364fc0693b01a4dc0d9332a04bc0d9230121bc1086701217c0585d03a15c0585503a0fc0683705e0bc0d81f04a05c04e7e0139f404c7601b1d406c740131c804c710131c004c6601b19404b7601add404b6601ed9632364012d3804b4d01e9e404a710129a80ba690329a004a6601298406a490269040ba3901e8c40497d01e5e4079750125c40496d00e5a40d96500e5840994d01a524069450265040793d00e4e40d93500e4c40487d01e1d40486d0161940984d01a1140583d0160d404d6f0135b804d6d012d9c04b6601ad9404b57012d5807b558b8d5004a6b01298c04a5b01296804a5601294c07a3b02e8e407a3301e8c40496f0125ac0496701258c0495f01256c0495701254c0793f01e4ec0793701e4cc0b92f02e48c0486f01219c0485f01215c0783f01e0dc0a82f02a07c0a81701b19c06c6601b19406b6701ad9809b658b0d9004b4f012d3804b4d01a9ac06a6a01a99804a6301a92c06a430268ec07a330125bc0696b01a59c0496301a53c0694b01a51c0694301e4fc0993b0264dc079330324bc0c9230121bc0686701a13c0684701e0fc0983702a0bc0a81f02a05c04b6f012db804b6d012d7c04b5e012d4c04b5201ad4406a6b01a9a406a6302298407a5b01294c06a3b01a8cc0696f0365b40696b00e5a40696701a5940696300e5840495f01e56c0795701254c0693f01a4ec0693701a4cc0c92f03248c0686f01a1b80586d0161b0068670161940686201217c0785701a0fc0683702a0bc0a81f02a05c04c6f0131b404c6701319806c65012dbc04b6e012db404a6b01298c06a4b02e92409a4302690404a3b0228e404a330128c40496f0125ac0496701258c0994f01a52c0694702650c0493f0124f40493b00e4e4049374644d40493300e4c40b92f02e48c0486f01219c0984f01a11c0483f0120f4048370160d40a82f02a07c0a81702f1bc0bc6e01f19c09c6302f18807b6a022d0807a6b01a9a808a4301290807a3d02e5bc0796b01e59c0b96302653c0f94b03e51c099430224bc0892d0224ac0392902249c0f92502248c0392102a1bc0786702613c0a8470220bc0582d02209c0582502a07c0a81701f5f809d7d01f5d407d7201f1d807c7502717807c5d032d2407b4100e9e807a7602697803a5201e93803a4d01e93003a4500e90803a4100e9000ca3e00e8c80497e00e5e80797600e5c80995e00e5680695600e5480794600e515201440324f80393200e4b80392d01e1340a84500e0b40a82500e07405815 16 65535 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_18 (Nat.sub p 576)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x91d2d48e966474b123a5691caa802d7e3d8df1ec6e8f636c7ad9a3d69d1ea398f49dc7a4de3d26a00b5b8d1af468d663924b1a2618d0b6c681ba340d91a062005abc64df2218cf1795f8bcabc5cdb2218cd1636c88632c42dba216db10b4e885a6c428e621277109378891dc448ce2126a00b5387d1943c4d61b49d0da4686c9280296e1928af9a4f8591942c0ca1526af9a4e84caebe691df348d0813583d273e68f60d4890535e82d26414559f325702b5a81d2c40a97a054acf99277d1b5404511f449f0035c7d125bfa571fd0b8fa2477ed263eed51f9488fba647dc123e890df405efa0277cc9280294dea8dcf54627a9373d49a9ed2daf52667a9313d449401476f426474a37ba51b9d28c4e936a78d2c3a49b9e124ae926a77cb6ba4999db4a8ed92576c923a4989d247ae912b74893bac8e5d36d4e9a6f74d31ba449401466e236b73c3e388d9dc46b6e2359711abb88d55c44b2e223b7153a38a991c524ae2233004afb7718dbb4dcdd9666eca737c901bb28cdd93e6ec0a00256dac6ded636d6b1b1b58d85b5af8d635f6b1a9b58985b06e2d83596b0afb58579ad6d2d606f004abb545119e8d6d4134679a1b4a96da54a6d216c6793333c5b99e29ccf1466789f33c4f0012a6ce258629b7314da98a6ccc536265c92b149ad9348ac9a3d64c92b1498d8a472c7c6a63d34b145bd8b8e4c5a7162cb731459c0127eb7c6b5be31adedad7e69abf236609b53044b97e468bf1365fdb52fc4d16f6c6bbc7a5ddbf2f49f1776ecbc36a5dc9a2ded0d6f49cb796e5bcb32e29ad714c6b79465bc9f0024ed6d4b06a46e5ad1c9a91acd48d4b3c6c59d301a9199646bab2239352319a9189616b86a36b57dae1a8d8d5c4bcae12535135a989794c4baac2325312e298955554b8a623d530952984994c24aa6a6a5349ca9c5514d262a612435131a951a8d449c9f5724f9bd28c4d13e6e49f27e4f93d2835f1418c09f2764fd2e27c9c8d4486974624ee3825c9bd394b89726b4cabe2651c1328c09a3504c8be2641f12e4ce97a5c4bc9225c98cd44846a2414a5a9a5249d2904e6a240491bd2489f9252f89227635119a391e11c8d48e468471b5238da11c4d28e240350b7a291c9148e08a460451b9228dc1144e28a16e350b39a84f9112527cc6a43c949f31890d2b87c96b428ae214050f92c67c94c40535202989012dc8096a40e36202599012c47c9413e8af9f456cfc8d87e06c3e8ab9f454cf92806a04e3dc0a9dc56cf425a7a0153b8a99e4564ee0be779613bc2f1dc15cd409876239356351aa9ace84b874124355319aa930df6d47213437db11be9a8e08d87006c37d331aa904d64be6b25b366361b25b0d90d86b25735c921ac94cd54806a0420049b954dacce69a6713633db519c4d0aa6c66614c2a9231545b8aa2cc642592ca2f987178c34c26196e30cb616515cc14ac5925b2f92b17c8f4b24a65b56e2d9b516c9b8b92485b26a2d93316c988b2496591362c825164118aa2a85514e2a89f15696cad47a55a532ac9b1540500126643c6f29ca290f18c876d443a6e21d3510e998a124a43a6227d3510e9388749443a4626c9290e908872de4396e21cb1126de8934f449a7224cbf10e53c886f44427a23c921109c8882fc44a6a224b5112588890dc4405c21ca38024bc852883ec631f5a10fa9b87d2dc3e9661f4a70fc9007d28c009231eebe0ccd9c7926a33359199aa8cc964752c83316b1cc9a0e4d64662ce37a6b1bd318cc5546d2c83313b1aa340d49006626e3312f19cb20cc48c010be2f36d18c9a8bcd845e4c22f16d1789d8bc4dc010ae2e25812db7096d984b4d62c12512d318968e44b2de2a27112cb389e9ac504b82812413d318964d44c6f42627a12c978020fc4926a1546a11c9a8551882a4d6221351052e0849404124a152630a92087d1a02a2de1cc720e638074970394e2151670c93586a93035248192630ccb08645982a29a15b7a0bd2e0569e82c4d41616a0acae0544bc0106e10b6a085370429982149c10a4608dbd04251c2124a0082f05db583c4d0176c60ba4605cb702e5981729c0b94605c9f00207c026d601363009350244f0024c40124a0262f81316c0c4c00616c0262b814920098a604154009210048c8022de01167008a50045180102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 588 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 588 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 588 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 588 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 588 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_18
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [14, 1]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3940592256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3940592256)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3940592256) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88287

theorem PEqualNP.Outside.L_meta_88287 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3940592256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3940592256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88287.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3940592256) 12 PEqualNP.Outside.L_meta_88287.root_lb PEqualNP.Outside.L_meta_88287.wg 17 rfl PEqualNP.Outside.L_meta_88287.wfits PEqualNP.Outside.L_meta_88287.weval
