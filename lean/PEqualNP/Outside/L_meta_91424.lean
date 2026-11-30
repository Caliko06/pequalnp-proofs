import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91424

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

def m_0 : Nat := 0xaaaa000000000000
def s_0 : List Nat := [0x2222000000000000, 0xa0a000000000000, 0xaa000000000000]
def g_0 : Nat := 0x22a000000000000
def ep_0 : Nat := 0x28000000000000020800000000000002200000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0xaaaa000000000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaaaa000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xcccc000000000000
def s_1 : List Nat := [0x4444000000000000, 0xc0c000000000000, 0xcc000000000000]
def g_1 : Nat := 0x44c000000000000
def ep_1 : Nat := 0x48000000000000040800000000000000000000000000000440000000000000
theorem epk_1 : ep_1 = edgePack 0xcccc000000000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xcccc000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0f0000000000000
def s_2 : List Nat := [0x5050000000000000, 0x3030000000000000, 0xf0000000000000]
def g_2 : Nat := 0x1070000000000000
def ep_2 : Nat := 0x60000000000000000000000000000010200000000000001040000000000000
theorem epk_2 : ep_2 = edgePack 0xf0f0000000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0f0000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xff00000000000000
def s_3 : List Nat := [0x5500000000000000, 0x3300000000000000, 0xf00000000000000]
def g_3 : Nat := 0x1700000000000000
def ep_3 : Nat := 0x60000000000000012000000000000001400000000000000
theorem epk_3 : ep_3 = edgePack 0xff00000000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xff00000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xffff000000000000
def s_4 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_4 : Nat := 0x177f000000000000
def ep_4 : Nat := 0x68000000000000060800000000000012200000000000001440000000000000
theorem epk_4 : ep_4 = edgePack 0xffff000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_3
theorem sub_4 : ∀ b ∈ bds_4, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_4_1 (Nat.sub p 32)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 43 bds_4 (dagTraceF m_4 s_4 6 f_4) (cur_4 0) s_4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_0 : treeBlockF 0 32 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 43 (dagTraceF m_4 s_4 6 f_4) cur_4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_1 : treeBlockF 32 43 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 43 (dagTraceF m_4 s_4 6 f_4) cur_4) = true := by decide +kernel
theorem nj_4_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 43 (dagTraceF m_4 s_4 6 f_4) cur_4) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_4_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_4_1 h1 h2)
theorem nc_4 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 43 (dagTraceF m_4 s_4 6 f_4) cur_4) i = true := nj_4_1
theorem lb_4 : LowerBin m_4 s_4 g_4 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xffff00000000ffff
def s_5 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_5 : Nat := 0x177f000000007fff
def ep_5 : Nat := 0x68000000000080060800000000080012200000000020001440000000004000
theorem epk_5 : ep_5 = edgePack 0xffff00000000ffff g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 7, g_4), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_1
  · exact lb_2
  · exact lb_3
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_5_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf05be037c06f01de01ba07602ec00d801ae075416a80d501a8075006981ce0b9c033806681cb0596032c06501ca019207102d6187f5a53580540001 0x1c12401a02401c23401a23401e34401d12801b12400282801902401413001212401001401213401013401424401313c01113400281800f01400a12000813400601400812400612400a23400914c00714400281800501402123f02023b01f23701823301713f01613b01513700e13300d12f00c12b00b12700412300283f00283b00283700283300282f00282b00282700282300281f00081b00081700081302c34f02b34b02a347022343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300394f00394b00394700394300393f00393b00393700393300292f00292d00292b00292a00292700292600392500312400092300284f00284b00284700284300283f00283b00283700283300282f00082b00082700082300281f00081b0008170008130ee45f0ec45b0ea4570dc453002b5f002b5b002b57002b53002b4f002b4b002b47002b43003a5f003a5b003a57003a53003a4f003a4b003a47003a43002a3f002a3d002a3b002a3a002a37002a36003a350b023400295f00495e00295d0af15c00295b00295a00295709915600295507515400295300295200294f00194e00294d07414c00294b00294a00294705714600294502d14400294300194200293f00293e00293d00292f00392e00292d00085f00085b00085700085300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081d00081b00081a0008190008180008170028160008150020140008130008118af34f8a934b88c3477ff3437f624f7ea24b7b724772a24371923f70723b6a82376182335ed14f5c414b55614746d14343a13f40813b35613726a13322f12f1f312b0f012700112300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081300001f 15 32767 7 127 11 2047 24 16777215
def cc_5_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe017003801bc1de06e0748ba40d206807305980cc065072037c58ec1ab4c826012c112108823c21c08c085822420240100080001 0x1e0923a01478268e84d1f1223d13c7626802061c80a34120642681805190920612468468cc53188a200818600292c8fe511dc923784467044fe009dbf13770266dc4bdb095b51275e246020fc041d8083701066020bc041580827010460207c040d808170102758d3ea9a5d4347986860a93c152582a47054860a8fc151d82a37054660e53c1ca583947072860e4fc1c9d83937072660a4bc14968292b052540a49c1493039255c2480248c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081b0102e0204d089220124526807c491411a261343c248900d0e09228344362487049131a21b1243402890d10c80a29454054709c8d01c9c25134302480a0e1181a1e230 13 8191 6 63 11 2047 19 524287
def cc_5_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6263031818c0c605f125a8927460a2050047043609908c025822a093085902c01600a0440420010007043801810228100080001 0xd08d2f8a2009340a02970532d8a200818b4029a8d2b49a36824ece4959891b092102a3e0547b804e6f098b712dba252d4496c8908083d0106a020b4041480825010421317b9a2d72456098a5c4d7b81ad6f356d66a40ad3815a681a4d0549206914152082a3d054720a8d415188194d07292065141ca08393d072720e4d41c988292d052540a4981c92d81240109a021240422808410107a020e4041a80831962492849299a049124a4469404d240924e0348c24948d12289246124a068914492200a4e344860294d150151c51234072713c4d21092008389a069208c23092440248c469108d241a2471288a248020a218123e130 13 8191 6 63 11 2047 19 524287
def cc_5_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b026c09a06602980260097064857a6136d25a08c221087c21e046c3171058114083080b04281090424009001c207001c006040450100001 0x7b1203213479014791247b2347a14c5f14400818780148f23f8e23b8d237872338613f8513b841377f1337e12f7d12b7c127771230083f0083b00837008330082f0082b00827008230081f0081b00817008139834f9734b963479034302a4f02a4b02a4702a4302a3f02a3b02a3702a330394f0394b03947039430393f0393b03937039330292f0292d0292b0292a02927029260392576124009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4701b4302a4f02a4b02a4702a4301a3f01a3b01a3701a330394f0394b03947039430193f0193b01937019330292f0292b02927009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b446a1246e3406912402b48681246712402b5004b40661245223450134651246d034630146d344620146e45402a3851234039384f13461124008386c03402a346523002a38461246302463234653446412845124008286202432124 14 16383 6 63 11 2047 20 1048575
def cc_5_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406a03501984a4a2b9d502a414e123110847c23c09c08a10500280130488444020090007822851400a004821c20e00604282005 0x9e13c9d134008189c01402b4e02b4da824d69245a723da6239a5235a2231a1149a01418613d9f139841359b1310084d008450083d00839008350083102c5e02c5dae35d01b597235501b51ad34dac349ab345a934102a5d02a5902a5502a5102a4d02a4902a4502a410395d0395903955039510394d0394903945039410292d0292a02926039259a1240085d0085900855008510084d0084900845008418f1248e124953408d12452234501348c12492034523448a124503448a1248901492344880149545402a389423403938931348712400838910348c230461248902446234892348c3448b1288a1240082888024831303c124100143c13410134832448213c811340081880014 13 8191 6 63 11 2047 20 1048575
def cc_5_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7169c0a2167459d02683980a504920a384842a1008401f0846d87a81c086c1190858314083080b042c00a042800a0024104141000010000 0x7d1545d1446012c029200c014bb2307c154bd14c351340b014b82447b14434124b60240a014ba1445c134090143213408014b82345f1445b134070147903406014b6234780445a03405014bb344b925cb72547715459144029285e12400828b502404014a114ab31466013ab21360092e0092d0081d00815da34fd834bd7347ce343cc24fcb24bc9247c1243bf23fbe23bbc237b42330294f0294d0294b0294a029479a1460294576144029430293f0293d0293b0293a0293758136029352e134029330292fb112e0292d0084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b0081a008170281600815030140081304b4f04b4b04b4704b4302a4f02a4b02a4702a4302a3f02a3b02a3702a330394f0394b03947039430393f0393b03937039330292f0292b02927009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302c54a8124a712402b5ca612401c5001b40a51246d344a30146e45402a38942340393893134a212400838aa03402b4402a4c6323465344a41288a12400828a302483244009443b1340f014 14 16383 6 63 11 2047 20 1048575
def cc_5_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x812bca19e4cc1612b0056caaa6502a68d2c48e4460a1110047843251884b48505280119478a3c01b18c885482620f202a8102004 0xd0124df04c6d0440183c24034de454cf1240485caa0540184c6c0440183c23034e856402b48e534403a48e2244ce2340496ca91640195c6b1540194c02948e01440194000848dd044008182201402b44a715402948db144681342101402a34a61546714402938d913420014d63400295869154a5144661341f014d423465144d2134d00341e014a4144641341d014461341c014d43448a144451341b0141a024d234402a4402a3419024630341a024d0344a30446203419024d6454d5238d3234a21546114402938d113400838cf0341801402b4486154cd14441134170149f15440144a112c0292016014c8240ca15c841443f13415014c52343e13483124c3024140149e144c7134130143c12412014c52449d1443b134110143a02410014c32449c044390340f014c8354c624cc42449b1543814402928a012400828c20240e01402a347e15437144c01340d014 13 8191 5 31 11 2047 20 1048575
def cc_5_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x880386048483828480847e847e807d827d807c827c807b826e1b5a282f562d83280b2683210b1f83198c1803130a130010850c880c800a050608040400080000 0x40055007268ff01400d200068c005280fc134015180064c00324001a4000d1800a501f826802b4000ca00064c00325802b4000d200068c00527003a4001ca000a9000528001a4000ca03e0d29ee68cf624a7a92300a8f80747202a3201d1880a8c1e8294f314600c9f00e4e4032640393100c980064b80525201922014908064800107a00835004168020940103a008158d22d46515a2e6b51435601da700ed36264b51125600d2700a9240348402a4100d200068fa2047201a32869188068c2162b502156808a700a525fc28402941014a03f44f5f6274fa1367c89abc84d00725c0392d004268021140107a00835004168020940103a00815f722ffa516fca8afda453ec9af812d7bae6b7d535aea1abf2cd5b846a604b52e09a7806d3b7e697bc34add9a3ec0d1b4e68601b42d212f80a96f3c4b59b257c492b00a94f0c49e02a4bc01255f491ed448c02a4301d1f80e8f80747b6615f01cadd6c56aac2af2f15601ca9cac53c072972014a8d8a3bc4518072860293f0149f00a4f40525e0292e01c9580e4a4052460292201c90ac0480010be0085b0042b80214c0109e0084b0042380210c0107e0083d0041d8020e40106e00835004198020c40105e0082d0041580209c0104a008230040f80207401036008170040a80204c058a801b486d8923688d0092d8ad164024ae00a561de2a80295000ca61c4510010302c014015ae00ad11b2248d8234024b62b0590032b87015400ca600a521da288019400040c0ac050058a001b50749a03a1141ae468eb16c014b41c8590052c00495c558aa006530de288008181500a39c8d1c8268df034731a238c911ac468e915c370aa006531c2288de0440040c0a4051a8468e714c290a200206050028e64546991a012571282a80194c288a20020604e028d4234720a6140510010302601471a2a34c8d0092b89315400ca613c510010302501400d1a0064d1a42482403470a2a00ad500568801a3400c9a3444900107023034 16 65535 7 127 11 2047 21 2097151
def cc_5_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c510a0233d624b5160aa25229510a1f23a4650b91702e050c98912202310510a01222404086204800800000 0x64c00d2800638015380174000e4000e3001d4800f5c017588fb5400f508f34800f408ea5c016508e24401d4801d4001d2801d207b144015300165001550841447a93400d2000e308c134829348224400d4401d248b0148aa50892447b954819447a23400d3000f4000e3000f5000e50892447992400d3c01d288795401d248701401630015408613483a34833440164401e348502401740015408382482814832308214084b50843447ba5481a440164c01e38 11 2047 4 15 10 1023 20 1048575
def cc_5_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x94025009209ddb7605d027305bc46d09b406c05b006b05a426510f683d00e44360cacb2b00ac02a04a0227048c422048021c106c1006c000 0x25200128c00569c03b49015a100ed04056813f24d9b122cf88f61046a0494e01ca481250807282039400249f00a4e40926402931014984f44aa7824c0084d004228020f40106a0081d0040a80ad00052a13a1449a91a4d0d100748802a349c01200ed0007281350249980a4d08c264281373509b1a23d49526248803c5e01e2ed54d76326ab5334da81a2812978054b204a520152880a9400949d4f24902521530904094814b23aa491b520578052b345152014a880a5428829b4214aa08a3500516762893913a9809b00e4b80725a0085d0042a8021340108a0082d004128020740102a01a4000d1800e501f826800a4000d1800a5025c6b001b5000da600ad223e68801b409692a00a922584892214401c9000a480072a1241440149000690003460029407e09a00ad00052a12414400d200068c005280fc134014944a8d6a526ac01b4e00da14a096a4e4ad2624a9292300e8f80747a0395a918ab4885180728b2113e01c9e80a4b8072520292201c9080a4800107a00835004168020940103a00815 14 16383 6 63 11 2047 21 2097151
def cc_5_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1c82c6191b9008c288280466d6226015c25a15244a44624604604033c23823042c22c02c02631e4183104084004000 0xa8c0052815e13401494012d78096a56534ab21a358c96ac44ad6124ab012300e8f80747b5f15601caa80e52aba28d5c13e01c9e80a4b8072520292201c9080a4800107a00835004168020940103a008150052e00e4a001490029480162800e9400548003958025b600ada2b46c802b60ac9ac012d42b04d802a60ab92a00e560072a00392801c904f855005280039300252055051266249322340249a00e492a402951250a511a4d8552622680493c01c94538510072494d0149e9220125000948004a30025a8012d02944893c144015ae00ed200728947134a300a00a9400748002950a18a200ad00072800293001528012900052a1431440162800e540052800493c0162800e9400548002948 12 4095 5 31 11 2047 21 2097151
def cc_5_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xee16a37405904c60e10b003704b02560aa054049c14e027012c392149024811833d41e00d085c31858c006002c10e20604204004 0xa48014a4006d70076b11f35400da85fcd200368002a48015205f8570072a0f91440149600a481f02880393001d2800e5426c288f713400c900068c2f42693303400d224c85100524978024bb9285d0911ea2a93114400d183d04d00368001a3000da8006942e8488f312400d1e00a4b2e24a802924b801200ed30054796d1540149a5b0052f88b57b456bc9ad5d8d580569c02b4dba92d5cc9580349c03a4900d2100e9040348001a3eb911c8068cade46201a30b00ad4c055adc29c03949b58a100e504072812d13d9289d3e84da3826af21340149700a4b40109a008450041e8020d40105a008250040e802054074a002a4001ca850c510014a004a40014a85a4da0096c004b5c015ac568d50056a1682640152c59c952be2a8039200149000e9400948002950a18a200a480072815e13401528012900052a143144 13 8191 6 63 11 2047 21 2097151
def cc_5_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b6e2428709e8d7809dc17509d017011b046a09a806a019c365098c25f117425d017405a0cca83200bc3242c90024008821e10741026c002 0x96bc04b52d19a5688d1b424ac02a550152568091b3e47c02a3db18ad50855a502950b1460149f00a4f40525c039290149100a484052400083d0041a8020b40104a0081d0040a8029700547800a58014ac012db0076d15a36401db0674d60096a002a58015286705b0072c1401540149600a4827e2a8039400149801290332289050240251a4104d00524997024cb12863c8d2102a9031340251e00a4b32648802924c90120129027a28804a4002518012d40096818f2449e0a200f1700569802944c609a62c050058bc02c5dcd1aedecd573069b953450252f00e964094a403a5101d2801293b2849204a42c8920812903204758e236c68af00e567142a40395101ca85a0536c429541146ab8a2cec5124e275021360149700a4b4010ba00855004268021140105a008250040e8020540348000a3001498620d60036a001b4c01da447cd1003681822447e8aa00e5230e2880292001ca84e85100348001a3001ca03f04d0052518535ac21ab006d380368402a5ac192b6089180548b8123e0151ed8456a722ad2614a7d8a300a4f80527a0292e01c9480a48805242029200041e8020d40105a008250040e8020540149801a3c 14 16383 6 63 11 2047 21 2097151
def cc_5_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f60bbeae6ae0ae0aa2aa0a24a019e19e09c19c069a6806045e15c15255205014652ae2a02430eb0e00e0064022001 0x68cd6b206ad8834dbf9a281297b7c4b5bd2560252947c91b6a48a01a3e01d1d00e8d8034656515aa58ab4b85363c28a0292d00c9480a494032420083d0041a8020b40105200825004108020740102a01b5cda9a46b8d023a4b97e15c5e0906e4170010a004b50025a063c9129428800a4c00526002d30098bdba45adc22b01314b6e6b5b6356da9a76a8d37444b58e256da1276cc936c82b549156d90a76c45340109a00849004228021040107a00835004168020940103a00815d612a6bc93176261a90245c8902e048003699ac344b892243c5116e240b602000da66a4d12e04890e0445a8100071735c8a96f354d69366ac9935449802a3c01d1a4345516826003928014920020a35004804a500052000a5034c6d004b60025ae00ed62b46a803b50d092a510590072b1a51540149000e9400948003950a18a200e5021826802928 12 4095 5 31 11 2047 21 2097151
def cc_5_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804a8e5032428664019fc2eaa7502bf944ca0150028013089614b0250528061a3001610ac254125292809023e5117059828200a 0xef22a0068c005260d0010ee22a33c043c8ac801b4cf19a4784d100368002a48ef92200e523ba288ce1200042476c113b06d004b60ad1aa59c9534a2a8cc120e512a7611b3a68c9943640252600e8e0054614f1646589800a4b007241a635dce9aae14d2aea68d5a256e992a80693b7c495d624600d2100a8f80747403a36015195a4576b22ab2a14a898a300a4b4072520292501c908020f40106a0082d00414802094010420081d0040a812db3a66b1c9350ac1366705b19224000a5c00e28006d02e846912134005ae003173a68bdc545de91ae806d67706aa01b51e89a6f40d179e4bdce25dc211d5cc8db9a2bdcc15d9489d4444d8010ba008590042a8021440109a00845004168020940103a00815e512e71c91190261c402463090314480096b9c7354c992a53855188240c3020025ae710d53244a94d054610100131b3928c991364e412e7189538a49802a3c01d1a5305918226003928014920020a386049c035800da847cd1258489871445f8906bc913808b9b5454b91aa0069300747002a30880aa2f84c00525803920 13 8191 5 31 11 2047 21 2097151
def cc_5_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf041e003c007800ed07da03a81f481e7058e82990abcf5602ac014c1a803431a84050801f833c065e34bc0158421141e482430303050206080c00003 0xf17803c5d814d7401b597f0d5401b51810d360334573897402a5956895402a518089360124500e5740295900e5540295100e5240394100e4e9ff13600e4b4039250021740085900215400851002134008450020740081500ed4004b407dc51000b400068c00394000e90004b407dc91004c5e7f5169fc456013149fb35a7e8d5803b4e00ed35b324d0069251f245006905f923d7e08d40395a7d85580194d00a5240194500a5040393900e4c40392d00e4940084d002124008450021040083d0020d40081d00205404b5e714d695a356012d4801b4e6a8d291f346006d0802a5a68495802a4a60891800a3e0028f40395a57c5580394a4885180293e00a4f40292e0024a40292200a484029200020f4008390020d4008310020b400825002074008158b117e2945b89d15e1d45386cd7c02b5b864d5c02b5385cd3c02b4b854d1c02b4300e97c03a5b00e96803a5783895803a5300e93c03a4b00e92803a4781891803a4300a8fc02a3e00e8f403a3700e8d402a3300a8c80395f0125780395b00e568039577f85580395300e5480394f0065380394b00e528039477d451803943006508039377d04d80393500a4bc0292e00a4b40085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b00209c0082500208c0081f0020740081b002064008170020540081300204401a5c00e9015415400e50002a4066455002940012db1d1364012d71f23587c4d5004b5066099002a587c09515316400e561ef15436848001a4c0068c11814400e4c001a305e851002930006d71b7354006d31ed3487b0d1001b405e495002a487ac9111715400e521ea144360481972445e08d1520444580d1963545dcd1001a5401291003a345445511514400a4900082879c091e44507a0db1be3686e0d91e6360012d71d0354006d31b634400a9a17b2646549517624400e5a1191645405511414435c48001b4c788d11e0244778510d612077011001a303544c001920350481e245434c481e04540068c003930 15 32767 7 127 11 2047 22 4194303
def cc_5_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x840bcade40e0970032ad940b895c028ad440a014e126852489012dd9680b405812a1148494848109d84802400c3060018c082002 0x21f45489959002b48890d1003a488889100194c00e52220144006500008488781121126400e9621c2540125b202164012570039587385500395000ad421a26c00e982102540125b00396856859003960012572011546844d20925400e92218244006571f9154006530039486cc5100194000ad021625c00e942082440065700395847c55001950006531f81446084d00394000e541f713400e50002c5000a9000395050c49003b4c00f17803c5d850d760c35584cd361234500a96402a518449361024583c5780395d0125380394900e5080394100e5000393a7d84d95f12600e4940085d0021540084d0021140081d0020540193000e542001440064c002b4000a8c0019403f049001a3c83516a0c45682cd6a0a35600ed3803b4d00a92402a418248f60823500e569ff15681c5380394d0064f8039390064c8039310064c12212600e4940084d0021140083d0020d40081d00205401c50006d020013400314002a4000e54001b4000694200244 13 8191 5 31 11 2047 22 4194303
def cc_5_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3016602a84d500a609460e605cb8197012e02384c7008a090e0df0596cf2d005a00904920024003624680868d080a0e041410280040206040018000 0x23f36400ad623e3540129b23d26401297002a5873095002a5000b14002a4000e5414312400314002a4000e5423b36c00ad823a3540129b002a6856899002a600129723925400e5415f1240068c23735400ad22363440069723525400693002a486c491001a4000ad0001a3000e500fc124002d0002a300065023335c00ad423234400697002a5847c95001a500069323124400e5012212499d17e6445b98915e5845300ad7c02b5b00ad6802b5794cd5802b5300ad3c02b4b00ad2802b47934d1802b4300a97c04a5e00a96c02a5a00a95e4725600a94c02a5200a93c01a4e00a92c02a4a00a91e4024600a90c01a4200a8fc02a3e00a8f63c15f00e56e3815700e54e3414f00e52e3014700e50c0293b00a4e80393900a4dc0293600a4cc0293100a49c029267d04940085f00216c0085700214c0084f00212c0084700210c0083f0020f40083b0020dc008350020cc0082f0020b40082b0020a400827002094008230020840081f00206c0081700204e1326400e9622e2540125b204164012570039588b45500395082c95003a488ac9100195c7ec5500194c00e5222a1440065000295889914003a68830992122548289122816c00e5a1fc16400e5800495c80c5500194c7e85122534488c9100194c8845121f0440064f2254540064f2234540064d2214540068e001934 15 32767 7 127 11 2047 22 4194303
def cc_5_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d0668399065c297025818b2e2c08a062028705b1b6c01b006b05a42680535b4d013404a0d24147089e027009c0270090323048420180001 0x68d25e4540068d0019380064f25c4540064f25a45498559002b4897cd1001a4c00a9225d2440069000394896c5100084896411002a4000a9424223400ad3002c5e00b1765735d944d565634d954d165425e00a97404a4e00a92402a4200a90402a4000a8ea4123600e564039518fc5363a14500a499a112500217400855002134008450020b4008250068c002a5092491001a3c94916a51456940d6a4f35600ad3802b4d00a96a4825693893802a4d0068f802a390068c802a310068c00394900e5063713d8c84d4029266084940084d0021140083d0020d40082d00209401c50006d0249234006d0001a5092491002c5e00b1764c35d006d6645355006d464b34d928d1402a5d00a96402a5500a94402a4900a90402a3a9208d9cc15d00e5655a15500e5463d14d8e45140292a00a4980085d002164008550021440084d0021140082d00209402b50012d024224400a90004b4090891004c5e91916a4545601314a4435a90cd5802b4e00ad3402a5a90495801a4d00a92401a4500a90402a3900a8c5b114d0065251f1450065063513d8c44d40292a00a4980084d002124008450021040083d0020d40082d00209402a40 14 16383 6 63 11 2047 22 4194303
def cc_5_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd501a8074816900d201a2074406801cb0b96032c06501c80590032006381c6038216a4c3e2d26ac4c009800e891d003a005048981061a02140400001 0x27c1309e8492780149e84d2781349f09127b13c9e44d0018189dc052721209c04d0060149c0490061249c88d27114c9bc510018189b80528923fa208ee87237a008ce7f13f9f84ee7d1379d84ce7512f9d04ae731279b448c0183f0060ec018370060cc0182f0020ac0082700208c0181f00606c0181700604c01b4f006d2c01b47006d0e9424fa4c92e92247a2890c01a3f0068ec01a370068cc0394f00e52c0394700e50c0193f0064f40193b0064e8019370064d8039359b04d00093300e4bc0392b00e49c0392300613c0184b00611c018430060fc0083b0020dc008330060bc0182b00609c0182300607c0081b00205c0081300717c01c5b00715c01c53d50d7f5235bd40d5f42353006d3c01b4b006d1c01b4300e97c03a5b00e95c03a5300693c01a4d00692c01a4a00691c01a4600e9171624400e8fc03a3b00e8dc03a3300657c0495e0065771515c00656c0195a00655eff156006556db15400654c0195200653c0194e0065340193f00a4f80193db684f00193b0064e801937af44d801935a544d0019330064c80192f00e4b80192d00217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081a0020640081800205c018160020566b01400204c00811958d9002b589a4d5004a6c92c99004a5c00a9626825400a9425035400ad22663440069724425400693002a4899491001a4000a9626145000ada251364954d524f34498c9b002a6891499002a600129724a25400693243244980d1001a4c9789125c14496811260454 15 32767 7 127 11 2047 22 4194303
def cc_5_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe02f003801bc1de06e07683a05a0c23b51028413e11b10d026022e09508a024821440a005002410e107003801810c0050400a000 0x152244a8c9e5424d0008314f8140d090064490062481a234a68a6532510008314c014ac51fd608eeaf46f54233a9c9fd4c4eea526f4f133a7497d384ae9b24f4b9230021f8010ec0086e00433002178010ac0084e004230020f80106c0082e00413007a7803d2c01e8e00f43af127d7692eba48f592430071f8038ec01c6e00e3300ea780752c03a8e01d430069f8034f401a7600d3a0069b8034d803a6b4b134002998074bc03a5601d2700e9180113c0089600447002218010fc0087600437002198010bc00856004270021180107c008360041700209cfe4d27e28948a409f49a5208d27c26947124a30124f4492904893c9349e89251c912792693c024a31224ee0d2916a800e4ca3d224ec51003a5146924006145160928646142124a08125088d28246943344a14945064900185140824 13 8191 6 63 10 1023 21 2097151
def cc_5_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ea289d3829814812010f827423809a08c825c21e40f007803811810c006002c11600a0428a1400a004041040800400104080001 0x5a092acf48d6723eb311959653aca29564946b10a15864fa9c2754d936afc990034b801a5a0042d00212801074008320041500208809d7ad96b56c356013a9003d3801e9400f46007a15ae97ad64b56aa56b452900393801c9400e46007210038f801c7a00d4d006a500351803a8b5f14400a9e8074e402a6a01d3100e968074a403a4a01d210021e8010e40086a00431002168010a40084a00421a9c9a54c512b948152934ae11a5484d2b62495a024a8892570912a126951124ad9225424d2a00495a244a7c1a572d5001c995ba44a78a20074a2b524800428acc1255c8c2ac24955024ab11a5548d2ae68956928aac920010a2a904952130a8892540052a226950134 13 8191 6 63 10 1023 21 2097151
def cc_5_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f06685826156d2da0ac229089c226048c31f107811c08508130448112004410d103010c003000a082800a00241041410004001000400004 0xb7c925c28d2e0299669440020c5bc052f547f7a23bbcd1bddc8ceed27f7613bbac9bdca4cee425f7192bb8893dba48c0087e0043b0021b8010cc0085e0042b0021380108c0083e0041b0020b80104c01e9e00f4b007a3803d0efe49f7ea4bbf123dec90c01c7e00e3b0071b8038cc03a9e01d4b00ea380750c01a7e00d3d0069d8034e801a6e00d3600e9adb84d000a6601d2f00e9580749c03a460044f0022580111c008860043f0021d8010dc008660042f0021580109c008460041f0020d80105c0082600f4f007a5803d1c01e860164f00b2580591c02c8600e3f0071d8038dc01c6601d4f00ea580751c03a8600d3f0069d8034dc00a660152f00a9580549c02a460044f0022580111c008860043f0021d8010dc008660042f0021580109c008460041f0020d80105c0082600e34b40a25a8902cf26800e48b2c9a59451001ca002640b249a5708d2c82695b124b4c1258c092d348962834b51aa003932b74896214400e9456a4900085169024006925904c0322481a234b34a20014926e02800d38a889258c052c626964244b1c9e5424d00083162814b08a65825100083160014 14 16383 6 63 10 1023 21 2097151
def cc_5_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46c1a8a6490a22845f25e1705c161509404c521354d0340c1288a024490204350c0300840200000 0x2ed26976144bed205d64d2b846975134ad8925f0092b848974134ad9225d04d2e70497c244b981a5f6d5001c997d244b94a20074a2f924800428bdc125e48c2ac24941024ab11a5048d2f268978928bc0920010a2ef04975130a88925ce052a226973934ba9225d24f2e826800418b980a5c2480322696f814 10 1023 4 15 10 1023 21 2097151
def cc_5_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd70b4c4d10b344c32b0c0c302ec885d97685b09681580954353092c84b011c447011c047011c04311081420104141010404004ec52750027 0x321349c00531e234b34512c11249bc052df0340180531c234b78112c00249b805321344c7c9731d254b74552bf1340064a2cc1240020a31b0249b40530e24ac6491800a3e0028f6ce12dc604940082d0020974034fcfcd2f3d347cd4d0f3324fcc492f30247c9c90f2623fc908ef22237c688cc0194f0065340194b00652801947c0051801945b70510019430064ff1713e0064f40192f0064b40192b0064a801927af849801925a584900192300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081a00205c018160020566c01400204c01b4f006d2c01b47006d0c04a4f01292c04a4701290c01a3f0068ec01a370068cc0394f00e52c0394700e50c0193f0064ec019370024cc0392f00e4ac0392700e48c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c01c54c1c4d3061340069730514400714002a40c104d2d3244c080d2d4354006932fa244c0451003928be449000828c40092f2344002912ab124a040930b128c2849000828c2409001b44006532c6134b209130313cba04d000818c0805001b4e006d370e249c34906f523dc308e6f3235c208c70714db3c5170613dc144e704135c044c40084d0021140083d0020e4008350020c401c5e00717401b5d006d6401b55006d4401b4d006d2401b45006d071425d00a966d825500a9471324dc4892711245c3c9040395d00e5640395500e5440394d00e5240394500e5040193d0064e80193600e4d70013400217400859002154008510021340084900211400841 14 16383 6 63 11 2047 22 4194303
def cc_5_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1a972ae50c4780ae25a2ac932a58c658a3015d3355646c09622b14e89490a17a24a4446a0d010a0d418003 0x33c340cf8572f3144abc49287014ce48d2f2134ab849337034a180530b144cec49285014ab049284014ce4d130a144aac49283014a08092aa014cdcd1309044a04092a9014cf11533a238ce08d3081540064e30d134aa049000838cd80d280014006d130615400652334144b2c4927f01400649305154b284d001928cc84927e014cbc90001958b3c55304144b244927d014cb48d2c8144cac493290249f005303144b1c4927b014a884d27a014cb4912e8144a84492790149e00532b244006510019249dc052c60349e005329244c08112c50249dc0532f354cb89332c244c04552c41340064a32a1240020a3280249d8052e4154b384f001930b0c49275014006492e3154a704d3251249d005321230b885532314ca6c49273014c78912e11440d04931c0249c805320144b0849271014 11 2047 4 15 11 2047 22 4194303
def cc_5_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x86828680860186008581848282846ea843d642033c8b3b03358b34032e0c2c83278a27802505210821001e851a8818841488148012050e080512048102840005 0xed0001d2035d0146b6028d708c1ad0a035f3506bc6883cc551ac8a2003c5e0078ba012d7800dac804b520036a2006d40025a737a349009684ddcd04025a037625e0034b2dcc94800d28801a506e449adc0929b792336e2456d848800e8f801d1eb6a15d2222aada0535b28a2b6313d29226ad844b5ac09280085d0010aa0021340042280083d00106a0020b400412c0745f0098bd01516e01a2d4024577f68acfc914c026293ef35f0036b6facd69f41abbde3560036a600ed3c01da7003b4d7ac4bef4496de492bbbe25377a49eee0935db125802a4976a48e6c0915d6921802a4100347eea08f5d211dba123771c46a0068cdc50af80395b7002b4dec55dab8ab00395300329e00653800ca680193f00327c00e4ec01c9c80193300326400e4c58b09823012f0072568184a88d8938f112600724600217c0042d8008570010a600213c0042680084b00109200211c004228008430010820020fc0041e80083b00106e0020d40041980082f00105600209c0041180081f00103a00206c0040b80081500102600715000d243341346664880125b1898b200495c0032b0d5455000ca800293c5ae2680020614a00a001a5c003468cc85119892a00496c6242c800a5316b0a200293c003270d4c4d000c9800081852602800714000d2834f24069c6a0cc0911a88b60019685b02c8006580024ae311154005278b544d00040c29201469a468d28491a281234c34465e488d248d1a78ae2d4154005278d1c4d1a201a000818522028cb48d1a68a62b8144001030a40051a61aa32c2440092b8be85500149e2b7134001030a3c0519691a34a14c56c2880020614700a3493546584880125717c8aa00293c56a2680020614680a002a3465626800a491460123473540034a800a91000d1a32a1440052480020a14581232913468a098b4c1100141628c0246886a8ca05100242e310054005078b480d00141628b02469c8c8006d71a59aa327254007470d208d0024b630f164005298b445100149e00193868c2680064c00041c343034001030a2805000da22f5154682288ac44914480a30c15461c2780064c158092288014 16 65535 7 127 11 2047 23 8388607
def cc_5_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc62c22ba4a0d9c29c09c09639229209208c38447e37646e466466031b3002c22a12622411c41441401020e10a2081004 0xb5c00e4e000b4800652001c5000ed4001b4000e56004c6c0071a37f4640071837e4580131437d36c006d837c35400e5600395000e4e00393001293003a3800e8d379124de009001b5c00ed2003a44dd449374024006d4003b4000694371244006d0003a400068c001b50012d0001a50dc491001c5000e94001a400128f001c5000ed4001b4000692001b4e00ed2401b4200ed0401b4001293803a4901290803a4100e90004a3e0068e404a320068c401a30db45375e145dac4f512135d904b54a125002134008450020f4008350020b400825dac95001a4000e90004b40da49135b02400e8d35a13401249367024d98d435e2544f04d359124d90d1004a40006d0001a50d889135d03400e9135c14400649360024 12 4095 5 31 11 2047 22 4194303
def cc_5_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8109f447c05e827905d447309bc46d09b406d01a836809a0068019433da0f403910d832b2ca81261098025048c21f107811d046c2006c000 0x2a303d849002b5000a943982443d44900192000a8c39c124d6c0d002a44d6851001924e6809002b4000a90399250e60910f3154d6451002a3c0064b3952540064939402400ed300193ce4455001924e40053a045ae7d15b9e35ae74d5802b4e00ed2402b4200ed0402b40e6c96b9725600693801a4de588f802a39e4c8c802a3100a8c38515ad6055b9214e00e5278f14200e504039400064f80193d8c84b60812a3e44991c1253c84900084d0021140083d0020d40082d0020940081d00205403b50006d0003950dc451000b50012d0001950e351a004c6001317001c58dfd15001c50e30d9001b58e2cd538415400e4c00193000ed4004b40006543711440064c003940e0849001b50012d0001a50dc491001a380064c001a30e084d004c5e01314b8935ae20d5803b4e00ed378724d5909178623de148d78415600e5578314e00e5340193e00e4e40193200e4c40193000e4ab81126002134008450020f40083500207400815 14 16383 6 63 11 2047 22 4194303
def cc_5_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d649aa4c12229104881cfce416c33319980c44610b0056cab41552a3b91c08e04512204a76520252110c5d62a21310334104004 0x3c8364f1c97002a58f1495002a50006933c3244c9c50003928f0449000828efc09002b5c00ed2001b40edc961b4254e58913261400064f00393040449004b40d90513bc45aeed15804b5eee8d6bb9356012d4801b4e00ed2803b46006d0ba724ae8c919b423647c8d78715ad8c5580193d00a4e40193500a4c63312d4744940084d0021140083d0020e4008350020c40081d002057b4234edcd7002b5047c95231244c90503a512400b1711e35c6d0933b3240e8857322130ec4953b424cc844c3af024c7c4c31e12000a923b1244e548d31d1304004931c02000a923af244e508d31b0303fc09002b58eccd5393344ec89b3b02646cc97001a4c00e9131a1403f84d00392800649000828eb809003950d8851001928eb116bab456006d6baa356ea4d3801b4d00a92402a410068dba6235e1856b611560065380194d0064f8039390064c8019310064c20912a3f44980084d0021140083d0020d40081d00205402b4000a8c0039403f049002a4000250001930e9cd7002b5000e97002a5847c95002a50e98910019403ec4d003928e9449000a4c0068f000b4800692002c5c00f1611f45400b143a324c00a90001a3c0068c3a215c00e5400193c0064c0fa12400e4c0f812400ed4003950d78510f7124 13 8191 5 31 11 2047 22 4194303
def cc_5_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb46d03603b00d41670f3038c3ac6d506a814839e1c236100f846853011782ac44e2154878c30316089084801830c0030c102002 0x1c5e00717404b5e00ed6404b5200ed4403b50012d3be7349012d0be4341012d03e325de7c957da24df28917bb23d6d88d7e215e00e567df15200e54403950e305378814adbc51b7c145db05100193e0064f60a12a4504980085d0021540084d0021140083d0020d40081d00205402b5c012d03d814400ed4003950da451001a30006d03d825400690004c6cf7519004c5cf71163db454013143da364006d63d9354da059003958f5c5533313000a8e002b4000e5010c124e708d0019400064c002b58688d539b344f5497002a58f5095002a50006933d3244cc45010b13400e4a3d2124f30d139a134d9c1110a014f2d15002b5400ed13992440128d3661540064d1091240020e3cf03400b14002a50e608d10812441c05004a340064d106124f300d3cb34063c8d11214440c493d046cee91a1b8464f3918004c5cf3515001b68e7cd93ca354f2094002a486389139723400e5a111164d945533013040849002a48f18913c4234cbc4c3c2124f0009001b40cb850002930cb4483c6254cb04c002b40f1095003940f08950019400064c329020f0095328030 13 8191 6 63 11 2047 22 4194303
def cc_5_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x8704306180d9a6c03411a00ce1660b095802b654d726812867eb3b21d04e043bb1b10c8831a1420a005001c60a203101800c0003 0x317200a2f3f845d8006bcffcd75ff12e802a593704aa00a945ee926bcd24575647ae748d5fe8af3fc15d4182544644980042e8008590010aa0021440042680084500107a0020d40040e8008157f46b8fd88d19e0a03f4034674260ce44c00262e3f64547cc6a8de45519c0983370300098b8fd1151f29aa37805466c0600135b1fcab23e44647f06b8006d3001da23f72387ea468ddc5919a8a00039380032680020e1f981a004b50001680006901f8a34004c600098b800f161bfa2a003c507dc6a8dc859001cac3f015400326000ed40025a00039506e22880064e001c981181240098bc013149f71ab001b557da69c006d35de1269b724500347afb08d5c48ad37015600329c00653400c9f0039390032640064c400c9820b12a22e24c0021340042280083d00106a0020740040a800b5c003698002d6000d2c004c6c0078d0dfd19001e303ea4580098a0006d6000da83e916c0072c0db855000c9e0019300096980064f1f311a0019347ca06800e541b68a2003c5c003698006511f08923e0014 13 8191 5 31 11 2047 23 8388607
def cc_5_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a848a808a01890288817b1b7b007983798079807803682057a15780578057805603560054835401530243201bcf18861801130a1300041e0106008100010000 0x1c5000368000e541b889a0039400072a102c49001da6003c5e0078ba006d6400da8c1f34d83c68b0749749492ac1c24d83648b06857801cae80494e00729200e50801ca080394070826c00e4d401c9540a1260010ba0021540042680084500103a00205400628001b400072a000b140015201241240078bc00f175ff9ae801b596fe6aa006d460c1a6c1734582c4ba00a9660812a802a5182a49b05091401cae8019590072aa00654401ca480394100727a00e4d401c951231260010ba0021640042a80085100109a0021140040e8008150098bcfe1169bfa2b004c520036b4fb8d58005a7000b4d36649a00a9248f922802a4100347ae988d401cad38415600329c00653400c9f0009390032640064c400c9800392a24424c002134004248008450010820020f40041a80081d00102a00e9400252040b1440014800068c001ca000394000948102c510025af41135a8206ac012d4800da71aa34a23e68c006d0a0792d40e25681a49503091801d1f003a3d0072b502855801ca680394500527a0064e40149a80193100725200e4840041e80083900106a0020c40041680082500103a0020561c22f801c5b86c8ae00714e199afc3035b85c6af090d4c00da7c2234b84068e006d0c01d2f803a5b0074b400e95e0c92b003a5300349e00693801d26803a4700748a00690c00d21003a3f00747600e8e801d1b92023600746600e57c024af00395b0072b400e55e098ab0039530072a400e51e090a300394500727e00a4f801c9d80393a00726f0244d801c9980293200325e0064b800c9680085f0010b600215c0042980084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041380082500104600207c0040e80081b00103200205c0040a8008130010230191a00263037f4547166a8fc0551a00983fa35480cad9005591f3a32004b5c007690006d01bd0b233f14000327800e4c1f8a2ebea4556fe6ad004d5400da7003b4a00768c006d09d6126b9e24577447a00a8e60211a802a3171a2badf855400c9e80393900326a00e4c50689511a12600109a0021140041e80083900106a0020c40040e8008150098d9005161fca2837d36c7d22d8cf44c0005ae000b5c 16 65535 7 127 11 2047 23 8388607
def cc_5_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3017e12f01d88b629ec401644ac804e169c01380228945008a00f049d812e1a5214a00930226004a049009083210040045458a800c1218000458001 0x714000da00039506e226800314000da000395087c8d80071821ea2a004b6c0036d0dfcd9000db0004b5c8786a800e541c209a001c5f0038b600716800e2bc6a4560038a6006d7c025af001b5b0036b4006d5e341ab001b530036a4006d3c00da7001b4d8c64bf18096e2e12bc5225300349e00693400d25801a4789448a00690c00d1f801a3d00347600a8e400d1bc432350034660068c61f8af80395b8762ae00e54c00ca580194a00729200651c00ca30019430032820064dc00c9b41213546825e00e4ac958938039230010be00216c0042b80085300109e0021340042580084700108a00210c0041f80083d0010760020e40041b8008350010660020c40041780082b00104e00208c0040f80081b00102e00204e0f932003a588724a80125b20c0b200495c0072b0ffc55001ca8001c5086e4d800e9820f12a00496c0072d0dfc59001cb000495c82e2a8fb85120e132003a5886a4a80125b20a8b200495c0072b10d055001ca81282440074710c88d0014a640f14400527800e4e21889a0029300032b10b4d4001d341292648364a849c8d2178b60039688202c800e580024ae4141540052790384d2161a242a2340052790a04d21301a00293c8586a800a532151aa0029248506a80069300149242635485a8c8006d72159aa003a3885246800a4f001c9c4271340052600020e21281a12624400747108c8d0014a640d14400527800e4e0d509a00293000368108497001d281252340052b800e5608f8aa00295074c28800a4f20609a003940 15 32767 7 127 11 2047 23 8388607
def cc_5_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f80f59b985cc06507203843c00de0af01741a45d2029014029e0ce066832c260db001800b825c02d055062a01208900480009 0x36900071400152844c2340038d11411922fa2a45e36c0036d1120d9000db0004b5c8ba6a916c94225922002a388884691689100151c4582348ac2491500922d12a002a34005689160950014a40029288ac4a800a4e22a12a45b3640034b916495000d26002a488ae48800690001c9445512400105114c0900152844c2440034780068c000da0001a5089848914516a2822b001b5a89e6ad138d3800da6c4d25a8964ac00693800d26801a3e0054720068c800d18801a3000729200e50400c9b3a613546e25a4b44940042680084500107a0020d40041680082500968111491000d18001b500096811149100262f44945a8908ac01314800dad44735600369a006d2400da2801b4188c4b511095800d27001a4d00347c0068c8d88a680294923e28a00a50400c9d00193646c25a4b04940042680084900108a0021040041e80083500105a00209400da04424640038b1105150025b64403640096b8006d61fe1aa001b50 13 8191 6 63 11 2047 23 8388607
def cc_5_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd01fa03f00fd81f60bec03d807a81f305e603cc07901f201e207b02ea18a75aa359400a80035366a005500a011400280050005890b0016000848002 0x47d1340202691fc9123f09e47c1340070311ec0523b0904741348e40291d0492390924762348ea2991cc51001c0c47101491647f2288ee4491bc8323390427f2044ee4009bc7a1338f225f1e04ae3b893c7012300707e0020ec0041b80083300705e00e0ac01c1380382300703e00e06c01c0b80381300969e012d2c025a3804b4300949e01292c02523804a4392c47f2548ee4a11bc8c23300729e00e53401ca580394a00728e01251801ca2c6f14400128600e4fc01c9d80393700726600e4bc01c9580392700724600e13c0042580084700108600e0fc01c1d80383700706600e0bc01c1580382700704600e07c0040d80081700102601317c0262d804c570098a6012d7c025ad804b570096a7550d3ea91a5d50347a8468600e97c01d2e803a5b0074b400e95c0252b003a55a2c4a800e93c01d25803a4700748600e8fc01d1d803a3700746600e57c024af00395d00729e00653801ca6d1514c00729600e52801ca3cff14600728b37051001ca180194200727e00a4f801c9ecdb13c00727600e4e801c9bcbe13600726b25c4d001c9980293200725e00e4b801c9680085f0010b600215c0042980084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103a00206c0040d00081900103000205c01c0b0008158dc02800204c00408801b4c0038bc007176361af001b5d00969c006d2400da1001b410036811ac9762812ac6724d8be48a0068f62391a8039590072a31085361e8a28019367dc26a0021740042a80084d00108a0020f40041a801c5e0038ba006d7400dac801b550036a2006d2400da0c6925d0054b312095401528c6524d8ba48a0068f62791abfc15d0072b2dfc55401ca8c4014d87828a0064e800c9b00085d0010b20021540042880084d00108a0020f40041a801b408ce8c80071623322a004b6c8ca6c8012d7000dac4643540036a1134d50015a44463440034b918895000d26002a488c248800690000da0445234 15 32767 7 127 11 2047 23 8388607
def cc_5_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe407203883c40e00eb169b09ad4a0a4051047843a09b08d026022e095086903401a00c0450428014009044020c50600300102002 0x93a4924d92493e8d24f14c938510004189340525923f9628ee582379548ce5493f9504ee539379464ce5112f9424ae5012793248c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c0274f009d2c02747009d0c0264f00992c0264700990e5ea3f9788ee5da379668cc01d4f00753401d4b00752801d4700951801d45930510005430074fc01d3b0074dc01d330074bc01d2b00749c01d2300113c0044b00111c004430010fc0043b0010dc004330010bc0042b00109c0042300107c0041b00105c004138f25523c1549268c23b9549249123b144920492470248e84d2492348e65123a1349208d2399448e40d2472348e211249b4400997248a548e055001d2891e49001c2891a0924423090c4914102490c8d141234910d124392890a49001c289080923f9308fa49008014 13 8191 6 63 10 1023 22 4194303
def cc_5_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xba7b41b01a829849418c28818027c17425485405405014824804414404012c52c02c02812802412010c50c00c0081002 0x275e005d6801756009d4800f4e9b4d2a6cb46003d080265e0099680265600994a6c24e9ae92a6b2469a490801e3e0078f401d5d007568025560075565f9540054f401d390054d401d310074b401d2900749401d210010f4004390010d4004310010b40042900109400421944552509549748c2501549729124f94496e4925a82493a4d25ca349385124e93496e8d24e1449360d25aa349341125d3440099725c25493255001d2896c4900042896809257a30558492560245588d25623495ed125712895a49000428956090419300784d0081341069125313c94a4d0004189480524f92093a4d24d814 12 4095 6 63 10 1023 22 4194303
def cc_5_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1659869b50683f08f423b08e81370ccc43204c022820a0027048c42204841210084021008401d107011c007001a086801a006411414014 0x271a349c4532709440010626f8149ea8fe7a23b9e68de77a339dc4fe7693b9d84de739339cc4be7292b9c849e6f1230010fc0043b0010dc004330010bc0042b00109c0042300107c0041b00105c00413009d3c0274b009d1c0274300993c0264b00991c026439fc8fe7ea3b9f88de7b23300753c01d4d00752c01d4a00751c025460075166e94400150c01d3f0074ec01d370074cc01d2f0074ac01d2700748c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c0274f009d2c02747009d0c0164f00592c0164700590c0163f0058ec016370058cc01d4f00752c01d4700150c01d3f0074ec01d370074cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c01e3499c5526aa3099a55001e3898e5526315400390000e3098a5525ca449885125b9249a8092610349a88d2608449aad100265c970952601540074a25b1240010a2698240784d041a449a04d0005248f605001d249884826593c9944d00041899205001d2893a4d261014984492622349865324e144001062608149a293a67a4299c8ea66a3699853a5414a94e51a6414298e4fa6313a98a4da601320074b801d2d0010b4004250010740041900105400411 14 16383 6 63 10 1023 22 4194303
def cc_5_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xb06b1a4a548ca12805e25a16058151541414c4e5380e0344b22c0b02845514050104220801104001 0x2731549ca5527da309c85525ca449c65125b9249f00925ca349c25125ba349c2512700349f08d26f8449f6d100265c9f49526f1540074a27c9240010a27b8245e48c1562345048d1793449e44a2789240010a2780249d64c01e1249d2052749349d69127513c9a04d0004189d00527192093a4d27001493a49270124 10 1023 4 15 10 1023 22 4194303
def cc_5_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7074c4d10b344c32b0c0c302ec885d97685b09681580954353092c84b011c447011c047011c04311081420104141010404004ec52750027 0x8e40294788d001c9a0039248e20293080923900a51c234a040693040923880a522344a424b947c952808a24c01340072514744900041451b0248e0028002d38005a6d0e23da3246b3444f68c09a80083d00106b504d3e9f9a5d3d347a6a6874d093e99125d30247a504874988fe9211dd23237a3446600e53e8b8a700394d00727e00e4f401c9d80393a00726f4004d801c9acdd13400726600e4bc01c9680392b00725400e49e5f89300392593024800e48c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081d0010360020680040b80381600102b1bc05000409801b4f003696006d1c00da1804a4f00949601291c02521801a3f0034760068dc00d1980394f00729600e51c004a180193f0032760064dc00c9980392f00725600e49c01c9180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409803b44a0e2a941855001d2650515400568000a8c2820aa4d4234a04089354d100252e4fa254a022a800e4a27c892000828a20048bc8d100051a4ad12490804942c4a285092000828a1204800e8d001c9e4c212498846940c532708a2000818a04029438d3a869a150c24e9e84953cc91a84121003a3e00747b41c4f66689ad0612da0a2534104968089080083d00106a0020b40041480082500104201317800e2d001c560098a4012d78025ad004b560096a400ed3801da6d1424d00549336491401520d1323da244734448d68791880395d0072b401255801caad0015400329a00e52400ca280394100727a00e4e401c9a80393100109a0021240042280084100107a0020e40041a800831 14 16383 6 63 11 2047 23 8388607
def cc_5_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01ad732e60c6784aea5b2ae936a42c718690c1f2b95720d8da13045c4a91051f134a644a28e612a18c21004 0xa786814f85727989a4b01249120294e48d17909a4af124a6e0692200528589a53b12490e028ab04924300a539344a142692b44924280a2820249580294dcd128481a4840249560294f11529d11c538234a1028800e4e28689a4aa1240010714d80d24180a4d114c0072813b84d2660924820140072493b45125409a5331249020294bc902988ae4ec13494e2492000529611a4eb1341062494a80923f80a52e1349962491f80501e09247d014a584893404d26509247c0149d2048040052951224e80349920491ec052979aa52d24ca5648939c5126409a00392899e2480020a29481247a01400746941851001c9c52713498e2491e405001c9250514498c26800e4a292892478014a4446000e522668a250413498a2491dc052901224c4134a3c2494700923b00a5031349862491d40524e892474014a404693844d24e092473014 11 2047 4 15 11 2047 23 8388607
def cc_5_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xf205e403bc1f780ec07d607a416e8c87ad080de45bb036b16d00d7062c834f149e01282a10842007a14d441884291052009028e080a240a141008004 0xabe46947c50000e2855d2340072a156c8d000ca8004940a380615648d28d820561344ac04d80069a2af132001a600094b95709528d0a8003928ab42480020a2ac012003c5f0078bc00f176e19afdc135db7e6b6006d66df1abbfb355b6c6a6006d44025a7db334db5e6976b0d1ed11a2804b43b424bf674976cd92d802a59b344ae72c956c9129802a5100949f638936c5125d87247af848a01290eba91fd6e23bac446f55c8cc024af80495e0092ba01253c024a700394b00729200e50c024a1003941a2c2810ec4fc01c9dc1913a6f626ed5c4d801c99a3812f0072568384a8ab09392f12600724600217c0042e80085b0010b200215c0042a8008530010a200213c0042680084b00108e0021140042180083f0010760020dc0041980082f00105600209c0041180081f00103a00206c0040b80081500102600ed100151c527154a4c4c8006572898aa00194c00729155451000ca000293c9b02680020624b00a001a4c0074694945529213200195ca242a800a5326b8a200293c00727154c4d00149800081892a028006d000152054f230a9c68148c992a88ae0039589b22a800e54000ca65111440052793584d00040c494014a9a489528492a281254c354a444a95248d2a78a64d514400327951c4d2a201a000818926029480912a689e4b9134001031248052a61a251f2540032993e85100149e4b81340010312440529012254a13c96e2680020624800a549344a3e4a80065327c8a200293c96c2680020624780a001a44a3c288006492470125473440034a800e91001d1a51d1540032480020a24681251c144a8a0793500d000c1648e024a8868946c55000c2651004400507934c0d000c1648d024a9c8a8012db2a59b251a2640074715208d000cae50f15400529934851000c9e003938a8c2680064c00041c543034001031230052870a6003940a182692c84924580a003a349e82895004d25889248a014 15 32767 7 127 11 2047 23 8388607
def cc_5_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x99025836ea1b026b05ac0680d9c1640d5cd55095015401443500534340350004000f043228b842d04a44251090120107040a48106010c001 0x57f1340092495f80500162f003c590058a400f1440162858635dad26ab614d35e69a2804a5e0094bb61093801524d8124200548200a902ba11d563236b002bc00e566be8a90039510072a0012538024a6c1b13a6ca26c8e84b5080951401262ae24a4ec4900042e80085500109a0021140041680082500103a00205400da057713400369000714001ca83621340034615dcd1000d28004a400038d0ead192bda2a57a36c0036d15e4d9000db0004b5caf06a9498541b08a2003938aec26800a902b8092001a480058a000e5409d092002930ae048800a540024a0002b683086c95d0d52b9936002a68ae44c800a9800252e571254a482a04e44d001c9456f124ad0689594511b001a138014ace8a800ed50015a2564254003468d7c5100249a1371240010715ac0d001e280039506bc2684d84909a80a001a340092684d0492b401a5673402e84885284d09889235d024005468d704d002492565024ac8680e609109e09a359124ada8d95b11a0dc23256a4600098b95a515000db439d364acc6a800a9a0b9932563254ac246148c54001ca41491446b02684c049000d2c55f254aba489488502ad8925590240038a148454000ca0520130 14 16383 6 63 11 2047 23 8388607
def cc_5_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x9603c79dc2e266b335819c8cc1650b0157c2b454c725852c09222ed9700a884e31c58d0860416d09103881440a0050010c004000 0x162f003c5a0078ac00b14ad01aed9f355ada69a006d26cf1a2801b41b1a4b5624958e792315a24500929a00a524024a280294183a274da84d91d8969581250010ba0021540042680084900108a0021040040e800815b32489670db0015b015a2644724a94c8542c5892002d6c2b28d873c972cc12858816ca60281664972cb11a52f140b280494b450296098002a58b2c4a960c912958a0147124a5406000a962ca12a582244a52080518090015b4598364b026a87389b00252e003a54b2e499654912940a81451340072500124900041459302400725000e541b489a59145e0098bb640d75ee9aa804b4db1e68a00a96401528804a46b1848a012578024ae80494e00729201250801ca0803940838274da04d9088951441260010ba0021540042680084500103a00205401628002a400072a050c49001528000950007281634db0015b0003a6c0054d05689900153058c2540092a05084d001c9458b1240016b800ad300062c003b58005ad800f5a0ad2b2002d60b124b800a94002526004a40b102d800e580024a600494028224800e5009f892002a4027c24800ad300249e58323400924960809001e2e00494c 13 8191 5 31 11 2047 23 8388607
def cc_5_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a8009c126c19a0654594063c5813a0017e098db63017c45c0d44b4f093424034f823e00f803b0ce423708dc03700d030ca008a0200002 0xeb637e46c8006b96f0d42d68b653d140b7a6b96e88d29e0a05b8034a742814e44c000dac5ba354b546894e0501ba89a5370300036b16e0d52d49a25360406e80680071a2de2325a84547fe6d8012d7001daa5bb238b724694d4541b98a20039380092680020e2db81a003938007280550492daa2f004c5d0036b2006d44025a35b1345b404ba74495402526db42450092bc012574024a700394900928400e50401ca041f13a6e426c84c4a8a989300085d0010aa0021340042280081d00102a00714000da00039506e2268006d4000528003a40b648d800718001db6001b686fe6c8006d82d89aa0049506e028800e4e2d809a000b5c00369800316001dac001d6c007ad0dfd59000eb05ae35c0036a0012d30025a05ad16c0072c0012530024a036f1340036980124f2d511a004934b5206800e541b689a003c5c0094980124d2d28925a40140038bc00f16400e29003c510038a0012d78025aedab34e0036936a0d0800da0801b40b4e4bb5a4956cf9269d0245af647b5988d6d30af003959b462a400e54401ca800494e00929b0f44f60f09d36e1366f826adb04d1090951501260010ba0021540042680084500107a0020d40040e8008150058d800f1600262859c26839e4c96109529a0a800494c00728052049000da036b134 14 16383 6 63 11 2047 23 8388607
def cc_5_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8881820d7f857f017e027e007d817d017b837b807b01758b6521650063836380638062035220520052005200508350804f033f2017cf128a1280039e03010006 0x1ca45dc3400074b0590951c2922160234bbc2b800e562e50aa0039500032997345100149e5c6134bb66a97648d000c9e5d7134baa068006532ed9a200195cbb2688006492eb9a2001a5c003249754d12ee22a004b6cbb46c800e8e2ec11a00193c0072717584d000c98000838ba80680031780062ebff35d0036b2dfcd5400da8804b4db6268a7389740152c95a2550054a2012936c612280495e0072ba012538004a480394200728200e50001c9d38413600725457c4980042e8008590010aa0021440042680084500103a002054005a8001b400072a000ad000151815e1240038bcfe1169bfa2b001c52ba26b5740d5801da7003b4db9e49a00a926e5122802a41b9c47b7348d401cae80395500329a00e52400ca280394100727200e4c401c9515d12600109a0021240042280084100107a0020d40040e8008150014a000a90001ca8001a40003460e084d0015af1c535a2b46ac00ad4800da75cb34ab9468c006d0ae492d5c8256b8e49571891801d1f003a3d0072ba00e55401ca538114600527a00e4e40149a80393100725200e4840041e80083900106a0020c40041680082500103a0020540262fdeb45bbd28ae01314c025afde735bbca6ae012d4ef11a7ddf34bbba68f74cd0c01d2f804a5e0074ba00e95c01d2a803a530074a400e93c01d25803a4a00748ee0091801d21803a3f00747600e8e801d1b95b23600746600e55ee90ab00395500729e00653801ca580394a00728f73051801ca180194200727e00a4f801c9d80393a00726f7144d801c9980293200725e00e4b801c9680085f0010b600215c0042980084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041380082500104600207c0040e80081b00103200205c0040a8008130010220071b001e2c004c50b806d1000d92d59aa54115000929800e501bb09a001c5e0078b400f15800e295b235ab5c6ad000d19bf9a2d9025db0a4ab5b493401524dc224500548201253400ca48049450032830f84f5be89aa1412a2aa24c0021740042a80084d0010920021140042080081d00102b6f4d12e0236001c606fe6c90f0d529f8a85b0134 16 65535 7 127 11 2047 23 8388607
def cc_5_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9056c0ed40d982b2035e0e886ce859d0138066c0cc0397032a0a5404a018916753ce80188931004c2c9800e891d00242c4800900091212002400009 0x12d02fd122002b500054a17f091001520004b40bf84880068c000da8001a50bf44880131b300a32004c5cc008b17fd150026285fe3640036b17f4d52fd932002a58bf24a97dc8c2fb12a001a48be84897c8492f80125f6234003688007152fa11a0019580032717c88d000ca45f0234bee6880129b2fa932004a5c0034b17cc95000d28003928be22480020a2f7812003c5f0078bc00f174025af804b5d0096b6012d5f0a9aa804b5300969e012d34025a5801b4900968f84cd14025a1801b410094be0129740252d804a57c1e4aa01294c02527804a4d00949600a92402523e0c24500948600a9070391fe0223bbf046f7b88cc01cad80495a0072b201255c024ab0039530072a201251c024a35d214587e27e00e4edc509b80393347825e00e4acb30938039230010be0021740042d8008570010aa00214c0042780084d001096002124004238008450010860021040041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204dc492a003a48bd8488006572e88aa00194c007290fe051000ca0004c50bd44d800e981c412200196c0072d0dfc59000cb05b1154003299740510b1922003a38bd046800a532e48a200293c0072707144d001498004b50bcc4d800e980b111a00296c0072d0568590014b058c1540052797204d1c312a003a48bc8488006572e70aa00194c00729178c51000ca01612440074717848d0014a65c714400527800e4e2f009a002930 15 32767 7 127 11 2047 23 8388607
def cc_5_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x99809901988196058a1873ad48d6480148003a9b3a802aa02a012a0029021b9b1b801a820aa00a010a000a000a00058905010500050005000089008000010000 0x187809003012620134c3e09987411000c1661c024c5a47f8b08ef1591be2423300327e0064ec00c9b80193300325e0024ac00493800923be007f7540eeac81bd44033c4605f8880af10813e1b02300303e00606c00c0b80181300369e006d2c00da3801b4300549e00a92c01523802a4300347e0068f400d1d801a3a00346e0068d80151ae1a23400146600653c00ca58019470032860064fc0049d8009370012660064bc004958009270012477bc13eea025d58047a860860060fc00c1d80183700306600a0bc0141580282700504600607c00c0d80181700302600717c00e2d801c570038a600ad7c015ad802b570056a6006d3c00da6801b4b003694006d1c00da3002b45d1468800697c0252f001a5dd124b800696c00d2d001a57cfc4ac0069572e92a001a530034a400693c00d27001a4d00347e00a8f800d1edee15fba62b755c55ea10a980194f00329600651c00ca180293f00527600a4dc0149980192f00325a0064ac00c95003929cb825000649c00c93650125c5c24800648c00c9080085f0010b600215c0042980084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041500082900105000209c00c13000825c3204800208c0041080081f00103600205c00409801b4cc2e8bc013174025af004b5d00969c006d24025a1001b410036818589770092a804a4dc1a48b82c8f6ff11a8039590072a201251ad88a2c4213d71826a0021740042a80084d00108a0020f40041a801c5d0078b200715401e28804b5e0096ba012d38025a161425d0054b37fc95401528804a4dc2048b8288f6fe91abfc15d0032b2dfc55400ca880494a00928d1044f5c589a80085d0010b20021540042880084d00108a0020f40041a802a3c0054a17f08d30922f004c5dc226bb804d54025a6e103450094bc01297402527002a4900948400a9040152060623abf646c00e56401ca8804946b1828a8fc4b4b409280085d0010aa0021340042280082d00104a006d02fd11a002c5d0078b200b15401e28e0e35d0036b37fcd5400da8804b4dc1a68a0129780252e804a4e0094858148eafc91b1cc15d0052b2568554014a880494a00928c8f84b4b389280085d0010b20021540042880084d00108a0020b400412801b40c168c80071630522a004b6cc126c8012d7000dac6083540036a000a903031b2002b58c0a6a80129b302132004a5c0054b180c95001528003b5c 16 65535 7 127 11 2047 23 8388607
def cc_5_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xacc5602a83540a80d306885440982ca0a3091418a04406104e881b68d006803011410a00482240120080418a0c00600204004000 0xc9e8ff2723bc9a8df23233c7a4ff1d93bc724df1b133c8a4bf2212bc8649f1f9230010fc0043b0010dc004330010bc0042b00109c0042300107c0041b00105c00413c7a8d31db44c6a4c31ca34c685031aa44c6e4f25b9340010631981493a49319014c6a8d27093493849318814c644d319124c668d318944c6cd131a2540035327c9440054f25b13400106318014003d3c00f4b003d1c00f4300593c0164b00591c016430038fc00e3d0038ec00e3a0038dc00e360058d71f2340018cf1e14fc7452f1c147c5e50c00d3f0034ec00d370034cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104f15230c5249313024c528d313234c54d1000d28c5049313828c4a09310020c3c0d003014 13 8191 6 63 10 1023 22 4194303
def cc_5_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2206d59a16405805504540150054015005010f143b04e42129c48012004410f083c00f003810e00341081420008001c107001810504005 0xccad1331a540035327d1440054f25c1340010632f814003d3c00f4b003d1c00f4300593c0164b00591c016430038fc00e3d0038ec00e3a0038dc00e360058d736a340018cf3594fcd252f33947cbc50c00d3f0034ec00d370034cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c00f4f003d2c00f47003d0c0164f00592c0164700590c00e3f0038ec00e370018cc01d4f00752c01d4700750c00d3f0034ec00d370034cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c19124cb49101a1340014930e024cae5332b1440010632a814ca492aafa46cb68fb2ca32be453aec94aab651aa4942cb04fb2213ac864db2a1320034b800d2d0010b40042500107400419001054004110034932934400349000f4d003d2800f46005d1729b4400997b28a5aabc9580265200393800e4a00391800e420058f80163a0058d801632be257aec15aab455aa415200353800d4a00351800d420054f80153a0054d8015320034b800d2d0010b400429001094004210010740041900105400411c988c325124c9009325234c908d326344c964a3249240010a3238240684801912400c4901a234c845332094400106320014 14 16383 6 63 10 1023 22 4194303
def cc_5_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe7fc0fc0f81f02f00ec1e81d45d40d40d01c82c80c80c41b055185004c14c04814413c23c02852021040c10c0081002 0xe2f001c5d0036ba006d6400daa801b5100369a006d2400da2801b410054ba00a9640152a802a5100549a00a92401522802a4100347a0068e800d1b002a35d024699fc57401cacd5e1550072a37d4536ed0a4d5c145a962820021740042c8008550010a2002134004248008450010839e88c325092629024c944698a48d33d1a2679128cf02480020a33b8126721200642699c005338092672234ce22999685100040c66f014cfa47f9f08ef3d91be76233cd827f9a84ef3409be65133cea25f9d04af39893e6e12300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b800813cd84699a8d1332098668234cc62819909133309e4b91340010319880524e892661014cc84693844d24e092660014cc22699844933111a660144 12 4095 6 63 11 2047 23 8388607
def cc_5_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xc213002bc12c8ab202c80aa22945a406804a0026c59616580930e4428d122c28711f4a47d87e81f006c41b006c01b006c017100d40204002 0x34f9a2684144c9224989405314892648014d3a689a0c51314092647014d448a9a0895000d1c687234d40271a784d323092000838d380698900934412569a24600147c0028f72d896e9912500105a0020973a92a65b23c00346196049311812001924ce86a99108d34b09a622034ce64a9a5093349098643124c420499c8913478a2034124c40049a3405348922657124c3e0480c84d30f00a65a244d1e2699584930e81267013400c0299bc9134689a655124c380499b8d5349122654234d202b9a3855000c9e659134c360680020634600a6a634fd4a697a8cd1f4d9a1801a4f00349a00692c00d25001a47d0248c00691736922001a4300347fa608f800d1edf714fbb829758451ea70a1e9713fd2a277a4c4df4589980192f00325a0064ac00c9500192700324d94c4971f09200192300109e00212c0042380084300107e0020ec0041b80083300105e0020b40041580082a00104e00609800412e1a02400104600207c0040d800817001026006d3c00da5801b4700368600a93c01525802a470054860068fc00d1d801a3700146601253c024a58049470092860064fc00c9d80193700326600a4bc0149580292700524600213c004258008470010860020fc0041d8008370010660020bc0041580082700104600207c0040d8008170010279e8d1000522649124c50049a144a342092000828d06048006d3800da6e88249d0e4839f48f74311ce7b235d04463a00536af8a2df613dbb62735744d6a609880084d00108a0020f40041c800835001062006d1000e2a680234 14 16383 6 63 11 2047 23 8388607
def cc_5_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xf101de0b1d45e8abd017a02ec15d80bb01720a6cf4d01940d1c1a3804504890310060c2c1017d0ade3866b0c0114081e143c00505050a0a000818002 0x1a50d7c48800b1780162e804b5e0036b2012d4800da8801b5000969db34d24025a16ca341009681b2497800d2cec62520034a200694362926ec324ad8448db049175f922002a3e00547baf4574b98aadfb14dac628bad44f4c709ac4b12d72e24a0021740042a80084d00108a0020f40041a80082d00104a00f170015a6001b4000349800a9034b9186b31583642a8e484d0b7092004b40d6c488012d035b122004c5ead88b5ae9158026296b935ad706ac00ad3400da4802b45003683adc96b5a92b001a4d005492006914015209b214623e28b0844e9d109b21612a2fc24c002134004248008450010820020f40041a80082d00104bac05134a9a06b325c0074a047c550fc0a240c1340078b85fcd71d192e693230364299abc503491186ad154d60299aac0534811868f120d1c46000e523568a23911342da249a3448346118003948d56288e404d0b609268b3400074b1abc951c792216b234d5c2d9ab0590d88ae00194c00528800a4f000c9a000818d54029c1917c0262f70445be048b5c0515f7d22b6f14530098a5bb8d7c00dadeea35adce6afb74d5800da9802b4f00569c00ad376c92f802a5bda64b5b3895f5e12b002a5300349e00693800d26801a3f00347c00a8ec0151c801a3300346400a8c7451185f815fbba2b758855ea80a9ebb14fd6829bac852c01ca4eb114736028baa450c01ca080193f89427b0804edd089bb8e13500326600a4bd26896a1512b2fa24e5a84940149180085f0010b600215c0042980084f00109a00212c0042480084700108a00210c0042080083f00107a0020ec0041b8008350010660020bc0041680082b00104e0020940041180081f00103600205c00409801b44cfa4a9a9c9132789262d024d0c4a9a208f000d1864e124c58049a88d035212e67b244c9a2498ac0933d11a69f134c98249a740d315012685244d4224989c09325092626014 15 32767 7 127 11 2047 23 8388607
def cc_5_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0a1a886020847f0dd0b7305bc46b11a81680935b4d012c249091443834d823600d80330cc423100c402e0ca84270c8c41f106c41b0001b 0x54a1b0091000e2f001c5d0096bc00ad64025a9002b510056a0012d3b731a4804b42dc6682012d037112f002a59dbe4a400a944015286db24ddae495b0891b67922ebf24400347c0068f76f0aeb9d155bfc29b5985175c09e9b613549e25a5d84940042e80085500109a0021140041e80083500105a002094015a8001b400054a1b10910005a8004b400034a1b711a002630004c5c0038b1b4915000e286db3640036b1b68d536b12a002a3000346000ad40025a0001a50d88488006d40025a0001a50d884880068e000d1839c1340098bc01314b6c1ad6d735600569c00ad376b12b002a55daa49c00a93400d1f002a3900346400a8c400d186b714d34428b1344f5cd89a80292dda824a0021340042280083d00106a0020b400412800b5c005470002d2000d24001c500056a0006d000152c004c6c0038d1b4919000e306d14580098a1b40db000db06cf3540054b000a9400151c002a3000949800a8e00151a6cc124d96048006d70015a4002a44d90249b1c09000da8002b400034a1b1091000da0002a40003460006d40025a0001a50d8848800714001528001a40009478007140015a8001b40003490006d38015a4801b42005682006d0002527002a4900948400a90401520004a3e0034720128c800d18801a30d8029ae605175f09e974135d6c25a63c4940042680084500107a0020d400416800825 14 16383 6 63 11 2047 23 8388607
def cc_5_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x85042061010806ad3501988cc0650b2057cabc1592a5b92c09033d59c90e026c21bd8c885c414d08104002000a303101800c0003 0xc5ce008bdbdd1777f9af6fe35ddfa4bdbf09777d8ae8039593702aa00e547008a6d691458a027ae7c4d52889697b1250010ba0021640042a80085100109a0021140041e80083500105a0020977c9ae6a2240dea269bcc0d35011869f1300098b9bd5153729aa6cc154d3c261a744c00262e6f3454dc86a9b2c5534e098004d6cdf0ac9b8d1937b9ae001b4c005689b289934d920002a38003469bd84e37a09a000838de4068012d40005a0001a40de08d00131800262e002c58da48a800b143769aa6c52640054b1bbc95000d18002b5000968000a94362122001a380054605e84900262f004c52dda6ac006d57761a7001b4ddb04b5b0c95800d27001a4d00347c00a8e400d19001a31003461ae4534db8a280193ddd626a9404b4bc89280084d00108a0020f40041a80082d00104a002d7000da6000b580034b00131b0016346d24640058c1ba516002628001b580036a1ba09b0015306c12540034780068c0025a6001a3c003469b944d37201a002c5c003698006913708926e0024 13 8191 5 31 11 2047 23 8388607
def cc_5_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xce83c90bc802c800b82090cf90808c098c00868b8601840483818380761b76007483748064a054215302530043201bcf18861801130a1300041e010600810001 0x18a0006d000152872046c0038c1c7d150025b6001b68da46c8006d80025ae71e3540054a1b588d0025a05771440038b5c71158025af71b35aaf26ac012d4800da7001b4a00368c006d0800d25001a4636647a00a8e48f91a802a31bc82b55d855800ca700194200327c0064f50c09518712600109a0021140041e80083900106a0020c40040e8008150038be00716c00e2d001c57e4e8ac00714c00daf804b5e0036b6006d6800dabf253560036a6006d4800da7801b4e00369bc8497c0152df1d2570054a600692c00d25002a4900348e00691800d21801a4100346e0068db8591ae0715fbc42b75d455eaa0a980194f00329a00652c00ca3ba81450032860064fc00c9e80193b0072720064df8d09a80193300326200a4bd0b89598612700524600217c0042d8008570010a600213c0042680084b00108e0021140042180083f00107a0020ec0041c80083700106a0020cc0041880082f00105600209c0041180081f00103600205c00409f143640056b1c60d500253670f2640094b800a9637f12a002a500038a1c58db0015b07133540094d800a9a369132002a600094b9c3895376922002a400038a0006d00015286c423400569800b1780162e801b590036a3c50d37899a2f1225e0054ba01293801524802a4200548200a9036b11b002a35e222ba610557030a6d7414500525bc284940042e80085500109a002114004168008250018a0006d0001528002c5e0058bbbf8d7400daced23550036a3c3cd37871a2802a5d0034b200a95400d28802a4900548200a8f40151af0d15d0072b35c855401ca8e0414dae228a00a4b4c189280085d0010b20021540042880084d00108a0020b400412804c5edee8b5b4915802629001b5adda6ac002d38005a6802a5adac4ac00693800d26801a3e0014720068c800d18801a3036229a00e5248f8a280394100327ae984d40149698212500109a0021240042280084100107a0020d4004168008250094815c0510015ad70a35600569a00ad140252f70925aae44ac01294800d271aa24a23e48c00690800d1f002a3a00546c0068caf08ad56f156846294e945180149f00293200525c00a4b40041e80083500105a0020a40041280082100103a0020578ba2f801c5be2a8ae00714c015af802b5b0056b400ad5f881ab002b5300369e006d38015a6802b4700568a006d0c00da1002a5f0094bc00a96c0152d002a57e184ac00a94c01529002a47e1648c00a91400d1f801a3e00347b80857eef8add6e157aa42a600653e110a5ba414700328600a4fc0149e80293b00526e6004d40149980292f00525a00a4ac01c94802927e1024a00a48c0149080085f0010b600215c0042980084f00109600211c0042180083f00107a0020ec0041b8008350010660020bc0041680082b00105200209c0041280082300104200207c0040d800817001027c151a0026306d2454db46a9bbc953531186f9354e0aad9c0159373232004b5c005690006d03669326a524000347800a8c37822eee9455da46adc00d5400da7002b4a00568c006d0b6e12eed125500347a00a8e400d1a802a318a229ae80516b609e803939e0626a00e4c52909697c12500109a0021140041e80083900106a0020c4004168008250098d9c011637c2286d036cdd04d9a8c8c0005ae000b5c 16 65535 7 127 11 2047 23 8388607
def cc_5_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xf901f203e00fb02f503ea03d407a01ef0bde03bc07701ec05d803b007581ea03ca1734c502d4aac9205240171b2e001c8034086800d0008241000004 0x73b230c52249ce00931491a738234e7668800a4a39d092739028e6e049cc80c398012010014e600680400d3990a273103ce5e06800a0b39701273e23fe7a477cf08df9b11980293f0012760024dc0049980292f00525600a49c01491f3503fe68077ccc0df96819c5402f84c056f0009da201180281f00503600a05c01409804b4f009696012d1c025a1802a4f00549a00a92c01525002a4700948c00a91796122000a4300547e00a8ec0151b802a3300529e00252c004a380094300527e00a4ec0149b80293300525e0024ac0049380092300909e01212c024238048438a607f0940eddf81bb4303300505e00a0ac0141380282300503e00a06c0140b8028130098be01316c0262b804c530056be00ad74015ad802b5a0056ae012d58015aaf9935400569e00ad2c015a3802b430054be0129780152e802a4f00349c00a937cc126002a4b00549400a91fc6923002a45eda48800a90c00d21002a3f00547c00a8f4024af80495b0092ae01254e290a7c2414b77c28ed0850c0149f80293b00526e00a4cc0149780292d00525600a4a801c94f6c12800524e00a49bb0092f3f12400524600a4840042f80085b0010ae00214c0042780084b00108e00210c0041f80083b00106e0020cc0041780082d0010560020a80041480082800104e00a09800412f2b0240010460020840040f80081b00102e00204c00da6001c5e0038bbca4d7800dae804b4e003692006d0800da0801b400054b200a94792126f1f24500346dbb48d7940aebab155c1629b5ec51400c9ef1c1350010ba0021540042680084500107a0020d400e2f001c5d0036ba006d6400daa801b51003692006d077e12e802a59da44aa00a94791126f1e2450034740068db930ae803959af22aa00e547048a6d7814500327aea84d40042e8008590010aa0021440042680084500107a0020d400da07244640038b1c8d150025b67223640096b8006d637e1aa001b500038a0006d00015286c4234 15 32767 7 127 11 2047 23 8388607
def cc_5_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607207805c00de0ef03703a45d206903403a00ce0e60708b25892048064011c18c0c40a200fc57a13911c02e006e0b50969002d 0x3ae230c94493ac824c948d3aca34eb8d13ad928eb449000428eb0090419300784d008134106913a993cea44d000418ea2053afa3febc8efaea37eae8cfab13feaa4efaa137ea04cfa712fe984afa5127e8e48c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104fa7254e98d53a3120e94953a2930e8c8d3a414c56c51000418e8805151134e86053a32445d051150924e84053a1924e864d3a2244e844d3a3b54e8a9100255c5f25500153c56a4d000418e820500274f009d2c02747009d0c0164f0059340164b0059280164700991801645e9e910006430058fc0163b0058dc0163300953c0254b00951c02543e9a4ffa593be924dfa01330054bc0152b00549c0152300113c0044b00111c004430010fc0043b0010dc004330010bc0042b00109c0042300107c0041b00105c00413 13 8191 6 63 10 1023 22 4194303
def cc_5_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xd016e18b802dc1b702d81b506cc2b302b85ac0aa04a7069c0a6069029c21bed47a11c04605084420108042010803e10a9429049c2009c000 0x3c1244f024f3b5134001063bf814f188ffc5a3bf148dfc3233f0a4ffc213bf064dfbf133ef84bfbd12bef049fba9230010fc0043b0010dc004330010bc0042b00109c0042300107c0041b00105c00413ef8953bd354ee8483bc254ee64c3ba234eec5315c144001063b90145444d3b8814ee891174144542493b8014ee2493b8934ee4913b8134eead53b9a440095717d1540054f15b934001063b7814009d3c0274b009d1c0274300593c0164d00592c0164a00591c02646005917bea4400190c0163f0058ec016370058cc0254f00952c0254700950fbd93fef24efbb937edc4cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c0274f009d2c02747009d0c0164f00592c0164700190c0163f0058ec016370058cc01d4f00752c01d4700750c01d3f0074ec01d370074cc0152f0054ac0152700548c0044f00112c0044700110c0043f0010ec004370010cc0042f0010ac0042700108c0041f00106c0041700104c1e134ed48d04194400149397024ece4f3b3134001063b2814ed693bb4a42ec48e9e3236ed053baa94aea851bb21428ac4fa1513a7844d9a49320054b80152d0010b4004250010740041900105400411005493b13540054900175d005d6802756005d57b1b5400997801e5a0079580265200393bb0a4a78a91800e420058f80163a0058d8016320095780255a009558025528aa53a1494a782519a41420054f80153a0054d8015320054b80152d0010b400429001094004210010740041900105400411 14 16383 6 63 10 1023 22 4194303
def cc_5_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40b004be0ae84b029eb652a14804e113804e013804e012843650d4133083270c003000b042c00a04241041410004000c101080400100001 0x1e092730014ed4469e78513b309272f024f00248040053bf91a79c144eca249cb8093bf1a27a1254ec8469e7c533ce8a200293ced2269cb40d00040c79b014f6c69fed0d2fd91a3faa34300549fe9c93801526802a3f00547a00a8ec0151d002a37f2046c00a8d7be91a002a33f4c29fe9052fd10a3f9a1438b627f0b44ede409bb4e13300525e00a4b40149580292a00524e00a49bb1892f4f12400524600213c004258008470010860020fc0041d8008370010660020bc0041680082b00105400209c01413000825e5804800208c0040f80081b00102e00204c00da7801b4b00368e006d0c01527802a4b00548e00290c00d1f801a3b00346e0068cc024a780494b00928e01250c00c9f80193b00326e0064cc0149780292b00524e00a48c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204f3d1a2000a34eb4249ce8093ca094793124001051e48093cb9a7796342f2a49de2c92bc512379124200547c00a8f7c789ebc61358b425b0b04a5e2092b4c12100107a0020d40041680082900104a0020840151a002b44f1e4a801317800e2d001c560098a4012d78025ad004b560096a400ad38015a6802a5d0054b40129580152af9025400349a00a92400d22802a4100547a00a8e40151a802a31f1c29a00e525e28a28039418b227b0ac4e5e189ab4b13100109a0021240042280084100107a0020e40041a800831cf44619288d31491a67a344f12251e2049000414787024f042600f0493c000a780134 14 16383 6 63 11 2047 23 8388607
def cc_5_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd097806ec0db05b50360168872656470a8c0508221003d0a7014e001a8333045e10b4114841f143e007c00b88120a22043420680080a06140c00003 0x7a1240f7e2b9ef04d3dd00a79f240f3c261e7490001cac7bc154afe288630493ce09879b2400072b1ee8552bf0a218b124f346a000e9a3df13257d2543144687305b0024ae002954f7a299eec5100149e004934001031ee40500162f802c5e0058bbfa4d7ff39aefe535b0036b3f90d5f7d1aafdc3530036a2012d3fec9a6fd534bfa468ff20d14025a1804a5f0094bc01297402527804a4e00549600a92401521804a42005483e649038e91f802a3be20475b388df5e11b002a33f8e2bff0c577e08ad803959f802ae72c557dc0a980395100929f83c536f28a5d87147af828a01250e2e09fc2e13b79226ed404cc01497a5312d43225666c49cc48928029230010be0021740042d8008590010ae0021540042980085100109e0021340042580084700108a00210c0041f80083b00106e0020cc0041780082d00105600209c0041280082300103e00206c0040b800813f2e49800a903ca91a75f124e7c04800a8d3c59227b5234ebc249cf4093d89a07b325cf14469d744939e01267a234f5c269d70493d601a73b024f28469ec04939c81264a124e70029eb8d13c989a75a124e6e0298a4493ac80a7ac344f24269ce8493ac00a7b1454f2248800a8e3cb11a7af138f5a269d5c4900041c7ab034e6c048002d38005a6f9723df5246bdac4f7d409a80083d00106bdac93001520785234ed0249cd409001492784344eaa469e944d39a01a7a325cf06469e84503aa092733024f04469e784d041892732024f38029e808d3b3892731024 15 32767 7 127 11 2047 23 8388607
def cc_5_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf06e85ac3aac1a90a39b8e02284870df0b7a09e026b35a426901a40660d9026401900610d7c237a0b4a2d00b402b0835e0c041860018000 0xf58260006d63ef1aa7cf344f56281b1c4d000e347e2464f9c8a9bf8db0025ae002b54f544a1b189100151c004a34fc2271f7c4d00041c7dd03400547000a900cc8927db45e0098ba006d6400da8804b46fae68a0129780252e804a4e00549201290801520802a40e28475b148dbe28ae9d115500929bf685152b0969981250010ba0021540042680084500105a00209400e28001b400054a1b108d000da8000a50005481f611b000e30002b6c0036d1b48d9000db07d73540094a1b0c9100151c7d62340016b8006d300062c002b58003ad800b5a3692b2001d60fa86b8006d40025a6004b40fa64d800a98002526004a40d84468006d300251e004a34fa0269f3c0d00162e004a4c009469f30493e5812002a50d804680071780162c801c520058a2007140025af004b5dfa269c006d27e71a1001b41003681f349780152cfca2520054a200a94002527004a4de3e47bc4c8eb6091b6cf235d7e469f24575e68aafc414d3a028b17c4f5e509aa5512d32a24a0021740042a80084d00108a0020f40041a80082d00104a00f5b00162e004c500094b800a943d31207c216839a2c9600510c6892001b40d7c46800b17401e2c802c550078a2f40d7400dacfc63550036a3f14d37e21a2804a5d0054b201295401528f1123ad7a46c734558ad0aade614ab1028c8684a8ce09300085d0010b20021540042880084d00108a0020b400412fbf154f486a1f089b001d3015a1644022a97204d001eb619d46cb124d9e88900e68ae7be150 14 16383 6 63 11 2047 23 8388607
def cc_5_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xd981d980cc1bcc00bc20bb02bb00ab2083cf83807f097f00798b692169006783678057a0578047a0204f1b0a1b000c1e0b810886058605800384030102810005 0x3699ff91780262e804b5e0096ba012d3800da4804b42003682006d000152c802a5100948df5c9179211eedb235ffa2baf74554024a6ff91458ce27af684d40042e80085500109a0021140041e8008350038ba00b16400e2a802c510096bc012d74025a7004b42df84ba0069676912a801a5100949401291b9191eeda235ff62ba00e565ed8aa80395100929b63c5163309ebd91350010ba0021640042a80085100109a0021140041e800835003680f604d00162f003c5a0078ac00b148025aeff9355ff069a006d25ed9a2801b410094b4012958e7126802a492b448a00a904024af00495200929c0125361a89d3d71364382546944980042e80085500109a0021240042280084100103a0020540162f802c5e0058ba012d7c025ae804b5b0096afff0d54025a9804b4f00969a012d2c00da4804b47ff468a012d0c00da0802a5b0094b400a9640252b804a560054a600a94402523804a46fe248bc848fc0151ded923700546601257c024ae80495b0092af638554024a980494f00929a01252c01ca4804947fee28a01250c01ca0c6313f866276f584ddaa09980292f43625669049c0149180085f0010ba00216c0042b8008550010a600213c0042680084b00109200211c004228008430010820020fc0041d8008370010660020bc0041580082700104600207c0040d800817001027b60d50015a47f53440034b9fc095000d26002a48dee488006900026287f336c0056c1b5cd1000d36002a68da44c8006983eb92a001a4cfde4880031780062eefe35d0036b3b48d5400da8804b4dfae68a0129780152e804a4e00149200a90801520802a40005475b588d8e60ae8039592b42aa00e544024a6d8c14500525a6844940042e8008590010aa0021440042680084500105a002094005a8001b400054a000717b7ba2d6d24560038a5fc0d6bf79ab002b4e00569a00a9740152a801a4d00549200691401520802a39005463fb853401ca4bd41450072831884f5e989a80292d34024a002134004248008450010820020f40041a80082d00104a00ad74015aa802b4ada868c00e978e292d15a2560074a400693bf61253d424600348400a8f80151d002a360054657a056ac58ab43214a7a428c00a4f80149900292e00525a0020f40041a80082d0010520020940041080081d00102a01317ffa22dff24570098a600ad7c025af002b5d0056ae00ad54015a9802b5200569e00ad2c015a5002b47da668c00ad0c0152bff12560054aa00a93c00d27002a4b00549400a91ff6923002a4300348400a8fc0151f002a3d0092bf79c56ec50ab8049538c029f0c052de88a3b5214300527e00a4f40149d80293733c26a00a4cc0149780292d00525600e4a401493feb12500524600a4840042f80085b0010ae00214c0042780084b00108e00210c0041f80083d0010760020dc0041a80083300105e0020b40041580082900104e0020940041180082100103e00206c0040b8008130038d800b160026287e6368dfe6c9f44d53db128004a4c005481b248d000e2f002c5a0058ac00714bec1ad7d4356dfe68db48d1402526801a4900948a0069079011eed0235c222bb618555e80a6803949fd028a00e5052b89699a1250010ba0021540042680084900108a00210400416800825fc6689f991b000e306d2364e3c6a9ed0943eb11a001d6cda28d9bfcd73f11a87d326cf64481f8cd73d89207e0134fbc069ebc903d7098001b58fc06a9f40d13d68a06c8134 16 65535 7 127 11 2047 23 8388607
def cc_5_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xf305e603b82f602e809ce079c07301e405b822bd6d780af015c06b015581ab015602a80d285a5014a02900d102a103420284050019b0b06615968056 0x81f45481a12081b23481d14c05014400081881901404613481801481b34408a14404513481701481812481823481934481712481c45481a23400495c09315400194c04f144000818816014001b4f001b4d001b4b001b4a001b47004b46001b45824344000b43004a4f004a4b004a47004a43001a3f001a3b001a37001a3300494f00494b00494700494300193f00193b00193700193382212f82012b81e12781512300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081381013062912480d01462913480d13481024400193c80f13480e01880c01480703028202480401428203480403480714400183c80603480502c803024001a3f000a3b000a37000a3381313f81213b81113780b13300192f00192b00192700192380a03f80903b80803780203300182f00182b00182700182325a01f21f01b1dc0170de013001b4f001b4d001b4b001b4a001b47004b46001b45801344000b43001a4f000a4b000a47000a43001a3f000a3b000a37000a3300494f00494b00494700494300193f00193b00193700193300192f00192b00192700192300484f00484b00484700484300183f00183b00183700183300182f00182b00182700182325901f21e01b1db0170dd013001c5f001c5d001c5b001c5a001c57004c56001c5586e454001b5f004b5e001b5d001b4f001b4e001b4d004a5f004a5b004a57004a53001a4f001a4b001a47001a43001a3f001a3d001a3b001a3a002a3986d238001a37001a36862235842234001a33001a3100495f00495b00495700495300194f00194b00194700194300193f00193d00193b00193a00393984113800193700193683513581413400193300193125812f21d12b1da1270dc12300085f00085b00085700085300084f00084b00084700084300083f00083d00083b00083a00083900083800083700183600083580003400083300083100082f00082b00082700082300081f00081b000817000813 15 32767 7 127 11 2047 24 16777215
def cc_5_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xde26f03781bc0de06b12ba9581a812d9d680b40580ac01582a814a2a50128090144122010828404009b141b00c00408200082001 0x83f2342f214400093480603483c12c83b12400081883a01484034e83e34283723d1e223583d14e83314a83214683914200193e00193d25c12e22312a1de1260e312200083d00083500081d000819000815000811001934837454001934001c5d001c5a004c56001c55838454004b5e003b5a003b56004b52001b4e001b4a001b46001b4283623d002a391e1235002a3100495e00495a00495600495200194e00194a00194600194200193e00193d25b12e22212a1dd1260e212200083d00083900083500083100081d0008190008150008112f22302ac1342822342f234483112883012400082882f02482a13064a12482701464a13482713482a24482913c82813400081882601483423f83323b83223782e23382d13f82c13b82b13782513382312f82112b81f12781c12300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081382345482145481b120 13 8191 6 63 11 2047 24 16777215
def cc_5_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0264198064c593024c0920640290024008f062857261c807105c407005bc16d09b406815982621184161018015e0958829b40680100001 0x64a23462923467a34485e12885d12400082885c0248571302ac12485501485513485724485613c83f13400081885401486123f86023b85f23785b23385a13f85913b85813785313385112f84f12b84d12784a12300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081385145484f45484912084d45484812084923484b14c05214400081884701404613484601484934408a14404513484501484612484623484734484512484a45484823400495c09415400194c051144000818844014001b4f001b4d001b4b001b4a001b47004b46001b45852344000b43004a4f004a4b004a47004a43001a3f001a3b001a37001a3300494f00494b00494700494300193f00193b00193700193385012f84e12b84c12784312300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813001b4f001b4b001b47000b43004a4f004a4b004a47004a43001a3f001a3b001a37001a3300394f00394b00394700394300193f00193b00193700193300392f00392b00392700392300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b0008170008132ac134 14 16383 6 63 11 2047 24 16777215
def cc_5_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00b704d22b345cc07204c8030c5be16f80bb0ee42b512cc2af1294a6fd91e847010c443010c043010c03f10ad42a04a02019c0400100001 0x62912482702487e24486723480f134826034883354866344001a4c86b24482514488112887f12480b04400082887d02484034c001b4085a23483d13480a03400193485934483324487a14480904487835c8582348761408321348080348572342f213487312480703487101487523483c1348050342ac12480402483f23487314483b13480303485512428202485423487114483a13480603485334487625483924400194c83e14487413c872134802044000818870014001b4f88934e001b4d88824f88624b88424787c243001a3f001a3d001a3b001a3a001a37001a36865235852234001a3387b14f87914b87714786f14300193f00193d00193b00193a00193700193683813582413400193326112f22612b1e41270e812300084f00084b00084700084300083f00083d00083b00083a00083700183600083580103400083300082f00082b00082700082300081f00081b000817000813001b4f001b4b001b47000b43002a4f002a4b002a47002a43001a3f001a3b001a37001a3300494f00494b00494700494300193f00193b00193700193300292f00292b00292700292300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081367a244000a3482813480f03486912886812400082886702486c34e86b34286a24e86024a85f246866242001a3e001a3d86413d1e213526012d2251291e01250e612100083d00083500082d000829000825000821001a34864454001a34001c5d001c5a004c56001c55865454004b5e002b5a002b56004b52001b4e001b4a001b46001b42004a5e004a5a004a56004a52001a4e001a4a001a46001a42001a3e001a3d86313d0039391e113500393125f12d2241291df1250e512100083d00083900083500083100082d00082900082500082167a230 14 16383 6 63 11 2047 24 16777215
def cc_5_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xe30bc407742e78ec5158a029cf5301a00d341a6804b04950328063c2c701890af63896b128025003a206028b8113082600382848509000c0c1010004 0x87f340002a5889f2547cc2446e123487e23087d340002a5889d2547cb2446e023487c450002b688a13647ca3546df3446fc26c004a5c001a54001a4c004a448a012889e12400082889c024003d6c001c5c004c50004b5c001b5087b3408971683fd1645a61443e2134001c5d003c59001c55003c51004b5d001b59004b55001b511e825d002a59899255002a517fd24d7c924572823d6de2353fd15637f1555ea14a5ad14643713a3e913600085d00085900085500085100084d00084500083d00083589415487945089726c003a6037f1644171545d0144003d6c3ea46c5ae36c8773403fd15c89315087634089415c89112488f0148743408732308723400039588911545a51443e113487123087034000395888f1545a41443e013486f450003a688932645a32543df2443fc16c00495c00195400194c00494489213c89013400081888e014001c5f001c5e001c5d004b5f004b5e004b5d004b4f004b4e001b4b001b49001b43004b42001b4186e3408a825f8a625d8a425b002a598a32576fa25589b253002a51004a4f7fc24d7f224b7d22477c8245004a43001a3f72723d71523b6e72376dd235001a3389a15f89815d89615b0039598951573fb15588d15300395100494f61514d5e914b5ac1475a214500494300193f46a13d43613b3e81373de13500193326212f22712b1e51270ea12300085f00085d00085b00085900085700085500085300085100084f00084d00084b00084700084500084300083f00083d00083b00083700083500083300082f00082b00082700082300081f00081b000817000813000b4e000b4d86c23d88b23584013d88a13500083d00083586c34c001b4086a23482d134813034001a3486034488724482c14481204488535c88324085f23482b13481103467a23482a13488012481003487e02486923488213480e03464a12480d02488024486823482813480c034 15 32767 7 127 11 2047 24 16777215
def cc_5_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd00ad20ad009d2075cf652165005520550045201dcf188a1880099e0901060603060300010400810001 0x1c5e002c5a002c56001c52004b5a004b566fe34d001b496d2345001b41004a5e004a52004a4e004a4d71823a6ef23600495d5b41558b314d0039491f114500394126912d1f012500085d00085500084d00084900084500084100082d000825001c5e003c5a003c56001c52004b5a004b563ff34d001b4937f345001b41004a5d7da2558b124d002a491f1245002a4100495e00495200494e00494d43913a3f013622e12a1ef12600085d00085500084d00084900084500084100081d000815001c5f001c5e001c5d001b5b004b5a001b59004b57004b56001b53001b51004b47004b468ae345004a5f004a5d004a5b004a577d9255004a53004a4f004a4d004a4b002a49004a478b2245004a43002a41001a3f71723b6ee237001a3300495f00495d00495b0049575b315500495300494f00494d00494b0039490049478b014500494300394100193f43813b3ef13700193326712f22c12b1ee1270ee12300085f00085d00085b00085700085500085300084f00084d00084b00084900084700084500084300084100083f00083b00083700083300082f00082b00082700082300081f00081b000817000813000c5e000c5d004b5e001b5d004b4e000b49001b42001b41001b406fc25d002a596d2255002a51004a4d7d7245001a3d6ed2353fc15d00395937f15500395100494d5b114500193d3ee13500085d00085900085500085100084d00084500083d000835001c5d001c55002b5e6f735a6d2356002b52001b4e001b4a001b46001b427f525a7d6256001a4e001a42001a3e001a3d00194d3ec1458ad13d0039391ec13500393126612d1eb12500084d00084500083d00083900083500083100082d000825001c5d001c55003b5e3f835a37f356003b52001b4e001b4a001b46001b42001a4d6eb2458ab23d002a391ec235002a315ec15a5b015600194e00194200193e00193d22b12a1ea12600084d00084500083d00083900083500083100081d000815001c5f004c5e001c5d001c57001c55001c53001c52001b578ae356001b55001b4f001b4e001b4d004a5f7f425b7d5257004a53001a4f001a4d001a4b001a476ea245001a43001a3f001a3d001a3b002a39001a378ac235001a33001a3100495f5eb15b5af15700495300194f00194d00194b0019473eb14500194300193f00193d00193b0039390019378aa13500193300193126412f22912b1e91270ec12300085f00085b00085700085300084f00084d00084b00084700084500084300083f00083d00083b00083900083700083500083300083100082f00082b00082700082300081f00081b000817000813002d6c001c5c004c50004b5c001b508883408a52686fd2647cd2446e2234001c5d002c59001c55002c51004b5d001b59004b55001b516fd2566d22557f324a7d324671623a6e82361e815d0039598a715500395161614d5a714546b13d3e313500085d00085900085500085100084d00084500083d0008358a22548864508a536c002b606d226470e2547ef244002d6c6e946c7d436c8843406fd25c8a12508833408a225c89f12489d024881340880230 16 65535 7 127 11 2047 24 16777215
def cur_5 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_5_69 (Nat.sub p 2208)) (cc_5_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_5_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_5_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_5_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_5_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_5_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_5_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_5_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_5_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_5_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_5_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_5_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_5_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_5_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_5_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_5_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_5_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_5_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_5_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_5_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_5_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_5_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_5_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_5_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_5_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_5_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_5_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_5_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_5_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_5_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_5_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_5_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_5_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_5_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_5_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_5_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_5_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_5_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_5_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_5_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_5_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_5_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_5_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_5_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_5_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_5_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_5_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_5_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_5_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_5_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_5_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_5_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_5_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_5_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_5_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_5_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_5_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_5_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_5_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_5_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_5_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_5_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_5_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_5_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_5_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_5_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_5_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_5_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_5_0 p) (Nat.blt p 32)
def f_5 : Nat → Nat × Nat := unpackForestF 0x8b329b1609162c526c5814500169f154d5a2b49ec552358ab47b1544d4005a5c46a5f8a72ab11a976295b6446a5b88d4af144972271b244e12889f4a91384922752a44e02488d4a711a57e2652ac4695d8974d911a56e234abc4a15c88e4c911c4f2244aa44713488f2a911c052234a9800b4788a46b1144d61bda7437a4f8874890de92e215ae437a4787d6a91044d21f49444024487d2490fc9121f412437a4386f29f0f45121bca5c3c35c86f28f0e09521d51a43813c8732890e04d21c4a243801486f2870011520011c43334e8666850cc93a19c944339248670490cc90a18e2a43245486327b0008d614d1fc29a3b85346f0b84a21709242e0248534670a64fe14c9dc299378544890a84f21549a42a014853267086d121462a42192f84f8a90864ae1362a42192784b299089152125a242223484568908c8d2114924220148432470008d20009c41cb4e83f469072d0a0e4a741d12c83a2490740520e4a141b4548378a906c8f60009ac12a3f82547704a8de0bc9441792482f04904a8ce0949fc1293b82526f04c9120989e41313482726904c05209499c0ab448238a902a4be0862a40a92b81f8a902a49e074a640b45481b68902c8d205da240c23481724902c05205491c0013480227f0044ee0089bc0624480c2690180620349a4060148022670040fe0081dc010378032890060d200c164020348030490040ce005a2400034001686ffb179ff4aebfbb557fb2bafeed15fe1aabfc34d7f728a00293dfd5a23f5c5b7f36d8fd715dfad2b3f735a7ee6acfdc535fad233f624a7eb24a00292dee1afbf41457b86bafcd1b1ee1adbdc3577e36b8fbb191f749c3f03547dd268fbcd51f741a3dc3537da8bcfb4515ee1a6beb46c7d66a8fac8d1ee1a5be9b5c7d34d8f70d1df25a73e79347cf068f92d09f252f3e59247cb048f92949f24aebdc3457b82bef88d55f11a6be23457b82baf849b1ee0adbdc1577bf2b8f72991ee4a63de1547b9288f74551ee40a3dc15300148ef34d3ded51a3cd34b7b34b8f34d1deae2a3d81247ab270f5cd11eac9a3d63447ab068f34d0dea11abd413579a49cf3453de949a3cd14b7a34b8f3451de6d2a3d023479b298f3c511e6ca23ce14479b028f3450dcadaa395a4c79169cf22d09e45273c9128792248f24091e45213c725478f4a8f1c535cad233bf23f77e476efc8dde1c943c3924787048efc8cddf89fbbf13b77e26eefe911dfc9e3c013477f028efc4cddb9223be25476e27eef4d51db89dbbc25476e26eeec531dbdaa3ba24476f488ee0911dc49a3b813476f028edc4cdcad2239592876449ced48d1d91213b214e765278eca4d1d940a3b21427616a8ec4d51d852539592575047eea08edd411bbac344758250eb0491d651a3ac024750466ea04fdd409dba8137751278ea24d1d440a3a8133740488e9c951d009fba6354740276e94951d009bba414c7416a8e8c911d05223a1244743268e844d1d040a3a013372b248e5a8fdcb51db96a37737688e6e491cdc1439c234737048e5a8cdcb41fb9683b72d06ee5c511cb81e39803472e068e5c091cb419b9624472b04800290dca1af39415d71a8ace4c575c69ab3914647228a8e44d91c692fb8f46c71e8a8e3cd51c692bb8dc5671b6b4e344d40051fb8c3547088bee2cdb1c222bb88b4d71168ae22979c44aeb8435670d69ae1ad15c34aeb8425670848ce12d59c252d384125001476d5317dc16b6354c5b70326ad53169aa62bb7dc5e6fb6bcdf6d75bed2f37da5d6fb2bad53159be5ae3795646f26b8de44e1bd62a3791346f38a8de40d1aa629b77c686ef4a8d52d7dbadab375b4e6eb26ad52d69ba22c37426c6a96aedbcd25b909a3720346de682dbc979b80923700246de4a4dbc575aa5ab36d4686da6c8db4d51aa52fb6a35a6d46acda8959b512736a1256a94b4d9f191b3e2c367b6c6cf6a8d5295daf5a4b659246cb048d7ad05af52f3639246c7048d7a949af526b622446bd494d7a919af522b6014d6bd488d7c911af4aeb54a566a929ed6b159ad5ad35ab566b54b4d6c911ad52b35494d6b34b8d5252daa4a3b5814c6aa4a8d545b1ab4a23551646ab288d54051aa4a1800a376a7488d16d3da2da5b5225c68b68ed39151a849234e13869f688d384d1a75a234e03468b686d32919a6492b45a3e68b27ed2c4d1a2c9db4a24c68b26ed18911a452234615c68f268d18551a349a34601468b266c32d118652e341249682482d048e5a0c94341924683048d048c59fd1a34023467f2bac329599b91fb3723b66e46eceed119dc9433b924677048cdc8cd9b897b3712b66e24ecde8d19bca633812466f028cdc48d9791a33623465e29ecd4d11978a5b3423465e28eccc4f197da233223465f4a8cc08d19849233014465f028cbc50d8652a30c92865447ccb49119511932a13e655298caa5119540a32a132651688ca4d119452d30c92563f47ec7e8ed8fd1bb23b44647250c948d191c92324234647048c7e8cd8fc97b1f92b63f24ec80531900a232001463f246c5e8d18f51a31794f63b688c5e52d8e51a317947637278c60d118d51a318254631468c644918c4a231801462f286c3249186d1fb0da3b61b46ec4ad118a51a312924625050c4c8d18941230da3361b05ec360ad86c13b0e13461c098c3c0918702230e02461b046c348d186412000a336168bcc2c9757b9aab0a25d5ee68ac21179841aeb083455ee4aac1ad75835a2af72456088c8c11151821b23043545ee47ec06d9180daa301a646034a8bdc8ed7e6322fcc585f98a8bf2d917e5aa2fe2445f94c8bf49117e52a2f72375ef688bec8d17bd322fa2345ef4a8be48d17bc922f82345ef048bdc8cc004a7af62445c58b6bd49b17162baf42345c56b6bcc9b1715abaf1a445e3288b8ad3d7811a2f01345c5696bbc571715a3aea4545db688ba8d91765a22ea2345d7688ba84d1755a22ea0345c5686b8a559735ad2e6b565cd49ab9a8f57351aae29465c6694b8cd197192d2e32565c6494b8c9197149b00094b5576beb8491555daeae046c5576b6aaed5d6f5ae2dbc645b7470b74d516dd1a2dc3545b7068aaed4d6d22f2da24555769ab611b16c1aa2d8134557696b5ad716b4b62abb475a369cb528d16a41a2d1b425a34bab46579690922d20145a32a4aaed1555d2facf35d59e6aab3cd1555d2eace36c5574b6aae95d6652e2c9b64593498b2c95164d222ca254593048aae94d63e2f2c7b5d58f68aaae93562db62c5a5458b248aae92d6212e2c416c55748eafad755f5a6abea4e582468b040915f5212be95e57e268afc0515f4a92aba455768a8aecdb15d9b22bb354577688aec4d155d1fab7b5456f4d8ade9915bd2a2b824456f248aae8ed58e362b1c6856b068ac718158e2a2b4034567680ac6d51594122b23405634a8aae8dd561a22ac26c55f468ab09915751a2ac25455b468ab04915651a2ac02455746600251d554a223734f5532688dcd2d544ae23734754f298a871515349e2a63445436c8a944f1525a22a1a34547688a864d15141e2a23445430688dcd0d45da7aa0134517696a7c57145da3a9b45453b248a6c8e14e5a229b234537688a6c0d145da1a8ba4f533248a2e92d4c4ae28ba475296a8a5c4d14a526296244529488a549114a41228ba43527268a2e8fd4949228ba3b51746ea36d1146d2e29023451b4a8a3c8d146c9228e23451b048a2e8cd4611aa8c13551729c8dc9511b8a628024d50047aa008e54011aa88024500462a02d39405a1280a4e509250a1249142412280a4250127aa024b540494a80925502298a0405140490a8015446e28c9ba8fd3751da6ea374f76889ee9513dc9227c2344f70489ba8cd3791fa6f23b4de46e9e04a13c0922780244de4669bc4fd3789da6f1374e84889d04f13a49a2740144de2669bc4bd37895a6f1274df4689be53137ca22701244df0289bc48d374a223714446e27897ed292fda325fa4e4bf49497e91934da226a2344d304897e909301272681344c04849808e93011b26014e4c92789924d13240a2601424c027c9804e93009b260a344c12989844913040a2601324bf2a88dc4d92611fa4c23b49846e968d112e51a25a2544b74689684912d51a25a0244984669328fd2651da4ca374ab6889564a12ac922562344ab0489328cd2649fa4c93b49926e9484f12909a2520144992669324bd26495a4c92749a4689345312749224d14449b24893405126491a4c14446e2688de8fd1bd1da37a3748d6889248d12352a24823448d24891c8d123412237a3347047e8e08ed1c11ba4234448425090c8d1210922420244704668e04fd1c09da3813747b4888f64f11f49a23d93447b0288e04cd1c097a3812b47024e8e28d11c4a623a1244712888e44911c40a23812346f2888dc050004a1a35b5e46b4ba8771591a52ea1db564648c88c9151191b223235443b4be8c29511852221da5b45d8a88badb1175aa21da574536c88b495114d2a22c2544534888ac95114c9222a25445304887694d12e2d225c5644b6ac896d3912d2d22624444b4ac8769151122d2224564446ac8889691152222225643b46a8811911022a22036443b2be8791b10f22a21e35443b2ae0024fd0e52a204c5f4374d881315d0d12a21a1544096be8628d10c49a204b5b42f2d8812d5d096322163544256a8854d510951a21435442526884cd510941a204b53423468812d2d0852e204b4741a69a834d150692ea0d24d41a48a8345790252b20a34d41468a82897505126a0a2454092ac812519029ad20535640a4b48149590292520524640b2888145590249b00093b3578be80d5b0d5e2da022353578b46af15cff22f1fe35e3fc6ba7f8974ff0af1fe15d3578ac7f4d70fceb21f9b5c3f34707ed150fcd1a1fa4543f30686af14cfc2341f81543576be7d8d58fb1a71f62353576b47d3160fa4b61abb573df6927ca8d0f941a1efb413df4ba7be578f80921f00143df2a46aed58f5e321ebc583d78a87aed90f5daa1ec2543d72a86ae97cf492e1e92543d24887a4490d5d2d9e546c3cf068795180f2a2a1e60343cb680794d50d5d2b9dfb643bf4b878c950efd2a1e22543bf488784950efc921e02543bf0486ae94cd5d279dcc5a3b98ac772d68ee5ab1aba4d3b76b86ae92cd5d239da24c3ae6a875c9b0ec5221d72643af48875c090d5d219d4c5a3a98ac752d58ea5a71aba3d3a56b874a910e94921aba3b3a2498744570d5d1b9c7c5a38f8ac71ed68e3dab1ce12438f4b4734090e61281cc24438f4ac71e8f8e512a1ca02438f46471e538e40aa1c801438f2846ae8d4e2e341c5b6438b6a86ae57ce05ad1c0b5638149a7028f4e051a9c095638129c7044d0e04931ab95a37c8c86f9160df1b61be3543572ae6b0d24de0921bc0243586826b0978dd0921ba0243584a46b0934dc5221ac24a35848c6b0914db4a69ac24436b4a86b0574da5221ac14d3670486ccd40d60a29b234435827a6c4910d60969b00243596a06b2d10d740a1ad23035b0286b4500d64a21ac1253572ac0024dcd54aa135b5f3532684d6d6cd44b6135b5734f2b8687190d34a61a63543436a8694530d25aa1a1a343476a86864d0d14261a23543430684d6d4cd04a218bb4f31769667c570c5da399b45433b24866c8e0ce5a219b23433768866c0d0c5da199a14431749e664490c5d2598ba473286a8650930cb52219424432b488650490ca52219402431748662e8fcc949218ba3b32329862e8dcc6da219014431b4b863c8d0c6d2a18e23431b04862e8ccc612318c12531727c4d69109acae18025d30049a600924c0122988024300482602924c0520980a39309250612490c2412180a3130129a6024f4c049c980935302278604050c049898013426b2ac5b893cb712596e2472f76a85ee910bdc9217c2442f70485b890cb751f96ea3b2dd46e5ded10bbc941779242ef0485ba8ccb749f96e93b2dd26e5cc910b989e1731342e72685cc050b749996e92f2dd2565ba49cb791a16f14c2df2485bc050b749196e13426b2a84d64f0af9ad15f3562be4bc57c968af92b1693542d34885a4090af92915fa4a2bf48c57e8f8b34a215fa322bf29c57e528afca3162a442c527858c4d0b140a15f9422bf27c580530b00a21600142bf26457c5109ac9b14b24f29649652c91cacdaa15c2442b348856c910acc9215a2442b304852c90ca5d1f94ba3b29746e552d10aa4941562342a92485548d0aa41214ba3329727e52e4eca5c9b94fa4429f2785444d0a7c9a15013429f02852e4cca5c9794b92b29724e530530a60a214c01429724652c4d09ac9a13624f26c4964d891ca2daa14824428b48851c910a2c9214624428b0484d890c9b51f936a3b26d46e502d10a04941422342812485048d0a0412136a3326d27e4da4ec9b49b93ba442772784f44d09dc9a13c1342770284da4cc9b49793692b26d24e4dc8d09b8a613812426e2884dc0509b49193613426b0280024cc9a1aa1342542308be4cad109952211845b2634d846115c966b21304542596884bd1509652212e4542592884b5150964221184532546ba4a8d34951a292a25e2306ac49d16893a2b12735a24e6ac49c9388c1a312435d24869a490d14925221242362304ac4831689062b120b5a2416ac4849109052b11824623d6c847ad508f53211815f2396d8472d508e52a1181572356a846ad108d52a11814f2316b8462d108c52211814700125e45a9508b4aa0fa45f22a4884545107d22d91416c1f48ae43d5908962a10f3442238a843c9108862a10f14421f8a843c1107d22990e2541f46be4349b07d1ab90c2441f469e42c9707d1a3907b5d20f69a41ed1483d26907a4520f2bc3e895881e2d103c562076b440ed5881d1e903a3520729c3e89187fdae8ffb4d1ff68a3fe9347fd229002441ff26c3e85587da2d0fb4561f66b43ecd587d91e8fb2351f74883ec5587d0a30fa1360012563ded607bdaa0f7a541ef2a81e317c7a9a40f53441ea4883d45103c62d8f336c1e70483ccd803c62b8edd641db6903c515076da20f04541db4883bd15076ca20ee4541db0881e314c3c5af8ec46c0f16b63ac9183c5ad078b571cc8bc398d74731a68e63451cc4bc398974730af0e615d0f16ac39497070e320e1a5c1c76a838695070d260e23541c30481e2d4c3c5a78e045c0f169637a9686f52b078b4a0f168e3631686e42e0d8c561b16b4362d586c5a70d8a4e1b149a3625386c4a6878b461af4983511506a1360d63441a84c83509306a5a20d40240f168634ada0694aa078a5f19f69433ed1867d2b0cfa4619f47c1e2968671ac0ce16c0f14ae314d74664a20c534d19704832c940629a28c5249192488324090629208c523a18f4883148d8628af0c593418b0283145483c52b0c3b581872881e293c605ad0c0b561814ac3029186051f078a4a17e6902fc5703c5238b5c5a16b8ac2f44d05adad0bc0241774a02d6d585ad2d0ba24416b4ac2d68e45c12a0b802416b4622d65385b0aa0b601416b2841e291859db40b3a641674a81e257c571a50ae34615c4b42b8958571250ae24615c2ac2bc4d0570a30ae13e0f12b42aed9055dac0aba6c1574a81e255c4c1ae8aa14413069a2a40505452809834513049229a5105340a0982411304742949104c11b09815e14626828c0504c0a909814d1432882605284c0a309814513c49a2788f44f09509e1261302882745104c09d09c0241316a0262d104d4120992301330282645004c5220981360f12ac258d604b12a0962440f129e242d68485ab090a5a1214ac242928485230921441212ac2425184849f07894a11c6a8238d204712e08e2440f128e1e51683ca2b08c1340f26b422c050455280793560f24b42249103c92b07923910e2a821c0503c9188861340f22b421409040da8081b441070482088c04140a0821401034881e45583c8a707f9540ff0281e45083c89e87e1340f22741e44d83c89a879b4a0f368c1e69283cd2307994a0f328c1e44d03c4a30009270ef2a800517c3b4a200145b0eb2d800515c3a4ae06ed640e72981cd150375a207214c0e38a81ba9103862a06e9440df0981bd150374220014530db288162d3c3649a058b4b0b168e19f15033d1c06a3440cf4681a4d1033c9a0683440cf068162d0c334a2058a4f0b14961945702c5238613540c7268184930315220612440c34881840902c5218601340b147e1628ec2f4a6058a370b56881745102d52e05c2340b54a816c8d02d412058a330b228c1644d82c4970012340022b8134d74269a684d34909a68a1540d0269a084da4d09b47a1368e426d1a8519280a30481368c426ca484d94109b2721384f02709a04e01409b262134490008ab03b34f0766960ecd1c2462a048a34091268124d102441a03b34307747e0ee8ec1dd1b8443440882501104902251a0440240774660ee4fc1dc9d83b9370804881004f02009a0400140772660ee4bc1dc9583b9270784680f05301e49203c0140772460ec490008aa00114c0588b40b1158161af02c35a0586ac0d91501b5a20360340586a40b2d28165a302ca4e0594940b2918189a20311280634680c40901652102c93905f2880b24c41649482d14c05a2880b40501649082c12400228c05cd3c0b9a581734704d8a80a4d101351a02834404d26809cd101341a01734302f47e05e8ec0bd1b821b4404325008c8d010c9202223404304805e8cc0bc9f81793b02f26e0729100e49e01e1340392680744d00e40a01793302f25e05e4ac0bc938182340302980644900c0a201801402f24605c490008a2001b4f003696006d1c08e2a01434402346804cd1008c9a012344023068006d0c0111f80223b00446e032d100649400e2340192480348d00641200223300427e0084ec0109b807a4400f2780244d003c9a00813400f0280084cc0109780212b00424e00a8d0014a600412400528800c4900140a0021230032480040500049180001f 12 11
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 2228 bds_5 (dagTraceF m_5 s_5 8 f_5) (cur_5 0) s_5 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_0 : treeBlockF 0 32 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_1 : treeBlockF 32 64 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_2 : treeBlockF 64 96 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_3 : treeBlockF 96 128 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_4 : treeBlockF 128 160 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_5 : treeBlockF 160 192 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_6 : treeBlockF 192 224 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_7 : treeBlockF 224 256 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_8 : treeBlockF 256 288 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_9 : treeBlockF 288 320 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_10 : treeBlockF 320 352 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_11 : treeBlockF 352 384 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_12 : treeBlockF 384 416 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_13 : treeBlockF 416 448 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_14 : treeBlockF 448 480 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_15 : treeBlockF 480 512 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_16 : treeBlockF 512 544 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_17 : treeBlockF 544 576 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_18 : treeBlockF 576 608 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_19 : treeBlockF 608 640 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_20 : treeBlockF 640 672 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_21 : treeBlockF 672 704 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_22 : treeBlockF 704 736 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_23 : treeBlockF 736 768 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_24 : treeBlockF 768 800 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_25 : treeBlockF 800 832 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_26 : treeBlockF 832 864 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_27 : treeBlockF 864 896 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_28 : treeBlockF 896 928 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_29 : treeBlockF 928 960 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_30 : treeBlockF 960 992 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_69 : treeBlockF 2208 2228 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) = true := by decide +kernel
theorem nj_5_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_5_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_5_1 h1 h2)
theorem nj_5_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_1 (fun _ h1 h2 => treeBlockF_at nb_5_2 h1 h2)
theorem nj_5_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_2 (fun _ h1 h2 => treeBlockF_at nb_5_3 h1 h2)
theorem nj_5_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_3 (fun _ h1 h2 => treeBlockF_at nb_5_4 h1 h2)
theorem nj_5_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_4 (fun _ h1 h2 => treeBlockF_at nb_5_5 h1 h2)
theorem nj_5_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_5 (fun _ h1 h2 => treeBlockF_at nb_5_6 h1 h2)
theorem nj_5_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_6 (fun _ h1 h2 => treeBlockF_at nb_5_7 h1 h2)
theorem nj_5_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_7 (fun _ h1 h2 => treeBlockF_at nb_5_8 h1 h2)
theorem nj_5_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_8 (fun _ h1 h2 => treeBlockF_at nb_5_9 h1 h2)
theorem nj_5_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_9 (fun _ h1 h2 => treeBlockF_at nb_5_10 h1 h2)
theorem nj_5_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_10 (fun _ h1 h2 => treeBlockF_at nb_5_11 h1 h2)
theorem nj_5_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_11 (fun _ h1 h2 => treeBlockF_at nb_5_12 h1 h2)
theorem nj_5_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_12 (fun _ h1 h2 => treeBlockF_at nb_5_13 h1 h2)
theorem nj_5_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_13 (fun _ h1 h2 => treeBlockF_at nb_5_14 h1 h2)
theorem nj_5_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_14 (fun _ h1 h2 => treeBlockF_at nb_5_15 h1 h2)
theorem nj_5_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_15 (fun _ h1 h2 => treeBlockF_at nb_5_16 h1 h2)
theorem nj_5_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_16 (fun _ h1 h2 => treeBlockF_at nb_5_17 h1 h2)
theorem nj_5_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_17 (fun _ h1 h2 => treeBlockF_at nb_5_18 h1 h2)
theorem nj_5_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_18 (fun _ h1 h2 => treeBlockF_at nb_5_19 h1 h2)
theorem nj_5_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_19 (fun _ h1 h2 => treeBlockF_at nb_5_20 h1 h2)
theorem nj_5_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_20 (fun _ h1 h2 => treeBlockF_at nb_5_21 h1 h2)
theorem nj_5_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_21 (fun _ h1 h2 => treeBlockF_at nb_5_22 h1 h2)
theorem nj_5_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_22 (fun _ h1 h2 => treeBlockF_at nb_5_23 h1 h2)
theorem nj_5_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_23 (fun _ h1 h2 => treeBlockF_at nb_5_24 h1 h2)
theorem nj_5_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_24 (fun _ h1 h2 => treeBlockF_at nb_5_25 h1 h2)
theorem nj_5_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_25 (fun _ h1 h2 => treeBlockF_at nb_5_26 h1 h2)
theorem nj_5_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_26 (fun _ h1 h2 => treeBlockF_at nb_5_27 h1 h2)
theorem nj_5_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_27 (fun _ h1 h2 => treeBlockF_at nb_5_28 h1 h2)
theorem nj_5_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_28 (fun _ h1 h2 => treeBlockF_at nb_5_29 h1 h2)
theorem nj_5_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_29 (fun _ h1 h2 => treeBlockF_at nb_5_30 h1 h2)
theorem nj_5_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_30 (fun _ h1 h2 => treeBlockF_at nb_5_31 h1 h2)
theorem nj_5_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_31 (fun _ h1 h2 => treeBlockF_at nb_5_32 h1 h2)
theorem nj_5_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_32 (fun _ h1 h2 => treeBlockF_at nb_5_33 h1 h2)
theorem nj_5_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_33 (fun _ h1 h2 => treeBlockF_at nb_5_34 h1 h2)
theorem nj_5_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_34 (fun _ h1 h2 => treeBlockF_at nb_5_35 h1 h2)
theorem nj_5_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_35 (fun _ h1 h2 => treeBlockF_at nb_5_36 h1 h2)
theorem nj_5_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_36 (fun _ h1 h2 => treeBlockF_at nb_5_37 h1 h2)
theorem nj_5_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_37 (fun _ h1 h2 => treeBlockF_at nb_5_38 h1 h2)
theorem nj_5_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_38 (fun _ h1 h2 => treeBlockF_at nb_5_39 h1 h2)
theorem nj_5_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_39 (fun _ h1 h2 => treeBlockF_at nb_5_40 h1 h2)
theorem nj_5_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_40 (fun _ h1 h2 => treeBlockF_at nb_5_41 h1 h2)
theorem nj_5_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_41 (fun _ h1 h2 => treeBlockF_at nb_5_42 h1 h2)
theorem nj_5_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_42 (fun _ h1 h2 => treeBlockF_at nb_5_43 h1 h2)
theorem nj_5_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_43 (fun _ h1 h2 => treeBlockF_at nb_5_44 h1 h2)
theorem nj_5_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_44 (fun _ h1 h2 => treeBlockF_at nb_5_45 h1 h2)
theorem nj_5_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_45 (fun _ h1 h2 => treeBlockF_at nb_5_46 h1 h2)
theorem nj_5_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_46 (fun _ h1 h2 => treeBlockF_at nb_5_47 h1 h2)
theorem nj_5_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_47 (fun _ h1 h2 => treeBlockF_at nb_5_48 h1 h2)
theorem nj_5_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_48 (fun _ h1 h2 => treeBlockF_at nb_5_49 h1 h2)
theorem nj_5_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_49 (fun _ h1 h2 => treeBlockF_at nb_5_50 h1 h2)
theorem nj_5_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_50 (fun _ h1 h2 => treeBlockF_at nb_5_51 h1 h2)
theorem nj_5_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_51 (fun _ h1 h2 => treeBlockF_at nb_5_52 h1 h2)
theorem nj_5_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_52 (fun _ h1 h2 => treeBlockF_at nb_5_53 h1 h2)
theorem nj_5_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_53 (fun _ h1 h2 => treeBlockF_at nb_5_54 h1 h2)
theorem nj_5_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_54 (fun _ h1 h2 => treeBlockF_at nb_5_55 h1 h2)
theorem nj_5_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_55 (fun _ h1 h2 => treeBlockF_at nb_5_56 h1 h2)
theorem nj_5_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_56 (fun _ h1 h2 => treeBlockF_at nb_5_57 h1 h2)
theorem nj_5_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_57 (fun _ h1 h2 => treeBlockF_at nb_5_58 h1 h2)
theorem nj_5_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_58 (fun _ h1 h2 => treeBlockF_at nb_5_59 h1 h2)
theorem nj_5_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_59 (fun _ h1 h2 => treeBlockF_at nb_5_60 h1 h2)
theorem nj_5_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_60 (fun _ h1 h2 => treeBlockF_at nb_5_61 h1 h2)
theorem nj_5_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_61 (fun _ h1 h2 => treeBlockF_at nb_5_62 h1 h2)
theorem nj_5_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_62 (fun _ h1 h2 => treeBlockF_at nb_5_63 h1 h2)
theorem nj_5_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_63 (fun _ h1 h2 => treeBlockF_at nb_5_64 h1 h2)
theorem nj_5_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_64 (fun _ h1 h2 => treeBlockF_at nb_5_65 h1 h2)
theorem nj_5_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_65 (fun _ h1 h2 => treeBlockF_at nb_5_66 h1 h2)
theorem nj_5_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_66 (fun _ h1 h2 => treeBlockF_at nb_5_67 h1 h2)
theorem nj_5_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_67 (fun _ h1 h2 => treeBlockF_at nb_5_68 h1 h2)
theorem nj_5_69 : ∀ i, 0 ≤ i → i < 2228 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := block_join nj_5_68 (fun _ h1 h2 => treeBlockF_at nb_5_69 h1 h2)
theorem nc_5 : ∀ i, 0 ≤ i → i < 2228 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 2228 (dagTraceF m_5 s_5 8 f_5) cur_5) i = true := nj_5_69
theorem lb_5 : LowerBin m_5 s_5 g_5 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def g_6 : Nat := 0x177f7f7f57ff7fff
def ep_6 : Nat := 0x4080008000006800000028000068000000a80080060808080200080012202020020020001440404054004000
theorem epk_6 : ep_6 = edgePack fullMask g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 9, g_5)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_6 : ∀ b ∈ bds_6, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 fullMask g_6 ep_6 0 bds_6 (dagTraceF fullMask rootStock 8 f_6) (cur_6 0) rootStock 8 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_6 ep_6 bds_6 0 (dagTraceF fullMask rootStock 8 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin fullMask rootStock g_6 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def wg : List Gate := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [14, 11]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (3900735616 * 2 ^ 32 + 2818605056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3900735616 * 2 ^ 32 + 2818605056)) (10 - 1) := by
  rw [show canon fullMask (3900735616 * 2 ^ 32 + 2818605056) = g_6 by decide]
  exact lb_6

end PEqualNP.Outside.L_meta_91424

theorem PEqualNP.Outside.L_meta_91424 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3900735616 * 2 ^ 32 + 2818605056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3900735616 * 2 ^ 32 + 2818605056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_91424.table2_from_lowerBin (3900735616 * 2 ^ 32 + 2818605056) 10 PEqualNP.Outside.L_meta_91424.root_lb PEqualNP.Outside.L_meta_91424.wg 15 rfl PEqualNP.Outside.L_meta_91424.wfits PEqualNP.Outside.L_meta_91424.weval
