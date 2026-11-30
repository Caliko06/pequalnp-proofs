import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88047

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

def m_0 : Nat := 0x44444444
def s_0 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_0 : Nat := 0x40444
def ep_0 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x44444444 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_3 : Nat := 0xf000f0000000000
def s_3 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_3 : Nat := 0x100070000000000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_3 : ep_3 = edgePack 0xf000f0000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaaaa
def s_4 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_4 : Nat := 0x22a
def ep_4 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaaaa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc
def s_5 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_5 : Nat := 0x44c
def ep_5 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_5 : ep_5 = edgePack 0xcccc g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0xf0f0
def s_7 : List Nat := [0x5050, 0x3030, 0xf0]
def g_7 : Nat := 0x1070
def ep_7 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_7 : ep_7 = edgePack 0xf0f0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff00
def s_8 : List Nat := [0x5500, 0x3300, 0xf00]
def g_8 : Nat := 0x1700
def ep_8 : Nat := 0x60000000000000012000000000000001400
theorem epk_8 : ep_8 = edgePack 0xff00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff0000000000
def s_9 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_9 : Nat := 0x170000000000
def ep_9 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_9 : ep_9 = edgePack 0xff0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x2222222222222222
def s_10 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_10 : Nat := 0x2020202020222
def ep_10 : Nat := 0x200002000000200000000200002000000000020000202020202020000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_10_2 (Nat.sub p 64)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 64 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f0
def s_11 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_11 : Nat := 0x10005000100070
def ep_11 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f00
def s_12 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_12 : Nat := 0x100070003000700
def ep_12 : Nat := 0x200000000000600000004000000000000000000000000000000000001000200030002000100040000000400
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaa0000aaaa
def s_13 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_13 : Nat := 0x20a0000022a
def ep_13 : Nat := 0x20000000000000000000000008000000280000020a0000020800000200000002200000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaa0000aaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f00000f0f0
def s_14 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_14 : Nat := 0x105000001070
def ep_14 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_14 : ep_14 = edgePack 0xf0f00000f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x55555555
def s_15 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_15 : Nat := 0x11151555
def ep_15 : Nat := 0x4400000000000040040000000000004040000000000111010000000000000000000
theorem epk_15 : ep_15 = edgePack 0x55555555 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0x20a022a
def ep_16 : Nat := 0x20000000000008002800000000020a020800000000020002200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555555500000000
def s_17 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_17 : Nat := 0x1115155500000000
def ep_17 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555555500000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc
def s_18 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_18 : Nat := 0xc044c
def ep_18 : Nat := 0x44000000000000c004800000000000c040800000000000000000000000000000440
theorem epk_18 : ep_18 = edgePack 0xcccccccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccc00000000
def s_19 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_19 : Nat := 0xc044c00000000
def ep_19 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_19 : ep_19 = edgePack 0xcccccccc00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0
def s_20 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_20 : Nat := 0x10101070
def ep_20 : Nat := 0x600000000000000060000000000000000000000000101010200000000010101040
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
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
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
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
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x13001700
def ep_23 : Nat := 0x4000000000000000000000000000200060000000000130012000000000010001400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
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
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff
def s_25 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_25 : Nat := 0x177f
def ep_25 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_25 : ep_25 = edgePack 0xffff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_7
  · exact lb_8
theorem sub_25 : ∀ b ∈ bds_25, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 43 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 43 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff00000000
def s_26 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_26 : Nat := 0x175f00000000
def ep_26 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_26 : ep_26 = edgePack 0xffff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaaaaaaaaaaaaaa
def s_27 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_27 : Nat := 0xa020a020a022a
def ep_27 : Nat := 0x20000200000020000000020000a000800080028000a020a020a020800000200020002200000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaaaaaaaaaaaaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_13
  · exact lb_16
  · exact lb_4
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c023008716181860210283060c08301f465b896c05a05602580160058016005801486520148052013454b08b5e01b0001 0x28341302c029341202c0192404014040381a05c008541902c018240801c02a4c1602c01824018241323e122320094e009420084e008421e34e1d34200a5e00a520095e009521c14a029460293e0293d02935021320292e039220085e0085a00856008521b04e1804a170461504202836028350382e1402d1102c0182a018260382501824038220281e0201d02834019240801400c580a45002a400194c09140080400605c008540502c018240401c01924008140f34e0e34200a5e00a520095e009520294e0d1420293d0213a02936029350192a019260085e0085a00856008520c04e0b04a07046030420283e0283d0382e0182a01826038220281e0201d00b4f00b4b00b4700b4300a4f00a4b00a4700a439e23f9323b76237532330094f0094e0094b0094700943009420193f4e13b01937481330192f3912b019272a1230084f0084e0084b0084700843008420283f2503b028371f0330282f1002b02827010230281f0181b01817038130001f 14 16383 6 63 11 2047 20 1048575
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701d817409d007401d007401d006e19b806e01b8069159c2497924049011054400a1c28009c126048842008020 0x1f80c0281405028f08f9d9190094e012840213804214734e8c6840297805294524a0348c068f80d1e81a35564640257804ad00956012a51053a08a5401467c284064d80c9a8192e5625a02178042901829070420a075e80d03819740300e058140a8281407022064d1909202824018b0cd1400d203214005098c410178ae009545c258b4060140a0092405048e0d39b9a100a5e014a406939b12101a3d56474068d80d1a8095e012b40255804a93514e68294c051960a10193e0327a064b958968085e010a40a0b40c128281d070320a0541c08a925c014a8a04a00c9204028014bc0294804af009520529c0a53414a2a0142382740a4d80c9501926010bc02168042b008520508c0a115381f1803a4c06c2c0c81c170182a0304c0e088140f2001d100600609004a7009420109c021081c1200814014bc0294804af009520529a8052814a3029450527c344c8149703922010bc02168042b008520509c0a135201f1503a4606c0c0c81c172202d42058060a80c1303825030480e088140f2001d 14 16383 6 63 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9502405900240090022c58b021c487021c082155ac560158051154403570d403404c823104b440d802c209081c2060418006000450004000 0x5e15c012a8b84b2d00c03814b84b802952d8945a124050480253804a10084e010855857004aa0412caa0300e050062f00c52016bc02d4b29a6e334ae268db8d14052f6d25dce4b802968052b00a55014a80294b31276524dc847d8c8f404af009528c272dc4c40c96e112ac02537c4a2e8930192503248b0484042f008523a072380c41416d902ab00535c0a2a01302825050480c086912e00a545c251440a0141200a5e014a4069380d2681a4596485148e80d1b0095e012b40255804a9019460328b404fa089d4f13668264064ba58968085e010a40a0b40c128281d070320a0541c08b2130012480e050140a0094e0128402138042100a5e014a406936592501a460348a068f9b1190095e012b40255804a90194e0329b344f9f09d4c13658264064ba58968085e010a4060a41c108281d940340e066480c038160502a0a0501c088193478030068d1d80c2e12405048b84e218ae009546425908060140a01a4c 14 16383 6 63 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x982cc026013008c346023010063921c00e007003801810c006002c1111488040120010007822c41600a045002411200414200004 0xc58804500834c0384c7f04000c587d4507824c7c14c7b1400284c7823e722320094e009420084e0084200c5e00c5a00c5900c5800c5600c52924518c4508834e6434d8a24e6624d8a23e88239712326e2310095e009528614e0194d0194c41149019458414283141811400085e008527e04e0284d0284c18049028457a0427904177040754507424c7314072040704506f24c00a54621285e1245c0285602469040691406c14e6b1426a04e6804200a4400a346225c00a54019245b028550240094e009420084e00842 13 8191 6 63 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9ea61a41a409869808c68c088288084251a4274204014004003e12e82e02642602222201851800c60c00c0006000000 0xb5e00b5a00b5600b529834e6534d00a5e00a529d24a9c2498a246652418a2369a2350095e009520193da0139019353e13147129381210085e008520283d9f03902835150311e0290f021742346f24400c589b4500194c321400284c080409925c00a542e12801924040280282497018028149502c0182400c5e00c529d34e9c34d883456334200a5e00a5a00a5600a529a246882459823e6323d0095e009520192d9612901925341210085e008520282d94029028250b0218945c00b5c8b25c8715c851508005c7d0508e0308e1308b24e8924975242702419113e901328f03e8d0328b45000a4c82140780408945000a4c00c58874503234c0384c7c04000c58854508224c0194c7f04c7b0408223e732320094e009420084e00842 12 4095 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_5 (Nat.sub p 160)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x4f9399f072028fe51a74a34d9b8a12891a652e4a23e97031284a654164a02901476ef146349f469328d07d1c4c234193bc508b8a0ee8fa26283ba39878a0ee53a16283b94277283048f9dca03fc507f080ee139ee283d94c7b280ee109dc20bc23e77080028ddca283924c72280e410151a337c506f498a8d15512eb414e68284d0139a4a034042544b8a89395126aa23e5447ac497150952a12954250bc57150932d25c5a250b449150152a02954050aa571540c2a02601466a297144142793e4f26c024ed249f249364925a92069240c009333a69c74d08e9251d14e422b884060e8a51d1463f03074508e80d1da3e3b46474060049595b4e2b68456908aca71594a318a062500c420159462d2b85a4b0b40c159422b25a0248ca12e141282607c4c0d8041d9003e2006c400b480161001d0106622d3845a10894a1109c3217064160884a1108c2c0b044210882d1247c248c844160082b0269c04d0808a10104e020941114020a0040400208c0817010160201c020840407404118001f 8 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 161 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 161 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 161 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_5
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0x3333333333333333
def s_28 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_28 : Nat := 0x1113131313131333
def ep_28 : Nat := 0x200002000000200000000200002000000000020000202020202020000000000000000001110101010101000
theorem epk_28 : ep_28 = edgePack 0x3333333333333333 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_28 : ∀ b ∈ bds_28, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 6 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f
def s_29 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_29 : Nat := 0x10f070f030f070f
def ep_29 : Nat := 0x20000000000060000000400000e0008000c0008000000000000000001000200030002000100040000000400
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f0
def s_30 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_30 : Nat := 0x1010105010101070
def ep_30 : Nat := 0x2000000040000000600000004000000060000000000000000010101000101010201010105010101040
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f0 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff
def s_31 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_31 : Nat := 0x1f005f001f007f
def ep_31 : Nat := 0x2000000040000000600000000000000000000e000a000e000800100000001000200010005000100040
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff00
def s_32 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_32 : Nat := 0x1100170013001700
def ep_32 : Nat := 0x200000000000600000004000000000000000000000006000200060011001200130012001100140010001400
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff00 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_23, s_23, 5, g_23), (m_8, s_8, 4, g_8), (m_24, s_24, 5, g_24)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_23
  · exact lb_8
  · exact lb_24
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x71206220c3c38601971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189671286238c46188630fc61f0c3b186e30cce19042f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_32 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 9 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 9 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff
def s_33 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_33 : Nat := 0x175f0000177f
def ep_33 : Nat := 0x20000000000000000000000048000000680000060a0000060800001200000012200000145000001440
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 7, g_25)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_25
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 7 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x131f177f
def ep_34 : Nat := 0x46000000000000c006800000000020e060800000000131012200000000010101440
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 7, g_25), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_2, s_2, 4, g_2), (m_15, s_15, 5, g_15), (m_0, s_0, 4, g_0), (m_7, s_7, 4, g_7), (m_4, s_4, 4, g_4)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_16
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_23
  · exact lb_2
  · exact lb_15
  · exact lb_0
  · exact lb_7
  · exact lb_4
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd186c990b5a8a1a88da88d018d008d008a068a008706742674007400740074007106710071006e06582c5800580058005702570057005406402814d700a80001 0x195c079540294c15144040180a81403b482034405a4804a440196c079640295c141540194c039481f144019401e04800844030180081401b4f01b4b01b4701b4301a4f01a4b01a4701a4303a3f03a3b03a3703a330194f0194b01947019430493f0593b04937059330392f0392b03927009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081307b4f07b4b07b4707b4303a4f03a4b03a4703a4303a3f03a3b03a3703a330494f0594b04947059430493f0593b04937059330392f0392b03927009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4303a4f03a4b03a4703a4302a3f02a3b02a3702a330494f0594b04947059430293f0293b02937029330392f0392b03927009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081303b4801b501025c0495c059500085c1705003a380d2340593804934150380083401c5e07c5a07c5601c521935e1835a163561435203b4e03b4d02a4d03a4902a4503a4103a3d03a3903a3503a310294d0594902945059410493d0593904935059310392a039260084d0084900845008410083d00839008350083100819008111025c03a500495c059500085c0f05003a380d23405938049340c038008341234f1134b0e3470b34303a4f03a4b03a4703a4303a3f03a3b03a3703a330494f0594b04947059430493f0593b04937059330392f0392b0392a0392703926009230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008190081700813008110985c0705003a3805234059380493404038098340934f0834b063470334303a4f03a4b03a4703a4303a3f03a3b03a3703a330494f0594b04947059430493f0593b04937059330392f0392b03927009230984f0984b09847098430983f0983b09837098330082f0082b00827038230081f0081b00817058132845f2645b214571d45303b5f03b5b03b5703b5303b4f03b4b03b4703b4304a5f05a5b04a5705a5304a4f05a4b04a4705a4303a3f03a3d03a3b03a3a03a3703a3604a350395f0195e0395d1c15c0395b0395a0395707956039551b15403953019520394f0294e0394d1a14c0394b0394a0394713146039450a14403943029420393f0393e0393d0392f0592e0392d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b008290082700823008210081f0081d0081b0381a0081902018008170081600815008140081300811c134fbf34bac3479f3439b24f9924b98247962439523f9323b8c237862338414f8214b80147751437313f6d13b6c1376a1335e12f5512b29127011230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b00817008130001f 16 65535 7 127 11 2047 20 1048575
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd701ae034436684cd019a03300e581cb019603280e187c10582030406080bf057e02fc05c868d587d3cd05190228144c0888211001c0c18401830006 0xe8e1f91a0593809268f80e1e81a049360926a0e4b81c91370406a068d4111b8aa3604c680880e0f02c1a0582c07048024e0249a304585e8a0b4171602a0383c0b068160b01c124434f8669700d1de1a186a4f074961a91c1d2186a3f074761a8dc1d198494f092961251c24a18493f09276ec4e8249b84936092660e4bc1c970492b0124e0e48c1c913a04f72096e011d9821b203f62076b80dd58198082f0b0560209c04118081f070360205c0409d445fa48b73915e522984b5f036bc12d6c3dad04b57096ac12d4c0da904b4f0569c12d2e31a504b470968c12d0c15a106a5f074b61a95c1d2986a4f074961a91c1d2184a3f0947c168f424af8495b092ae1254c24a78494b8a2941251c24a3049430727e0e4f81c9e8392f0725c124ac2494839230724412484042f8085b010ae0214c04278084b0108e0210c041f8083e0107a020f0041d808390106e020d404198483201062a80c004178082b0104e0208c040f8081b0102e0204c0cb607964032b80e56044aa019500529864510480c00814036b80ed100cb607964052b86055014a6039484e2880a500400c008140f288404d00e2802b50010b81c1400cae07954052985c510380c230144a6d80ed80253605a60482d80e5a03cb203960032b81e55014a616144010d888180300c00814032b81e55014a60d1440a030020501daa03b4403468064d0201c00834 15 32767 7 127 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3979e132436401c8018022fc0df80b514d52d88431005814ac095802a024c109011083200230205e04bc01682153008441000102020004000010000 0x34a2fe745bc88af8114c1daf83b5b076ae0ed4c1da783b4b0768e0ed0c1d2f81a5e074b60e9681d2b87a56074a6069481d2782a4e074960e9281d23df246074860a9081d1f83a3e0747a1257c24ad84957092a61253c24a584947092860e4ec1c9d049390726e0e4d81c99839310724e0e49824928085f010b60215c04298084f010960211c04218083f01076020dc04198082f0105a020ac0414808270104a0208c04108081f0103602064040b8081301022065702cac06954032a01692025220294c0b2901a51014a004954b66d80ed8034b6059680d2c81658004365a060032780ed22c1a205a4809488065302ca406944032815c12004225d45fb88b76515eb22986b5f076b61ad5c1da986b4f076961ad1c1da184a5f0b4b61295c2d2984a4f0b49616928252386a460b4860e8fc1d1f04a3d0946e128d41d1983a320b2be065782cad8595a0b2ae1a5582ca9819520b29e0a5382ca58594a0b28e1a5182ca1829420926e124d8249a8392f0725c0e4b4042f8085b010ae0214c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081d0103602064040b8081501026020440dae08b58096a806d4249a402b4001079100c03db401b60056994cd2025a202b400b29012510041e430300105904082801e41030096d81eda025b251360010d93c180041e40030034600648004163e0200f4b006942412401a3001058fc080541e3e0300f6d006d8239ac02b500369934d2025a201b4007491309102ca4049449609002110041e3c0300948920d1024a24945e8e8a41ad3435a281a5e0f4b41e9580d2904a460948a0a8f82d1d05a36054641253424a28392d052520e49414908082d0105202094041087b5a096ac0ad3815a104a3e0b47a1251824a28493e0b27a0e4b81c910083e01072120c80418bb0300b270124d2102e41050 15 32767 7 127 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c464e2026f05299c94c04a6024f0926828c4e3d125be54b7cf5bc02cc255d12ad8250cc1e93ca3a2429e0f2486c18360019040c8006008261413000901048001a14001a 0x7d6803ac0129702d287f15c032b1e05500ca80294cf82880e4f3b89a01c5003680071780e2d01c56038a406d780da901b4e0369bf49341d24f824507482228f7e11a8195a032ac0a5342ca4829450b282164e42c988084d010920211404208083d0106a071402ca00084cf2080069002ca001b5e036b406d580da902b4ef4695e0d1815a101a5e034a41a92bb92301a3e0347a0657424aa8393d0b2720e4d42c98859290b242020f4041c8083501062020b4041281c5f038b60715c0e2981b5f036b606d5c0da988b4f0d697f8d1c35a181a5f034ba0696c0d2d01a57034ac12954252785a4b0948e1690c251f85a3b0946e168cc0caf8195e032ba0653c14a70194b032940651fd8a30194303284064fc1c9f0193b03274064dfb09b0193303264064bc2c970192d010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02074040d808190102e020540409808110569e0ad2c15a382b430d49e1a92c352386a430547e0a8ec151b82a330929e1252c24a3849430127e0a4ec149d029370526c0a4cc24978492b0924e1248c44278884b1108e2210c041f8083b0106e0a0cc34178682b0d04e1a08c040f8481b0102e0204c162f82c5b058ae0b14c15af81b5e056b60ad6815ab87b56056a606d4815a782b4e0569a1a97c352d86a570d4a60a93c152682a4b0548e1a914152182a3f0547a0a8ec1d1c82a370d46a0a8cc15188495f092b61255c24a98294b052941252414a382946052860a504149b829360926a124bc249584927092460217c042d80857010a60213c04258084701086020fc041e8083b05074020e7a01c008370106c020d4041a0083301062020bc041580827010460207c040d80817010261a9902d2c04a54032d81e5900cae05958e42a806540252e05a50072b81656024aa03950092880e4f3789a00a400b28006d783dad07b56036a40ad3825a504b46056841a92b792305a3e0b47a1253424a28393d052720e4d41498859290b242020f4041c80835010622317c162d88c57058a7c4d7c35ad88b570d6a60ad3c35a5f0347056861297c2d2d85a5a094ae229582d2982a4f0549c12934252384a45054860a908251f85a3b0b474128de291b05a330b2be065782cad8595a0b2ae1e5582ca9819520928e1251824a28593f0727c164ec2c9d05937dc26c164cc1c990292f0525c0a4b4042f8085b010ae0214c04278084b0108e0210c041f8083b0106e020cc04178082b010520209c0411808210103e02074040d808190102e02054040980811098be07178262d87c5a098ae13158262981c52116be0ad6c45ab82b530969e12d382da686a5f0d4b61a95c352984a4f0d49a1292c1d2484a470948a1290c1d2082a3f0d47a1a8ec351b86a35054661257c24ad8895a092ae1255824a98294f0529c0a534149f8293e09276124e414998293209262124bc24958692a0924e1249824918085f010b60215c04298084f0109a0212c0424808470108a0210c04208083f01076020dc04198082f010560209c04118081f0103602064040b808130102206d783dad07b56036a40ad3815a502b46056841a968452b02a4e054840a8f8151e8294d052940a51824a28393d0b2720e4d42c98859290b242020f4041c8083501062020b4041282c5f058b60b15c162988b5f0d6b622d5c35a982b4f056960ad1c15a184a5f0b4b61295c2d2982a4f0549a0a92c152502a470548c12914251f85a3b0946e168cc14af8195e052b60a56814ab87956052a60654814a78294e0529a0a4fc1c9f0293b052740a4df589b02933052640a4bc2c970292d010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02074040d808190102e02054040980811034d81e9900d2e03a58114a806940152603a48d04880a9000d2e07a54cc4d80e9a03d3203a60034b81e95024b605960010d9941800d1a01938076918cd100d2603a48c4488069002ca404944c2090021100e2f07c5a0f8ac071481da703b4d0549a0e924152283a41074720e8c424a6829490928a0a504249e84935072540e4980426808490108a02104040c80811 17 131071 7 127 11 2047 19 524287
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5a128e11a08625acf916aa1e4f7d745e69e709259ccb642616b4b5a2156586592096009576155a864d135202842ca8f728388a8ce2828f54969a1c52c641a0fb2c28ac001440000 0x2b4901b4101a4607a4507c5e01c5d01b5e01b5d02b4901b4103a5903a5101a4607a450495d049550085e0085907852008519e05001c5d01c5901c5501c5101b5e01b5d01b4e01b4207a5d02a5907a5502a5101a4a01a4608a3d902350495d0595904955059510085d00859008550085101c5f01c5e01c5d01b5f01b5d01b5b01b579d35501b5301b4f01b4d01b4b02b4901b479c34501b4301b4101a5b01a5a03a5901a5701a5601a5301a5101a4701a4607a4508a3f03a3b8f23703a330195f0195d0195b0195706955019530194f0194d0194b05949019470494501943019410693f7113b06937089330392f0692b06927039230085f0085b008590085700853008510084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f07b4b07b4701b4301a4f03a4d00a4b03a4703a4501a4303a3f03a3b03a3703a330194f0694b06947019430693f0693b06937069330392f0392b03927039230084f0784b00847008430883f0883b08837088330082f0082b00827018230681f0681b068170681301c5f07c5b07c5701c5301b5f01b5e03b5d03b5703b5501b5301b5203b4f03b4b03b4a03b4708b4603b4303a5707a5603a5503a4f02a4e03a4b03a4a03a4708a4603a4302a4201a3f01a3e01a3d0195f0695b06957019530694f0694b06947069430393f0393b03937039330392f0392d0392b05929039270492503923039210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0382a008299a0280082700826008250082400823008210081f0081b008170081303c5f03c5e03c5d07b5f08b5d07b5b02b5907b5707b5507b5302b5101b4f08b4d07b4b07b4707b4501b4301a5f01a5e01a5d01a4f01a4e03a4b03a4901a4301a4203a4108a3f03a3b08a3a08a3708a3603a330695f0495d0795b05959069570495507953059510194f0694d0794b0694706945019430693f0893b06937089330392f0692b06927039230085f0085d0085b00859008570085500853008510084f0084b008490084700843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301c5e01c5a01c5601c5201b5e01b5201b4e01b4d01a5d01a5a01a5603a5502a4d03a4902a4503a4103a3903a310494d0594904945059410693d069350084d0084900845008410083d0083501c5f01c5b01c5701c5301b5f01b5d01b5b01b5a01b5701b5603b5503b4f03b4b03b4703b4301a5f01a5e01a5d01a4f02a4e01a4b01a4a01a479724601a4301a4201a3f03a3e01a3d0195f0195b01957019530694f0694b06947069430393f0393b03937039330192f0192d0192b05929019270492501923019210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081b008170081302c5f02c5b02c5702c5302b5f01b5e02b5b02b5a02b5707b5602b5301b5202b4f02b4e02b4d08a5f03a5b08a5703a5302a4b02a4a03a4902a4702a4602a4302a4102a3702a36942350695f0895b06957089530294f0294d0294b0294706945029430293f0293d0293b05939029370493502933029310392f0692b06927039230085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b008170081301c5e07c5a07c5601c5200b4e00b4d03a5a08a5602a4e02a4d02a3e00a3902a3202a310494d0594904945059410293d069350084d00849008450084108c5f02c5b08c5702c5303b5f03b5b03b5a03b5708b5603b5302b4f02b4e03b4d03b4703b4502b4302b4203a5f01a5e03a5b03a5a03a5707a5603a5301a5203a479424603a4502a3f02a3e02a3d0695f0695b06957069530294f0694b06947029430393f0393b03937039330392f0392d0392b05929039270492503923039210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081b008170081308c6801c6007c549035408a5401d6c08d6407b5c08a6403a3802a3400b5001b4007c6801c6001c5c02c5807c5401c5002b589035407a5406a5c05a5004954069446f13405a5806a5406a440495c0294c039449245f01c5e08c5b07c5a08c5707c569145301c5208b5f02b5b08b5702b5303b4f03b4e03b4d8f25f03a5b08a5a08a5708a5603a5302a4f02a4e02a4d02a3f02a3e03a3b03a3902a3302a3203a310695f0895b069577e1530694f0494d8e14b0594906947049458d143059410293f0693d7013b0693706935029330392f0692b06927039230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4701b4301a4f01a4b01a4701a4302a3f02a3b02a3700a330194f0194b01947019430293f0293b02937029330392f0392b03927039230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4303a4f03a4b03a4703a4302a3f02a3b02a3a02a3702a3600a330694f0694b06947069430293f0293b02937029330392f0392b03927039230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4303a4f03a4b03a4703a4302a3f02a3b02a3700a330594f0594b05947059430293f0293b02937029330392f0392b03927039230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4303a4f03a4b03a4703a4302a3f02a3d02a3b02a3703a3500a330494f0494b04947049430293f0293b02937029330392f0392b03927039230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4303a4f03a4b03a4703a4302a3f02a3b02a3700a330694f0694b06947069430293f0293b02937029330392f0392b03927039230884f0884b08847088430083f0083b00837028330082f0082b00827038230681f0681b068170681302c5f02c5b02c5702c5303b5f03b5b03b5703b5302b4f02b4d02b4b02b4a02b4702b4603b4502a5f01a5e02a5d8b25c02a5b02a5a02a5707a5602a558a25402a5301a5202a4f02a4e02a4d02a3f03a3e02a3d0695f0695b06957069530294f0294b02947029430393f0393b03937039330292f0292d0292b0292a05929891280292702926049258812402923029210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0282a00829870280082700826008250082400823008210081f0081b008170081301c5d01c5901c5501c5101b5e01b5d01b4e01b4206a5d03a5906a5503a5101a4d06a450495d0295904955029510194a019460493d049350085d00859008550085101c5f01c5e01c5d01b5f01b5b01b5701b5301b4f01b4d01b4b02b4901b478534501b4301b4101a5f01a5d01a5b01a5706a5501a5301a4f01a4d01a4b03a4901a4706a4501a4301a4106a3f06a3b06a3706a330195b0195a04959019570195601953019510194701946049450493f0493b04937049330492f0492b04927049230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301b5e04b5a04b5601b5202b4e08b4a08b4602b4206a5a07a5605a3e05a3d0495d049550594a069460393d01939039350193105929059210083d00839008350083101c5f07c5b07c5701c5301b5f06b5b07b5701b5308b4f06b4b08b4706b4301a5f01a5e04a5d04a5704a5501a5301a5204a4f05a4b05a4a04a4708a4605a4304a3f05a3b04a3705a330495704956049550594f0294e0594b0594a059470894605943029420593f0393e0593b0593a059378313605933039320192f0192e0192d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081101b4f07b4b07b4701b4301a4f06a4d06a4b06a4706a4501a4306a3f06a3b06a3706a330194f0494b00947019430493f0493b0893a0493704936049330492f0492b04927049230084f0584b00847008430883f0883b08837088330682f0682b06827068230081f0181b008170081304c5f04c5e05c5d04b5f08b5d04b5b02b5904b5704b5504b5302b5101b4f07b4b07b4701b4304a5f06a5d04a5b03a5904a5704a5504a5303a5101a4f06a4d06a4b06a4706a4501a4306a3f06a3b06a3706a330195f0195e0195d0194f0194e0494b049490194301942049410493f0493b0893a0493704936049330492f0492b04927049230085f0085e0085d0085c0085b008590085700855008530485200851810500084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b0081700813 18 262143 7 127 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf218f102f100f100f100f002f000f000ed06ed00ed00ec81ec01ec00ec00eb81e807d22caacf96a883a6838083808380808680807d8667ac53a83fa82ba80057 0x2c5d01c5902c5501c5101b5d02b5901b5502b5107a5607a5507a4a07a4608a3a08a360495d0595904955059515b129251210085d00859008550085100a5c07a54bb13cba1300185c028540284c01844b802cb7024b2010b0024b0014b21240185c028540284c01844b103caf03401b4f02b4b02b4900b4701b4302b4101a4f9e24d07a4b07a4707a4501a4302a3f08a3b08a3702a330194f0794b07947019430293f0893b08937029336512f5a12b4f127221230084f0284b00847008430083f0183b0083700833bd02fbc02bb9027b6023b501fb401bb3017ae01302c5f02c5e02c5d01b5f01b5e01b5d01b4f01b4e02b4b02b4901b4301b4202b4107a5fbe25d07a5b03a5907a5707a5507a5303a5101a4f9d24d07a4b07a4707a4501a4302a3f08a3b08a3702a330795f0495d0795b05959079570495507953059510194f0794b07947019430293f0893b08937029336412f5912b4e127211230085f0085e0085d0085c0085b008590085700855008530785200851ad0500084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4700b4301a4f01a4b01a4701a4302a3f02a3b02a3702a330194f0194b01947019430293f0293b02937029330392f0392b03927039230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301c5d02c5501b5e01b5a01b5601b5202b4e02b4a02b4602b4201a5e01a5a01a5601a5202a4e02a4a02a4602a4201a3e01a3d0493d0593904935059316312d581294c1252012100859008510083d0083900835008310082d00829008250082107b5801b504834802b400083ca70300195c079540294c0d144a50180081401b4f01b4d01b4b01b4702b4500b4301a4f01a4b01a4701a4302a3f02a3b02a3702a330194f0194b01947019430293f0293b0293702933a912fa812ba6127a41230084f0084b008490084700843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4700b4301a4f01a4b01a4701a4302a3f02a3b02a3702a330194f0194b01947019430293f0293b02937029330592f0592b05927059230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4700b4301a4f01a4b01a4701a4302a3f02a3b02a3702a330194f0194b01947019430293f0293b02937029330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f01b4b01b4700b4301a4f01a4b01a4701a4302a3f02a3b02a3702a330194f0194b01947019430293f0293b02937029336112f5712b4b1271e1230084f0084b00847018430083f0083b00837028330a82f0a82b0a8270a8230a81f0a81b0a8170a81301c5f01c5d01c5b01c5a01c5701c5602c5501b5f01b5e01b5d01b4f02b4e01b4d01a5f01a5b01a5701a5302a4f02a4b02a4702a4301a3f01a3d01a3b01a3a03a39ab23801a3701a36aa235a323401a3301a310195f0195b01957019530294f0294b02947029430193f0193d0193b0193a05939a2138019370193604935a113401933019316012f5612b4a1271d1230085f0085b008590085700853008510084f0084b00847008430083f0083d0083b0183a00839a00380083700836008350083400833008310082f0082b00827008230081f0081b0081700813 16 65535 7 127 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x32cb966804b 0x1c5f01c5e01c5d01b5b01b5a02b5901b5701b5601b5301b5101b4701b4607b4501a5f01a5d01a5b01a5708a5501a5301a4f01a4d01a4b03a4901a4708a4501a4301a4102a3f08a3b08a3702a330195f0195b01957019530194f0194d0194b05949019470494501943019410293f0893b08937029336912f5d12b54127281230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081302c5d02c5501b5e07b5a07b5601b5201b4e02b4a02b4601b4207a5a07a5602a4e02a4202a3e02a3d0493d05939049350593100859008510083d00839008350083101c5f01c5e02c5d02c5702c5501c5301c5202b5707b5602b5501b4f01b4e01b4d01a5f07a5b07a5701a5302a4f02a4b02a4702a4302a3f02a3d02a3b03a3902a37c023502a3302a310195f0795b07957019530294f0294b02947029430293f0293d0293b05939029370493502933029316712f5c12b52127261230085f0085b008590085700853008510084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b0081700813 14 16383 7 127 11 2047 20 1048575
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_6 (Nat.sub p 192)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x5a7e0235016975a976b817d702bba279744c2b813db82cb70495c08eb80fd701bae02f5e492bc1e58014af0695c04eb42800b47a0471408d69097d212ba70614849e940c52123a0469404e2809a50038016873c14271aace3450149f340a0052580a479748c0290c051fca246014771b17e3629c83548d4bf1a52e34a180a37874b90e9521c944392487050028ce15a28094f8326c0252e0428009477f2b8ecd1df126be2357628ceed29e4203bb467748cec4d804a1ba0380127ee4551b9afb73476f48cdc4d8049d809376b26c024cd7e2fb42445f8b6ca9b194302fc5761688c291184242fc535f48c024bd5a2fab45b5a6d8b41815a2babb4457090ad14c04959545f536905516d3db02803c4f0c05515d2da425a444b0905514d1e2f24344478a454d28a8a515b4f2b69682171042815b473d4687a0e0f41a15b432b2745613cac2595847342a868130d4221a0442b086560fcac1d97c582f8a0560dcb02e160542b066540c004938145f272880516c89b61116c23028441800a2b8f3441e2883c1200a298115c022a80453051af0a35a170a028d58541c0a3520228c16d3c2da587a5c0f0a016d1c311a060380b686045100da781b4b070a006d1c111a02038036860406004918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 194 bds_34 (dagTraceF m_34 s_34 8 f_34) (cur_34 0) s_34 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 194 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 194 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := nj_34_6
theorem lb_34 : LowerBin m_34 s_34 g_34 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x111f175f00000000
def ep_35 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_24, s_24, 5, g_24), (m_26, s_26, 5, g_26), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_19
  · exact lb_21
  · exact lb_24
  · exact lb_26
  · exact lb_3
  · exact lb_1
  · exact lb_6
  · exact lb_9
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c490d24049012404510a5c01a0001 0x2b5d0b5a0b560b550a5e2a5d1a4e6a4a6a461a420a3e0a3d592d392959253921482dd029482520216c5e1c520b5a0b561b4e1b4d2b451b426a5e0a5a0a566a521a462a451a3e1a3d592d392959253921482d7829482578210c5e3c5d6b4d1b496b451b412a5d0a552a4d5a492a455a41095a09590956395109460945592e3922484d8849484588416c5e0c5a0c566c526b5e1b523b4e1b4d2a4d5a492a455a411a3d2a35095a0956194e194d193e393919321931592e3922484d784948457841183d4835381d48150c591c51495d095a09560955194e1942493e6132892a4926085e485d184e684a68461842803e283a28362032382e882a88263822081e081d293408540814184c4044382c30242a393a31495e6152794a4946493d293a29362935392e3922505e085a08562052184e784a78461842283e483d382e582a58263822281e281d6b4f0b4b0b471b432a4f0a4b0a47c2431a3fb23b2a371a33a14f094b09473943193f393b91371933592f292b29273923484f084b08477043183f783b48371833482f282b28271023381f881b48173813001f 14 16383 6 63 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 14 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 14 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x6666666666666666
def s_36 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_36 : Nat := 0x6064602060666
def ep_36 : Nat := 0x200002000000640000004600006004000040060000606020206060000000000000000000000000000000000
theorem epk_36 : ep_36 = edgePack 0x6666666666666666 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_1
  · exact lb_0
theorem sub_36 : ∀ b ∈ bds_36, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe006e0b701b02d806b07581a81d406907481a40c246103081801c0060030017c1b03d802c014869c24c0a4092008c12b6c0d4001 0x1623c1e1341c2340d1241a13c1813c0c1241623e152321013a0b1361412e1312d0084e00842102340c13000c5801c500e2400d1400b1240284c018400195c009540913c0812c018180281401a5c00a54018280282403234009340195c00954018180281403234009242134e1f3421d24e1b2420523d0223a1923617235122340095e0095a00956009521114e0f14a0a146071420613e0513d0412e0212d0085e008520281d01819028150181100b4f00b4b00b4700b4300a4f00a4b00a4700a43c523fbe23bab237902330094f0094b00947009438d13f8613b72137561334812f3612b23127011230084f0084e0084b0084700843008420283f0183b02837018330282f0182b02827018230281f0181b02817018130001f 13 8191 6 63 11 2047 20 1048575
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0e9174038c5c40e106f076c37313805c00e00700321958eac052129014809c24e025092809404612108f8411b0800208100002 0x204e00cae009541a25806060140a3324c032b802551689a01818050280c480191a0195c012a80a050142e00854030391cd3a29a14424a8448d048fa011ea42350446402579f8ae8195c012b40255804aa80954012a4f8539e8a53c14676284e84d9209ab912e0425a0217804290281d70034060640c0c370160502a0a0500c0896120018b00714199263214c05098061000d2e00a545a468544c140920182805048bc8f080902d24058280a84f08090282404e280024f018960093c0625802d7805ad00b56016a4d4d39a1a53134660684b892959232423e0847aa452930a32513e0c27a944b92094991222e24248480042f008520507a060e4141a818312c478884d1011a0e134 13 8191 6 63 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00760bb01d80e22f103881b059124706381142841c105e0aec16c2b505a80cc2601ad0c5c428114008083821c00a10404182003 0xbc4d00524035700554b84f2d93405050145c01152c83cb00d00c1cd4936ea4ade91b6a45968f8da320157b615d03570055a015580555015500552d653b514dd24fb393dcc4f1d93aca4db1935c04d03932be4bae92d01178045205076d01a030640c18ae0581415050500c11128d1124ca85000654030a01424128e00e5c01950723c030a01424645300e5c019514124030a01424644d26134544900e5c019501424055700554034b2ab4aa6d18065ea49740e5c0196806560195406540194a8a4ea092a7a469c909ca3e0a8f6694e9650a093a804e529360a4c5292674494045e01148142d940a80c29030a248260509414240308599348c8d17934104921a403c530d124304d00554030601414 13 8191 6 63 10 1023 18 262143
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21d90298d4c0a215006801400962cb0258118545221050807833c01d04c0a6002e09700b804852010d0c6801c60c0860000c000 0x4313827134281247b13e711324312a7d1260084e0084200a4c7b1400094c00c5802c5001b4c7814c7714000c5801c507524c742400284c00c5e00c5a00c5900c5800c5600c528545101c507934e5f34d8324e8224d8124c50249312457f2427e2417c2407a14e6b14d7a13e791396f1326d1314212a261260085e008527604e0284d0284c01849028457304201841018400c124712407014c621246e14c009546813c641340181802814009446815c009542d1345c018590140084e008420d1304c12c1c1206415c009540913c5e12c5b018580140c1305e13a621364c12e611220084e00842 13 8191 6 63 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0260298024868f0e3c08e06206880220083160c08301f855a916805514f583c04ec13518c053000a8612603450d0020508001820600006 0x84e008429c15c009549913c0812c95018920140e23046138201300c1309923a98236461297d1210084e0084201a5c00a549612895124028240295c009540192c9301892014a334da134aa8346a634500a5ea525d01a5c00a5a00a5600a5500a5400a52a424ea324da223ea123d451391f1314e12d9f12a9e1299d1289b1269a12597124071210085e008520282d9402a01829018289102602825028240182100c5801c503214c0284c0184000b5e00b5a00b5600b528734e6a34d3523d8f2398e2354e2318c14a8b1497a1466a1417a1368a1354d12e1d1220085e008520283d018390283501831701346e14400c5801c503324c0e2400284c0184001a5c00a540812801828028240195c009540913c2d13401818028148c24e8b24d792455d2424423a292360095e0095a00956009528a146791458913e3d13a881360f1328712e5d12d0085e008520281d01819028150181100b5c8425c802500285c0185000c58844500e24c7804c750400084e0084200c58804503324c7b14c7704c74040 14 16383 6 63 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcc5916b85581ac051168813c29e0491a3071808034002000ec57603b01b0a4a424011047063801a088144001c10e00508280005 0xc434ec334dbb345a134200a5e00a5a00a5600a52c2246bb245c123ea123d5513d2e1355012dc0129bf1250f1210085e008520282d01829028250182100b5cba15cb61500285c0185000a4cb314000a4c00c58ba4500d34cb104cae0400084e0084200c58b6450b324c3214cb004cad0405423c2c2342d134b323ea92325412d611250084e0084200c5802c5001b4cb104cb004000c5801c50ae14cad1400284c00c5e00c5a00c5900c5800c5600c52bd45101c50bb34ea234dbc24ea424dbc23ebb239a8232a6231b914eb814db714c3d14931145b5142b4141b21405312d2b1250085e00852af04e0284d0284c0184902845ac04201841018400c124aa24ca914098124a724c00a54a01289c124018280282400a4400a3499124a025c00a54281249602893024 13 8191 6 63 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x600aca9e120a212cc29802800 0xb5801b503323c0283c0183000b5e00b5a00b5600b52c134ea334dc424ac3249bc246a3241bc236c22353513dc7139c61353b13147129211210085e008520283d018390283501831aa234a724400c5801c503214c0d1400284c0184001a5c00a54081282812401828028240195c009540913c0181802814 11 2047 5 31 11 2047 20 1048575
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_6 (Nat.sub p 192)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0xc62738c4d4051fdfb4ebf69b7e91afd1f5f929bf24a028eeb228d623eac47375142b0a75614dac2996d142b0a156141b347d58502c02658040ac09d5a532b4a0560420146f52932a4a048b46a749922d16452ec8a4e9149b228fa451ed025c91255224a644944e15c9124d22496611d4c236912492a4a254924882a9203124052441300a338e4731c8d4049fc3a4e8749b0e51a1c9f439368725c024edce28c24507349ce6935cd264045073484e6905f49339a407b280e64f9cc9cbb94c77280e6139d1263a24073084024ddc1203814c5748cdc5315d22ab95d5729cae5355c9f3415c5727aae4f15c9b3215c5726ac24d984912b9345725cbc4d15c96ad93c5b268ae069601e2c0345702c024cd25a52a1404968c92975252724a4a4948c9290924a72613449284920a924130092f3769c8c8d0dda11ba4a434806e918dd1f1ba3d372ba6e538dca51b946372846e4d8dc971b81a3702c024ac91a71234a324986453091a3123422f47848928b120161402448c544f090a513a4027280485189097121290124e444d009a710234026843c4d009270e23402484344f0091b0c13c0246a268f84d190992e1325a048d008a70823402294169002ca0061300b24804518209e0412c02284044f8089e8112e03468044b404918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 200 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 200 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 200 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 200 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 200 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_6
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xc3c3c3c3c3c3c3c3
def s_37 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_37 : Nat := 0x103034303030343
def ep_37 : Nat := 0x200000000000240000000400002004000000040000000000000000000000000000000000100004000000040
theorem epk_37 : ep_37 = edgePack 0xc3c3c3c3c3c3c3c3 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_37 : KnownBin bds_37 := by intro b hb; simp [bds_37] at hb
theorem sub_37 : ∀ b ∈ bds_37, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_37] at hb
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_37] at hb
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa605302981403a004e0a6833409a04b0a5812819404a025012808e1c7023811428a044062011008413439a00d0064131040e0001 0xe8440e024078140d04406014050100b9380b0380a14408b4008130078300694c06018051240404c0382c1014a0f9460f13e0d9320c92a0c1260a84e098420903a070360582e048220301e0101d02044018240101c9d34f9cb4b9934795b439324f90a4b902478da438d23f8aa3b8723783a338114f7e94b7e1477b9437b13f7893b75137719336f12f6c92b6c127699236904f6684b5f84a5f04754846538435303f4d83e4c83b4c037488333a8323a02f3782b2e02a2d827208261f0231e81f1c01b1181a1101702816008130001f 13 8191 6 63 10 1023 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46c1ac6b0a86a095623881f37c1d2741d0741d068da05cd7050d4050140489204804e0c43004801 0xfc1c901420141c141924f05cec54e83ce4341044a02420141044d8245814b42c9c24c044bc243c14b4440c241c14ac440c243014a04c9c44dc4dd44ad046cc45c844c43eb832b02da82aa42698259424901618151818842458145030 10 1023 4 15 9 511 16 65535
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8b2093a318c212806008020074dd0741b26c1a1681a0681a05cd705c152541324c1124042e08002 0xc0132f844dc137604ad611b5045d2113403eca0cb20268e097101d5406b0816bc056e8148e0a29924b40528130ac5126124aa0529938a40e282449ad026130960c2484c90072314406492204c060b05124b292ac246ae8faa232a253a79429c4ea51368e4b9f92d8a0b4c025860661011801106014 10 1023 4 15 10 1023 18 262143
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8158eb0560ac1582b04e49c0b4550a81500985301c52c658081900184300600c018018c3006000600000000 0x7f111f8240f051ec4c7a111e42c78092404d8c12a2c468a1162444880fa1c3d850b5942a8409a042580091f41d2e069f01677055d814640912424480911d3473171c854710b1c02440111242460051004453091b414630717c14671113024660518c44480903014 11 2047 5 31 9 511 18 262143
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c270949d868d916058060180601806011738ce0380e02ccb01d0701c0701c043100401000400000 0x13cd22749e52a4aa248d348fa1d1eab92d9f24a3c0b67012c78444c0481e052680e4404c872992e172582a4a83c94069260b248124784483048f60523c22470248d0290c0b208123f81c7a0290c11130123c8148309904111f80e3c014 10 1023 4 15 10 1023 19 524287
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0262982608ce308c23080e00789e0709b16c192641725848e1885110440100400882008002 0x5d848bd059780723d225d124b90491ed02d8a05a84040689660d100a6588185048808d12b89a0204cac05828512eda75434da549370906dd1eda235b229ab0516c09cd7931ad09a3e116ac1cd5031530482c052a00e43840a42994613285a45003c 10 1023 4 15 10 1023 19 524287
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5701c02f1bc2a59ce6198251942057c5e1781d1741856018054d504c9304c10340100400e23800e 0x3892e70a54e0051be0902c0a2202403049ba57370aa21834db031b40535c9015038180681409358226ba344206812093540c6a014cc0897a112f0225d954d1079a00d33c1667024bd088a60930c0a6301cc20297811318120b014c30598409330235d845cb07d180cb2816b602ac904d900971c126281d350358805b040ae0014 10 1023 4 15 10 1023 19 524287
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047606f97c3c5e0cd5d2e170aa5424d2089442050079239008040201008016048200200 0x8089e4004d1560a8ff0187f00a3ec5006a0b01f0540a0223e8091f64a8aa054098123e4061f00281e03c170183d4111e8048120247980c3c805022028100140780a3c1161de8a0ee24c769203b0131d60800e014748ae3a0551ce278e61347280c3900501a0280c014 9 511 3 7 11 2047 21 2097151
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x984a65105793c1e0e27032d90c1602e570b13f9e0f0783c1e0f04e2090072380a8241001 0x23c0291f3545782a13c0d23a0511c0242b81e1940c232089180142701a45c0a22c0484d02425812130092288b113450890a6444502200990f04025012434972184a90b128850924240a210048170140b00a4189220a48904048818220540515808804044 9 511 3 7 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4522753891c4a21098440600f963b0180c060301809644a2102802e944a049240941601 0x9f0249e8145b8549e0489d8445283c460305b0445a844478449c25c9ba509b15c9a9509a05c998505a04498a38982349793897134968389603429024298249514894944940489384428824588442004492928921245805491828910248fa40360582c05428044 9 511 3 7 10 1023 20 1048575
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_9 (Nat.sub p 288)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0x9e8249e8149d8489d84400b4f00b4b99a5c99a509995c999509985c9985000b4796238962349613896134960389603400b439394893944938489384400a4f9112891124910289102400a4b00a478e3548f0148e0288e02400a4300a3f8c0448c0148b0288b02400a3b87c5887c508794c879408784c8784000a378425c842548412884124840288402400a3381a4881a4481848818440094f7f13c7f1347f0187f0140094b009477c2547d0247c0187c014009430093f7a0447a02479018790140093b75c5875c5075a4c75a407584c75840009377215c721547213c721347201872014009336fa5c6fa546f8286f8240092f6d15c6d1546d0186d0140092b009276a2346b0446a0186a014009230084f6703c670346702c670240084b600466003e6002d600266002560024630246001d600166102c6102460015600140084a008475e02c5e01c5534e5c9245c824552415523d5a9405a84055235598345514d588185513955131571345504d5602c5503955031008465401c008430083f4e24a5194c5184c4e246503485003c4e1254eb484e93c4e0250083e4d01c0083b008374905c490544903c490344902c49024008333b04d4684446824468143b04a3b0463b0453b0443b03e3b03d430443b02d3b0264104c410443b0253b0243f0443f0243b01d3b0163c04c3c0443c02c3c0243b0153b014008320082f3805c380543802c380240082b2e84d368142e84a2e8462e8452e8442e83e33044330142e8322e826318442e81d2e8162f84c2f8442e8152e8140082a008272d0142124a212462123e2a9442a8142123229138290382114e28244211422113a25b402593025830211362404c2401c2112e231442102d2204c210192101100826200441f81c008230081f1c85c1c8541c83c1c8340081b1204d1b0241204a1204612045120441203e178441782412032168441202d158441202a120261384c138441202512024120160081a00817108240314a031460313e0e0440e024031320d0440312a031260b1380b0380304e0a144030420303a07b400793007830030360614c060180302e05124030220384c0382c0301e0081601844018240101c008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 319 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 256 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 256 288 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 288 319 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := nj_37_9
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xff00ff00ff00ff0
def s_38 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_38 : Nat := 0x110075003100770
def ep_38 : Nat := 0x200002000000640000004600000000000000000000000000000000001100200031002200110045000100440
theorem epk_38 : ep_38 = edgePack 0xff00ff00ff00ff0 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_38 : ∀ b ∈ bds_38, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910e44091024408b1a2c08a06280870e1c0850a14084061007d1df407c05ec17a05e41760dd417501cc27109b836d05b405e3cc6d01c0001 0x80d701f35000c1101d14c0705100193c0024d00181806c0501924c0064f00093405c0501324c03c500133400551601445000293001a400488f00e1300441300f340038910019200200b00713c0064a00b024006930019240200500193000248000a4001c8c0061340064e001b4e006d3400a490029040c2390288c40193a0064e4019380244d8019310144b8019220100f4030350d4d3c3434b0c0d1c2d34300293c01a4b00692800a470ac91801a430028fc2423e0068ec00a370068cc01a3208853c2114b07851c1a1430604fc1613b0404dc0d1330064bc0092b00249c0192300613c0184b00612801847008118018430020fc0083e0020f40182f0020ac0082700608c0181f00606c0181700604e1834f82cd2df334774cd0c00a4f00692dc624a00291db824600690c00a3f6ac8f801a3b0028dc01a336748c98d14f5fc52d731474d850d2613f4384eccb1372b44cc0192f0024ac0092700648c0084f00612c8d04a00211c5704600610c0083f0dc0f80183b0020dc018330040c80082f0020ac0082700208c0081f00606c0081700604c0001f 14 16383 6 63 11 2047 22 4194303
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe437203787bc0de06a17500f6d7a03911a0ad00680340178abc05a125212807483a01b08b0a580281110c2981400028000000000 0x8209900110041e3f0340305802090881a0182c01048ed161d2281724c0129806502b1a7d534ba468f3cd0c052780a4b014940291e612300a430147e068f8051e8094f012972452804a38094601286024fc049f0093b0126e024ce30990092f012560249c0491c404f860970811df021bd03f78076e40ddc0198082f010560209c04118081f010360205c040981a4801488a88f1b02200a3c0346030150041e01830014b80694198ae32150620b8a44f058222824c03470028d1789c2e134140a8060e0041a00b4e0369a0292561208183a1206c020b80416a72341006898d100d1a291240e0880209138920082403480988c0301a2a34e5068402929292301a3e0147a644f4909a8184a0a08c020f8041e81a4801488101500c2423044 13 8191 6 63 11 2047 19 524287
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20690318d8c0c606303006ced601ab15580ac04c2a6013007c73e01f00a945402808c2060030008404000080000000000000000 0x7585f6a0bcd2175a00053c01a60b6d4168262c84400e9e01d3807a68064f00c96019240323806438c483148fe211dc1a377f4660153c02a58054700a86014fc029dba13a00a6e014d802998052f00a5c014ac029380523712440113c02258044700886de0fdb41db603764066c60bd8015ae027580460107c020d80417008266291006a4005444e6a8038e003180052c01a406c97002ae00d50540b8a614135aa0063c01c68034a00292288285004801d3803a680e4901c829c8e53518a593a00a6c014b9209100e3c00c9496918071f0063d00a8c01515289f00d3200c9490918071f0063d01a948e518029f0053d00c908a91006a400544 13 8191 6 63 10 1023 19 524287
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xecfb0e4b90dcb25c0b00b8ab37f1e178168581334c121445013c4f03c0f03c0d219c601445001400 0xf8d100e44f04f0053cf60c3da30ee4b00f40f88c0054cec4b3d040018d00d34038c3b830f0903b234014d0074e03d340649fc907ea3df28d40536014d7a92e0348b7039d60c4053c01d380f4d019279a41034eb9136014b8052de0d700d38014d37248d40c33834cc0933938cc0d35a48d4513485cd00f32834030b00424010931350c21700454030b00424 10 1023 4 15 10 1023 18 262143
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe407203901b45da06d03489a40d20690318d8c0c6063031818c0b252cb4e9e740322180498a4032000f046841480a00500280005 0x9d14c9c1440193c00934700140193c009340181899014974589645000a4c01a409504c018409234a9134600a4a00a4601a3e01a3d0194a901468f13e01932ac34fab34ba8347a534300a4f01a4b01a4a00a47a324601a4300a3fa123e01a3b00a3701a3301a32a014f9f14b9e1479b1439a13f9813b94137931330192f0092b00927019230084700846008450183f8e03e0183b0183701833018320182f0082b00827018230181f0181b01817018138934a8734601a4a01a4600a3e00a3d7e14a009460093e0093d0093c0093573132620395b0318b35c7d14801938009340093c8935000a5801a500092c019200094c7c138850407b138852407a13800c5c01c50872400095c01950791388605c840508225c01928009248102880024 13 8191 6 63 11 2047 20 1048575
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00b84b80b61b60aa6aa0aa0aa0a43a40a409869809618e48c151e4a3405400400327320320285280188161068003000 0xc1450bf23cbe14c0e030bc14cba25801a4800a445a0540184800844b7248b615059044b414c0193c00934b312c0181800814009440193c00934018180081400924c935ac8356c734ec6342c425ec2252b024dae24abd246bb245b915eb815ab5156b2152b114eb014d0193e0093a0093601932af12eae12d9305a580563804e0d0420081d01819008150181101a4800a448204400a3c01a309204c0083c0183000a5c01a50aa15ca91500085c018509103c01a3800a34a7138a61348b03400b4e01b4d00a49a424100836008359002e018220083400a4aa224601a3e00a3d00846008458f03e0183201a4800a4469044 12 4095 5 31 11 2047 20 1048575
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x94049064812018a1c5022810c2860410a0030008004001d8aec07603b01b0a2ac140070c3801810c006002821400610108080001 0x1b8298dc2486f228374d61b6298d93506c1a0359140014980094c69a2c349140036980094c688a033d1619c8a0cd24c00d200021321a8bd0c45a8522cc15162068ad0245280228be5141ee6b4f53566a1a72bcd35e24b4ed256751270029340149801a4900522b9c9080348201a407191f37c8c9b42b4d71566a8a72c4535aa27cd41395e8992ec4c5280b45c05668027002134010980184900422b3010803082018401c81f0400c994698ba15c5b8aa2fc9118a288c32445b0923009301e080c0340 13 8191 6 63 11 2047 21 2097151
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4350d4350d427e9c2529424190240901e6781e078186601804d5304c0e5380c2300571405014005 0xf834dff345e524ee1242fe23afd236d614ec1142de13afc1363a04e14042fb03afa036f8450dd158f6350f4458f3450f224c01a400084c0184000b58f0350ef348ee3400083c01830ec458eb45001a4c0084ccd040e9458e845000a4cd104c01840c014013040e6458e5450e424cbf1300084c0184012030e2458e1450e024c0084c01840 10 1023 4 15 11 2047 20 1048575
def cc_38_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x81060017f05f817915d057011ac565198835f0d7c05f017035c016433398b85262098021148402100840210064819004c606341800018000 0x166248c515c5f09a2f05100349000a44598a4006120010880193c0049a2d84b0030300081400d2c002950030b0008547b0a20064f001268018180040a405162168a000a4c00d20002130030800093400c0c44005003279120180040a0064f224268008148801e0020d0030392335a909ab480d3a3e6851e25a8e92b47093a3649ad42455712146857a322b5181568b8a9458519a828a0193e8a89e8064f001274009368a09a8024d0032651312e57096a60168c00ac3c04e0b021002076220340181900c0c43c0580102a0081400c08c2d1700349000a4400c24002111e84b0ef2540051e0068c12e0b05e0540041e0060c2166b8ec25c7492834c1719e0a0e624e711214248fa104643b04e0a82141c0fa0c0650145c0052e006942082b80085c00c283e1161ec688f32587712a0068e001468de1586c0aa3644d12c0b05d05400c1c0020d2026b8eb25c74128358571a40b8ce050 14 16383 6 63 11 2047 21 2097151
def cc_38_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf407a03d01d45ea07503a81c05896420a101041782bc01d82d856c03601a82d40680b305980c032100f047802851400610186003 0x27c2993d14400c9e4f04d0010293a04c9c8224e00f0010680181cb922cdc5146de6b56d356b59a75a4d0ac44bb3f25ab312b5909564e49cc2242b18af588576be29d5e14dab8a645c52aa828d53145a40a22c85080327d4513d00c9e0024e80126d421350049a0064ca8225d3f12d4d82d1901587c09c1a0420040ecec06803032018189b80b00205401028018115a1a24a4542682a0b434800d240029100309000844820ae0068e001468d913400c1c0020d032081042446e0a24a516250288db1349aa2d4cd15a646bd3135a981ab4bcd4a2669cb034d9712d4b495a5849d2b2420051e8068e40146a01a31950af49c54a382951b1496a8a32c0505aa26d161354d02d18c1587a09c180420041e8060e40106a0183100c0c494d30032792413400c0c002052442b80095400c0c002051c0268018180040a3904d00303000814 13 8191 6 63 11 2047 21 2097151
def cc_38_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5790e4390e4390e4318c4310935e6781c2701c0701c0689a0681a0338c0300751c0700942008002 0x1ec2894713ca209a4f8062740295d24aae12356c8fab44649d04a340235640fab00650b450a91ac002930034815623caa9182d850250278c313000426006100800781c0305a0a65184f2862694012c9e80c4e40529a28867044a689c1980d2a4692ff341a892554091a9e47d4e232a00a553051a5027d4b1324e02519411a9407d49032a38a651851001268018189c00a510532862880193c9e00c0020528028800924 10 1023 4 15 11 2047 21 2097151
def cc_38_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa6a43a21a20a20a20a209c39c09a19815de5825615604874803e53e03263202662412401c41c01a1124101100100008 0x6920014897a23c00c24002110400617924c6c89a07c102d02817a35cbc9a85e0910016b80095cba22f505176fc6bb31359819aadf4d44014ba01a590052a806946f84957b246bb91f5d88caea2bd6315dba8a75d0526cc285641418e89d35c4d8010ba018590042a8061453c0946c0462101f0780ca524b952154858a25a0952ba29951144b809a1ac1500303000814b70ae5704f2a0268018180040a584532ac2880093cb609a006060010296014caa8a20064f2d4268018180040a5344d2d04916715ca609a1a8112ca2b801a48005220061200108800954b09265809000147801a30208260741000107801830 12 4095 5 31 11 2047 21 2097151
def cc_38_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa29f6d7911d05710db836b0da0367059c062158805e117805b0d6c0580cca63008c002f04b812e00b802e00b412c04b002b049852018020 0xda7006d340149200a41d011ce7c8c403074720362381700608b5269fa834bd21a3e84d0c0349e01a4b00d2500691f3c48c01a430051f8028f80147b9214fc30a5dd851ed22872b13f8f89db7c4dd8c2660192f00c9580649c032460084f00c258061280108e7104600c218020fc8c07c0183b0041b8060cc030640082f00c1580209c030460081f00c0d80205c0302600a3c00d180020f00306000a5c00d28410570010b801850b7122006120010897035c00c1c0020d00148801848c7822006d7322070008340041a658950014919524400c24002110034919324400c24002110034919124400422006d331e27000934c022f5891761a69b9c349cd9a2cbcd07344b59925600526e609280349201a48cb9230029140148801a41ca11f6488cb0a2b584159ba8ab588546ea28d831459509f3104c9400b46f05600426e401280309201848c702300211401088018412201f0880c9ba4a901144c59221b8152ce289651545989c4051600149801a400042600610168298f614400c9e0024d00303000814c622ce29147126b588356c39a7618d0b0a4bd8425dba12acfc94a3c494da246c18ab5d05570429d1914ac08a32e05080327c0093a0049b0064cb0025d3f12d4f82d1b41588609c210420040e8060640102a01811 14 16383 6 63 11 2047 21 2097151
def cc_38_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6027c79f027c09f026856db5a44641590064017c55f0174255215015305403413c52d14004430c143000c0030007141c007000070000000 0x18b801c50e01206fc5737c2a00085c00c286f097376251ba12400c140020900169e00b4e00da680293c0149600a490052380290f8a483c323fe091def48df724660094f004a580251c012879913fc409ddec4deda2672d12f90895bb449d902460084f0042580211c010860083f0041da8c0e80106e00836004198020bc0105c0082b0041380208c560440081f0040d80205c01027a724400c2400211054061af35400d1c0028c00105801820d512e6d4573682a00085c00c286b891052061ad3540051e0068d364251b1124140200060a0010480082c138106b84904c06000824005a7002d340349201a41d791ceb48c72c27b781350041ea880e80106c008350041a0020b84a045b734fdb1a5eccd1f6068600a4f005258029280148fac246005218028fc0347c00a3dca0a7e1c52eee28f6b1439609fc804edc626ec7133004978024ac0124e009230042780212d42094008470042300210c0107e0083e0041d8020dc0106624032004178020ac0104e008230040f80206c0102e00813d512200612001089a02540051e0068c00107801830d392e6985734a2a00085c00c2867c9500347000a34d189c6884d00307000834 14 16383 6 63 11 2047 21 2097151
def cc_38_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xab02ac09f327c09f027c09a166809a026809515aea67118856201802582160058014c552054414e0cfcf12b420a080014305000050000000 0x778d2bba68d8b2497e120f3052b7428db113ed10992981290008c5003e170190068e3b6469da138ec89a0020d003479d7128004927580a3aa049ec45df522d7c515bdc8abed35ef61aefacd3bd469bcb25adc92b6c093b4248400a3df491d0068e403471e82360051a8028d0034638a159b88a8cbc4f7ca275e4139f189c7804dbbe26bdc13459098a94168fe0ac4f04e168210020f7b00740183900c1c7500d80106a0083400c18ef0910fa0a801848004227289300147801a300041e0060c3924787a0440052e00694390479d015ce78a8002170030a079044e211a7344e398268018380041a006080ee069c914000c201d80d394695c8346005250029180347c01a3d9289cb284c403094750462501f0060e4030640183100c18748d3fa2697ce347e59a180291c0148c00a4500d1ff1c8f80347601a3700d198068cb3429f8914bbe0a3dbc50e5c27f2313b7889bb244cc0325e0192b00c9380648c0109e0184b00c2500211ce808c018430041f9240f8030760083700c198060c80105e0182b0041380608c0103e0181b0040b80604f84695c034600d250069180147c00a3d520250021180107c2c032e21ae0060e001069c23500052c0069400105801820 14 16383 6 63 11 2047 21 2097151
def cc_38_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc16e03119880c406202e8b740ba05d02c0abaa5c02c09600b0054126112828443e11a14a8a5402a01014800208100080010c002 0x4d0930f61447f4d25ef34173c929be2466d08f9a52324d04f54b1352a41288404614c0f8320320071700095c7ec541fa05c7e4141f725c006941f615c7d45400085c825179eb45d828d79ed35d828d3a093497c4d09ee34182097800a5d00297001a590029560725200694401a50738929bd2466cc8f9a423281057a0315d8085711915940c555ff1527f8545fc1504cc4f4f51357e01780085d00217001859002155f4052006144018502a0128830461480f8300327c8d71dd1347c0d71ef15000692000a4400612000844002d5000a3c0068c00083c0060c000b447784d000a3479c4e1e21340060e1d70340068f1e6128784491db028002091e72387988d0d91347680e1d6034734929bb2466c88f9a323229c128810461440f82f032778930b323c7884a1e11247640a1d502442cd418b158 13 8191 6 63 11 2047 22 4194303
def cc_38_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e027809e026c39b026037491cc17205b0666198455c155c552154804d1534048148281f0474218144c513004c00e1438006201800600006 0x69221c24400211001b4c8684e000934851179ec45d85cd6a16359828d59ec351828d1a15345748969c32560029362024a00692401a4887c91800a4500291001a416dc8f9a92324345361e149874515171412b01688a0560021361b04a0061240184886411800845002110018411580f8350327c8d11f035400297001a50410570b6150002170018500068e000a342cc4e0d91340060e0008346bc951c224c0068f00083c8340c1a025472893000a3c83c0f0018302d05300193c0024d001818002051013580028f001a300020f0018301389508924c0068f00093c83c4c20d23c0068c00c0542481300083c85d17a1645d825155ea452854d5a09355850d39ea34d744969c12566d8939a824284c8f800a3d0028f001a390028d6122320068c401a30630565721514d4534f71454c44f6111398404d4b81312ac16888056154138340428380f80083d0020f0018390020d60c0320060c401830002d7000b5c7f454001c5c81857201150002171f70500029720515c800541fb05c006140b645c818572051507e8171f60507404e9bf1366d44b9a61222a80e8860361500b8330227f51720125c8009410415c7e4171f5050 14 16383 6 63 11 2047 22 4194303
def cc_38_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3 0xc8800c4886822003d321c07000434 4 15 2 3 10 1023 21 2097151
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_17 (Nat.sub p 544)) (cc_38_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_38_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_38_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_38_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_38_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_38_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_38_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_38_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_38_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_38_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x10ca4a865234325261928b0e244864254344e21908c00b4f8322f4191760c6ad0634e8311f4188ca0c2730613583c984180fa0d47906032005a5be8d39f4692fa25e7d12940a572052a0fa15e7d0aebe8572004b9002507d0a93e8545fd692fa1507e4a83f2171f90a0fa05e7d52e3ea571f52a0fa052005a3be4d71d48acf7b5c7bca83a9155d46bcea35d751a73a8d35d4474ea2367991c3cc8d1d4274ea1397509c3c24a1e1248ea1367509abbad29dd68cea1347651a3b24e1d9268ea03a754943aa0a1d5048ea036005a1b8ed3dc7696e795c73ca838ed1dcc270e613471da1b90d29c9280e434671d1f002929b9482e235c6e51fb84d41b9476df2406f8ae37c541b946edd25c6e894374491b946600a466b1a7b58d2db42b8da1506b1a3b624a1b1248d63436b51cb5c491ad462d62460051f3549119e69ecf34b6952e34a571a52a0cf3476889c3444d19e686cfa3967d18b3c91801464c7349639a2b1c9698e4acc724a6392332a95195488c723e64d2231c8c991488c704a63c9c31c1180129ec045962d22301145806b4c0356601a7300d09804bcc025d600ab3005398028cc012e004a5ae8d75746a2ba24a5d1232f0d71786a0bc2445d11f2e88c97429cba149004a3a6f165378a2b81344ddad2dc571376acb61344dda72d44d137684b3a4859cae26e959652b89ba554dcaf26e57560498b02404dca726e53558494ac2465611f2b08c95807cac0324dca62aa8f1554609b9464dca2a92d2549494a4a465251f2928c94d270a4946524992920f9490649b944518a628c5113727aa194c50ca226e4d53725ca01444dc96a785313c2889e1344dc0d270131380889c03c4dc0b00250d278b49a15049e2b24ed79276b493b5649da924e969274ac93a4e49d2124e579288b09414449ca90024fd246989213443dad2445710f6ac87b4e43da121e9690f4ac87a4e43d26a1e5790f2b48795643ca921e5190f27a8793543c972244d10f0348803c43c0b0024eccc8bc6645a42dae1991650647c832324181f20c0c8cc8b08215c3322b199149016b8664513e9a29f48e8fa46c7d1363e81d1f40d8cc8a07c450331ad1ecd40cc6ac794583ca281e4930cc4b4773503b9a41dcd00cc4ac75c583ae28198938e88b074450331211c9160e48a07224c3311f1c1160e08a07024c331191b7140db6b06e24836ca6198568d86a06c340330ab1ad140cc27c661393462c1a3140d12806604e3362c19b140cd498660420049b994d30ae6b4573562b9a715cd08c52885725e30d2215c948be8a0603402f91e17c530ae48c5e14c2b922974960ae2bc5715a2d92416c540ae2ac5994c2cc9615c548ae29c5714d2b89715c4b4012664734f239a5952570a92a0473472989c14c4d08e68652241239231449188e47c4714f238a591c51c9c2984e144238a191c4fc990284713b2562c12b14095098471372389991ed288f68c4794623c9f11c0f8010942c24122dae0b08fc896a02c23b2112010817085480420501611b9009708005040024161198ea9047547a3d2301ed180f41007546a3b2401dc180ec8d07525c2c13a1c9208e44d8582443835c1601f8dc920580762c037195240ca510650b83283c1989c0cc0d0650682c033160178c2d40610b82c02b175a80bad205d6802c027165a80b2130590882c02300423070d3c386962985c14c28070d1c50050280240e1a189a8e44d4621c246129230944f83829423a4611ca30704c8454881c04f0e02587011c3f0981f8440fc1a07010c3807e1c03b0ea2c0751403806e1c0330041f06c1100269e0134b0c4ae062540310b8013470b89c05c4d002686162410092304ad382924812b4209c9204c8c02548c0123e08c2200453c022960fb5c07da800451c1b2980d94406c0a00450c194980113f05c0a0044ec118b008c5004da00228f0110980113703da001c9100226601a3902c120068c40326c040140191800c4d00325c0183d00c1a804118010640001f 10 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 545 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 256 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_8 : treeBlockF 256 288 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_9 : treeBlockF 288 320 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_10 : treeBlockF 320 352 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_11 : treeBlockF 352 384 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_12 : treeBlockF 384 416 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_13 : treeBlockF 416 448 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_14 : treeBlockF 448 480 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_15 : treeBlockF 480 512 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_16 : treeBlockF 512 544 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_17 : treeBlockF 544 545 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nj_38_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_7 (fun _ h1 h2 => treeBlockF_at nb_38_8 h1 h2)
theorem nj_38_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_8 (fun _ h1 h2 => treeBlockF_at nb_38_9 h1 h2)
theorem nj_38_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_9 (fun _ h1 h2 => treeBlockF_at nb_38_10 h1 h2)
theorem nj_38_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_10 (fun _ h1 h2 => treeBlockF_at nb_38_11 h1 h2)
theorem nj_38_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_11 (fun _ h1 h2 => treeBlockF_at nb_38_12 h1 h2)
theorem nj_38_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_12 (fun _ h1 h2 => treeBlockF_at nb_38_13 h1 h2)
theorem nj_38_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_13 (fun _ h1 h2 => treeBlockF_at nb_38_14 h1 h2)
theorem nj_38_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_14 (fun _ h1 h2 => treeBlockF_at nb_38_15 h1 h2)
theorem nj_38_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_15 (fun _ h1 h2 => treeBlockF_at nb_38_16 h1 h2)
theorem nj_38_17 : ∀ i, 0 ≤ i → i < 545 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_16 (fun _ h1 h2 => treeBlockF_at nb_38_17 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 545 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 545 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := nj_38_17
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xf0f0f0f00f0f0f0f
def s_39 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_39 : Nat := 0x10101050030f070f
def ep_39 : Nat := 0x400000040000000040000c0008000000000000000010101000030002001010105000000400
theorem epk_39 : ep_39 = edgePack 0xf0f0f0f00f0f0f0f g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x860420610108084042021010807833c01e00f007803a09d00e807403a01d00e806833401a00d006413201900c415e12f000dc001 0x3c8d0702e0d8541a078320d060160b82413278244c0402e078540e0981a110301605824080b80e150109a02a380346152d3e91a5d0b479a6873293e5125c8a47904871a8fe311dc523a8946f068d9fd19bf14f7a29cf052ddca3bb1436a284cc4fd949daf93a5a26e844d8f8999e92f3c2567649ce0919b04f330965411ca4219003f1f0763a0dc58198a82f140562209c28118481f060360405c04098001f 13 8191 6 63 10 1023 19 524287
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3c0c0c0c0c0b2b0a9a8a89a98919090909090895750494848484140392a0500 0x2093c804d1f92c74531c9446e541a82c68091614058d01935c62d41825c5e941715c5a5415940444911934464c123404449142444e8e132344a4e10934 8 255 3 7 10 1023 18 262143
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82d1b42c1a12629463288611715c06c5926057154950505404c5214811144110440c50300000000 0x2e1225c240bc8b175142d91a53138b069924492409a5824c8e269184d2289a5213da0275344da589ac41349026948d027892481349026140d0278924d24096481208f240964913e8e273184ca2898c4130b269d5cd26b1a155341a86814c8f9f91ed112d9c2553049a5092c3124 10 1023 4 15 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0b82d19da7098651906408c60380200789c2701c06c5923e8e1380e029091240812008018806 0x36950924f3cb4edad36ca3dfa8d7e12af649bc92cdc5736a5ce24d38244b04d3a034904938824e09036124904c2c340d8493ab49e6d07923ade8db714eda537093ad64d9b84d561167924d29134238ce8d30134a69127924b0d027924c88eb1a36c453b0942c04da9935 10 1023 4 15 10 1023 18 262143
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8342d0322aa2a0a82a0a82a0992609824290240902047c5e161962545414c5034003d0c0300c003 0x161204393486268e81021522502389f468e6542789c4e9349c071360d261264ba44962512a4924cae491508b468a25123c9c47134846889e4922d1b422357c29ce4509909d2713684470944d1249e2413071060e05021c92430248849d0a90a111f4123d7b29cde509a496b192a4c24cb64950c921402d1e04b048f2049440124 10 1023 4 15 10 1023 19 524287
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x3be38e38550402000 0x2211a2c94c61281508e29d1a3a950a62714a4d28cae51150 6 63 3 7 10 1023 19 524287
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_5 (Nat.sub p 160)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x5a7d2a38a54694a4e2949a00b4ba22b94454005a3cda389b469364e26c9a4d8389b06802d0c0527caa4c954892a4a2549200a4b922b924540052380a438e2711c4d0051f80a3b8b46c028e8051bc224e862490c09211214223e0146d008f2009440124014660253ded1abd92a7b24c02539e4960094b0128e0250dada4ba0346b682d68e9c412382406b46cd6539aca6b61246b26c025099d2233a3867468024fc049db023a6046cc053980a13013601274b71616e282e2405b468024dd0da72c24c4369286d090da0a1b404347ca4d010c96a7b404f248864a93520219264b48086495109f2412c44272884c91098a213043248024d8fc9e1f9343f258024cc04978092b0124e72530e4a200923372a00213cd0161a0240109656d70ada815a5c2b4a056570aca8163402b2800211c042190a4421470428d0849c113402326044490849a0083f010763c8d0041b8b85c170a82e0f05c1a0b82c17048020cc04178082b12278244c004138585c0b0a8161302c220582c0b0480208c040f8385c070a80206c0d1c02134034600205c04098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 170 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 170 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 170 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 170 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 170 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := nj_39_5
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def g_40 : Nat := 0x111f175f131f177f
def ep_40 : Nat := 0x20000200000064000000460000e0048000c0068000e060a020e060811101200131012201110145010101440
theorem epk_40 : ep_40 = edgePack fullMask g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_34, s_34, 9, g_34), (m_33, s_33, 8, g_33), (m_27, s_27, 8, g_27), (m_28, s_28, 7, g_28), (m_32, s_32, 7, g_32), (m_35, s_35, 8, g_35), (m_38, s_38, 8, g_38), (m_10, s_10, 6, g_10), (m_29, s_29, 6, g_29), (m_30, s_30, 6, g_30), (m_31, s_31, 6, g_31), (m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_36, s_36, 8, g_36), (m_12, s_12, 5, g_12), (m_21, s_21, 5, g_21), (m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3), (m_14, s_14, 5, g_14), (m_37, s_37, 7, g_37), (m_5, s_5, 4, g_5), (m_19, s_19, 5, g_19), (m_9, s_9, 4, g_9), (m_8, s_8, 4, g_8), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_39, s_39, 7, g_39)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_34
  · exact lb_33
  · exact lb_27
  · exact lb_28
  · exact lb_32
  · exact lb_35
  · exact lb_38
  · exact lb_10
  · exact lb_29
  · exact lb_30
  · exact lb_31
  · exact lb_11
  · exact lb_17
  · exact lb_18
  · exact lb_36
  · exact lb_12
  · exact lb_21
  · exact lb_0
  · exact lb_3
  · exact lb_14
  · exact lb_37
  · exact lb_5
  · exact lb_19
  · exact lb_9
  · exact lb_8
  · exact lb_4
  · exact lb_6
  · exact lb_20
  · exact lb_22
  · exact lb_39
theorem sub_40 : ∀ b ∈ bds_40, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf588dbb4da03d902d802d800c1adc180b0a2af03ae02ad81ab84aa82aa80aa80a707a681a601902c8f028e028d818d808b8476aa75825fac3f4120bd00c00001 0x5c5e00b17400b59002d4407b4900ad0402a4d03e91405d6e00b5b400c6900318407c5900b14402b5d03ed542126e01298804a3d0128e806a360128d42016e0125b41f16c0125a80c9660125940c9640125880295e00a5740295c00a568029560125540c95400a5480794e0125341194c00e52803946012514039440125081293e0124f40492e0124b4178290120840181d01206817819078060048160060540181401204405b640064d001834006550018540069700ca540175b802d6d0031a400c6101f16402c51032da41c36100ad740cb5506c9b40ca650065b40c96a006598019650065900295a0065580194e01e5080193e0544c80912a0064980186e0061b40185e00a168018560061480784e00a1280284600a1081a03e0420e8108360380c80482e0200a8190260120880181e03207405d6e00b5b400c6900318407c5900b14402b5d022d540193e0064f4019350424c81292a0064981706e0321a80c8660421880285e00a1680285600a1480784e00e1280384601e108018360060d40482e01a0a8128260120880181e0420740c8640321500c81401716002c5003215002c5a00b15807b4900ad0400c600401b01006c00a17005854036130028440120b00f02400a1b0068200175b802d6d0031a400c6101f16402c5100ad7410b550065b8151620064f41093a0064d8019350064b8129220501b81306d0481b00c86a032198110650321900e06200a1780285d00a1700285a00a1580d0550321500285201e1380384a00e118078420060f80183d0120b80602a030098048220060781081d05e1b0018240325900481405e1b00706c0321900285c03215005d6e00b5b400c6900318407c5900b14402b5d04ad540a23e05e8c80196e0245881293a0064d80192e0064b4019250124881786e05e1b41786c0321a80c86605e1940c8640201880285e00a1680285600a1480784e00e1280384601e1081783e01a0e8108360180c8018260060940181e01207405c5800b14005d6e00b5b400c6900318407c5900b14402b5d03ed5412a3e0128c80193e04a4c80192d0124a8019260064940406e0121a80c8660121880285e00a1740285c00a168028560121540c85400a1480784e0121341184c00e12803846012114038440121081283e0120e8108360120c80182e0060b40181e01207402c5f01717802c5d00ad7c00b5b002d6400b57002d4c00b5100ad3c02b4b01ed2400b4700ad0c02b410d897c0ca5b03295c3325300a93c02a4d00a92c02a470c491402a4301e8fc03a3b00e8dc07a330b857c0c95b03255c2d15300a53c0294b00a51c0294301e4fc0393b00e4dc079330a84bc2812b08849c1d12300617c0c85b00615c1805300613c0284b00611c028430060fc0383b0060dc078330060bc1602b00609c0b02300607c0501b00605c0301300b17c07c5b00f15c02c5300ad7c7935b1d0d5c02b531ccd3c03b4b00ed1c7134300a97c6f25b1ac95c02a531a493c03a4b00e91c6824319c8fc6623b1748dc5823300657c5115b00655c0295300653c0394b00651c491430064fc4813b0064dc3f1330064bc3a12b00649c3812300a17c0585b016168058570081580285300213c0084e0021340583f0160ec058370160cc0582f0160ac0582701608c0581f00606c0181701604c02c5fcc116ec145700b14c02b5faf0d6eb335700ad4ead34faa0d2ea3347a64d0c02a5fa4c96e8a25700a94e8124f9f092e752479b490e5823f9148edfa2377208cc0195f6b456c0195700a54c0194f68052c019475a050c0193f54c4ec019374684cc0192f3b44ac0192730c48c0085f00216c7e05a00215c0085600214c0084f0021380084b00211c008430041080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c0003f 16 65535 7 127 11 2047 22 4194303
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd30de8823263d71449cb845d11bce4dc836395b18098c00b0ab4dd51e318ee0676023114136a499044b821bd40de004f40278011450860843001b8c03d401a080a06000a 0x4b4e12d34ba4a069181a3d2a8e81a36068d4a94d1a52869462a514193d1a4e81936064d41934064b8492d161a8a06602178085d160f4583516068a816264e81936064b8492232168c856021380842269281a46068f84a320a5b8996a32598296236578395a0e558995226538994d2a4d89935064b8992d161a8606602178085d16074581a160645818260585815f405058110b17c7c5b0f15c2c530ad7cbb5b4ad5c2b534ad3c3b4b0ed1cbb430a97c4a5b2a95c2a532a93c3a4b0e91c4a432a8fc4a3b2a8dc4a330657c195b0655c19530653c194b0651c1943064fc193b4a4e81937064d81933064bc192e024ac19270648c49220a17d785b3216978573215828530213c084e0e12c08470210c08422e0fd283b4a0dcb833060bc182b0609c48230607c181b0605c18130b5bc7d6b0f59c2d630b1bcbc6b4b19c2c634b17c3c5b0f15cbc530adbc4b6b2ad9c2b632ad7c3b5b0ed5c4b532ad3fe34e12d2cab4712d0d7b42069bc1a6b0699c1a630697c1a5b0695c1a530693c1a4b4a9281a47069181a43068fc1a3e068f41a37068d41a33128c8296f0a5b8a96b325a979673259829630a589595f36578395b0e56839570e558a95336548b94f5e538a94b1a528b94742518a943f05081937064d81935064bc192e124b4286f161ac586a1619c50660a18c085f02178085d1613c584b1611c5843120fc583d160ec5837160d44833060bc182b0609c18231607c581d1606c581a1606458181605d781616057b0141604c58110b17cdc5b3715c2c530ad7d1b5b3ed5c2b5336d3cdb4b36d1cdb430a97c4a5b1295c2a530693c1a4b0e91c1a43128fc4a3b128dc4a330657c195b0655c19530653c194b0651c1943064fc193b064dc1933064bc192b0649c09230a17c585b1616858574615828530213c084d1212c0847021140843160fc583b160dc5833120bc482d120ac48271609448230607c581d0606c18170605418130b5bc7d6b0f59c2d630b1bd2c6b3f19c2c633f17c3c5b0f15d2c530adbc4b6b12d9c2b6312d7c3b5b0ed5c4b5312d3d2b4e12d2c4b4712d0c4b42069bc1a6b0699c1a630697c1a5b0695c1a530693c1a4e0692c1a470690d2a42068fc1a3d068ec4a3a068dc1a36068d4296f0a5b8496b125a849673259829630a588495f36578495de4570395b0e56839570e55849550e550495312548494f4a538494b12528494742518494312508193f064f8193d064bc192e124b4286f161ac586a1619c30660a18c085f02178085d1613c584b1611c5843120fc483d120ec4837160d44833060bc582d060ac18270609418231207c481d1206c58191205c58151204c4811061b0285c321505d6e0b5b4cc6e431b42c5e0b1685c59171602c560b1482c510b1400b6902d847b590ad442b4d1ed242b450ad04ca6a329a4ca66429842a5d0a9682a5622954ca5432918ca454a5b4c9651a53449494a5144941061b41865061377049061150841429812960175b82d6d031a40c611f1642c5142db4cb6a32d98cb650ad742b5a0ad58cb5532d50ca6e429b42a5e0a9742a5c0a9682a56169545a540a9487a4e0a9282a460a908ca3e328f4c9694a586c12d124a7512512484c86970184182dd00a4182538084cb4f02d2c0b4702d0c8a4f3292c5a473290c2a3f0e8ec3a3a0a8dc2a360a8ccc94f3252cc9473250cd93f364ecd937364ccf92f224ac89273e48c184f3212c18473210c183f360ec1837360cc182f220ac18274208c181f4a06c18173e04ccc5f1716c5c591715c5c53171443b5f1ed787b5b1ed643b571ed4ccb521ed4723500ad3c0b4b02d1c0b430a97c2a5e0a9748a4f32938ca4b1691cca43329087a3f0e8ec3a3a0e8dc3a361e8ccc95f2256c89573254cc94f3252cc9473250c793f0e4ec39371e4ccf92f224ac89273e48c185f2216c18573214c184f3212c18473210c183f0e0ec18371e0cc182f220ac18274208c181f4a06c18173e04d2a6c0a970ca540a170c854175b82d6d131b84c6d0b1782c5a0b1582c5202da40b611ed642b510ad347b490ad142b414a9b4ca650a974ca551a937024942916c241325a849693259849610a568295632518c945ac4ba1122321a5b06106136f049061148041175b82d6d031a40c611f1642c5132da52b610ad74cb55129b44a6a329984a65329902a5a0a9592a3e128c8c96e125b4295e0a56829560a548794e0a52829460a509293e124e90936124c8492e124b4186d06194181d5e0641815120442a5c16950c9541a5105d6e0b5b40c69031847c590b1442b5d3ed552a6e329a8ca66b09882a5e0a9742a5c0a9682a563e954ca540a9487a4e0e9283a461e9084a3e128f6b16e4a589093a124e46936124c469261a494182d4a0a4182518084a0194a0445d6e0b5b40c69031847c590b1442b5d22d550a3e128f44a35128ca916e125a8c96612588295e0a56829560a548794e0e5283946125086936124d4492e124b4181d5e0641815120447c590b1442b5d22d542a5a0a9587a4e0a908693e1a4c8285c321505c5e0b1740b5902d447b490ad042a4d22914692e1a488284d901145d6e0b5b40c69031847c590b1446b6e32da86b6932da06b669cd886b6198d802b5e0ad682b560ad486b4e0ed283b461ed082a5d229544a3e128f4693e4a4f4692e124a4692212484683e060f4183c1a0e418351a0ca50318c0c0c964325505d6c171602c500b1685c590b1582c511ed642b511ed242b410a974fa55 17 131071 7 127 11 2047 18 262143
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c9023a7086ef5fac2770f5b9465f5e17b045ea057a805da21679e5627922ec482111e84478051e004642908223d0a0be6c225a8840a1baac6c841a8145b1e16a0458050d910006c 0x58be1f16c1e2b82c53056be42d6c65ad10b57196ac0ad4c05a780b4e016960ed1c05a180b42054be2e96c452b82a531149e0e92c1d238ba430947e168ec2d1b85a33052be1256c54ab829531529e0e52c1ca3849431527e124ec2c9b849330d25e124ac049384923030bf5416c0c2b828530309e0e12c0c23cd0430307e420ec0c1b908330305e220ac0c138b8230303e2a06c0c0b8481305ade1f5ac1eb382d63058de0b1b836358cc6a0d8ce1b198163182c620d8be1b1781e2d83c5a078ae0f15836298dc52056de2edac45b382b63116be0ed6c1dab8bb530969e12d3825a682a6f094d62a99c15318aa5f074b60e95c252986a4f0d49c4a934351f86a3e09476128e4251986a3209462065bea0b581967052c60657c1cad81957982a60653c34a70194d032981a52c34a4819470328a1a50c34a165141be280064fc449d8193717266064bc549581927092460a1bc2c358586a0b0ce8819814318085f010bc021742c278684e0b09b781302c25858490b08e161142c21858420b082161002c1f8583b0b06e160cc24178582d0b0561609c2c12848230b03e0606c0c0b85813078be3316c1e2b8cc53056be26d6c65ab89b531f69e0ed2c1da389b43054be1296c252b84a530949e0e92c1d2384a430947e128ec251b80a33032be3256c0cab8c9530329e0e52c0ca3919430327e3e4ec0c9b899330325e124ac0c93849230b0be1616c2c2d05857190ac1614c04278084e0109a160fc2c1d858370b066120bc241584827090461607c0c0d818170b0260b17c6e2d8dc57058a60ad7c4dad8fb57056a636d3c4da583b47136860a97c252d84a57054a61293c252583a4709486128fc251d84a37014660657c8cad81957052a60653c6ca5819471b286064fc7c9d8193713266064bc249581927092460a17c2c2d8585a0b0ae4615814298084f0109c021342425808470108a0210c04210583f0b076160dc2c198482f090561209c24118581f030360605c2c0982c5f0f8b60f15c162982b5f136b63ed5c15a98fb4f076960ed1c4da182a5f094b61295c152984a4f074960e91c252184a3f09476128dc05198295f2f2b64e55c14a99394f072960e51cbca18993f1f276064dc4c998492f092560649c24918285f0b0b6161682c2b9e056050a60213c04270084d0b07e160ec2c1b858330905e120ac2413848230b03e1606c2c0b85813058be1f16c1e2b82c53056be26d6c7dab82b531f69e0ed2c1da389b43054be1296c252b82a530949e0e92c1d2384a430947e128ec251d04a370d46c028cc14af9295b192b44a55c64ab029530129e0253804a68394b0128e0251404a1809421327e164ec2c9b859330925e124ac249384923030be5e16c0c2b828530309e0e12c0c23978430307e3e0ec0c1b898330305e120acbc148182709046120840c0f9281b0302e4a04c16b787d6b07ace0b58c163789c6b1f8ce0b18c7e2f83c5b078ae2714c15b784b6b096ce0ad8c25af83b5b076ae12d4c25a784b4d0969612d2825a386b460968a0a9bc153704a6d054d8129ac253504a67194cc12996e13202a63054c41297c6d2f04a5db64b80e96c1d2d03a57074ac129541d2a04a53094a41293c952704a4d0947e128f8251e8196f2f2d60659c14b18195f072b60655cbca98194f1f2960651c4ca18193f092765e4e40c9b8493309262064bc0c968492b092545e4a6d094019270924c064940c9204923092420a1bc2c358586a0b0ce7419814318085f010bc021742c278584b0b08e1610c241f8483b0906e120cc24178482d09056120a82c14858280904e120982c12d902409046120842c0f8181b0302e1604c4ca60c9481f28826500149201a5cac4a06657034ac06954192a1541702c2802c6a058cc0adb80db501b66036c41ed781dad03b560f6a426d384da689a3d094722a8d425188194903282064f40c9c81935032620a1a814330085e010ba160f42c1c858350b06206db80db501b66056c41ed781dad03b560f6a426d3835a506b46136840a9a815330aa3e1547a064f40c9c8193503262064a40c908286a050cc02178042e8583d0b072160d42c1882d6f05ad61f5a416b382d6305ac20b1bc163582c67058c61f17c1e2d83c570f8a60adbc15b582b67056c61ed7c1dad83b570f6a75cd3cbda5d43472f686069bc0d3701a6d034ce069940d3182a62034be0696c1d2d01a57034ac0694c0d2781a4b0348e0690c0d1f81a3b0346e068cc0cb381966032ca1e57c3caf0395b072b40e55c1cab079530f2a43253e98a70c94b192943251c84a30c94319284324fc249f0c93b19274324de909b0c93309264064bc0c970292d050de0a1ac143502867050cc0a18c042f8085e010ba1613c2c25858470b086160fc2c1d858370b066060bc2c168182b0304e060940c118581f0b03a1606c2c0c858170b02a1604c2c088994c1b2903e5104ca004a3c154680e5501c920194c034b93c94270ae069580d2a836540249e0a9349a0b81614016b702d620f8d41f1981e2f03c52056dc1eda83db302b62036bc06d681dab01b521369c26d344d1e84a391546a128c40ca4819410327a064e40c9a819310b0d41e198042f0085d0307a060e42c1a8183105adc0b58815b707b6a0f6cc0ad880daf03b5a036ac06d484da706b4a0d68c26d083d3507a66074bc0e9485d250aa461547c2a8f40cae819550327a064e40c9a8193103252064842c3507866010bc021742c1e818390306a060c42c148582105ade0b5b81eb583d6705ac60b588163787c6b0f8ce0b18c1e2f83c5b078ae0f14c15b787b6b0f6ce0ad8c1daf83b5b076ae0ed4e81a797b4b9868e5ed0c0d3781a6e034d60699c0d3182a62034be069740d2d83a5a034ae069580d2a81a4f034960691c0d2181a3f03476068dc0d198296f052dc1e5ac3cb5079670f2cc0a58c14b10195f032bc065746ca7cb14e1b296365286ca3909461b286365086c9f8493e1b276364e86c9bca1361b266124c80c978192e0725a0a1bc2c358586a0b0ce1e19814318085f010bc021742c278584b0b08e1610c2c1f8583b0b06e160cc0c178582d030560609c0c12808230103e020740c0d818190102e0205404098081105ade1f5ac1eb382d63058de431ac463382c63118be0f16c1e2b90c53056de3edac95b382b63256be0ed6c1dab8fb531f69e22d2c45a38fb43034de069ac0d3381a63034be0696c0d2b81a530349e069380d2681a470348a0690c852101a3f034764a8e80d1b81a36034660a5bc14b70896b192d44259c64b302963052c44257c6caf0395b072b40e55c1cab089531b2a40651c0ca3019451f27e124f8449d8693a1f26e4a4d84499849320325e064b884968286f0b0d6161a82c3396066050c60217c042f0085d0b09e1612c2c23858430b07e160ec2c1b858330305e160b40c15818270304a0608c2c0f8581d0b036160642c0b858150b026160441ebe15d70052f8265a014b005878220e8341902c0c44014056dc32da855b302b62156bc0ed681dab0db520369c12d280da301b42254d42a9981d2d03a561349c269084d1f09a3d17294065180c9f0193d03272064d45499019310d260064b80c948492203242161a860330085e010ba160f42c1c858350b062160b42c128296c192c816060140a03c6c2b8c0161a014320c8580349a269280d2301a450347c2e8ca28b511166012bc0254814370986a880cc0a188ac2f0385a010ac261480c270184d1707c260e85c1b098320305c260b484160581e0b03a1607064b203c6c018c0065b084b00c858058be1f16c1e2b82c53056be26d6c85ab82b532169e0ed2c1da389b43054be4a96c5d2b82a531749e0e92c1d2392a431347e2e8ec5d1b89a33032be0656c0cab819530329e0652c0ca3819430327e064ec849d019370326c024cc0c978192e032560649c0c9192922050bf0816c642d41057190ac0a14c04278084e070960211c0421808420307e160ec0c1b818332505e2e0ac5c13928230303e0606c0c0b8181305ade1f5ac1eb382d63058de271ac863382c63218be0f16c1e2b89c53056de4adac5db382b63176be0ed6c1dab92b531369e2ed2c5da389b43034de069ac0d3381a63034be0696c0d2b81a530349e069340d2590a4a0348e069180d2281a3f0347c068ec0d1b81a33254640a5bc14b70996b192d51c59c64b302963052c45657c6caf0395b072b40e55c1cab099531b2a40653c0ca70194d1727e124f84c9dbc13a1726f184d84c99849320325e064b884968286f0b0d6161a82c338b066050c60217c042f0085d0b09e1612c2c23858430b07e160ec2c1b858330305e060ac0c13818230b03e160742c0d8581a0b032160602c0bc30160b02b000502c0985811 18 262143 7 127 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcdef73780cce2320a6c3a92d9eaad91eb502ab83a9a28983ce2bea856b1e0ea6fb1187ee60a296e2956c99256c43eacd8ee293a070e80f3a023b208e0023800880c22000820c0041 0x2c5f02c5b02c5702c5302b5f02b5b02b5702b53c234f07b4b07b47c034302a5f02a5b02a5702a53be24f07a4b07a47bd243bc23fbb23bb5237b02330195f0295b01957029530194f0794b01947a91430193fa813b01937a41330192fa012b019279f1230085700856008550584f7f04e0584b0584705843058420583f0583b05837058330582f0582b05827058230581f0181b018170581302b5d0bb5502a5a02a5600a4e00a420295a0295602c6d0bc6502b6e02b6a02b6602b6207b5e03b5a03b5607b5202b4e04b4a02b4602b4202a6a02a6609a4e09a4209a3e09a3d0193d0a939019357d1310286a028660085e0085d0a83e0583d7c03c05839058350583205831058300582d0582502a6a01a6601a5e07a5201a4e09a420ba3a01a360196e0296a01966019620795e0395a03956079520194e0194a01946029420493e0a93a0a936049320192e0992d0286a028660085e0085d0582d018250581d05819058150581102d6f02d6b02d6702d6302c6f02c6e02c6d02c670cc6502c6302c6207c5f03c5b03c5a03c5703c5607c5302b6702b660cb6507b5f07b5e03b5b03b5a03b5703b5607b5307b5202b4f02b4e02b4d02a6f02a6b02a6702a6307a5f03a5b03a5707a5309a4f0ba4b0ba4709a4309a3f0ca3d0ba3b04a390ba377b23509a3304a310196f0296b01967029630195f0395b01957079530194f1094b01947099430193f0193d0c93b7a1390193701935099330c9310192f0b92b01927129230286f0286b0286a0286702866028630085f0085e0085d0584f0584d0584b0584705845058430583f0583d0583b05839058370583505833058310582f0582b05827058230581f0181b018170581302c5f02c5b02c5702c5302b5f02b5b00b5702b5302b4f03b4b03b4a02b4702b4602b4302a5f02a5b02a5702a530da4f0da4b0da470da430fa3f08a3b08a370fa330195f0295b01957029530194f0d94b019470d9430193f0893b01937109330192f1292b019270f9230285f0285d0285b0285a02857028560585532054028530084f0084d0584b0084700845008430583f0583d0583b0583705835058330582f0582b05827058230581f0181b01817058130882c0581c0295a019560194e079420893a019360192e0f9220285a018560084e00842018190581102a6a01a6601a5e07a5208a4a01a4601a3e0fa320196e0296a01966019620795e0395a03956079520194e0294a01946019420493e0a93a0a936049320192e0892d0286a028660085e0085d01829058210581d0581a05819058187701605815760140581102d6f0cd6e02d6d03c6f07c6e03c6d03c6c07c6b07c6903c6703c6507c630cc6207c617846002c5f02c5b02c5702c5302b6f02b6e02b6d02b5f02b5e02b5b0cb5902b5302b5202b5107b4f03b4b03b4a03b4703b4607b430ca6f12a6d08a6b04a6908a6706a650ca6304a6102a5f02a5d02a5b02a570ca5502a5307a4f03a4b03a4707a430fa3f08a3b08a370fa330196f0196d0896b0c96901967019650c963751610195f0295b01957029530194f0394b01947079430193f0893b01937109330192f1292b019270f9230586f0586d0586b05869058670586505863058610285f0285d0285b0285a02857028560585531054028530084f0084e0084d0583f0583d0583b0583705835058330582f0582b05827058230581f0181b018170581302d6f03d6b03d6702d6302c6f02c6e07c6b07c6a07c6707c6602c6302c6203c5f03c5e0dc5d02b6f07b6b07b6702b6303b5b03b5a03b5903b5703b5603b530db5103b4703b4603b4502a6f07a6b07a6702a6303a5f0da5d03a5b03a5703a5503a5308a4f06a4d0da4b04a490da4712a4508a4304a410fa3f08a3b08a370fa330196f0796b01967029630195f0395b01957039530194f0194d0d94b159490194701945089430d9410193f0893b01937109330192f1292b019270f9230286f0586b0586a0586707866028630085f0085e0085d0084f0084d0584b05849008470084500843008410583f0583d0083b0583705835058330582f0582b05827058230581f0181b018170581302d6e02d620bc5d03c5502b6e07b6a07b6602b6203b5e03b5a03b5603b5203b4e04b4a03b4603b4207a6a07a6603a5e03a5209a4e09a4209a3e09a3d0193d0a93901935159310192d019250586a078660085e0085d0a83e0583d1883c05839058350583205831058300582d0582502d6f02d6e03d6b03d6702d6302d6202c6f07c6b07c6702c6303c5f0dc5d03c5b03c5a03c5703c5603c5502b6f02b6e07b6b07b6a07b6707b6602b6302b6203b5f03b5e0db5d03b4f03b4e03b4d02a6f07a6b07a6702a6303a5f03a5b03a5703a5309a4f0ba4b0ba4709a4309a3f0da3d0ba3b04a390ba377223509a3304a310196f0796b01967029630195f0395b01957039530194f1094b01947099430193f0193d0d93b159390193701935099330d9310192f0b92b01927129230286f0586b0586a0586707866028630085f0085e0085d0584f0584d0584b0584705845008430083f0083d0583b05839008370083500833008310582f0582b05827058230581f0181b018170581302c5f02c5b02c5702c5302b5f02b5b02b5702b530db4f0db4b0db470db4302a5f00a5b02a5702a5302a4f02a4b02a4a03a4703a4602a4304a3f04a3b04a3704a330195f0295b01957029530194f0d94b019470d9430193f0f93b01937129330192f0492b01927049230285f0285b0285a0285702856028530084f0084d0484b0084700845008430583f0583b05837058330482f0482d0482b0482705825048230581f0181b018170581302d6f02d6b02d6702d6302c6f02c6b02c6702c6307c5f03c5b03c5707c5302b6f02b6e02b6d02b6704b6502b6302b6204b5f03b5b03b5a03b5703b5604b5304b4f04b4b04b4704b4302a6702a6604a6504a5f07a5e04a5d7025c03a5b03a5a03a5703a5604a5503a5404a5304a5204a4f12a4e04a4b04a4a04a4710a4604a4304a4202a3f02a3e02a3d0196f0296b01967029630195f0395b01957079530194f0f94b01947129430193f0493b01937049330192f0192d0492b17929019270192504923049210286f0286b0286a0286702866028630085f0085e0085d0584f0584b05847058430483f0483d0483b0483705835048330482f0482d0482b05829048270582504823048210581f0181b018170581302b5d02b5a02b5609b5507b4e07b4202a5a02a5600a4e00a4202c6d02c6a02c6609c6507c5e07c5202b6e02b6d02b6a02b6609b6504b6402b6207b5e03b5a03b5607b5209b4e09b4d09a4d0aa4502a3d04a3902a3502a310193d1393901935099310286a028660085e0085d0583d0583a058390583809836058356e0340583102a6a01a6601a5e07a5201a4e0ba420aa3a01a360196e0296a01966019620795e0395a03956079520994e0894a08946099420193e0293a01936019320192e0a92d0286a028660085e0085d0583d058350582d018250581d05819058150581102d6f04d6e02d6d03c6f03c6d07c6b07c6903c6703c6507c6307c6102c5f02c5b02c5702c530bb6f10b6d0ab6b0cb690ab6706b650bb636d36102b5f02b5d02b5b02b570cb5502b5307b4f03b4b03b4707b4302a6f02a6e02a6d02a5f02a5e02a5b04a5902a5302a5202a5107a4f03a4b03a4a03a4703a4604a430aa3f04a3b0aa3704a330196f0196d0a96b0c96901967019650c9636c1610195f0295b01957029530194f0394b01947079430193f1293b019370b9330192f0a92b01927049230586f0586d0586b05869058670586505863058610285f0285b0285a0285702856028530084f0084e0084d0583f0583b05837058330482f0582d0582b0582705825048230581f0181b018170581302d6e02d6207c6a07c6603c5e09c5d03c5503c5202b6e07b6a07b6602b6203b5e09b5d04b5c03b5a03b5603b5503b5209b4e09b4d09a4d0aa4503a3d04a3903a3503a310193d1393901935099310586a078660085e0085d0583d0583a058390583809836058351d8340483102d6f02d6e03d6b03d6702d6302d6202c6f02c6e07c6b07c6a07c6707c6602c6302c6203c5f03c5e04c5d02b6f07b6b07b6702b6303b5f0db5d03b5b03b5703b5503b530ab4f06b4d0bb4b6a3490bb4710b450ab430db4102a6f04a6b07a6702a6303a5b03a5a03a5903a5703a5603a5304a5103a4703a4603a450aa3f04a3b0aa3704a330196f0796b01967029630195f0195d0395b0195701955039530194f0194d0d94b1594901947019450a9430d9410193f1293b019370b9330192f0a92b01927049230286f0586b0586a0586707866028630085f0085e0085d0084f0084d0484b04849008470084500843008410583f0583b05837058330482f0582d0082b0582705825048230581f0181b018170581302d6f03d6b03d6702d6302c6f07c6b07c6702c6303c5f03c5b03c5703c5302b6f04b6b04b6702b6303b5f04b5d03b5b03b5a03b5703b5603b5504b4f04b4b04b4704b4302a6f02a6e04a6b04a6a04a6707a6602a6302a6203a5f03a5e04a5d04a4f12a4e04a4b04a4a04a4710a4604a4304a4203a3f03a3e03a3d0196f0796b01967029630195f0395b01957039530194f0f94b01947129430193f0493b01937049330192f0192d0492b15929019270192504923049210286f0586b0586a0586707866028630085f0085e0085d0584f0584b05847058430483f0483d0483b0483705835008330082f0082d0482b05829008270082500823008210581f0181b018170581302d6f07d6b03d6702d6302c6f09c6b0fc6702c630fc5f03c5b03c5709c5302b6f02b6e09b6b0cb6a0fb670cb6602b6302b620fb5f0db5e03b5b03b5a03b5703b5609b530db5204b4f04b4e04b4d02a6f04a6b0aa6702a630aa5f03a5b03a5704a5304a4b10a4a04a4906a4706a4604a4304a4106a3706a3606a350196f5716b01967029630195f0395b01957501530194f0f94b01947099430193f0193d0f93b129390193701935099333c1310192f0a92b3e1290192704923129210286f0586b0586a058672a066028630085f0085e0085d0584f0584b05847058430583f0583d0583b05839058370583505833058310482f0582b05827048230581f0181b018170581302d6f07d6b03d6702d6302c6f0bc6b08c6702c6308c5f03c5b03c570bc5302b6f04b6b04b6702b6304b5f03b5b03b5704b5304b4f10b4e04b4d04b4704b4504b4304b4202a6f02a6e04a6b04a6a04a670ca6602a6302a6204a5f0da5e03a5b03a5a03a5703a5604a5304a5204a4706a4604a4504a3f04a3e04a3d0196f1796b01967029630195f0395b01957179530194f0894b019470b9430193f0493b01937049330192f0192d0492b17929019270192504923049210286f0586b0586a0586728066028630085f0085e0085d0584f0584b05847058430483f0483d0483b0483705835048330482f0482d0482b05829048270582504823048210581f0181b018170581306b4e06b4201a6e5626a01a6602a6201a5e03a5a01a564f25201a4e08a4a01a460ba4201a3e0aa3a01a3604a320296e0c96a0c966029620d95e0395a039560d9520194e0494a01946019420193e0993a01936019320192e0692d0586a250660085e0085d0583d058350582d0182901825058210581d05819058150581103c6c634602405403a540493c0a93402c5f07c5b03c5702c5302b5f0bb5b08b5702b5308b4f03b4b03b470bb4302a5f04a5b0aa5702a530aa4f03a4b03a4704a4306a3f06a3e04a3b00a3704a3306a320295f6415b62157029536114f0394b03947601430193f0493b089370b9330192f0a92b0a927049230285f0585b0585a0585723056028530084f0084e0084d0583f0583b05837058330482f0582d0582b0582705825048230581f0581b0581705813 18 262143 7 127 11 2047 20 1048575
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x904486e67d6672ab71c3676a674067015ea25e80571e568255065500530848aa478446c344c8434636f22ee02e812d062cc1236622c222c0224218680fe2003f 0x3a580da5010a481294802d6a02d6600c6a00c6605c5e05c5d02b6a02b6607b5e07b520db4e0db4d10b450db4202a6e02a6a02a6602a6205a5e03a5a03a5605a520da4610a450da3e0da3d129490d9419812d049299e12504921158490d8410182d15829018251582102d6e02d6a02d6602d6202c6a02c6603c5d05c5903c5505c5100b6a00b6610b5e0db5d05b4e05b4d02a6a02a660da5e0da5d07a4e07a420da3e10a390da320da311295d0495906955049510d93d129350185d1085901855158510183d0183502d6a02d6600c6a00c6605c5e05c5d12b490db4102a6a02a6607a5e04a520da4e04a4d0da4c04a4504a4212a3e04a320296e0296a02966029620595e0395a03956049520d946049451293e0493a10936049320492e0492d0184d018450182d018250181d1581901815048110da5c03a5412a4402d6e02d6a02d6602d6202c6a02c6603c5d05c5903c5505c5100b6a00b6604b5e04b5d05b4e05b4d10a5d9825906a559a2510da3d12a350296a029660d95e0d95d0794e079420d93e049390d932049319712e8e1220185d158590185515851158390d8310181d018150695c02d6a02d6600c6a00c6605c5e05c5d02a6e02a6a02a6602a6207a5e03a5a03a5607a520da4e9824a12a460da4204a3e04a3d1294a971461093a04939069360493106926069250182d128290182582021840191281102d6a02d6600c6a00c6605c5e05c5d10a3e04a3d04a3504a320296e0296a02966029620795e0395a03956049520d94e0494a951460494206936049350492e0492d0181d17819018150481103a5805a5002a5a02a5605a4e05a420693e0693202c5a02c5600b5a00b5605b4e05b4d0692e0692202d6a02d6600c6a00c6605c5e05c5d02b6e02b6a02b6602b6206b5e03b5a06b5903b5803b5607b5206b510db5006b4e9334a06b499234806b460db4206b410db4004a3e04a3d0693e1293d0692e0492906922049210683e0183d0183c0683901835068329103190030119640d94c0d93c0181405c5803c5405b4c02c5a02c5602b5a02b5605b4a05b4904b4604b4102c5a02c5600b5a00b5605b4e05b4d02d6a02d6600c6a00c6605c5e05c5d04a4a8e24604a3d04a3a06a3604a350296e0296d0296c0296a029660496511964029620795e0495d0d95c0395a039560495503954049520d94e0494d0d94c0494a8d146049458c144049421293e0493d0492e0492d17829048210181d0481a178198b0180481601815018140481102d6a02d6600c6a00c6605c5e05c5d0193e0193d01935109321292a019260286e0286a02866028620785e0385a03856078520d84e1084a158460d84201836018350482e0682a12826048220181e1081d0d85c02c5a02c5602b5a02b5605b4905b410682002d6a02d6600c6a00c6605c5e05c5d1594a019460193d1093a01936019350192e129220286e0286a02866028620785e0385a03856078520d84e1584d0d84c1584a1584688045870440d8420183e0183d0482e8202a86026048220181e1081d17844018240d84c8304402d6a02d6600c6a00c6605c5e05c5d8423e17a321594a019461293a019360192e0192d01925049220286e0286a02866028620785e0385a03856078520d84e1584d0d84c1584a1584617845178440d8421783e0683a108368203201826018250181e0481d02d6a02d6600c6a00c6605c5e05c5d12a3e04a320193e129320192d0492a01926019250286e0286a02866028620785e0385a03856048520d84e0484a15846048421283e0483a10836048320182e0182d0181e0481d02c5f02c5b02c5a02c5702c5600c5302b5f00b5b00b5a00b5700b5600b5305b4f05b4e05b4d02a5f02a5b02a5702a5307a4f03a4b03a4707a430da3f9d23b9c2370da330295f0295b02957029530794f0394b03947079430d93f9b13b991370d9339612f9412b8f1278a1230185f0285b01857028530184f0384b01847078430183f1583b018370d8330182f8902b01827850230181f8101b0181780013 16 65535 6 63 11 2047 20 1048575
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7fa36ce6ce3a305e6bb6c2ed80bb20acd3fab502766e9550a36bd860f5f7426ede1b9046de0db7016c829a220640915b6a499a911a940a78e0c42abb09e1923c786d440d9b8006c 0x2d6f02d6b02d6702d6302c6f02c6e02c6b02c6a02c6702c6602c6302c6204c5f04c5e04c5d02b6f02b6b02b6702b6307b5f11b5d03b5b03b5707b5507b530ab4f06b4d0bb4bbf3490bb4710b450ab4311b4102a6f02a6b02a6702a6303a5b03a5a04a5903a5703a5604a5304a5103a4703a4603a450aa3f04a3b0aa3704a330196f0296b01967029630195f0395b01957079530194f0194d1194b1a94901947019450a943119410193f1293b019370b9330192f0a92b01927049230086700866008650585f0785e0385b0385705853058520584f0584d0584b05849058470584505843058410583f0583b05837058330482f0582b05827048230581f0181b018170581302d6f02d6b02d6702d6302c6f02c6b02c6702c6307c5f03c5b03c5707c5302b6f02b6b02b6702b6304b5f04b5d03b5b03b5a03b5703b5604b5504b4f04b4b04b4704b4302a6f02a6e02a6b02a6a02a6702a6602a6302a6204a5f07a5e04a5d04a4f12a4e04a4b04a4a04a4710a4604a4304a4203a3f03a3e03a3d0196f0296b01967029630195f0395b01957079530194f0f94b01947129430193f0493b01937049330192f0192d0492b17929019270192504923049210086700866008650585f0785e0385b0385705853058520584f0584b05847058430483f0483b04837048330482f0482d0482b05829048270582504823048210581f0181b018170581302d6f02d6b02d6702d6302c6f02c6b02c6702c630fc5f07c5b07c5709c5302b6f02b6e02b6b02b6a02b6702b6602b6302b620fb5f11b5e07b5b03b5a07b5703b5609b5311b5204b4f04b4e04b4d02a6f02a6b02a6702a630aa5f04a5b07a5704a5304a4b10a4a04a4906a4706a4604a4304a4106a3706a3606a350196f0296b01967029630195f0795b01957af1530194f0f94b01947099430193f0193d0f93b12939019370193509933a21310192f0a92ba31290192704923129210086700866008650585f9605e0585b0585705853058520584f0584b05847058430583f0583d0583b05839058370583505833058310482f0582b05827048230581f0181b018170581302d6f02d6b02d6702d6302c6f02c6b02c6702c6308c5f07c5b07c570bc5302b6f02b6b02b6702b6304b5f04b5b04b5704b5304b4f10b4e04b4d04b4704b4504b4304b4202a6f02a6e02a6b02a6a02a6702a6602a6302a6204a5f11a5e04a5b03a5a04a5703a5604a5304a5204a4706a4604a4504a3f04a3e04a3d0196f0296b01967029630195f0795b01957179530194f0894b019470b9430193f0493b01937049330192f0192d0492b17929019270192504923049210086700866008650585f9405e0585b0585705853058520584f0584b05847058430483f0483b04837048330482f0482d0482b05829048270582504823048210581f0181b018170581306b4e06b4201a6e02a6a01a6602a6201a5e07a5a01a56ae25201a4e08a4a01a460ba4201a3e0aa3a01a3604a320296e0296a02966029620d95e0395a039560d9520194e0494a01946019420193e0993a01936019320192e0692d00866008659105e058520582d0182901825058210581d0581905815058110493c0a93402c5f02c5b02c5702c5302b5f02b5b02b5702b5308b4f07b4b07b470bb4302a5f02a5b02a5702a530aa4f04a4b07a4704a4306a3f06a3e04a3b00a3704a3306a320295f0295b0295702953b914f0794b07947b81430193f0493b089370b9330192f0a92b0a927049230085700856008550584f9004e0584b0584705843058420583f0583b05837058330482f0582b05827048230581f0581b058170581302c5f02c5b02c5702c5302b5f00b5b00b5a00b5700b5600b5310b4f0db4e07b4b07b4710b430db4202a5f02a5b02a5702a5308a4f07a4b07a470ba4304a3f05a3b05a3705a330295f0295b02957029530a94f0494b07947049430a93f0493b05937049330692f0492b00927049230185f0285b01857028530184f0784b01847198430183f1083b01837108330182f0882b018270b8230181f0a81b018170481302d6f02d6b02d6702d6302c6f02c6e02c6b02c6a02c6702c6602c6302c6206c5f06c5e06c5b03c5a06c5703c5606c5311c5202b6f02b6b02b6702b6308b5f07b5b07b570bb5304b4f04b4e04b4d02a6f02a6b02a6702a630aa5f04a5b07a5704a5306a4f06a4e12a4d06a3f06a3e04a3b04a3904a3306a3204a310196f0296b01967029630195f0795b01957ac1530194f0694e0194d0194c0694b0694901947019450694306942ba141b71400193f0893b019370b9330192f0a92b01927049230086700866008650585f8f05e0585b0585705853058520584f0684e0584db604c0584b058490584705845058430584205841058400583f0583b05837058330482f0582b05827048230581f0181b018170581307c5f0cc5b07c570cc5302b5f09b5b02b5702b530fb4f07b4b07b4709b4302a5f04a5b02a5702a5304a4f04a4b04a4704a4304a3f04a3b04a3700a330195f0c95b019570c9530194f0794b01947119430193f0f93b01937099330192f0492b01927049230085f0085d0085b0085a008570085600855048530584f1184e0584b0584705843058420583f0583b05837058330482f0482b04827048230581f0181b018170581302c5f02c5b02c5702c5302b5f02b5b02b5702b530db4f09b4b07b4709b4302a5f02a5b02a5702a5304a4f04a4b04a4704a4304a3f04a3b04a3700a330195f0295b01957029530194f1194b019470d9430193f0f93b01937099330192f0492b01927049230085700856008550584f0d84e0584b0584705843058420583f0583b05837058330482f0482b04827048230581f0181b018170581302c5f02c5b02c5702c5302b5f02b5b02b5702b530fb4f07b4b07b4709b4302a5f02a5b02a5702a5304a4f04a4b04a4704a4304a3f04a3b04a3700a330295f0295b02957029531394f0794b07947179430993f0f93b01937099330492f0492b01927049230085700856008550584f8b04e0584b0584705843058420583f0583b05837058330482f0482b04827048230581f0581b058170581302c5f02c5b02c5702c5302b5f02b5b02b5702b530fb4f07b4b07b4709b4302a5f02a5b02a5702a5304a4f04a4b04a4704a4304a3f04a3b04a3700a330095f0095d0095b0095a009570095600955029531294f0d94e0794b07947129430d9420993f0593b05937059330492f0492b04927049230185f0285b01857028530184f0784b01847178430183f0f83b01837098330182f0482b01827048230181f1281b018171281302d6f02d6b02d6702d6302c6f02c6b02c6702c630fc5f07c5b07c5709c5302b6f02b6b02b6702b6304b5f04b5b04b5704b5304b4f04b4d04b4b04b4a04b4706b4604b4502a6f02a6e02a6d02a6c02a6b02a6a02a6702a6604a65b426402a6302a6204a5f11a5e04a5db325c04a5b03a5a04a5703a5604a5507a5404a5304a5204a4f12a4e04a4d04a3f04a3e04a3d0196f0296b01967029630195f0795b01957179530194f0f94b01947099430193f0493b179390193704933049310192f0192d0492b0492a17929b21280192704926019250192404923049210086700866008650585f8a05e0585b0585705853058520584f0584b05847058430483f0483b04837048330482f0482d0482b0482a0582905828048270482605825b102404823048210581f0181b01817058130994c0d9480f9440994004a3c0aa34039240194c01a5cae250ad15c06958069540d9500493c0a9341985c0585002c6a02c6607c5e07c5202b6e02b6a02b6602b6201b5e01b5a03b5601b5209b4e09b4d09a3d04a390aa3504a3101949019410193d01939019350193100866008650785e058520583d05839058350583102b6e02b6a02b6602b6201b5e03b5a01b5601b5209b4e06b4a06b4609b4202a6a02a6607a5e07a520ba4a0aa460aa3e0aa3d0193d019390193501931019290192100866008650785e058520583d058390583505831058290582102d6f02d6b02d6702d6302c6f02c6b02c6702c6307c5f03c5b03c5707c5302b6f02b6b02b6702b6307b5f03b5b03b5707b53af34f17b4bac34717b4301a6f01a6e01a6b01a6701a6302a6201a5f01a5d01a5b03a5a01a5701a5601a5501a4f01a4b01a4701a4301a3f01a3b01a3701a330296f0296e0296b0296a029670296602963029620195f0195e0195d1194fab14e0d94b1094a11947109460d943119421193f0493e0d93b1193a11937aa1360d933049320192f0192e0392d0086700866008650585f0785e0385b0385705853058520584f0584b05847058430583f0583b05837058330182f0582d0182b0182701825018230581f0581d0581b058190581705815058130581102d6f02d6b02d6702d6302c6f02c6b02c6702c6308c5f07c5b07c5710c5302b6f02b6b02b6702b6312b5f07b5b07b570fb530fb4f08b4b08b470fb4301a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4e01a4d01a4701a4501a4310a4201a3f01a3b12a3a01a3701a3601a330296f0296e0296b0296a029670296602963029621095f1195e0795b0395a079570395608953109520194701946019450f93f0493e0893b0693a0f9371293608933049320192f0192e1092d0086700866008650585f8905e0585b0585705853058520584f0584b05847058430583f0583b05837058330182f0582d0182b0182701825018230581f0581d0581b058190581705815058130581102b6e02b6a02b6602b620ab5e03b5a03b560db5201b4e04b4a01b4601b4202a6a02a6607a5a07a5609a4e09a4209a3e09a3d0b94a019460193e0193d01939019350a93201931069300192e01929049220192100866008658605e058520583d05839058350583101a4d09a4a01a4601a4501a3e0ba320096a009661595e159520086e0286a02866028621a85e0785a07856098520184e0184d0b83e0983a0b836098320182e0982d1082c0581e0581d0581c02c5f02c5b02c5702c5302b5f02b5b02b5702b5310b4f07b4b07b4709b4302a5f02a5b02a5702a530ba4f07a4b07a4712a4309a3f0ba3b0ba3709a330195f0195b01957019530194f0194b01947019430193f0193b1093a0193701936009330192f0192e0192b0192701923129220085f0085b0085a0085700856028531984f0d84e0784b07847198430d8420183f0583b01837018331282f0b82b0b827128230181f0181b018170181302d6f02d6b02d6702d6302c6f02c6b02c6702c6310c5f07c5b07c5709c5302b6f02b6b02b6702b630bb5f07b5b07b5712b5309b4f0bb4b0bb4709b4301a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4d01a4b10a4a01a4701a4601a4501a3f01a3e01a3b01a3701a3312a320296f0296e0296b0296a029670296602963029621a95f1195e0795b0395a079570395609953119520194f0194e0194d0b93f0493e0993ba213a0b937a713609933049320192f0192e1092d0086700866008650585f8505e0585b0585705853058520584f0584b05847058430583f0583b05837058330182f0182b01827018230581f0581d0581b0581a058190581805817a601605815a5014058130581104b4e04b4d0ba4a01a4601a3d0aa3a01a3601a350a94d0694a069460a9450193d0693a0193601935019340192e0492d00866008658405e058520581a0a81609a4a01a4601a3e04a320296e0296a02966029620d95e0395a03956099520994e0994d0a936099350192e0992d00866008658205e058520581d0581a05819058180981605815198140581102c5f02c5b02c5702c5302b5f02b5b02b5702b5312b4f07b4b07b470bb4302a5f02a5b02a5702a530aa4f04a4b07a4704a430aa3f04a3b0aa3704a330195f0195b01957019530194f0194b01947019430193f0193b1293a0193701936019330192f0192e0092b0192701923049220085f0085b0085a0085700856028531784f0d84e0784b07847178430d8420b83f1283b128370b8330182f0182b01827048230181f0181b018170181302d6f02d6b02d6702d6302c6f02c6b02c6702c6312c5f07c5b07c570bc5302b6f02b6b02b6702b630ab5f04b5b07b5704b530ab4fa334e04b4b0ab4704b4317b4201a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4b12a4a01a4701a4601a4301a3f01a3e01a3d01a3701a3501a3304a320296f0296e0296b0296a029670296602963029621795f1195e0795b0395a07957039560a953119520b94f1794e0a94b0694a0b947109460a943a21420193701936019350192f0192e0492d0086700866008650585f8105e0585b0585705853058520584f0584b05847058430483f0583b05837048330182f0182b01827018230581f0581d0581b0581a0581905818058171781605815a1014058130581102d6f02d6b02d6702d6302c6f02c6b02c6702c630fc5f07c5b07c5712c5302b6f02b6b02b6702b6304b5f04b5b04b5704b5304b4f12b4e04b4b04b4704b4304b4201a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4e01a4b01a4701a4312a4201a3f01a3d01a3b04a3a01a3701a3601a350296f0296e0296b0296a029670296602963029620495f1195e0495b0395a049570395604953049520494f1294e0494b0494a049471094604943049420193f0193e0193d0192f0192e0492d0086700866008650585f8005e0585b0585705853058520584f0584b05847058430483f0483b04837048330182f0582d0182b0182701825018230481f0481d0481b0581904817058150481304811 18 262143 7 127 11 2047 20 1048575
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e813328aa4322484029060320c023e834205d83a07070060e0041b018280eeb59d9e38ac6765800cb00015c0424771476188e00d1c002330544e1883c60c7409216d172d023ca814b300029 0x1a7ce0270df17c049780c974049700296c0c964008640bc5d0bc5502b6e0cb6a0cb6602b6208b5e03b5a03b5604b5203b4e04b4a04b4603b4209a4e04a4204a3d01a3901a3501a310194e099420193d0193901935019310192d0492a01926019251286a008660085e128520083e0083d0083c00839008351283200831058300bd6d03d6a03d660bd6502c7e0bc7ade47602c720fc6e0bc6d03c5e03c5d09b5e04b5204b4d04b4904b4504b4101a5e09a5201a4d01a4901a4501a4101a3d04a3a01a3601a350297e0497a11976029720d96e0396a03966049620995e0495a08956049520994e0494d0994c0494a04949049480b94604945dd1440494204941049400193e0193d0192e0492d1287a008760086e128620084d0084900845008410081d0081900815008110085c0585009a3c01a7cda270d917c049700087c0587002d6fdb56bd856702d6302c6f09c6b0fc6702c630fc5f09c5b0fc5709c5302b6f09b6b0fb6702b630fb5f09b5b0fb5709b5304b4f04b4e04b4d01a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4e01a4b01a4701a4309a4201a3f01a3e01a3d01a3b01a3701a3501a3309a320296f0496b04967029630495f0495b04957049530194f0494b0494a049470894604943049370f936049350192f0192e0492d0086f0086b1286a0086700866008630085f0085e0085b0085700853128520084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b0081700813069240085c05850d416cd416cd527c09a70d317c04970069240087c0587002d6fd656bd256702d6302c6f09c6b0bc6702c630bc5f09c5b0bc5709c5302b6f04b6b04b6702b6304b5f04b5b04b5704b5304b4f09b4e04b4b04b4704b4304b4202a6f09a6b0ba6702a630ba5f09a5b0ba5709a5301a4f01a4e01a4d04a3f04a3d04a3b04a3a04a3704a360ba3504a330296f0496b04967029630495f0495b04957049530494f0494d0494b0494a049470894604945049430193f0193e0193d0492f0492d0492b0492a049270b9260492506924049230086f0086b1286a0086700866008630085f0085e0085b0085700853128520084f0084b00847008430083f0083b00837008330082f0082b0b82a0082700826008230081f0081b008170081302d6f04d6e02d6d07c6f03c6d0cc6b0cc6907c6703c650cc630dc6102c5f02c5b02c5702c530cb6f08b6d0cb6b09b690cb6708b650cb6309b6102b5f02b5d02b5b02b570cb5502b530fb4f07b4b07b4711b4302a6f02a6d01a6b01a6901a6701a6501a6301a6102a5f02a5b04a5901a5702a5302a5104a4f04a4b04a4704a4304a3f04a3b04a3704a330196f0196d0196b01969019670196501963019610195f0195b019590195701953019510194f0194b01947019430193f0193b01937019330192f0192b01927009230086f0086d0086b00869008670086500863008610085f0085b0285a0085700856008530084f0084e0084b00847008430c8420083f0083b00837008330082f0082b00827008230081f0081b008170081302d6f07d6b0dd6a03d6711d6602d6302c6f02c6e0dc6b0cc6a0dc670cc6602c6302c6204c5f04c5e04c5d02b6f11b6b0fb6702b630db5f0db5d03b5b03b570fb550db530db4f08b4d0db4b09b490db4708b450db4309b4102a6f04a6b04a6702a6301a5f03a5b04a5903a5704a5304a5101a4f01a4d01a4b01a4903a4703a4501a4301a4104a3f04a3b04a3704a330196f0196b01967019630195f0195b019590195701953019510194f0194d0194b01949019470194501943019410193f0193b01937019330192f0192b01927009230086f0086b1186a0086700866008630085f0085e0085b0085900857008530d85200851390500084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b00817008130cb5c07b5807b5409b500085c058500fb7c03b7803b7409b700197ccd1700087c0587002d6fce56bcc56702d6302c6f09c6b09c6a09c670fc6602c6309c5f09c5b09c5709c5302b6f02b6e09b6b09b6a09b670cb6602b6302b6209b5f0db5e09b5b03b5a09b5703b5609b5309b5204b4f04b4e04b4d02a6f04a6b04a6702a6304a5f04a5b04a5704a5301a4f04a4b04a4904a4704a4304a4101a3f01a3d01a3b01a3904a3704a3501a3301a310196f0196b01967019630195f0195b01957019530194f0194b019490194701943019410193f0193d0193b01939019370193501933019310192f0192b01927009230086f0086b1286a0086700866008630085f0085e0085b0085700853128520084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b00817008130cc7802c7008c5c07c5807c540cc5001a40069400085c058500084c05840c81300083c0583001a40c81400a9240084c0584008c7c03c7803c74c947001a400197cc7170069400087c058700084c0584002c6e02c6203c5a03c5602b6608b6508b4e0bb4d08a4e01a4204a3904a310194e0894201939019310492a019260286a008660085e108520084e0884202d6fca56bc656702d6302c6f02c6e08c6b0cc6a08c6708c6602c6302c6208c5f08c5e08c5b03c5a08c5703c5608c530dc5202b6f08b6bc536a08b6708b6602b6308b5f08b5b08b5708b5304b4f04b4e04b4d02a6f04a6b04a6702a6304a5f04a5b04a5704a5304a4f08a4e04a4d01a4b01a4901a4701a4501a4301a4201a4101a4004a3f08a3e04a3b04a3901a3704a3304a3204a310196f0196b01967019630195f0195b01957019530194f0194e0194d0194b019490194701945019430894201941069400193f0193e0193b01939019370193308932019310192f0192b0492a0192701926009230086f0086b1086a0086700866008630085f0085e0085b0085700853108520084f0084e0084d0084c0084b008490084700845008430884200841058400083f0083b00837008330082f0082b00827008230081f0081b008170081302d6fec56be556702d6302c6fe346b0fc6702c630fc5fe145b0fc57dc45302b6f04b6b04b6702b6304b5f04b5b04b5704b5304b4fd734e04b4b04b4704b4304b4201a6f01a6b01a6701a6301a5f01a5b01a5701a5301a4f01a4e01a4b01a4701a43d124201a3f01a3d01a3b04a3a01a3701a3601a350296f0296e0496b0496a04967d016602963029620495fcf15e0495b0395a049570395604953049520494fcb14e0494b0494a04947c414604943049420193f0193e0193d0192f0192e0492d0086f0086b9f06a0086700866008630085f0085e0085b0085700853380520084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081102d6f02d6b02d6702d6302c6f02c6e02c6b02c6a02c6702c6602c6302c6207c5f07c5e10c5d02b6f02b6b02b6702b6303b5b03b5a07b5903b5703b5607b5310b5103b4703b4603b4502a6f02a6b02a6702a6307a5f11a5d03a5b03a5707a5507a5308a4f06a4d0fa4b04a490fa4712a4508a4304a410fa3f08a3b08a370fa330196f0296b01967029630195f0395b01957079530194f0194d1094b1a949019470194508943109410193f0893b01937109330192f1292b019270f9230086700866008650585f0785e0385b0385705853058520584f0584d0584b05849058470584505843058410583f0583b05837058330582f0582b05827058230581f0181b01817058130bc5d07c5502b6e02b6a02b6602b6206b5e03b5a03b5606b5203b4e04b4a04b4603b4202a6a02a6607a5e07a5209a4e09a4209a3e09a3d0193d0a939019351a9310192d0192500866008650785e058520a83e0583d1983c05839058350583205831058300582d0582502d6f02d6b02d6702d6302c6f02c6b02c6702c6307c5f10c5d03c5b03c5a03c5703c5607c5502b6f02b6e02b6b02b6a02b6702b6602b6302b6207b5f07b5e10b5d03b4f03b4e03b4d02a6f02a6b02a6702a6307a5f03a5b03a5707a5309a4f0ba4b0ba4709a4309a3f11a3d0ba3b04a390ba37c123509a3304a310196f0296b01967029630195f0395b01957079530194f1094b01947099430193f0193d1193b1a939019370193509933119310192f0b92b01927129230086700866008650585f0785e0385b0385705853058520584f0584b05847058430583f0583d0583b05839058370583505833058310582f0582b05827058230581f0181b018170581302c6a02c6607c5e09c5d07c5507c5202b6e02b6a02b6602b6204b5e09b5d04b5c03b5a03b5607b5504b5209b4e09b4d09a4d0aa4503a3d04a3903a3504a310193d13939019350993100866008650785e058520583d0583a058390583809836058351983405831 19 524287 8 255 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a006280089e06220b79dd9e38778c05dd8b68fd19e8a66e199a0364c395ee9576095909493a4ec7131538c48130e08adac2b600ac82268947250178a0394a09898014a000080000 0xfd1607e89c03f1f0138e0fe37c01dbc00edd0136e00197c7e0b80124e0010f805870016b7bfd5adf6ace02d63016378271ac138ce02c6304e2f82716c138ae09c53015b780adb8136d609b6a04db3832d98056c602b6204daf836d78136b603b5a04dab80ed58136a609b5204da7826d381369a02a6f0253582a99c054c60aa5f0252d82a95c094a609a4f04d2681292c1348e0aa4500d218068fc0347a04a3b0251c8068dc0346a01a3300d188065bc032d60196700cb180657c032b60195700ca980653c032960994a00ca480651c0328c0194300ca08064fc0327a0193b04c9d0064e4092700193700c9b0064d4032660193100c978064b8012560192700c91812488010de0086b0bc3500219c010cc008630042f802178010b6008570042985e1480109e0084b0042380210c0107e0083d0041d8020e40106e00835004198020c40105e0082b0041380208c0103e0081b0040b80204c118b807c5803e2a02f140034980085c02c28006930118f803c7801e3a02f1c0116f80bb7000d260065f1f02e00087c02c3800b5bdf2ad6f7567016b180b1bc058dc08c6b05e3502319c118cc02c630163102317c118bc08c5b01e2d02315c078ac08c5305e2900adbc116d608b67015b1822d7c116b608b57045a981ad3c0d69c06b4d015378129ac154ce02a630552f81296c154ae04a5300d278069380349a01a4c00d258069240348e01a450252181a9080948206a3f0351f01a8f40347606a370351a8128cc0d4640196f00cb580659c032c60195f00cad80655c032a60194f00ca680652c032920194700ca280650c032820193f00c9d8064e40326e0193300c988064bc012560192700c918021bc010d61086a00433802198010c60085f0042f00216c010ae008530842900213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103600817004098365b0072c80c95c03cac01e550132a00085c02c28016060010280296c064b203657007248058180040a0065b0010d80586000d3e3d09c1e62f80397801cba0265c0052d80c96406cae00e550010f80587002c0c00205005adef556b792b380b58c058de09c6b04e3380b18c138be09c5b04e2b82714c056de04b6b055b380ad8c156be04b5b055ab812d4c0369e04b4b035a3812d0c034de01a6b00d3380698c034be01a5b00d2b80694c0349e01a4b04d2500691c0348c01a4300d1f8068f80147601a3700d198128c8052de0296e04cb58265a8132ce0c966014b180a588132be0d95e04cad80e568132ae0395604ca98265481329e0994e04ca68264dc1526c0993500c978064b81325a0086f00435a881a8010ce008660043180217c010bc0085b0042b80214c780a40084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c130340081902c0c00205c0102c008150040a00204c0102203924004120069f1e04e01797c01cbc00e5d0152e01c87c02c3800205005ade1ad6b77ab380b58c058de0bc6b05e3380b18c178be0bc5b05e2b82f14c056de04b6b055b380ad8c156be04b5b055ab812d4c1569e0ab4e025a582ad1c096860bb4200d378069ac034ce01a6300d2f80696c034ae01a5300d2780692c1749401a4700d2300690c0347e01a3e00d1e8068dc0346a01a330251900a5bc052dc0a96b054b502a59c192cc02963014b102a57c2d2bc0a95b054ad02a55c2f2ac0a953054a902a53c1729c0a94b054a502a51c1728c0a943054a10064dc0326c0193500c978064b80925a0286f02c358161a80b0ce1c8660143181617c390bc0585b02c2b81614c0b0a40584f02c2581611c0b0860083f00c1d8020dc010660082f0041580209c03046008170040b0020540102802d6f8cab5c5559c05ac602c6f05e35c5119c058c71145f05e2dc4115c178a602b6f025b582ad9c056c60ab5f025ad82ad5c096a60ab4f861a7012d2c1568e04b43839a10069bc034d601a6700d3180697c034b601a5700d2980693c034970424a00d238069180348601a3f00d1f0068f40346e01a3500d198128c8052de0296e054b5c0c5a82f2cf02166014b180a5882f2bf0115e054ad80e5682f2ae03956054a9c005481729efa14e054a581a5281728ef6146054a1bc45080326e0193600c9a8064bc0325c0492d004378021ad400d4008670043300218c010be0085e0042d80215c010a63a0520042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80207401036ee01a0040c8160600102e008160040a80205001026008110173f00b9f407cea02e72016bb00f5d405adc02d6d07e2e81f1640f8aa0bc51025ae812d64096aa04b516d9a7012d08034f201a7100d2e806964034aa01a5100d273589080347a04a3a00d1b0068d4052fc0297a014bb00a5c80f2dc0496d06cb600e5a8072cc0496501cb20125880f2bc0495d064ae012568092b20495803cab0125540f2a804952024a88125419c29c0494a650a30125080327c0193d00c970124b4050f4008760043701e188010bc0085d0042e002164010aa07852004288161400103a008190040a80204407240058180040a00f5a405ac2da34e025a10269381348404a3d0251d0128d9d646a0aa34014b700a5a8052cc0296201caf012574232b80395a01cab00e554072a803952668a70125298e28c0494200c9f0064f5d425c0492d01c9500e4980724a0392401c9100a1a8010cc0085e01c290020740103200815004088065b1d024802d6d016b480b59405ac202c6d01e3480b194058c208b6d04db4822d94136c201a6d00d3480e994034c2d923e025190065b8032da0196c00cb4806595ce2c40196100c9f34c4c80925401926004368021a4010ca008610142d0021580109c0384201f3f00b9f405afc02d7d016b700f5a405ac402d6107e3e80f1e4078ea0bc71025be80ede4076ea04b716c1a7012d08034fc01a7d00d3e0069e4034ea03a7200d38ba49c00349cd224200d1e8128e80346c01a3501cbf0125f5cc2f80397a01cbc80e5e0072ec0397501cba00e5c8092e204970014b700a5a8052cc0296201caf012574232b80395a01cab00e554072a803952660a70125298c28c0494200c9f0064f40325c0492d0043f0021f4010f8008790043a80e1c8010e20587001435002198010bc038520040e8020640102a008110163682f194056dc02b6a015b300ad881b6bc03b5a01dab036d480569c04b4a015a300ad081349c04a420251e8068e40346a01a3100ca70265080327a0193900c9a8064c4092540192601435002198010bc128520041f0020f401078008390041a84a0c80106205830016bf00b5f417aea02d7203eb501f598058ec0bc750ae3700f1a8078cc0bc620162f00b174136bc04b52025a6812d240968a04b4100d2f0269480349a01a4900d228069040347a04a3a00d1b0068d4052fc0297a014bb00a5c8232dc0396a01cb3012588132bc0495d04cae012568112ac04955628aa0125481329c0494d04ca6012528092920494805ca3012515c828804942024a08125000327c0193d00c970124b4050f4008760043704a1880109a00849004228021040103a008190040a8020440f8d407c6605e2e80f154056dc07b6a03db300ad88076bc03b5a01dab00ed481369c04b4a025a3012d081349c04a4201d1e8068e40346a01a3100ca70265080327a0193900c9a8064c4092540192603c35002198010bc038520041e8020e40106a0083103ebd01f5d807adc0bd6d01eb280f588058fc03c7a03e3b00b1c8078cc03c6505e2f00f174136bc04b5201da6812d240968a03b4100d2f0269480349a01a4900d228069040347a04a3a00d1b0068d4052fc0497a03cbb00a5c8072dc0396a01cb300e588132bc0495a044ab0125480729c0394d01ca600e528092920494801ca3012515c42880394201ca080e5000327c0193d00c970124b40f0f4008760043700e1880109a0384a004248161200108c00845004220021040103a008190040a802044154680a924 18 262143 7 127 11 2047 21 2097151
def cc_40_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc40eea8db58a6a2e79adbe444e9100243028b6ae05d077741dc8276221b1ce61f51860361605820753b9d4d03534014c8152025156644e0d10073739caa651c3cc3773013940009 0x196c00436002180034f91f2708f0be00e5e0072e809970014b60325902d2b8039540dc3e0161c00102802d6e03eb500f59805ac407c6a01e3300f178078ba08b5d00dac806d54036a203b4904da082e974074b203a550252882e9340748a0195d00cac806554032a20194900ca08161a80f0cc0085e0042e802170010b20085501c290161440b0a00384e02c2686e1300708a03842016b786b5ae3aace02d63016378271ac138ce02c6304e2f82716c138ae09c53015b782edac176ce02b6305daf82ed6c176ae0bb5304da7826d2c1368e09b4300d378069ac034ce01a6300d2f80696c034ae01a5300d278069340349609a4a00d238069180348a01a3f00d1f0068ec0346e01a3305d1900a5bc052dc0996b04cb502659c192cc02963014b102657c2d2bc0995b04cad02655e382ac0995304ca900653c0329c0194d04c9f82e4f8132760993a04c9b82e4d8132660993200c978064b81325a0286f02c358161a80b0ce1b8660143181617c370bc0585b02c2b81614c0b0a40084f0042580211c030860583f02c1d8160dc0b0660082f0041580209c03046008170040b0020540102802d6fa92b5d2559c05ac602c6f04e35d2119c058c74545f04e2dd1115c138a602b6fa11b582ed9c056c60bb5fa01ad82ed5e766a609b4f05da582ed1c1368601a6f00d3580699c034c601a5f00d2d80695c034a601a4f00d2680692e4049401a4700d230069140347e01a3e00d1d8068dc03466d1232014b780a5b8132d73a16a9b0b3cd4598052c602962980afcbc578132b60395a970ab80e558132a72b15200ca78065380329a0b93f0249f0264ede22740b9379209b0264cc092640192f00c974804b4010de0086b5203500219c010cc008630042f802178010b600857004298fc1480109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081d0040dc6c06801032058180040b8020580102a008140040980204405cfc02e7d01f3a80b9c805aec03d75016b700b5b41f8ba07c5903e2a82f144156ba04b5903daa812d461e69d0b34200d3c8069c4034ba01a5900d2a8069460c49401a4600d1f0068f40346a04a32014bf00a5e8052ec0297203cb700e5a8072cc0796203caf056574192b80795a03cac81e5600f2ac0795503caa01e548152a20a9507f8a701a529f228cf514200c9b0064d40325c0492d0143d0021d8010dc078620042f002174010b8008590042a81e148010a2058500040e86a06801032058180040b00205401028008110051e0124a007ad202d61871a7424d08054dc02a6a0153300a988074bc03a5a01d2b00e949f849c06a4a7c1233d09080346c01a35044a50225180927d1813d8b89a8124c80725a0492a0249480e4980724a0392401c9080a1a8010cc0085e01c290020b5e00540082902c140020980104a008240041080f9f805cfa02d7e016be80b5b807ad202d62016b083f1f4078f203c7505e3882adf4076f203b75025b8c34d3a1068401a7e00d3e8069f0034f201a7501d390069c62c4e10524a00d230068f80347a01a350251900e5f82f2fa1797c01cbd00e5e4072f00397601cba80e5d0072e40a971054b800a5b8052d402966014b100e578072b40395601ca93ec5380d294f7146790a10064d80326a0192e024968021f8010fa0087c0043c8021d4070e40087102c3800a1a8010cc0085e01c29002075de0340081902c0c0020580102a008140040882f9f805cfa03d7d07ebc80f5d42bae202c7e0163e80b1b8178d202c620163081f1680f8ac0bb7e055be82adf0096f206b7507db9012dc4096e002b6d055b282ed381768401a7d00d3c8069d4034e208a4a00d230068f80347a01a350251903e5f8172fa1797c034bd01a5e40d2f00897605cba8225d0172e40a971054b800a5b8052d402966014b1046578072b40395605ca90265380d2940894604ca10064d80326a0192e024968021f4010f2008750043880a1a8010cc0085e09429002074170340081902c0c0020580102a00814004088124900104801a7c8993805e5f0152f00c974054b80160600102802d7e07ebd4495d805ae40bd6e05eb680f1a8178d203c6605e3080f158078aa0ab6d055b281ad741f6b404b59025ac02ed58156aa0ab54025a882ed381768401a5d00d2c806954034a208a4a00d230068f80347a01a350251900a5f8172f411976014b90365b8072d40396605cb1022578172ba0895c05cad02a564152b00f95605caa85e5500d2a406951034a80265380d2940894604ca10064d80326a0192e0249684a1e8010ec0086e09431002174010b20085500428802074170340081902c0c0020580102a008140040880b9f80fcf403e760173900f5b807ada07c7a03e3b00f1b8178da03c5e01e2c80f148178a203b6e055b682adb0076d203b6501db1012d84096c00ab5d01daa82ed381768401a6d00d34806994034c208a4a00d230068f80347a01a350251900a5f80f2f407976014b900e5b8172da1796c01cb500e5a4072d00396601cb280e590072c40a961054b000e578072b40395601ca90265380d2940894604ca10064d80326a0192e0249681e1e8010ec0086e004368021b0010d20086501c310021840b0c00085e01c29002074170340081902c0c0020580102a00814004088064d0010b80585000d1a0069f21c4e01797c054b80064d0010f805870016b7c3d5ae1aace02d63016378271ac178ce02c6305e2f82716c178ae09c53015b7826dac156ce02b63055af826d6c156ae09b53025a7812d380969a01a6f00d3580699c034c601a5f00d2d80695c034a601a4f00d2582e9280348e01a4600d218068fc0347a01a3b0551d0068dc0346c01a3500d1980a5bc152d60a967014b182a57c152b60a957054a982653c1529a0694b034a502a51c0d28c0a94500ca18064fc0327a0693b0349d0064dc0326c0193500c9a0064cc0325e0192e024968021bc010d6a306a00433802198010c60085f0042f00216c010ae008531f02900213c0109600847004218020fc0107600837004198020bc01056008270041180207c010360a81a0040b8020580102601a340042e016142142680fc7c04e380069f2124e001a340bcbe02a5c0010f805870016b7c2d5ae10ace02d63016378271ac178ce02c6305e2f82716c178ae09c53015b7812db4096d604b67025b280ad8c096be04b5d025ad812d5c096aa04b53025a782ad380969a01a6f00d3580699c034c601a5f00d2d80695c034a601a4f00d2582e9280348e01a4600d218068fc0347a01a3b0251d0068dc0346c01a3500d1a0068cc052de0a96b05cb380a58c172be0a95b05cab82a54c0329e0694b034a501a51c0d28c069430249b8124d81726a0192f00c970124b4010de0086b0bc3500219c010cc008630042f802178010b6008570042985e1480109e0084b0042380210c0107e0083b0241d0020dc0106c00833004178020ac0104e008230040f80206c17034008170040b00204c092480085c02c2805e9f0154e01397c044b8012490010f805870016b7c195ae0aace02d630163782f1ac118ce02c630462f82f16c118ae0bc53015b7812dac156ce02b63055af812d6c156ae04b53055a782ed380969608b47025a182ed08054de0aa6b05d3380a98c174be0aa5b05d2b82a94c1749e09a4e05d2682292c1148e0ba45055218269080346e01a3600d1a80a5bc112d60f967014b183e57c112b60f957044a980651c0328c019450249f8124f81f27a0893b0549b82e4d40926604932054978264b4092560492a05c938124981f24a04924044918021bc010d61286a00433802198010c60085f0042f00216c010ae008530942900213c0109600847004218020fc0107600837004198020bc010560b82a00413802098010460081f0040d80205c0102602d6f016b580b59c05ac602c6f0163580b19c058c60bc5f03e2d81f15c178a602b6f015b5806d9c056c60ab5f025ad81ed5c096a60ab4f025a582ad1c0968601a6f00d3580699c034c601a5f00d2d80695c034a601a4f00d2580691c0348601a3f0051d8068dc0346602967014b302a594152be0d95e03cad80e5680f2ae03956054a982a5481529e0994e054a581a5281528e06946054a18265081526e0a9360549a8064bc0325c0a92d004378021ac050d4008670043300218c010be0085e0042d80215c010a60c8520042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f802074010360a81a0040c8160600102e008160040a8020500102600811016b782b5b805ada07c6f01e368331ac198d207c6701e3283318c1b8c202c5f0162d80b15c058a60cb6f045b682edac136d20cb67045b282ed8c136c202b5f015ad80ad5c056a611b4f03da581ed1c1768601a6f00d368069ac034d201a6700d3280a98c054c202a5f0152e80696c054ae0aa550152982a93c0949607a470252182a8fc094760aa37025198065bc032da0196b00cb480659c032ca0196300cb080657c032b60195900cab80654c032a20194f00ca580651c032860193f00c9d8064dc032660192f0049580649c032460086f004368021ac190d40086902c3400219c010cc008650043200218c010c20085f0042d80a168010ae008560042980213c0109c0084b0042380210c190840083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102602d6f03eb580f59c05ac602c6f016370371ac198d40dc670663300b18c058c40ac5f0562f02b174056de0bb6b08db380ad8c1b6be03b5b01dab82ed4c1b69e08b4d05da5826d241b68e08b4505da1826d04054de04a6b0553380a98c154be0aa5d01d2d80e95c154aa01a5300d278069340749603a4900d238069140348601a410551f8128ec1546e04a3300cb78065ac032ce0196300caf80656c032b20195700ca98065440329e0194d00ca58065240328e0194500ca18065040327e0193b00c9b8064cc0325e0092b00c9380648c010de0086b08c3500219c010cc008630042f802178010b600857004298361480109e0084e00426802130010960084900423802114010860d842004208161000107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c05ade07d6b01eb380b58c058de0bc6b05e3380b18c178be03c5b01e2b82f14c056de04b6b055b380ad8c036be03b5b01dab812d4c1569e04b4b055a3812d0c034de01a6b00d3380698c034be01a5b00d2b80694c0349e01a4b00d2380690c0347e00a3b00d1b8068cc052de0296e054b582a5a8152ce0c966014b180a588152be0d95e054ae82a53c1329c0a94b034a502a51c0d28c0a94304ca102a4dc1526c0a93500c978064b81525a0086f004358461a8010ce008660043180217c010bc0085b0042b80214c1b0a40084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c150340081902c0c00205c0102c008150040a00204c0102202b7c065ba032d700f6b007b5404da80124e0010b805850 18 262143 7 127 11 2047 21 2097151
def cc_40_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9de02728a982923dc682d96090481226018677329a17767c119b086660d938c5bb29337743928ee403390097ed2482c9102240088a8b1fe5873980dbe835030d204310700d700006 0x69f27e4e13e17c04cbc0325d0132e00296c064b20160600102804b5d01dad00ed58096aa02a6e06535032998054c40aa5e01d2d00e958154a401a4e025250069180348403a3e0251d0128d8074640b94a00ca30064f8092640192d00c94806494032421286a00433002178250a40082d004148020940104204c6d01e3500f198098ca02b7e025bd4f4dd8056e40bb6e025b6826d78096b408b56025a900ed380769a01a5d05d2d006958034aa01a4e025210068f40347201a3500d1880a5f8172f411976014b90365b8072d40396605cb1006578032ba0494e024a5012518092840493e0249e8124f0092740993904c9c0124d81726b3c134024990124c4092600192e05c9684a1e8010ec0086e094310020f4010720083500418802074170340081902c0c0020580102a008140040880b5bc05ad602d67016b180b1bc038d602c670163182717c0f8b607c5704e2980adbc056d602b67015b182ed7c0f6b607b5705da9826d3c1369609b4704da18069bc034d601a6700d3180697c034b601a5700d2980693c0349601a47005218068fc0347601a3700d1980a59c052cc0996504caf8365780f2b60395a03cab80e558132a60995204ca78265381329a0993f0249f0264ec13274099370549b0264cc092640192f00c970264b4010de0086b0143500219c010cc008630042f802178010b600857004298321480109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081d0040d82606801032058180040b8020580102a0081400409802044052d80e95c0640c00205013ce13927001cbc0265c0052d80e95c01caa032060010280297c04cb400a580010e81b8640cc0a0279f805cfa03d7d0aebc80f5d42bae202d6d9c2b280b1f4038f201c7500e388271a4058c20bb7d025bc82edd4096e202b6d05db28069f4034f201a7500d388069a4034c201a4d04d250069180348a01a3e05d1900a5f8052fa0297c014b700a5a8132d209968014b100a584052c01195e03cad01e558132a40194e00ca682e4f8132740b93604c990064b81325a0087d9b83d0021e40b0f0008760043a8021d0010e20286a004330021788e0a40081d04c0d00206419030008160040a8020500102202d6f04eb700b5b40f8de03c6d066358331a40f8ce03c6506631837184058be02c5d0162d80b15c198aa02c53015b780adb4036d601b6900db3806d94036c601b61015af80ad6c136b201b57015a980ad442369e07b4b03da3826d0c174de0aa6d065358129a4174ce0aa6506531812984054be02a5d0152d80a95c174aa02a5305d2781e92c0f48e11a4304d1f82e8ec1746e09a3300cb78065b4032d60196900cb3806594032c60196100caf80656c032b20195700ca98065440329e0194b00ca380650c0327e0193b00c9b8024cc0325e0192b00c9380648c010de0086d004358321a8010d20586800433802198010ca0086400431802184010be0085b0142d00215c010ac00853004278021380109600847004218321080107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c052d80e9640b40c002052684e00397804cb800a5b01d2c8039540b40c002050192c8039240040a0069f2644e00297c014bc00e5d0052e00296c064b20021f00b0e00c8180040a0579ea66cec02d7e0aebd4c55d805ae409d6e04eb68271a4138c201c5d00e2c80f154038a20bb6d05db282ed74096b20bb55025a88069a4034c201a5d00d2c806954034a201a4d04d250069180348a01a3e05d1900a5f8132f411976014b900e5a8132d20996801cb3026588132c20996001cab00e554072a80194e00ca682e4f8132740b93604c990064b81325a1a87a0043b0021b82b0c40085e0042e802170010b2008550ac290021440b0a00081d04c0d0020642d030008160040a8020500102202d6f03eb58375a807ace11d66016b180b1bc058dc0dc6b0663503719c198cc02c630163102717c138bc09c5d015b7826dac236ce02b6300daf80ed6c136b203b5704da9826d440369e01b4d00da5806d240768e03b4500da1806d04054de11a6b05d3380a98c174be0ba5d01d2d80e95c174aa0da5305d2782a9341b49604a4905d2382a9141b48604a4104d1f82e8ec1746e09a3300cb78065ac032ce0196300caf80656c032b20195700ca98065440329e0194d00ca58065240328e0194500ca18065040327e0193b00c9b8024cc0325e0192b00c9380648c010de0086b08c3500219c010cc008630042f802178010b600857004298361480109e0084e00426802130010960084900423802114010860d842004208161000107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c05cfc07e7a01f3b00b9c80faf403d7601eb700f5b4118da01c6900e32807184078b209c5105db680eda4076ca04b6105dae80ed54034da01a6900d32806984034b201a5100d268269280348c01a4500d1f02e8c8052fc0797a03cbb00a5c8072dc0996d06cb600e578072b40395901cac00e548132a20995000ca70065341727c0993a05c9b0264c80325c0992d03c3d0021d8010dc0086d004360021a4010ca0386200430816180010bc038520040e826068010331c0180040b00205401028008110162f83316c078ae0cc53015af826d6c136ae09b5304da780ed2c0768e01b4305d2f82e96c174ae0ba5305d2780e92c0748e0ba4304d1f8268ec1346e09a3300caf80656c032ae0195300ca780652c0328e0194300c9f8064ec0326e0093300c978064ac0324e019230042f80216c190b4008570042b00214c0109e0084e0042580211c010860c8420041f8020ec0106e00833004178020ac0104e008230040f80206c0102e008130162f81f16c078ae02c53015af826d6c136ae02b5304da780ed2c0768e01b430152f82a96c154ae02a530552780e92c0748e0aa4304d1f8268ec1346e09a3300caf80656c032ae0195300ca780652c0328e0194300c9f8064ec0326e0093300c978064ac0324e019230042f80216c230b4008570042b00214c0109e0084e0042580211c010860d8420041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813016b781f5ac07ace02d63016378271ac138ce02c6304e2f80f16c078ae01c53015b782edac176ce02b6305daf80ed6c076ae0bb5304da7826d2c1368e09b4300d378069ac034ce01a6300d2f80696c034ae01a5300d2780692c0348e00a4300d1f8068ec0346e01a33014b780a5b8132da0296c04cb58265a8132ce0c96604cb2cb4590052c60296204caf836578132ba0994f04ca70265341327e0493e04c9e8124f0132760993a04c9b82a4d81326b2c13404c998124c80325e0192e04c968021bc010d61186a00433802198010c60085f0042f00216c010ae0085306c2900213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b04c0d0020640b030008170040b002054010280081300408832de0056e00ab5c03dac01ed50196a004a5803d2a01a4c0010b80585001d1a320481902600492c055be00ede0076e92937001d3c00e9d0032f928170034980021f00b0e002b6e015b100ed68076ac02a660253280e968074ac09a4e0252102a8f80947a0b94a00ca30064f8092640192900c9080a1a8010cc0085e0942901eda80f6cc03b5e01da900e9a80f4cc03a5601d2a826938074840aa3e01d1e82e5280328c0193e024990064a4032420786a00433002178070a40382a0041300b5be54ad727567016b180b1bc138d60bc670163182f17c138b60bc5704e2980adbc056dc0ab6b065b502ad9c156cc02b63015b102ad7c156bc0ab5b01dad02ad5c076ac0ab5306da9006d3c0369c04b4b025a5006d1c0368c01b4300da100a9bc094d72626a0553382a998054c60aa5f0252dc94968154ae0aa560252982693c1349c04a4b00d2381290c1348409a3f04d1f0268f4032de0196b00cb380658c032be0195b00cab80654c0329e0194b05ca500651c0328c0094300c9f8064f80327a0193b00c9c8064dc0326a01933054990064c40d2600192f00c970064ac032520192700c91812488032420086f00435a9c1a8010ce008660043180217c010bc0085b0042b80214c8c0a40084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c01026009240042e016140032d813a7c045384885f0132e0009240043e0161c005adf2356b90ab380b58c058de08c6b0463380b18c118be08c5b0462b82314c056de0bb6b05db380ad8c176be0bb5b05dab82ed4c1169e08b4b045a3822d0c054de08a6b0453380a98c114be08a5b0452b82294c0348e01a4600d228228fc0947c08a3b0451b8228cc094640296f04cb582659c052c60995f04cad82655c132a60194f00ca70065341327e0993b04c9d0264dc1726c09933004938024980124a00924004378021ac210d4008670043300218c010be0085e0042d80215c010a6108520042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c13034008170040b00204c052d80c9640b4ae00e5500724800814 18 262143 7 127 11 2047 21 2097151
def cc_40_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc101ae244aed3a8ae194dbe1bef7ad85e8067a001e30a6afbd766b539414d81536014d804d6c131884c40530024729cf1d633f10ca8a2e29098411d71463a40f73029a8007400003 0x34f95f27009cbe0225e0192e808970016bf02f5eabcaec02d72026b70135b4118da08c650362e827164118aa09c5101db5012da4076cc04b6101dab00ed54034ba01a5900d2a8069440349c01a4d00d2282e9081547401a36014bf03e5e8232ec0297206cb700e5a8072cc0d962054af02e574152b80b95a044ac822560172ac0f95509caa01a5480d2a20695000ca30065140927c0693a0549b0124c80325c0b92d0943d0021d8010dc128620042e802164010aa008510040e8020640102a008110173f01f9e807cec02e7201eb700f5b4078dc08c6d0463600f1a4078ca03c6204e3084f180118ba03c5503dbd01edd8076dc0bb6d01daf00ed64076a404b5100d368069a4034ca01a6100d270069340348a0ba420551d0068d8052fc0797a03cbb00a5c8072dc0f96d09cb600e5a8072d20396801cb300e594072c803962044b0822580072bc0395a01cab00e5480328c019450249f01a4e81526c0493200c9702e4b40f0f400876004370021b4010d8008690043280e188010c2058600042f00e1480103a008190040a80204405ade02d6b016b380b58c058de02c6b00e3380b18c118be07c5b03e2b82314c056de02b6b015b380ad8c1f6be07b5b03dab83ed4c1169e08b4b045a3822d0c034de01a6b00d3380698c034be01a5b00d2b80694c0349e00a4b00d2380690c0347e01a3b00d1b8068cc052ce02966044b282257c1b2bc0795b01cad01e55c072ac08953044a902251c1128c089450449f8124f8112760693a0449b81a4d8112660493200c978064b81125a0086f0043580a1a8010ce008660043180217c010bc0085b0042b80214c190a40084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c01032008170040a80204c0102202d6f046b700b5b40f8de03c6d066358331a40f8ce03c6506631837184058be02c5b0162b80b14c036de01b6d00db5806da4036ce01b65015b180ad84056be02b5d00dad80ad5c116aa02b53045a781ed2c0f68e11b430653782a9b4194d604a690653382a994194c604a610152f80a96c054ae02a5308d2781e92c0f48e0fa4307d1f8228ec1146e0fa3300cb78065b4032d60196900cb3806594032c60196100caf80656c032b20195700ca98065440329e0194b00ca380650c0327e0093b00c9b8064cc0325e0192b00c9380648c010de0086d004358021a4010ce0086500431802184010be0085b0142d00215c010ac00853004278021380109600847004218321080107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c05ade07d6b01eb380b58c058de02c6e06e358331a81b8ce0cc660163180b188118be08c5e0462e80adbc236d608b67015b1822d7c116ba03b5b01dab822d54036a601b4f00da680ed2c0769201b4700da2806d0c0368202a6f07d3584699c054c60da5f01d2d80e95c1b4a60da4f0552683692c094920da470552283690c094820fa3f0451d8228dc1f4660196f00cb580659c032c60195f00cad806564032ae0195300ca880653c0329a0194b00ca480651c0328a0194300ca08064fc012760193700c998064bc032560192700c918021bc010d61186a00433802198010c60085f0042f00216c010ae0085306c2900213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c01036008170040980b5bc0fad603d67016b180b1bc118d608c670163180717c078b603c570462980adbc1f6d60fb67015b1836d7c076b603b5706da9822d3c1169608b47045a18069bc034d601a6700d3180697c034b601a5700d2980693c0149601a4700d218068fc0347601a3700d1980a5bc052dc0896b044b502259c192cc02963014b102257c1b2bc0895d044a38225181128a0893f0249f0224ec0d274089370349b0224cc092640192f00c970224b4010de0086b0843500219c010cc008630042f802178010b600857004298361480109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081d0040d8020640102e0081500409802044156b807b5803daa032d40010b805850055be00ede0076e80fb700553e0129c0032f9561700043e0161c005adf5756baaab380b58c058de0bc6b0463380b18c118be0bc5b0462b82f14c056de02b6e055b5832da8156ce0ab66015b180ad88156be0ab5e055ad80ed68156ae03b56055a9836d480369e01b4e00da5806d280368e01b46025a1812d08054de04a6b0553380a98c154be04a5b0552b81294c0349e04a4b0352501a91c0d48c04a430351f81a8f80d47a0196f00cb580659c032c60195f00cad80655c032a60194f004a580651c032860193f00c9e8064ec032720193700c9a8064cc032620192f00c958064a40324e0192300c908021bc010d61286a00433802198010c60085f0042f00216c010ae008530942900213c0109600847004218020fc0107a0083b0041c8020dc0106a00833004188020bc01056008270041180207c01036008170040980b5becead761567016b180b1bc278d608c670163182317c278b608c5709e2980adbc1f6d760367015b1d74d7c1f6b75c35707da983ed3c1169608b4707da18069bc034d601a6700d3180697c034b601a5700d2980693c0349c01a4d00d23806914034872024200d1f8068ee0847401a3700d1b0068cc052de0296e044b5d6c5a8272cf5a166014b180a588272bf5915e044ad80e568272ae03956044a9d605480328e0194600ca283e4fc0927c0893b0349d03e4dea826c08933024990064bc0325d2012d004378021ad500d4008670043300218c010be0085e0042d80215c010a6480520042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80207401036008190040b80205401026008110173f00b9f407cea02e72016bb00f5d405adc02d6d0462e81f1640f8aa09c5105dae812d640f6aa04b5100d3c8069c4034ba01a5900d2a8069440349b2324a00d230069140347cd6232014bf00a5e8052ec0297203cb70565b41b2d80396a01cb301e594072c80796203caf056574192b80795a03cac81e5600f2ac0795503caa01e548132a20995000ca70065340927cf513a9509b0124c80325d2312d0143d0021d8010dc078620042f002174010b8008590042a81e148010a2058500040e86a06801032058180040b0020540102800811004a200f5a405ac35124d0452502291aa048a04a3e0251900a5b8052da0296c014b500a59a722ca0c964014b100e57a682ba1195c01cad00e558072aa0395200ca70065340927cf413a9409b0124ca9e25c0892d01c9500e4980724a0392401c9100a1a8010cc0085e01c290020763e0340081902c0c0020580102a00814004088069f0114e003974910960021f00b0e11e0180040a0065b0032d80086c016b680b5a405aca02d610163680f1a4058ca02c6100db6806da4076ca01b61055368129a4154ca04a6100cb70065b4032d80196900cb2d30588032c32213a00c9b0064b9aa2440086e004368021b0010d200865a58310021840b0c00285a0042b0021380708403e7e0173e80b5f805afa02d6e01eb480b58805ac208c7d01e3c80f1d4138e20bb7d01dbc80edd4096e201a7e00d3e8069f0034f201a7501d390069c69c4e001a4d909250069180348a01a3e6911900e5fa9a2fb4a17c01cbd00e5e4072f00397601cba80e5d0072e40997104cb800a5b8052da0296c014b500a59a702ca0c964014b100e57a662ba1195c01cad00e558072aa0395401ca90065380329a0493e7909d49c4d8092640192e908968021f8010fa0087c0043c8021d4070e40087102c3800a1a8010cc0085e01c290020763a0340081902c0c0020580102a00814004088239f805cfa03d7d046bc80f5d42bae202c7e0163e80b1b8118d202c620163081f1680f8ac0bb7d025bc81add4096e202b6d05db2822d241368201a7d00d3c8069d4034e201a4d045250069180348a01a4400d1f02e8c8112fc0997d0ccbe00a5b8052d401966014b1046578072b40395604ca90065380329a0493e04c9d02e4d8092640192e044968021f4010f2008750043880a1a8010cc0085e08429002074130340081902c0c0020580102a00814004088069f2644e00297c014bc0325d0052e00296c064b20160600102802c6e06635033198058c401c5e01e2d007158038a408b59045a8802d340369201b45005a082e974174aa0aa4d0252482a914094820194d00ca4806514032820893a00c9b0064b8172441086a00433002178210a40084d004248021140108202d7e046bd51d5d805ae409d6e046b680f1a8118d203c660463080f158078aa0bb6d05db281ad74096b20bb55025a8822d241368201a5d00d2c806954034a201a4d045250069180348a01a3e05d1900a5f8132f411976014b90065b8072d40396604cb1022558132ab4615400ca70065340927c0993a05c9b0124c80325c0892d0843d0021d8010dc108620042e802164010aa008510040e82606801032058180040b00205401028008110173f01f9e807cec02e7201eb700f5b40f8f407c7601e370231b4078bc03c5901e29023144176da03b6901db2812d84176ba03b5500d368069a4034ca01a6100d268229280348c01a4500d1f02e8c8052fc0797a03cbb00a5c8072dc0996d0acb600e578072b40195601ca90065380329a0493e04c9d02e4d8092640192e0449681e1e8010ec0086e004368021b0010d20086501c310021840b0c00085e01c29002074130340081902c0c0020580102a008140040880adb4096ca04b5a03dab00a9b8054d402a6601531036978074b403a5606d290069380949401a4600d2100a8f80947402a360151902e5280328c0193e024990064b4032520192500c9080a1a8010cc0085e094290020b401052008250041080b1f8058fa04c75016390131a80f8cc02b76025ba856db8076d403b66025b1026d78096b408b56025a900ad380569a01a5d05d2d006958034aa01a4e025210068f40347201a3500d1880a5f8052f402976014b90465b8072d40396605cb1006578032ba0494e024a6812530092940494605ca2c98510092840493e0249e8124f0092740993904c9c0124d81726b43134024990124c4092600192e05c9680a1e8010ec0086e094310020f4010720083500418802074170340081902c0c0020580102a0081400408812da80f6cc04b5d01daa80a9b80f4d407a660153100e978074b403a5601d290069380749401a4600d210128f80947404a360251902e5280328c0193e024990064b4032520192500c9081e1a8010cc0085e01c290020b4250540082902c140020980104a00824004108131e80f8ec03c6e0263680f194078c402b7e01dbd01edd8056e403b6601db2826d78076b408b5601da9012d380769a01a5d05d2d006958034aa01a4e025210068f40347201a3500d1880a5f80f2f407976014b900e5b8072d40396601cb1006578032ba0494e024a6812530092940494605ca2c94510092840393e01c9e80e4f0072740993904c9c00e4d81726b4113401c9900e4c4072600192e05c9681e1e8010ec0086e01c310020f4070740083902c1c0020d80106a0083400418802074170340081902c0c0020580102a00814004088325901124800814 18 262143 7 127 11 2047 21 2097151
def cc_40_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x83029ec406cfc5b08663b11547554e055105542054c88530054c0052e05468a48b211f864780d1d8146a19158a3cf10b97520fac5fc817e005f0117c005b081229423ca003180001 0x34b97f250b90ae02a5600d2a804950ba09e02a4d0010b80585008ebd0475d81badc0dd620163f0471e8238ec02c7200e370071a8078cc01c6206e2f0371742769a04b49bf1a2812d04034fc02a7200d3680e9a8034cc01a6500d2c8069440349a01a4900d22806904052fc0d97a08cbb00a5c8032dc0196d06cad0365641b2b01395604ca9036544132a01394606ca2822512e227c0b93a05c9b0364c80325c0392d08c3d0021d8010dc0d862004268021240108a008410040e8020640102a00811016b781f5ac07ace02d63016378271ac138d409c6708e3300b18c138be0dc5e00e2d80f15c138a609c52015b780adb8136d609b6a04db3832d98056c602b6200daf806d78036b601b5a01dab80ed58036a601b5204da7826d381369a02a6f05d3582e99c054c60ba5f01d2d80e95c174a609a4f04d2582691c1348609a3f04d1e8268ec0947209a370551a8268cc094620196f00cb580659c032c60195f00cad80655c012a60194f00ca58065240328e0194300ca08064fc0327a0193b00c9c8064dc0326a0193300c988064bc032560192700c918021bc010d6ab06a00433802198010c60085f0042f00216c010ae008532582900213c0109600847004218020fc0107a0083b0041c8020dc0106a00833004188020bc01056008270041180207c010360081700409826530092900f944054a003e4f01526802d7e08ebd0475d805ae401d6e01eb500759803ac411c7a08e3b0371b81b8c40dc5e06e2edecd74096b206b55025a88069f8054e401a6d01d35006998034ca01a5d00d2c806954034a201a4900d2080a5f81b2f411976014b90065b8032da1395e06cae8265702729c0894a06ca48225201b2840d94106ca003e4f81b2756b13606c990064b80725a1187a0043b0021b81b0c40085e0042e802170010b2008550b4290021440b0a00081d0040c8020540102202d6f03eb580f59c05ac602c6f016370231ac198d408c670463300b18c058c401c5f00e2f00f16c078b401c5700e2b00714c038a402b6f045b5846da8116ce08b66015b1822d7c116bc03b5b00dab822d4c1b6a408b4f045a7022d34054de0fa6b07d3380a98c1b4be03a5b01d2b83694c1149e06a4d045258129241148e06a45045218129041147e08a3b0451b8228cc032de0196b00cb380658c032be0195b00cab80254c0329e0194d00ca58065240328e0194500ca18065040327e0193b00c9c8064dc032660193100c978064ac0324e01923004378021ac210d4008670043300218c010be0085e0042d80215c010a610852004278021380109a0084c004258021240108e008450042182210801082058400041f8020ec0106e00833004178020ac0104e008230040f80206c0102e008130551a5e09400d2b00d9500549a0161400724801a5cbb1285c8570112b00695404ca85cc530112880584000ca6012d22e868809a5cb992a0269300949172244025200160a00104804c7a08e3b0371b8098c404c5abba2b00adf8096f411b76015b9006db8036d403b6600db104ed78096b575356025a9012d380969a01a7e015390069b4074d401a6600d328069240348201a3d00d1c8068d4034620297e06cbd0465d8052e40196e00cb6dc45781b2b40f95606ca90125281b2920d948024a301250809282049400249b0364d4152680192e01c968461e8010ec0086e06c31002124010820083d0241d0020e40b070008360041a8020d0010620081d0040c802054010220b95c044aa0124f0132700b9340449801253017270049300251e036d42da4a00695806ca80124f00b0a009b5c025ac01ad50276a008b4809da002a970094a00085c02c2800b1f8238f411c76016390071b8078d401c6600e3104f17ade8b406c5609e29046de8236ec0db6e06db15b8d6ad86ac0db4e06da68069f8054e401a6d01d35006998034ca01a4d00d248069140348201a3900d1880a5f81b2f411976014b90065b8032da0b95e06cad5ac558172a40494e024a68125300927c0a93a06c9c82a4e0092640d93106c980064b80725a1187a0043b0021b81b0c40084d0042480211401082008390041880207401032008150040880b5bc0fad603d67016b180b1bc178d60bc670163182f17c078b603c5705e2980adbc056dc0ab6b065b502ad9c156cc02b63015b1006d7c036bc03b5b01dad006d5c036ac01b5300da902ad3c1369c0ab4b035a502ad1c0d68c0ab4304da100a9bc094d611a6a0553382a998054c60aa5f0552f00e96c034ae04a5306d2902a93c094960ba4a0552382a918094860aa3f0551f02a8f4032de0196b00cb380658c032be0195b00cab80254c0329e0194b00ca380650c0327e0193d00c9d8064e40326e0193500c998064c40325e0192b00c9480649c0324601921004378021ad540d4008670043300218c010be0085e0042d80215c010a64a0520042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0105200827004118020840103e0081b0040b80204c05ade07d6b01eb380b58c058de11c6b08e3380b18c1b8be03c5b01e2b83714c056de11b6b08db380ad8c1b6be03b5b01dab836d4f3c69f9c34bcb1a3e48d0c034de01a6e00d3580699c034c602a6200d2f806974034b603a5a00d2b806958034aa01a4f00d2580691c0348601a3f00d1d8068dc034660296f014b70365af122d411967c00b300a58c052c40195f00caf006576fa29f7c14e06ca5d6052af428f7914606ca1cac50ae027e0493e06c9dc004ead426f6913606c998124c80325e0192e01c968021bc010d6a906a00433802198010c60085f0042f00216c010ae008532482900213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b0040c80205c0102a008130040880b9f805cfa03e750173900b5d807aea02d6e016b68231740f8b207c5504e2882ed74096b207b55025a88069e4034e201a5d00d2c806954034a201a4e00d26806916464850623a00d1b00a5f8052f402976014b901e5b8072d40396603cb101e578272ba0c95c03cad01e5640f2b00795603caa81e5500f2a408951044a80065180328a0493e0349d55c4d8092640192e9189680a1e8010ec0086e03c31002178010ba0085c0042c8021540f0a40085102c28002074010320081500408802930052d80c96406cae00a550092796413402c0c00205007ad202d610153700a9a8054cc02a6201d2f00e968074ac03a5200d230069140947c06a3aab11b0128c81329d6614db28a2826508152740a93601c968264aac62520392601c9280e490072420286a00433002178070a40082d004148020940104203e7e0173e80b5f805afa02d6e01eb480b58805ac208c7d01e3c80f1d4138e20bb7d01dbc80edd4096e201a7e00d3e8069f0034f201a7501d390069c6c44e001a4e00d26806916424850523a00d1b00e5f8272fa1397c01cbd00e5e4072f00397601cba80e5d0072e408971044b800a5b8052d402966014b100e578072b40395601ca90065180328a0493e0349d5544d8092640192e908968021f8010fa0087c0043c8021d4070e40087102c3800a1a8010cc0085e01c290020740103200815004088139f805cfa03d7d05ebc80f5d42bae208c7d04e3c81b1d4138e202c6d0463280adf8056fa02b6e025b480ad88056c207b5a03dab0069f4034f201a7500d388069380349a01a4505d2102a8e80346c0b97e07cbe84e5f00d2f406979034bc02a5d8172ea0a97405cb90225c4112e00296e014b500a598052c41195e01cad00e5581f2a40194600ca28124f80d2740a936024990064b81725a0087d0043c8021d4010e20286a00433002178250a40081d0040c8020540102209924 18 262143 7 127 11 2047 21 2097151
def cc_40_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2582067b8d3d019e804a2a64d09152377273728db20ec32c4caa25c11280c92834900a342919028b03428614b949c124b85258092a048c12450222408f43c02f00002 0x58fc11c7a08e3b00b1c81b8dc03c6a01e33037188098bc04c5d09dad012d640d6ac04b51035a301ad14034fc02a7200d3680e9a8034cc01a6500d268069240348a01a4100d1c8068c4052fd9117ac40bb00a5c8032dc0196d04caf022568112ac0995204ca704e534132980f94a06ca48365201f28d9f14507ca20265081b282099400249f02a4e81526c0493200c9700e4b55e0f400876004371401880109a00849004228021040103a008190040a8020440927813c5e0262e813154098a402b7e025bd046dd8056e40db6e01db500ed98096c406b56025aa812d380969a01a7e015390069b4074d401a6600d328068f40347201a3500d1880a5fb202f587176014b90065b8032da0995e044ad022558132a40494e024a68125300929404946b70a282e510092840493e0249e8124f0092740d93905c9c0124db3a26a0b934024990124c4092600192e01c9685e1e8010ec0086e0bc310020f40107200835004188020740103200815004088029500d69c06b420153763c9ab0a4cc02a6200d2f0069741349c08a4a045230269080947d7823d0251e02a8e81546d6d2350551a0128c8052dc02962cd8ae80e568072ad9a1550349680e4a807252039260349280e4900d242ae06a004330021789e0a40082d004148020940104201a5c01d2801a5500725802c6e06635033198058c401c5e00e2d00f158038a404b4d04da4812d141368209a4d02524826914094820196e014b100e568032ac0194e00ca6806530032920194501ca10065055a0d4008660042f1381480109a008490042280210405afc11d7a036bb00b5c80dadc03d6a01eb3037588098bc04c5d035af04ed740d69c04b49035a1012d04034fc02a7200d3680e9a8034cc01a6500d2f006974034b801a5900d2a81a948034a399250014bf6345eb082ec0297200cb70065b40d2bd9815dcb8ae01a5680d2b206958034ab01a5540d2a80695206ca88365401329c0894a044a30265080927d7713d0249e02a4e81526d6c1350549a0124c80325c0392d5603d0021d8010dc4c0620042f002174010b8008590042a81a148010a2058500040e8020640102a008110153700a988274ba03a5a01d2b04e954052dd8c16ac10b300a588032bc0195d04ca70225281128c099420249f0124e80926c0493201c9700e4b4092540492601c9280e490092441786a004330021782f0a40081d0040c8020540102201b6c00db200e8e0034680196c0249e00e4b00969406b46015370329a8194cc02a6200d2f006974074b401a5600d2a806950034a409a4e045250229181348404a3e0251d0128d8094640196e014b1006574072b40195600caa8064e4032620192d01c950064a40324c0192500c920064842f0d4008660042f05e1480105a0082900412802084098ba04c5a0362b013154056fc04b7d015be012de8236ec04b7508dba00adc81b6dc04b6d06db600eda8076cc04b6501db2012d88276bc04b5d025a7012d34034fc02a7200d3680e9a8034cc01a6500d248069040347a04a3a00d1ce548e00346c01a3500d1a0068c4052fd8a17ac08bb00a5c8032dc0196d04caf022568112ac09952024a70125280928c049420249f0124f4092780493a06c9c8364e00926d94135c989a0124c8092620493000c9700e4b42f0f4008760043705e1880107a0483a0041c8160e00106c008350041a0020c40103a008190040a802044132980c94807ca2026500092980a9440249e02e4e017268049300251e02a8d00d2480194c00d2e63c9431c2b806958034aa032540092780a9340042e0161400924802a6c01d2a006490056f80cb7406db600ed931847001a340249e0324e3162680493002c1c0020d005ade01d6b016b380b58c058de02c6b0163380b18c0f8be03c5b01e2b81f14c056de02b6b015b380ad8c0f6be03b5b01dab81ed4f2269f9034bc69a3e28d0c034de01a6e00d3580699c034c602a6200d2f80696c074b401a5700d2b00294c0349e01a4b00d2380690c0347e01a3b00d1b8068cc052ce02966064b281e57c0f2bc0c95d064a7826538192960894a064a382251819286099420649f8124f8192760a93a0649b82a4d8192660493200c978064b80f25a0086f0043580a1a8010ce008660043180217c010bc0085b0042b80214c0f0a40084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040e80206c01032008170040a80204c010220fb7c04dbc032dd0136e002b6c065b202a9f0094e00297005d3e0129e0174e804a70014b800a4c00f2c006c7c0663c01b1d30c8e00297000ca66145000109805840016b000a5400f2c00ab7c025b860c9f0094f00ca740253800a9b0194c80da5c01d2a00a5c3042500192402c1400209005ade0cd6e016b680b1bc058da01c6b00e3480719c038ca01c6300e3080b17c058b607c5900e2b80b14c058a20cb6f045b6832dac136d20cb67045b2832d8c136c202b5f015ae80ad6c056ae0cb55015a981ed3c0769603b4703da18329bc154da0ca6b0253483299c154ca0ca630253080a97c054b602a570152981e93c0749603a4703d21e208ff0e47784237c09198065bc032dc0196d00cb58065a4032ce0196500cb180a588032c20296000caf806578032b60195900cab80654c052a40195100ca780652c072940194700ca300250c0327e0193b00c9b8064cc0325e0192b00c9380648c010de0086d004358021a4010ce0086500431802184010be0085b0142d00215c010ac008530042780213801096008470042181e1080107e0083b0041b8020cc0105e0082b0041380208c0103e0081b0040b80204c1546803924 17 131071 7 127 11 2047 21 2097151
def cc_40_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9b33210bc82070e25b8d5adf87b7416dc81b7006d68bb560ad501b363e92f696dbe21f37a9bdb3ed63f216cc65b2016b8255ca5304e47c890ba737f60a86f1c3bc396f007bc0003 0x1c26790173880b5f805af402d76016b901b5b807ad403d6608eb1013178098ba06b5e09dae81ad380969206b42025a08069f8034fa01a750153901e9a8034cc01a5e00d2e806970034b201a55035290069477e4a00197600cbaed45b8072d403966c68b101a578332ba1995c034ad01a5640d2b006956034aa81a5500d2a40c951064a8026538112940894604ca10124f8152740a936024990064b80525a0287a0043b0021b8a80c40085e0042e802170010b200855034290021440b0a00081d0040c802054010220db7c01dba032db00f6c9bc23800d1a006590192701993402c1c0020d0032a9bc569016b080a9b8054da13a650153100e968074ac0196600cb2ecc578072b403956c60a9026538112940894604ca10124f809274049360249900a4b80525a0492a0149300a494052480292201435002198010bc178520040e8020640102a00811deb3c80b9c4098ba04c5a0362b013154056fc02b7d015be00ade8056ec04b75065ba00adc8236dc04b6d08db600eda8076cc04b6503db2012d88276bc04b5d025a7012d34034fc01a7d00d3a80a9c80f4d401a6600d248069040347a04a3a00d1ceec8e00346c01a3500d1a0068c4032ec01975d90b700e5a8072cd8a16204caf022568112ac09952024a70125280928c049420249f0124f4092780493a0649c8324e00926c199350cc9a0124c8092620493000c9700a4b4050f4008760043705e1880107a0483a0041c8160e00106c008350041a0020c40103a008190040a8020441b6b809b5807daa026d40094b00aa54014ac02e970094b00ba540252800a5600f2600294801e340371800d8b9b74580362a037140052b00194cdb0a00021300b08003c5403cac00a520096b00ab540153e0329d01b4d803a6406d2e012963684a804a50014ac6cc4a003248058280041200b5bc05ad602d6a016b380b59803ac602c6f016370071ac038d401c6700e3300718c038c407c5f03e2f033174056de02b6b015b380ad8c0f6be03b5b01dab81ed4c1b69e08b4d06da5826d241b68e08b4506da1826d04054de02a6b0153380a98c0f4be03a5b01d2b81e94c1b49e0aa4d06d258129241b48e0aa4506d218129077247fb823bda91bec88cc032de0196e004b580659c032c60296200caf80656c072b40195900cab806558032a60195100ca7806534032960294a00ca480a5200328e0194600ca280650c032820193f00c9d8064dc032660192f00c9580649c032460086f0043580a1a8010ce008660043180217c010bc0085b0042b80214c0f0a40084f0042680212c01092008470042280210c010820083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102602d6f016b580b59c05ac602c6f0163580b1a8058ce02c6600e3182717c0f8b607c5704e2980adbc056dc01b6b00db5006d9c036cc01b6300db1026d7c1b6bc07b5b01dad01ed5c076ac09b5304da9026d3c1369c09b4d0153780a9ac054ce02a6305d2f81e96c0f4ae0ba5304d2782692c1348e09a4304d1f8268f41347604a3904d1b82a8d41346604a3100cb78025ac032ce0196300caf80656c032ae0195300ca780652c032920194700ca18065040327e0193d00c9d8064e40326e0193500c998064c40325e0192b00c9380648c010de0086b0143500219c010cc008630042f802178010b6008570042994c1480109e0084b0042380210c0107e0083d0041d8020e40106e00835004198020c40105e0082b0041380208c0103e0081b0040b80204c05ade02d6b016b380b58c038de01c6e00e358071a8038ce01c660163180b188118be08c5e03e2d80f1680f8ae03c5604629837148036de02b6b015b500ad9c056cc02b63045af81ed6c0f6ae08b53045a7822d381169a02a6f0153580a99c054c60fa5f03d2d81e95c1f4a608a4f0352682292c0949208a470352282290c0948208a3f0451d8228dc114660196f004b580659c032c60195f00cad80655c032a60194f00ca680652c032920194700ca280650c032820193f00c9d8064e40326e0193300c988064bc032560192700c918021bc010d60286a00433802198010c60085f0042f00216c010ae008530842900213c0109c0084d0042600212c01092008470042280210c110840084102c200020fc0107600837004198020bc01056008270041180207c01036008170040980b5bc05ad602d67016b180b1bc058d602c670163182f17c0f8b607c5705e29806dbc036dc01b6b00db5006d9c036cc02b63015b102ad7c156bc07b5b01dad01ed5c076ac0ab5306da902ad3c1369c0ab4b035a502ad1c0d68c0ab4304da10069bc054d602a6a0153380a998054c60aa5f0252d81e95c094a60aa4f0252582a91c094860aa3f0551f02a8f4032de0096b00cb380658c032be0195b00cab80654c0329e0194b00ca380650c0327e0193d00c9d8064e40326e0193500c998064c40325e0192b00c9480649c0324601921004378021ac050d4008670043300218c010be0085e0042d80215c010a6520520042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80206c0102e00813016b780b5af8ead202d67016b180b584058de02c6b0163380b18c238be07c5b03e2b84714c056de02b6b015b380ad8c236be07b5b03dab846d4f8a69fc334bdf1a3ee8d0c034de01a6e00d3680699c034ca01a630153100697c034b607a5a00d2b806958034a601a4f00d2580691c0348601a3f00d1d8068dc034660196700cb3006594232bfb115e03cad80e5680f2ae03956064a9e245483329fb014e064a5d6c5283328faf146064a1ce85083327e0493e0649dc0c4e83326fae136064998124c80325e0192e014968021bc010d60286a00433802198010c60085f0042f00216c010ae008532882900213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b0040c80205c0102a008130040880b1f80f8f407c760163900f1b8078d403c6601e31013178098ba13b5a025ac81ad58096a206b46035a281e9e8034ec01a6e00d36806994074c401a4d00d248069140348201a3900d1880a5f8072f407976014b9006598032ca0995e01cad022558072a40994e01ca6826530072940394901ca403e5180728a0f94401ca100e504072800493e01c9d02a4d8072640192e01c9681e1e8010ec0086e01c31002134010920084500420802074070340081902c0c0020580102a008140040884f178098ba04c550262900adf8096f407b76015b900edb8076d403b6601db101ad58096aa04b4e025a681e9e8034ec01a6e00d36806994074c401a3d00d1c8068d4034620297e01cbd01e5d8052e40196600cb2826578072b40895601ca9012538072940494601ca10124f80727a0493c01c9d00e4e4072700493601c9a82e4d0072640393101c980064b80725a0787a0043b0021b8070c40083d0041c8020d4010620081d01c0d0020640b030008160040a802050010220493c04c9a01ad380d68402a6e01d3501e998054c401a5600d2a8269380749408a4601d210128f8074740aa3601d1901e5a80f2cc0395ed50ae80e554072a40392d01c956a44a40724c069250349200e4840f0d4008660042f00e1480105a0382a004148160a00104c008250041200208405afc07d7a036bb00b5c807adc03d6a01eb300f588098bc04c5d035af04ed740d69c04b49035a1012d040f4f401a7600d370069b4034ca03a6200d2f006974034b801a5900d2a81a948034a3a8250014bf00e5e80f2ec0297200cb30065940d2bc0395d0acae00e568072b203958034ab00e5540d2a80395201ca880e5401329c0394a044a300e5080927c0393a0549b00e4c80325c0392d03c3d0021d8010dc038620042f002174010b8008590042a81a148010a2058500040e80e06801032058180040b002054010280081106535006998034bc01a5d00d2a80e948232dc0396a064b300e588032ac0195504ca700e5281128c039420249f00e4e80926c0393200c9700e4b4230d4008660042f00e1480103a0381a0040c8160600102c008150040a0020440f4d407a6601d2f04e974074aa03a52014b700e5a80f2cc0296200cab0065541329c0394a044a300e5080927c0393a0249b00e4c82725c0392d01c950124980724a0492401c9101e1a8010cc0085e01c29002074070340081902c0c0020580102a0081400408813174098b406c560262a80adf8096fa02b7c025bd01edd8096eba6374015b900edb8096da15b6c01db500ed98076ca03b6401db104ed78096ba04b4e025a681e9e8034ec01a6e00d36806994074c401a4900d208068f40947401a39d291c0068d80346a01a3400d1880a5f8072f407976014b9006598032ca0995e01cad022558072a40494e01ca5012518072840493e01c9e8124f0072740393901c9c0124d80726a1593401c9900e4c4072600192e01c9681e1e8010ec0086e01c310020f4090740083902c1c0020d80106a0083400418802074070340081902c0c0020580102a008140040880b5bc07ad603d67016b180b1bc0f8d607c670163180f17c078b603c5a01e2b80f158038a602b6f015b701edac0f6d407b6703db300ad8c056c403b5f01daf006d6c036b401b5700dab006d4c036a403b4f01da700ed34054de07a6b03d3380a98c074be03a5b01d2b80e94c1349e09a4b04d2382690c1347e09a3d04d1d8128e41346e0aa3504d198128c4032de0196b00cb380658c032be0095b00cab80654c0329e0194b00ca480651c032860194100c9f8064f4032760193900c9b8064d4032660193100c978064ac0324e01923004378021ac0f0d4008670043300218c010be0085e0042d80215c010a6038520042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80206c0102e00813016b780f5ac07ace02d630163780b1b80f8d607c6a03e3381f198058c602c6200e2f807178038b601c5a00e2b807158078a603c52015b781edac0f6ce02b6300daf80ed6c076b403b5701dab00ed4c0769e03b4e01da680a9bc0f4d607a670153180e97c074b603a5701d2982293c0d49a08a4b0252482291c0d48a08a43025208228fc1147608a37045198065bc032d60196700cb180657c012b60195700ca980653c0329a0194b00ca480651c0328a0194300ca08064fc032760193900c9b8064cc032620192f00c9580649c032460086f0043581e1a8010ce008660043180217c010bc0085b0042b80214c070a40084f0042680212c01092008470042280210c010820083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102602d6f01eb580f59c05ac602c6f03e3581f19c058c603c5f01e2d80f15c078a602b6f015b701edac0f6d407b6703db300ad8c056c401b5f00daf006d6c036b401b5700dab00ed4c076a40ab4f04da702ad2c0d6940ab47035a302ad0c1368402a6f0253581e99c054c601a5f01d2d80e968074ae03a5601d2982a93c094960aa470252180e8fc0747c03a3d00cb78065ac032ce0196300caf80256c032ae0195300ca780652c0328e0194300c9f8064f4032760193900c9b8064d4032660193100c978064ac032520192700c91806484010de0086b03c3500219c010cc008630042f802178010b6008570042980e1480109e0084b0042380210c0107e0083d0041d8020e40106e00835004198020c40105e0082b0041380208c0103e0081b0040b80204c05ade03d6b01eb380b58c058de07c6b03e3380b18c078be03c5b01e2b80f14c056de07b6b03db380ad8c076be03b5b01dab80ed4f5869fab34bd39a3e90d0c034de01a6b03d3500699c034cc01a6300d2f806978034ba01a5700d2a80694c074a401a4f00d2580691c0348601a3f00d1d8068dc034660296f014b700e5ac072d40396703cb300a58c052c40195700cab0065540729fa314e01ca580e5280728fa214601ca180e5080727e0493e01c9d80e4e80726fa113601c9980e4c80325e0192e01c968021bc010d60786a00433802198010c60085f0042f00216c010ae0085301c2900213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103a0081b01c0d0020640b030008170040b0020540102800813004088265300109805840 18 262143 7 127 11 2047 21 2097151
def cc_40_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8207341b9a01c80ac975e2e3b15058a80c2c5519fe6a4535009903480923f031f0187903f889fc00fd81774f33b0122f65ee52f008ed18750218c40a838500827020027 0x162f80f16c078ae02c53015af81ed6c0f6ae02b5301da780ed2c0768e03b430152f81296c094ae02a5301d2780e92c0748e03a430251f8128ec0946e00a3300caf81e56c032ae0295300ca780e52c0328e0394300c9f83e4ec0326e0993300c978124ac0324e049230042f80216c0f0b4008570042b00214c0109e0084e0042580211c01086038420041f8020ec0106e00833004178020ac0104e008230040f80206c0102e00813065ae01ed600f6a809b500042e0161401f6f803b7801dba026dc0154f804a7000cbe7705c0010f805870016b7f755afb6ace02d63016378271ac118ce02c630462f82716c118ae09c53015b780adb8136d609b6a04db3832d98056c602b6204daf836d78136b603b5a04dab80ed58136a609b52005a7802d380169a02a6f0253581299c054c604a5f0252d81295c094a604a4b025250129240948e06a46005218029040946e06a360251a8065bc272d601967014b180657c272b60195709ca980653c112960194704ca18064fc0327a0993b07c9c8064dc0326a0993304c988064bc092560a92900c9381248c092420086f0043584a1a8010ce008660043180217c010bc0085b0042b80214c250a40084f0042580211c010860083f0041e8020ec01072008370041a8020cc010620082f0041580209c010460081f0040d80205c01027bc278015380069700f4b001a54c61280325e0052e00c95c03cac01e550192a00085c02c2800e4900724001a7c01d3c0069d3b04e01397c01cbc00e5d3ae2e00087c02c3800b5bfb2ad7d6567016b180b1bc138d60fc670163183f17c138b60fc5704e2980adbc096d604b67015b1812d7c096b604b57025a9812d3c0969604b47005a18069bc034dc01a6bdd93500699c034cc01a630153100697c034bc01a5bd292d00695c034ac01a53ca92900693c0349c01a4b07d2500691c0348c01a4304d210068fc0347c01a3b0251d0068dc0346c01a330251900a5bc052dc1396b064b504e59c192cc02963014b104e57c1b2bc1395b01cad04e55c072ac1395306ca900653c0329c0194b00ca500651c0328c0994304ca10064fc0327c0193b00c9d0064dc0326c04933024990064bc0325c0492d004378021ac2f0d4008670043300218c010be0085e0042d80215c010a6178520042780212c0108e008430041f8020ec0106e00833004178020b401056008290041380209401046008210040f80207401036008190040b8020540102600811016b700b5b407aca02d620163300f194058bc02c5d045a681ed240f68a09b41025268129240948a04a41e80b480a5842729a0794903ca2f30504050d4008660042f01e1480109c0084d004260021240108a0784200420816100078b202c510142d0021580109c0384201eb700b5b4058dc02c6d0162f00f164058a402c51045b680eda4076ca09b610253680e9a4074ca04a6101cb704e5b4272d80396901cb280e58ba62c3d2160004370021b4010d8008690043280e188010c2058600142d0021580109c0384201caa00a523a0ad202d610153700a9b4274ca02a6203d2d01e958052cc13965e78af00e568072adcc15204ca70225281128c099420249f0124e80926c049320149700a4b4050d4008660042f05e1480103a008190040a8020440f4d407a6601d2f04e974074aa03a52014b700e5a80f2cc0296201cab00e5541329c0394a044a300e5080927c0393a0249b00e4c82725c0392d03c35002198010bc038520040e80e06801032058180040b0020540102800811014b000a9b8054c413a5d01d2d00e958274aa0296ee60b572c598052c41395e09cae826538112940894604ca10124f809274049360249900e4b80725a1786a004330021782f0a40081d0040c8020540102202c5fea22df4515c058a602b5f04dad83ed5c056a60fb4f04da583ed1c1368602a5f0252d81295c054a604a4f0252581291c0948604a3f0251d8128dc014660295fe70ad84e55c052a61394fe68a584e51f942860993f07c9d8064dc132660492f0249580649c092460085f0042dac8168010ae008560042980213c0109c0084b0042380210cb40840083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102602d6ffcab5f9d59c05ac602c6f04e3583f19c058c60fc5f04e2d83f15c138a602b6f025b5812d9c056c604b5f025ad812d5c096a604b4f025a6812d2c0969404b47035a3012d14054de02a6e0253680a9b0094d604a6a02533f94998094cbe22640153180a988094bfe125e0252ef7c970094b603a5a0252b80e958094abde254025298129480949fda24e025268128fc0947c04a3d00cb7ee85ac032ce0296300cafe9056c032af9215300ca783e52c0328e0994300c9f8124ee0e27201937024998124c40325e0192d024958124abaa253c912800c938124980324a0192402491812484010de0086b5803500219c010cc008630042f802178010b600857004299601480109e0084b0042380210c0107e0083b0041b8020cc0105e0082d004158120a80105205828004138020980104a00824004118020840103e0081b0040b80204c05ade02d6e016b681f1bc078d603c6703e3181f17c0f8b607c5703e2981edbc076d603b6703db181ed7c0f6b607b5703da9f18d3f88697c2347de9a18069bc034d603a6a00d33806998034c601a5f00d2e80696c0f4b401a5700d2b006954034a601a4f00d2580691c0348601a3f00d1d8068dc034660796f064b680e5ac072d40396701cb301e594032c60195f00cae80e56c072b40195700cab006554032a801953064a783252c1928e0c9430649f8324ec1926e0c93300c978064b80525a0086f004370021ac010ce0086303c3100217c010bc0085b0042b80214c0f0a40084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040d80205c0102601964e333c80b9c4058fc02c7a0163b00b1c8238dc03c6a01e33047188098bc04c5d09dad012d640d6ac04b51035a301ad14034fc01a7d00d3a80a9c80f4d401a6600d268069240348a01a4100d1c8068c4032ec01975dc8b700e5a8072cd9116204caf022568112ac0995204ca704e534132980f94a064a48325201f28c1994507ca202650819282099400249f02a4e81526c0493200c9700a4b4050f4008760043715c1880109a00849004228021040103a008190040a802044032c9c46790173884f178098ba04c550262900adf8056f402b76015b9046db8076d403b66025b101ad58096aa04b4e025a68069f8034fa01a750153901e9a8034cc01a3d00d1c8068d4034620197600cbaee05b8072d403966c80b1026578112b40895604ca90125380929404946024a10124f80927a0493c0249d0324e417270049360cc9a82e4d00926404931024980064b80525a0287a0043b0021b82f0c40083d0041c8020d4010620081d0040c8020540102201a5ce0928006590332b80c9500042e016140034a803964005367055a405ac206b4e035a1006998034cbb625e01d2d00e95b1e4a409a4e045250229181348404a3e0551d02a8d8094640296e014b6f00594052c40395a01cab01a4b405254029290149300a494052480292101435002198010bc56052004168020a40104a00821 17 131071 7 127 11 2047 21 2097151
def cc_40_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fc031f4062c924174274ce2d3961a601347056840ad08019e0333c0066e0ac24b98202af2125e400bc00978002ed035da00b8c295998251624505268e14bf921423d204801f614201e80040 0x99340124f006b4e01ad0802a6e00a989ff25d00e96803a5680c9540296e8085aa0116600a58a0015e7fc5740994e012528049460265080493e7f84f40493c0264e80a9367f44d40a9340124c80392e00e4b4b806a0021980085e1801480081d0020640081500204402c5f87116e1545700b14c02b5f02ed6c08b5700ad4c08b4f02ed2c08b4702ed0c02a5f01296c0aa5700a94c0aa4f01292c0aa4701290c06a3f01a8f804a3b0028dc04a3301a8c80295f84856e0f15700a54e0914f81c52e051477f050c0193f0124ec0893702e4cc0192f02a4ac0a92701248c0085f00216cb705a00215c0085600214c0084f0021380084b00211c0084317c1080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f9115ae3356700b58c02c6f00b1b806c6b8c51a806c6701b19802c6300b18806c5f01b17806c5b00f16806c5700f15806c538c114802b6f02edac08b6700ad8c08b5f02ed6c08b5702ed4c04b4f012d3804b4d00a9bc04a6b02a99c02a6302a97c04a5b02a95c04a5301a93c06a4e76893406a3f01a8f804a3b0128e404a3301a8c804a310065bdbe16b00659c0296300657da715b00655d9615300653c0694e0065340194c01a52c0694900651c0194501a50c06942874505fb1400064fc0893b0064dc0b9330064bc0a92b00649c049230021bc0086b2d41a8008670021980086300217c0085e00216c0085700214c5d05200213c0084e0021340084c00212c0084900211c0084500210c06842002104058400020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b9f802e7d00f9d402e7200b5d803d7500b5b802d6d02317407c5901f15409c51012d7404b59012d5404b51012d3404b4a01ad1804b4500a9f802a7d00a9f002a7a00a9d804a750329d002a7201e9b804a6d0369b003a6a00e99804a6500e99004a6201e97804a5d03297004a5a01296404a5801e95804a5501e95004a5201294404a5077493804a4d0128f804a3d6f45e402971006574079590065558a15142c4e4049310064b40492a7644a5d4128012498019250064900492100a1e8008760021b8078620021780085d0021700085900215407852002144058500020b40482a0020a405828002098008250020900082100b1b1f51603f55b002c6000ad800086c05e1800296c012570fd12c016060008147d55b002d6000b1800196c0021b1f306000b58002c6005e5b1f31600021b1f856e00b5b402d6900b59402d6200b58402d6000b1b802c6d00f1a402c6500b18802c6100b18002c5e00f16402c5200b14403b6d00eda403b65026d8403a6d00e9a403a65012985f716e0065b40196c7d85a4019657d0589d71617485800086e0021b40086c0021a4008657c8188008610161800285a0021580084e00e10804a304284e0049300064900392000adf00cb74046db003b6442492004a400068f1d82380068d004a3002a520049400124f1d71387c04d0049300160e0008347a88d1ee1340128c1ea1380124c003c5900b14404a3a01a8d9ea1290124840285a0021580084e00e10803d6900b58404b4d012d2806b46012d1402a6e00a9b402a6c00a9a802a660129940ca6400a98803a5e01297411a5c00e96803a5600e95403a5400e949dc24e01293404a3e0128f5ed1390124c40492d0124a9ec1297484a0049267ac495e91240124840286a0021980085e00e1480082d0120a8008290160a0008260020940082400208403e7e00b9f402d7e00b5f402d6e00f5a402d6200b58403c7e0231f40fc7c00f1e403c7500f1c809c710271c003b7e012df40bb7c00ede403b7500edc804b71012dc004b4d012d2806b46012d1403a7e0129f5f127c00e9e803a7900e9e003a7600e9d403a7400e9c804a710129c002a6e00a9b402a6c00a9a802a660129940ca6400a98803a5e01297411a5c00e96803a5600e95403a5400e949db24e01293404a3e0128f40397e0065f40197c00e5e40197500e5c9ef1717a05c1081390124c40192d0124a9d61297444a004926006494019240124840087e0021f40087c0021e40087500e1c8008710161c00286a0021980085e00e1480082d0120a8008290160a000826002094008240020840cd6900b58401a6d00a9a801a6600699401a5e0469480196e0065b40296a00659801965006590019620365780395a00e5580d9520265380294a00a518029420124f80293a00a4d8029320064b80c92d00a1a8008660021780c8520020740c81a00206405818002058008150020500081100b5bc04d6e00b5b407c6f00f1b40cc6b0331a407c6700f1940cc6303718402c5f00b17402c5b03316402c5703315402c5300b14402b6f00adb409b6b026da402b6700ad9402b6300ad8402b5f00ad7402b5b026d6402b57032d5402b5300ad440fb4f01ed2c07b47026d0c02a6f00a9b404a6b0129a402a6700a99402a6300a98402a5f00a97402a5b01296402a5701295402a5300a94404a4f01292c04a4701290c04a3f0128ec04a370028cc0196f0065b40c96b0325a4019670065940c9637985840195f0065740295b032564019570065540295300a5440194f01e52c0194704650c0193f03e4ec019370264cc0192f0124ac0192701248c0086f0021b40086b0321a8008690161a00086700219800865002190008630021840085f0021740085b00a168008592d01600085700215800855002150008530021440084f0021380084b00211c008430321080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c0cd6904758401a6d0329a801a6600699401a5e0469480196e0065b41195e00e568039560465480994e00a528029460265080493e00a4e8029360124c80192e0324b40c86a0021980085e0321480081d0320680081901606000816002054008140020440cc5f03316c0cc5703314c02b5f026d6c0cb57026d4c0fb4f026d2c0fb47026d0c02a5f01296c04a5701294c04a4f01292c04a4701290c04a3f0128ec04a370028cc0195f03256c0195703254c0194f04652c0194704650c0193f03e4ec019370264cc0192f0124ac0192701248c008570021580085501613c1184e01612c0584701610c058420160fc0583b0160dc058330120bc0482b01209c0482301607c0181b00605c0581304717c0cc5b03315c11c5300ad7c09b5b032d5c09b5303ed3c09b4b03ed1c09b4300a97c04a5b01295c04a5301293c04a4b01291c04a430128fc04a3b0128dc00a3300657c0c95b00655de415300653da614b00651c119430064fc0f93b0064dc099330064bc0492b00649c0492300217c0085b78c168008570021580085300213c0084e00212c0084700210c5c0420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6e01f5ac0dd6a00f59c11d6600b58c02d6200b1bc02c6e0371ac0cc6a03719c0cc6600b18c02c6201317c04c5e01317402b6f026dac0fb6700ad8c0db5f036d7403b5b026d6403b5703ed5409b53026d440db4f00ed3409b4b026d2403b4700ed1409b43026d0402a6f0129ac04a6700a98c04a5f01297403a5b01296403a5701295404a5301294404a4f00e93404a4b01292403a4700e91404a4301290404a3f0128ec04a370028cc0196f0465ac0196700a58c0195f0065740395b056564019570065540d9530365440194f0065340d94b056524019470065140d9430365040193f03e4ec019370264cc0192f0124ac0192701248c0086f0021ac1186a00219c0086600218c0085f0021780085d0021700085b00216400857002154008530361480085116c1400084f0021380084d0021300084b0021240084700211400843036108008410161000083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02c5f03716c0dc5700b14c02b5f026d6c0fb5700ad4c0db4f026d2c0db47026d0c02a5f01296c04a5700a94c04a4f01292c04a4701290c04a3f0128ec04a370028cc0195f04656c0195700a54c0194f03652c0194703650c0193f03e4ec019370264cc0192f0124ac0192701248c0285f01616c0585a01615c1185600a14c0084f0021380084d0160fc0583b0160dc058330120bc0482b01209c0482301607c0181b00605c0581300b17c0dc5b04715c02c5300ad7c09b5b03ed5c02b53036d3c09b4b03ed1c09b4300a97c04a5b01295c02a5301293c04a4b01291c04a430128fc04a3b0128dc00a3300657c1195b00655c0295300653c1594b00651c0d9430064fc0f93b0064dc099330064bc0492b00649c0492300217c0085b2cc168008570021580085300213c0084e00212c0084700210de00420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c00813 19 524287 8 255 11 2047 22 4194303
def cc_40_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8034be06124d090081833fc11fe00ff00798632ca19204c801531128811420281203f811fc00fc027e003e8096c88b40236241803018a80c00050101810040802000001 0x369b2202640125300a94487c4f00392c00b5be2f56b8ad59c02d6300b1bc0bc6b02319c02c6302317c0bc5b02315c0bc5300adbc04b6b02ad9c02b6302ad7c04b5b02ad5c04b5301ad3c06b4e012d2c00b47012d0c06b420069bc01a6e0069adbf26a00699c01a6600698c02a6200697c01a5e00696da825a00695c01a5600694d9925200693c01a4e00692c08a4a00691c01a4600690c0ba420068fc01a3e0068ec0aa3a0068dc01a360068cc04a3200a5bc0296e8a45ac0c96a8a059c0c96600a58c0296289c57c0d95e89056c0395a88855c0395687854c0d95200653c0194e01252c0494a00651c0194600650c019420064fc0193e02a4ec0993a0064dc019360064cc019320064bc0192e01a4b40086f0021acba06a00219c0086600218c0085f0021780085b00215c008531941480084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b0020a400827002094008230020840081f0020740081b002064008170020540081300204402d6e00b5b403d6500b58802c6600f19402c5e00b17408b4d01ed2407b45026d040aa4d01292407a4501290406a3e01a8ca1416900a5860e15d01e5560b14d01e524079458085040286a0021980085e01e1480084e0021340084c0021240084501e108008410161000692e01a4880284a0021180083e00e0ca0d25c00a5500493c0264d003c5900b14406a3e01a8ca0d14d00a5161812d85c4940285a0021580084e00e10803d6e00b5b402c6e00b1b402c5e00f16402c5200b14408b6d00eda403b65026d840aa6d00e9a403a6501298406a3e01a8c80396e86c5b61a16c00e5a40396500e58a191618585820c14d00e5140086e0021b40086c0021a40086500e188008610161800285a0021580084e00e10807a6400e550029488515a402d6101ad3806b4200a9b802a6d84099402a6201e96807a5600a59a1016584c5780395a00e55a021520265380494a012518099420124f80993a02a4d80493200a4b80292d00a1a8008660021786405200207400819002054008110129200aa4400a510630500025b21056e00b5b403c6d82d1a403c6584518408b6d006da408b65006d840aa6d0069a40aa6500698406a3e01a8c80296e00a5b40295e8405640295200a5440794a01e5180086d0021a4008650021840285a0021580084e18810802c5400a5820d16000a5b20e56a83159802c6e82d1aa0a46600b189a945e7fd17408b4d006d2408b45006d040aa4d0069240aa4500690406a3e01a8c80296e00a5880395a820564039567fc5440394600e514b906a0021980085e1841480084d002124008450021060415401ad3806b4201e9a807a6600e97a0825d00e95403a5200a5b80396a01e5980296200e558039550265380394a012518039420124f80393a02a4d8039326a44b80392d01e1a800866002178038520020740381a00206405818002058008150020500081101a8f806a32002178038520021380784200b5b807d6a00f5a60656800f59802d6200f58402d6001f1a803c6600f17803c5d022d7401b5900ed5401b5102a97401a5900e95401a5101a8f806a3201e5a80796600e57a0015d00e5380394900e50a0314101e1a8008660021780085d002170008590021540385200214405850002138038428105700493c0264d00296000215000954 17 131071 8 255 11 2047 22 4194303
def cc_40_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xffacfe82f88cf880f586f305f300f202f200f102dd28b550a32468f52e7526102385228221821b8c1886168412090d890d010b8308860880020d020001810003 0x2d6e00f5a402d6200b58402b6e00ada802b6600ad8803b5e00ad6802b5600ad4803b4e012d2803b4600ed0806a4e01292406a4201290409a3d00e8e403a3500e8c64313e0064f40193c9084e4019359044ca2c1318584c00286a0021980085e00e1480083e0020f40083c0020e4008358fc0c8008310160c00194c00e52001a5c01a96001a548b89423d15c01a560069548b05400493c02a4d00085c01614003c5900b1440285a0021580084e00e10a1823c8d88d00d95c00a551641348e0932181405909023614000f5a402d6100b1b802c6a00b19802c6200f17803c5a00f15803c52012d3804b4d01a939dc24d01a8f804a3901a8c804a3101a53a3b14d8e85300694901a514069428e4506161408dc4b63512500a1a800866002178038520021380084d00213000849002114068420021040584000f9f802e7d00b5f802d7d00b5b803d6900b58802d6100f1f806c7d01b1f003c7a00f1e403c7800f1d803c7500f1d003c7201b1c63e47000b1b802c6a00b19802c6200f17803c5a00f15803c52022df403b7900edd409b71012d3804b4d02a9f403a7900e9d404a7101a939db24d01a8f804a3901a8c804a3100e5f80197d0065f0039790065d4039728f05c63417001a5380194d00653006949006514069428ac506151400021f80087d0021f0008790021d4038720021c40587000a1a800866002178038520021380084d0021300084900211406842002104058400335a402d6100a9a801a6600697811a520065b80296a006598019620365780395a00e5580d95200a5380294a0225180294200a4f80293a02a4d8029320064b80c92d00a1a8008660021780c8520020740c81a00206405818002058008150020500081100b5bc02d6b0335a402d6700b58c02d6100b1bc02c6d00b1ac02c6702319402c6302317c07c5b01f15c0bc5300ad9c02b6601ad940cb5f036d7807b5b00ed6807b5700ed580cb53032d4802b4f00ad3804b4b012d2802b4700ad1802b4300ad0802a6f00a9b402a6b00a99c0aa6500a98c0aa5f01296c07a5701294c06a4f01292c00a4701290c0aa3f0268f402a3b00a8e402a3700a8d402a3300a8c40196f00a5ac0196700a58c0195f01e56c0195704654c0194f02252c0194702e50c0193f0064f40c93b8c84e4019370064d40c9330324c40192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c008530321480084f00212c0084700210c0083f0020f80083d0020f00083b0020e4008370020d4008330320c8008310160c00082f0020ac0082700208c0081f00206c0081700204c02d6f00b5b807d6b00f59c02d6300b58802c6f02f1ac08c6700b18c08c5f02317403c5b00f15c08c5502f14c02b6f00adb80db6b032da80db67032d9802b6300ad8806b5f01ad7806b5d00ed3c03b4e012d2c04b4a022d1c04b4602ed0c03b4200a9bc04a6b02a99c02a6302a97c0aa5d00e96c03a5702a95404a5301a93c04a4b00291c04a4302a8fc09a3d00e8ec03a3902a8dc0aa350128cc03a310065bc1196b00659c0296300657c0395b00655c0d95300653c0894b00651c0b9430064fc0193d0364ec159390064dc019350364cc0d9310064bc0a92b00649c049230021bc0086b0461a8008670021980086300217c0085e00216c0085700214c0d85200213c0084b00211c008430020fc0083e0020f40083c0020ec008390020dc008350020cc0d8320020c4058300020bc0082b00209c0082300207c0081b00205c008137049e002a7000697007a580069518f2500325e0029700365b0039640325700795801e5500c950002170058500128f00aa340365700392400e4800196c00e5a0029540264d001a7c00e9e001a748b89c22d17c00e5e0039748b05c00d95c00e5500087c0161c002a4c00a8f00aa340024900582800209002a7c0329d22a13c00a4b001a7c01a9e001a7400a9c1c026800a9800297c0325a0029606a89a19b26000697006a5800695006a508985a00d96000e552211540128f00aa340024922626c00e9922513c0364b0058180020522367800b9c001a6c00e9a001a6401a98003a586689400d96c00e562201500021b005860884570009240160a000824 16 65535 7 127 11 2047 22 4194303
def cc_40_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x987be30638b41a2c818a221f16f6efad98c664e2992826440d9100604815b4c5660d59015561d29d845e90e06f2a3bca48828c0c9e0a18fd42f6901948048300c0c0183006000003 0xb5bc07d6b00f59c02d6300b1bc02c6e0371ac0cc6a03719c0cc6600b18c02c6202717c09c5e02717402b6f026dac0fb6700ad8c0db5f00ed6c09b5900ed5c09b53026d440db4f00ed3409b4b012d2403b4700ed1404b43012d0402a6f0129ac0aa6700a98c0aa5f02a97403a5b00e95c0aa5501294c06a4f01a93403a4b00e9240aa4701a91404a4300e90400a3f0128ec06a370128cc0196f0465ac0196700a58c0195f00e56c0195703654c0194f0065340d94b056524019470065140d9430365040193f03e4ec019370264cc0192f02a4ac0192701248c0086f0021ac1186a00219c0086600218c0085f0021780085b00215c008530361480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f01f5ac03d6700b58c02c6f0271ac09c6700b18c09c5f02717403c5b00f15c09c5502714c02b6f00adb809b6b026da809b67032d9802b6300ad8809b5f036d7809b5d026d3c09b4e026d3402a6f0129ac0aa6700a98c0aa5f00e96c03a5701294c00a4f01292c06a4701290c09a370268d80aa350065bc1196b00659c0296300657c0395b00655c0d95300653c0994b00651c099430064fc0193d0264ec139390064dc019350264cc099310064bc0a92b00649c049230021bc0086b0461a8008670021980086300217c0085e00216c0085700214c0d85200213c0084b00211c008430020fc0083d0020ec008390020dc008350020cc008310020bc0082b00209c0082300207c0081b00205c008130325700795801e5500c9500021700585000e49001a7c96c9c01397c00e5e00397403e5c00087c0161c002d6f9715ae5a56700b58c02c6f0271ac0fc6700b18c0fc5f02716c0fc5702714c02b6f012dac0ab6700ad8c0ab5f012d6c0ab57012d4c00b4f012d2c06b47012d0c01a6f0069ac01a6700698c01a5f00696c01a5700694c01a4f00693801a4b00691c01a4302690801a3f0068ec0aa3a0068dc01a360068cc0296f00a5b80f96b0325a80f9670325980296300a5880f95f0365780f95b00e5680f95700e5580f9530365480194f0065380194b00652801947006518049430125080193f0064f80693b01a4e8019370064d8019330064c80192f0064b80992d0021bc0086b04a1a8008670021980086300217c0085e00216c0085700214c1285200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081900205c0081500204c0081100b5be6c56b98959c02d6300b1bc09c6b03f19c02c6303f17c09c5b03f15c09c5300adbc02b6e026dae6136a03ed9e5f36600ad8c02b6203ed7e5e35e026d6c03b5a03ed5c03b56026d4e5d352012d3c04b4e012d3402a6f0129ac0aa6700a98c0aa5f01296c0aa5701294c04a4b93492804a4901a91c06a4601290c04a4101a8dc06a3601a8d40196f7145ac0196700a58c0195f6b056c0195767854c0194f03e52c0194702650c0193f0064f40f93b9644e4019370064d4099333c44c40192f02a4ad0c12900649c0492335c4840086f0021acbc06a00219c0086600218c0085f0021780085b00215c0085319c1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02e7e00b9f403e7500b9c802d7600f5d402d6e00b5b408c5d01f16407c5502714404b5d012d6404b55012d465034e012d3404b45012d0802a7e00a9e802a7600a9c807a6e00e9a803a6601298807a5e0129740ba5c01296804a5901296007a5601295407a5401294804a5101294006a4601291404a3e0128f5c417900a5c40195d01e564019556405440192d9244a4019250124840287a0021d80086e01e1880085e0021740085c0021640085501e148008510161400082d0020a40082500208401a3c9208e001a340128c00494c02a5100493c02e4e00b9340124c1ee23c0124800493c0160600081400f5a402d6193cd3804b4d012d1404b4200a9b802a6a00a99802a6200e97803a5a00e95803a5201a91804a450128f804a3d0124f6551350124b65412994c4940492100a1a800866002178038520020b4008290020940082100f9f802e7d00b5f802d7d00b5b803d6900b58802d6100f1f808c7d0231f003c7900f1d403c720271c40bc70012df403b7900edd404b71938d3804b4d012d1404b4200e9f804a7d02e9f003a7a00e9e403a7800e9d803a7500e9d003a720129c404a7000a9b802a6a00a99802a6200e97803a5a00e95803a5201a91804a450128f804a3d00e5f80197d0065f0039790065d4039729585c6521700064b647129006494049210021f80087d0021f0008790021d4038720021c40587000a1a800866002178038520020b4008290020940082101a8d00085c01614006a3402e9f004a7001a8d00197c93c5c00087c0161c002d6f9415ae4e56700b58c02c6f0231ac08c6700b18c08c5f02316c08c5702314c02b6f026dac09b6700ad8c09b5f026d6c09b57026d4c04b4f012d3804b4d00a9bc04a6b01299c02a6301297c04a5b01295c04a5301291c06a4601291404a3701a8d804a3501a8d00196f04e5ac0196700a58c0195f04e56c0195704e54c0194f02252c0194702250c0193f0264ec019370264cc0192f0124ac0b92900649c049230124840086f0021ac1086a00219c0086600218c0085f0021780085b00215c008530421480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02a6a00699801a5e04694801a4e02e90804a3a0068d80196e00a5a8019660065880d95e00e568039560365480294e00a5280894600a5080493e00a4e80293600a4c80192e02e4b40286a0021980085e0321480082d0020940081d0020640081500204402d6f0135b802d6d01f1bc03c6d02f1ac0bc6901f19c03c6502f18c0dc6100b17c02c5b00b15c02c5300adbc02b6d00adac02b6901ad9c06b6500ad8c02b6100ad7c02b5d00ad6c02b57022d5402b53022d3c07b4b01ed1c0bb4300a9bc02a6d0129ac04a6900a99c02a6500a98c02a6100a97c02a5b01296402a5700a94c02a5101293c04a4b01291c04a430128fc00a3b0128dc04a330065bc0196d02e5ac0b96900659c0196502e58e4c16100657c0295b00655c0295300653c0794b00651c119430064fc0893b0064dc0b9330064bc0492b00649c049230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c0c8420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc07d6b00f59c02d6300b1bc02c6e02f1ac0bc6a02f19c0cc6600b18c02c6201317c04c5e01317402b6f02edac08b6700ad8c08b5f022d7403b5b00ed5c08b5502ed4c06b4f01ad3403b4b00ed2408b4701ad140bb4300ed0402a6f0129ac04a6700a98c04a5f00e96c04a5900e95c04a5301294404a4f00e93404a4b01292403a4700e91404a4301290404a3f0028ec04a370128cc0196f0465ac0196700a58c0195f00e56c0195703654c0194f0065340b94b056524019470065140b94302e5040193f0224ec0193702e4cc0192f0124ac0192701248c0086f0021ac1186a00219c0086600218c0085f0021780085b00215c008530361480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c0c95c01e5600795402e5400085c01614005818002050039240160a0008240069f24827005e5f00397800e5d00b9700021f0058700160600081400b5be4956b91d59c02d6300b1bc0bc6b02319c02c6302317c0bc5b02315c0bc5300adbc04b6b012d9c02b63012d7c04b5b012d5c04b53012d3c0bb4e002d2c04b47012d0c04b420069bc01a6b00699c01a6300697c01a5b00695c01a5300693c01a4b02292801a4700691801a430068fc01a3e0068ec01a370068cc04a3200a5bc0296e02e5ac0b96a02e59c0c96600a58c0296202e57c0d95e02e56c0395a02e55c0395602e54c0b95200653c0194e01a52c0694a00651c0194600650c019420064fc0193e0064ec0193a0064dc019360124cc049320064bc0192e0124b40086f0021ac1786a00219c0086600218c0085f0021780085b00215c0085305e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b02e0680081901606000817002058008150020500081300204402d6f95d5ae5156700b58c02c6f02f1ac08c6700b18c08c5f02f16c08c5702f14c02b6f012dac04b6700ad8c04b5f012d6c04b57012d4c04b4f934d3804b4d012d1c04b45012d0c04b4200a9bc02a6e0129ac04a6a01299e4b26600a98c02a6201297e4a25e01296c03a5a01295c03a5601294c04a5201291c06a4601291404a3f0128f804a3d0065bdc316b00659c0296300657dab15b00655d9c15300653c0894b00651c0b9430064fc0493b0064dc049330064bc0192d0124ae4612900649c0192501248c049210021bc0086b2ec1a8008670021980086300217c0085e00216c0085700214c6605200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300b9f802e7d00f9d402e7200b5d803d7500b5b802d6d00b1f802c7a01b1e40cc7800b1d802c7200b1c402c7001b1b803c6a00f19807c6201b17806c5d01b17007c5a01b16407c5801b15806c5501b15007c5201b1440cc50022d7407b5901ed5409b51012d3804b4d02a97404a5901e95404a5101a939dd24d01a8f804a3901a8c804a317085e402971006574079590065558d15101a5380194d00653006949006514069428bc5061c14000a1e8008760021b8078620021780085d0021700085900215407852002144058500021380084d0021300084900211406842002104058403208f00083c05e0c0c812c016060008140064f00083c9000c01793c9004c00083c 18 262143 7 127 11 2047 22 4194303
def cc_40_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa9c7b0f3de5bf3ff3c0fe2d65bb5012cf0aa57ce5d719289a10f376dada2f1646895677467e4e56930520bb0c2ea04ba802e40cb5872d404b5002d008a4201f5384be30dea0006f 0x2d6f00f5ac03d6700b58c02c6f00b1b807c6b01f1a807c6701f19802c6300b18803c5f00f17803c5b00f16803c5700f15803c5300f14802b6f01edac07b6700ad8c03b5f00ed6c03b5a00ed5c03b5600ed4c03b4f00ed3803b4d00a9bc04a6b01299c02a6300e97c04a5d00296c03a5700e95403a5301293c04a4d01292c04a4901291c04a4501290c04a410128fc04a3b0128e404a370128cc04a310065bc0796b00659c0296300657c0395b00655c0395300653c0194d02252c0894900651c0194502250e7f1410064fc0893b0064dc089330064bc0492b00649c049230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc03d6b00f59c02d6300b1bc07c6b01f19c02c6300f17c03c5b00f15c03c5300adbc04b6b012d9c02b6300ed7c00b5b00ed5c03b53012d3c04b4b012d1c04b430069bc01a6e0069ac01a6700698c02a6200697c01a5b00e96801a5700695801a5300693c01a4b03e92801a4700691801a430068fc01a3e0068ec01a370068cc04a3200a5bc0296e01e5ac0796a01e59c0796600a58c0296200657c0195e00e56c0395a00655c0195600654c0195205e53c0994e03e52c0894a03e51c0894605e50c099420064fc0193e0064ec0193a0064dc019360124cc049320064bc0192e00e4b40086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b002064008170020540081300204402d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f00f16c03c5700f14c02b6f012dac04b6a012d9c07b6600ad8c03b5f00ed7804b5d00ed5c03b5500ed4c03b52012d3c04b4b012d1c04b4300a9bc02a6e00e9ac03a6a00e99c07a6600a98c02a6200e95c03a5600e95403a4fa0093803a4b00e92803a479f891803a4300e90803a3f0128f803a3d0065bc0796b00659c0296300657c0395b00655c0395300653c0f94b00651d401430064fc0493b0064dc049330064bc0192d00e4ae7d12900649c0192500e48c039210021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0382a0020a40582800209c008260020940082400208c0082100207c0081b00205c0081300b5bc03d6b00f59c02d6300b1bc02c6e01f1ac07c6a01f19c07c6600b18c02c6200f17c03c5e00f16c03c5a00f15c03c5600f14c03c5200adbc02b6e01edac07b6700ad8c02b6200ed7c03b5b00ed6803b5700ed5803b5300ed1c03b4600ed1402a6f0129ac07a6700a98c03a5f00e96c00a5700e94c06a4f01a93404a4b01292406a4701a91404a4301290406a3f01a8f404a3b01a8dc06a350128cc0196f01e5ac0196700a58c0195f00e56c0195700e54c0194f0065340894b02e52401947006514089430225040193f0224ec089390064dc0893302e4c40192f02a4ac0192701248c0086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f00b1b807c6b01f19c02c6300b18803c5f02717403c5b00f16803c5700f15803c5500f14c02b6f00adb807b6b01eda807b6701ed9802b6300ad8803b5f00ed7809b5d00ed6c03b5a00ed5c03b5600ed5403b5400ed4c03b5200ed3c03b4e00ed3402a6f0129ac07a6700a98c03a5f00e96c00a5700e94c09a4f02693404a4b02691c0aa4501290c09a3f0268f404a3b0128e409a3702a8d404a330128c40196f01e5ac0196700a58c0195f00e56c0195700e54c0194f02652c1394900651c099430265040193f0064f40993b04e4e4019370064d4099330264c40192f02a4ac0192701248c0086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f00f1780fc5d00adbc07b6b01ed9c02b6300ed7c03b5b00ed6403b5700ed4c09b5100ed1c03b4600ed1402a6f0129ac07a6a01e99c07a6600a98c03a5f00e9780ba5d02293c04a4b0129240aa4701290c04a4102a8fc04a3b0228dc04a330065bc0796b00659c0296300657c0395b00655c0395300653c0f94b00651c089430064fc0893b0064dc0b9330064bc0a92b00649c049230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081302e97008a5402e4f00992c02ad7001b5000697003a5002e9000995c0225200b9400021700585000b5bc03d6b00f59c02d6300b1bc07c6b01f19c02c6300f17c03c5b00f15c03c5300adbc04b6b01ed9c02b6300ed7c03b5b002d5c03b5302ad3c04b4b02ad1c04b430069bc01a6e0069ac01a6700698c02a6200697c01a5b00e96801a5700695801a5300693c01a4e00692c01a4700690c0ba420068fc01a3b02a8e801a370068d801a3300a5bc0296e01e5ac0796a01e59c0796600a58c0296200657c0195e00e56c0395a00655c0195600654c0195202e53c0994e9e052c0894a9dc51c0894602e50c099420064fc0193e02a4ec0a93a0064dc019360064cc019320064bc0192e00e4b40086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b002064008170020540081300204402d6f00b5b803d6b01f5a803d6700f59802d6300b58802c6f00f1ac03c6700b18c03c5f00f17803c5d00adbc07b6b01ed9c02b6300ed7e7b35d00ed6c03b5900ed5c03b5500ed4e7a35100ed3e7934d00ed2c03b4700ed1403b4300a9bc04a6b01e9a807a6701e99802a6300e97c03a5e9c897403a4f00e93803a4b00e92403a4300e90804a4102a8fc04a3b02a8dc04a330065bc0796b00659c0296300657c0195d00e56c0395900655c0195500e54e7615100653c0394b00651c039430064fd5c13b0064dc0b9330064bc0a92b00649c049230021bc0086b01e1a8008670021980086300217c0085e0021740085c00216c0085900215c0085500214c038520021440585000213c0084e00212c0084700210c038420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081301f5a402d6100a9a801a6600697807a520069393f2420128e801a360065b80296a0065980196201e5780295a00a558029520265380894a022518099420124f80293a00a4d8029320064b80c92d00a1a800866002178078520020b400825002074008190020540081100b5bc04d6e00b5b402c6f00b1b407c6b01f1a402c6700b19402c6300b18402c5f00b16c07c5900b15c02c5300b1440cb6f022db40cb6b026da40cb67022d940cb63026d8402b5f00ad7402b5b00ad5c0cb5500ad4c07b4f00ed2c03b4701ed0c02a6f00a9b403a6b00e9a402a6700a99402a6300a98402a5f00a96c04a5900a95c02a5300a94404a4f00e92c03a4a00e91c03a4600290c04a3f0128ec04a370128cc0196f0065b40c96b0325a4019670065940c9639d05840195f00a56c0195700a54c0194f00e52c0194701e50c0193f03e4ec019374f44cc0192f0124ac0192701248c0086f0021b40086b0021a400867002194008630021840085f00216c0285a00215c0085600214c0084f0021380084b00211c0084301e1080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f00b1b807c6b01f1a807c6701f19802c6300b18800c5f00317800c5d00adbc07b6b01ed9c02b6300ed7c0bb5d00ed6c03b5700ed5403b5302ad3c06b4d02ad2c09b4902ad1c06b4502ad0c09b4100a9bc04a6b01299c02a6300e96c03a5a00e96403a5700e95800a5300294403a4700e91803a450128fc04a3b0128dc04a330065bc0796b00659c0296300657c0395b00655c0395300653c0194d02a52c1594900651c0194502a50c0a9410064fc0b93b0064dc0b9330064bc0492b00649c049230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc07d6b00f59c02d6300b1bc09c6b0271a809c6703f19802c6302717c0dc5e00f16c03c5702714c09c5200adbc02b6e026dac09b6a026d9c0cb6600ad8c02b62026d7c0db5e00ed6c03b5a00ed5c03b56026d4c09b52012d3c04b4e012d3402a6f0129ac04a6700a98c04a5f00e96c03a5700294c04a4f01292c04a4901291c04a4301290404a3f0128f404a3b00e8e404a370128d403a3300e8c40196f0465ac0196700a58c0195f00e56c0195703654c0194f02652c0194702650c0193f0064f40993b03e4e4019370064d4099330264c40192f0124ac0192701248c0086f0021ac1286a00219c0086600218c0085f0021780085b00215c0085304a1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c01a6e00a98803a5a00695808a4a00691801a3e0128c80296e0325a80c96600a5880d95e00e568039560365480194e012528019460065080493e0124e8049360124c80192e0224b41086a0021980085e0421480081d0020640081500204402d6f01f5ac03d6700b58c02c6f00b1b808c6b0331a808c6702319802c6300b18808c5f01b17803c5b00f16803c5700f15808c5301b14802b6f022dac11b6a022d9c08b6600ad8c08b5f022d7803b5b00ed5c08b53036d4804b4f012d3804b4d00a9bc04a6b01299c02a6301297c04a5d00e96c03a5701295400a5301293c04a4d00e92c03a4901291c04a4501290c03a410128fc04a3b0128e404a370128cc04a310065bc1196b00659c0296300657c0395b00655c0d95300653c0194d02252c0894900651c0194502250e701410064fc0893b0064dc089330064bc0492b00649c049230021bc0086b0421a8008670021980086300217c0085e00216c0085700214c1085200213c0084e0021340084c00212c0084900211c0084500210c08842002104058400020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc07d6b00f59c02d6300b1bc11c6b03f19c02c6303717c03c5b00f15c0dc5300adbc04b6b012d9c02b63012d7c03b5b00ed5c00b53012d3c04b4b012d1c04b430069bc01a6b0469a801a6700699801a6300697c01a5e00696c01a5700694c0da5200693c01a4b03e92801a4700691801a430068fc01a3e0068ec01a370068cc04a3200a5bc0296e0465ac0c96a04659c0c96600a58c0296200657c0195e00656c0195a00655c0195603654c0a95205653c0994e03e52c0894a03e51c0894605650c099420064fc0193e0064ec0193a0064dc0193600e4cc039320064bc0192e0124b40086f0021ac1786a00219c0086600218c0085f0021780085b00215c008530561480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082900209c008230020840081f0020740081b0560680081901606000817002058008150020500081300204402d6f01f5ac03d6700b58c02c6f0471ac0fc6700b18c0dc5f00f16c03c5703714c02b6f012dac04b6700ad8c04b5f012d7403b5b00ed6803b5700ed5804b55012d3c04b4b012d1c04b4300a9bc02a6e0129ac04a6a01299e7326600a98c02a6201297e7225e01297404a4f9c493804a4b01292804a479bc91804a4301290803a3f00e8f803a3d0065bc1196b00659c0296300657c0395b00655c0d95300653c0f94b00651d3b1430064fc0493b0064dc049330064bc0192d0124ae6e12900649c0192501248c049210021bc0086b2f41a8008670021980086300217c0085e00216c0085700214c6805200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300b9f802e7d00f9d402e7200b5d803d7500b5b802d6d02317407c5901f15409c5100adf802b7a00add802b7201edb803b6a00ed9807b6201ed780fb5d032d7007b5a01ed6407b5801ed5807b5501ed5007b52026d4409b50012d3804b4d02a97404a5901e95404a5194092804a4901a91804a4101a8d806a357185e40297100657407959006555911510064f65c1390064d4f513143c4a4db12100a1e8008760021b8078620021780085d0021700085900215407852002144058500020f4008390020d4008310069325b248006910f42404388e0da2300265300f94803e5100994002a4e00493099448006a3c0020f00583000a5b00c964036570029545904d005818002050069349948f23813400f5a402d6100adb802b6a00ad9802b6200ed7803b5a00ed5803b52012d3804b4d93c92804a4901a91804a4101a8d806a359a84f6691399a04d6671319984a66412100a1a800866002178038520020f4008390020d40083100f9f802e7d00b5f802d7d00b5b803d6900b58802d610231f403c7900f1d409c7100edf80fb7d03edf003b7a00ede403b7800edd803b7500edd003b72026dc409b7000adb802b6a00ad9802b6200ed7803b5a00ed5803b52012d3804b4d00e9f80aa7d02a9f003a7900e9d403a720129c404a7093892804a4901a91804a4101a8d806a3500e5f80197d0065f0039790065d4039729ac5c6631700064f65a1390064d4f21314344a4d81210021f80087d0021f0008790021d4038720021c40587000a1a800866002178038520020f4008390020d40083100b5bc02d6b00b59c02d6300b1bc02c6d00b1ac02c6702719402c6302717c07c5b01f15c09c5300ad9c02b66026d9409b5f036d7807b5b00ed6807b5700ed5809b53026d4809b4f026d3809b4d00a9bc02a6b00a99c02a6302a97c04a5b01e95c04a5300293c04a4b01a91c04a430268dc09a3602a8d40196f00a5ac0196700a58c0195f01e56c0195704654c0194f02652c0194702650c0193f0064f40993b04e4e4019370064d4099330264c40192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c008530321480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02a6a00699801a5e0469480fa4a00691801a3e0128c80196e00a5a8019660065880d95e00e568039560365480994e00a5280294600a5080293e00a4e80a93600a4c80192e0324b40286a0021980085e032148008290020840081d03206800819016060008160020540081400204402d6f0275b802d6d01f1bc03c6d0331ac0cc6901f19c03c6503318c0dc6100b17c02c5b00b15c02c5300adbc02b6d012dac04b6900ad9c02b6500ad8c02b6100ad7c02b5b026d6402b5700ad4c02b5103ed3c07b4b01ed1c09b4300a9bc02a6d00a9ac02a6901a99c06a6500a98c02a6100a97c02a5d00a96c02a5702a95402a5302a93c04a4b01e91c04a430028fc04a3b01a8dc04a330065bc0196d0325ac0c96900659c0196503258e6016100657c0295b00655c0295300653c0794b00651c119430064fc0f93b0064dc099330064bc0a92b00649c049230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c0c8420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c00813 18 262143 7 127 11 2047 22 4194303
def cc_40_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb55d75ff5ab594d2dfb9e6eb2fba640bdc49ef87144ff9d5e0fcb8c6b6a2ecc63c56dfd2a96550c8ca10113f85244f541cda7738ce3d518f712bdc24c56c7a3d0bbf1102ea12fac0a3780028 0xb5bc03d6b00f59c02d6300b1bc02c6e01f1ac07c6a01f19c07c6600b18c02c6200317c00c5e00317402b6f01edac07b6700ad8c03b5b00ed6803b5900ed5c03b56002d4c00b5100ed1c03b4600ed1402a6f01e9ac07a6700a98c03a5f02e97403a5b00e95c03a5500e94c08a4f01a93408a4b01292408a4701a91408a4301290408a3f0228ec08a370228cc0196f01e5ac0196700a58c0195f00e56c0195700e54c0194f0065340894b05652401947006514089430225040193f0224ec019370224cc0192f02e4ac0192703e48c0086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f0235ac08d6700b58c02c6f0231ac08c6700b18c03c5700f15803c5500adbc09b6b026d9c02b63002d5c00b56002d5400b5400ed3c03b4e00ed3402a6f02e9ac0ba6700a98c08a5f02296c08a5702294c08a4f02292c08a4702290c09a3f0268f409a3b0268dc0ba350268cc0196f0465ac0196700a58c0195f02256c0195702254c0194f02252c0194702250c0193f0264ec019370264cc0192f02e4ac0192702e48c0086f0021ac1086a00219c0086600218c0085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c09b4e026d0801a6e00a98803a5a00695801a4e02690801a3d02a8e801a360068d40296e0325a80c96600a5880d95e00e568039560365480994e012528049460265080193e0064f40993a0064d8019350064d0019320064b80a92d06a1a80086600217815852002074008190020540081100b5bc07d6b00f59c02d6300b1bc09c6b02f19c02c6302f17c0bc5d00f16c03c5702f15400c5300adbc02b6e02adac0cb6a02ad9c0ab6600ad8c02b6202ad7c06b5e00ed6c03b5a00ed5c03b5602ad4c06b5200ed3c03b4e012d2c04b4a02ad1c04b46026d0c03b4200a9bc04a6b0469a80aa6702a99802a6302a97c0aa5e00e96c03a5701294c0da5202693c09a4e01292c0aa4701290c09a420268fc09a3e0268f40196f0465ac0196700a58c0195f00e56c0195703654c0194f02e52c0194702650c0193f0064f40a93b02a4e4019370064d40a933a704c40192f0064b40a92b00649c0192501248c0086f0021acc106a00219c0086600218c0085f0021780085b00215c008531c81480084f00212c0084700210c0083f0020f80083d0020f00083b0020e4008370020d40083302a0c8008310160c00082f0020b40082b00209c0082500208c0081f00206c0081700204c02d6f01f5ac03d6700b58c02c6f0271ac11c6700b18c0dc5f00f16c03c5700314c02b6f046dac0bb6700ad8c0bb5f00ed6c03b57036d4c09b4f02ed2c0bb47026d0c01a6f0069ac11a6a00699c01a6600698c01a5f00697801a5b00695c01a5303694801a4f00693801a4b00691c01a4302690801a3f0068ec0ba3a0068dc01a360068cc0296f00a5b81196b0325a8119670325980296300a5880195f0065780195b006568019570065580d9530225480194f0065380194b006528019470065180394300e5081393f0124f80b93b02a4e80b93702a4d8139330124c80192f0064b80992d0021bc0086b06a1a8008670021980086300217c0085e00216c0085700214c1585200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081d00206c0081900205c0081500204c0081100b5bc07d6b00f59c02d6300b1bc09c6b04719c02c6303717e9d45d00f16c03c5a00f15c03c56a8915402b6f00adb809b6ba84da811b67a7cd9802b6300ad880db5fa78d7a9d35d00ed3c03b4e00ed3402a6f0469ac0ba6700a98c0ba5f00e96c03a5703694c09a4f02e92c0ba4702690c09a3f9748f40ba3b0128e40ba37a6c8d409a330128c40196f0465ac0196700a58c0195f00e56c0195703654c0194f04e52c0194702650c0193f0064f41393ba684e4019370064d4099334ac4c40192f02e4ac0192737048c0086f0021acc006a00219c0086600218c0085f0021780085b00215c008531c41480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02d6f00b5ac02d6a00b59c02d6600b58c02c6f00b1b802c6b00b1a802c6700b19802c6300b18804c5f01317804c5d00adbc02b6b00ad9c02b6301ed7c0db5d00ed6c03b5701ed5407b53036d3c08b4d036d2c09b49036d1c08b45036d0c09b4100a9bc00a6b00a99c02a6300a97c03a5b00e96804a5900e95c03a5601294c04a5100a93c02a4d00a92c02a4a00a92402a4800e91c03a4600e91402a4300a90404a3f0128ec04a370128cc0196f00a5ac0196700a58c0195f00e56c0795900655c079530365440194f0065340d94b056524019470065140d9430365040193f03e4ec019370564cc0192f0124ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b0021640085700214c078520021447005000213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b59c02d6300b1bc02c6b00b1a802c6700b19802c6302717c07c5b01f15c09c5300adbc02b6e00adac02b6a00ad9c02b6600ad8c02b62026d7c0db5e01ed6c03b5a01ed5c03b56026d4c09b52012d3c04b4e012d3402a6f0029ac02a6700a98c04a5f01296c04a5701294c02a4f01292c04a4901291c04a4301290402a3f00a8f402a3b00a8e404a370128d402a3300a8c40196f00a5ac0196700a58c0195f01e56c0195704654c0194f02652c0194702650c0193f0064f40993b03e4e4019370064d4099330264c40192f0124ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085304a1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c01a6e00a98807a5a00695808a4a00691801a3e0128c80296e00a5a80296600a5880d95e00e568039560365480194e012528019460065080493e0124e8049360124c80192e0224b40286a0021980085e0421480081d0020640081500204402d6f00b5ac02d6700b58c02c6f00b1b802c6b00b1a802c6700b19802c6300b18808c5f02317807c5b00f16807c5700f15808c5303714802b6f00adac02b6a00ad9c02b6600ad8c08b5f01ed6c07b57022d4c04b4f012d3804b4d00a9bc02a6d0029ac02a6701299402a6301297c04a5b01295c04a5301293c04a4d00a92c02a4900a91c02a4500a90c02a410128fc04a3b0128e402a370128cc04a310065bc0296b00659c0296300657c0795b00655c1195300653c0194d02252c0894900651c0194502250e961410064fc0893b0064dc089330064bc0492b00649c049230021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c1085200213c0084e0021340084c00212c0084900211c0084500210c08842002104058400020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b59c02d6300b1bc02c6b00b19c02c6303f17c07c5b01f15c11c5300adbc00b6b00ad9c02b63012d7c04b5b012d5c04b53012d3c04b4b012d1c04b430069bc01a6b00a9a801a6700699801a6300697c01a5e00696c01a5700694c11a5200693c01a4b03e92801a4700691801a430068fc01a3e0068ec01a370068cc04a320065bc0196e00a5ac0296a00659c0196600658c0196204657c0d95e01e56c0395a01e55c0395604654c0d95205e53c0994e03e52c0894a03e51c0894605e50c099420064fc0193e0064ec0193a0064dc0193600a4cc029320064bc0192e0124b40086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085305e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082900209c008230020840081f0020740081b05e0680081901606000817002058008150020500081300204402d6f00b5ac02d6700b58c02c6f00b1ac02c6700b18c0fc5f01f16c07c5704714c02b6f00adb802b6d00ad9c04b6500ad8c02b62012d7c04b5b012d6804b5701ed5804b53012d3c04b4b012d1c04b4300a99c02a6601299404a5fa6097804a5b00e96804a5700e95804a5301294804a4fa5c93804a4b01292804a47a5491804a4301290802a3f00a8f802a3d0065bc0296b00659c0296300657c0795b00655c1195300653c0f94b00651d421430064fc0493b0064dc049330064bc0192d0124ae9412900649c0192501248c049210021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c6f05200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac0082900209c0082500208c0082100207c0081b00205c0081300b5bc02d6b00b5a802d6700b59802d6300b1bc02c6e00b1ac02c6a00b19c02c6600b18c02c6201f17c07c5e02b17402b6f00adac02b6700ad8c07b5f00ed6c07b5900ed5c07b5302ed440db4f022d340bb4b026d240db47022d140bb43026d0402a6f00a9ac00a6700a98c07a5f02a97403a5b00e96803a5700e95807a5500a94c02a4f00a93403a4b00e92803a4900a91c02a4600a91402a4400a90c02a4102a8fc04a3b02a8dc04a330065bc0296b00659c0296300657c0395b00655c0795300653c0194d03652c1594900651c0194503650c0d9410064fc1593b0064dc0b9330064bc0a92b00649c049230021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c0785200213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6e00b5ac02d6a00b59c02d6600b58c02d6200b1bc02c6b00b19c02c6301f17c03c5d02316c0bc5901f15c03c5502314c08c5100adbc02b6b00ada802b6700ad9802b6301ad5c06b5601ad5408b4f022d3807b4b01ed1c08b4302ed0802a6f00a9ac00a6700a98c02a5f00a97404a5b01296402a5700a95402a5300a9440aa4f01292c07a4701290c06a3f01a8f402a3b01a8dc06a350128cc0196f00a5ac0196700a58c0195f0065740895b02e56401957006554089530225440194f01e52c0194704650c0193f0224ec019370224cc0192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021740085b00216400857002154008530021440084f0021380084b00211c008430421080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00b5ac02d6700b58c02c6f00b1b402c6b00b1a802c6700b19809c6500b18c09c5f04717807c5b01f15c09c5302714802b6f00adb802b6d00adac02b6a00ad9c02b66026d9404b6400ad8c02b62026d7c0db5e01ed6c03b5a01ed5c03b56026d4c09b52026d3c09b4e026d3402a6f00a9ac00a6700a98c0aa5f01296c07a5701294c09a4f02693404a4b02691c0aa4500a90c02a3f00a8f404a3b0128e402a3700a8d402a3300a8c40196f00a5ac0196700a58c0195f01e56c0195704654c0194f02652c0194702650c0193f0064f40993b04e4e4019370064d4099330264c40192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c008531b41480084f00212c0084700210c0083f0020f40083b0260e8008390160e0008370020d8008350020d0008330020c40082f0020ac0082700208c0081f00206c0081700204c0ad6f0275b804d6b0135a408d6702f58c0cd6201358404d6001f1bc08c6b01f19c0cc6301f17c0ac5b01f15c0bc5300adbc02b6e00adb408b5f02ed780ab5b026d6408b5702ed4c0bb52026d4408b4f01ed2c07b4a01ed1c07b4602ed0c0aa6f02e9b804a6b0129a408a6701298c0ca6201298402a5f00a97802a5d02a93c04a4b01e92807a4701e91804a4302a8fc04a3b0228dc04a330065bc0896b00659c0c96300657c0a95b00655c0b95300653c0794b00651c119430064fc0893b0064dc0b9330064bc0a92b00649c049230021bc0086b00219c0086300217c0085b00215c0085300213c0084e00212c0084700210c0c8420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c008130139f802e7d01f5f40ad7901f5d411d7102f1f40ac7902b1d40bc7100b1b40bc6500adf802b7d00adb804b6900ad8802b6101ed6807b560069f40aa7a0069e40aa780069d801a750069d002a6a00699801a5e04694801a4e02e9080aa3a0068d80197e0065f40197c0065b80296a006598019620465780395a00e5581195202e5380b94a02e5180b9420064f80293a0064d8019320064b80a92d0021f4008790021d40087100a1a8008660021780c8520020b400825002074008190020540081102e97008a5402e4f00992c02ad7001b500069700aa5002e9000995c0225200b9400021700585000b5bc02d6b00b59c02d6300b1bc02c6b00b19c02c6304717c07c5b01f15c0bc5300adbc02b6b002d9c02b6302ad7c04b5b01ed5c04b5302ad3c04b4b02ad1c04b430069bc01a6b00a9a801a6700699801a6300697c01a5e00696c01a5700694c11a5200693c01a4e00692c01a4700690c0ba420068fc01a3b02a8e801a370068d801a330065bc0196e00a5ac0296a00659c0196600658c0196204657c0d95e01e56c0395a01e55c0395604654c0d95202e53c0994ea3452c0894aa3051c0894602e50c099420064fc0193e00a4ec0293a0064dc019360064cc019320064bc0192e02a4b40086f0021ac0286a00219c0086600218c0085f0021780085b00215c008531b01480084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b00209c0082500208c0081f0020740081b002064008170020540081300204402d6f0135b802d6d01f1bc03c6d02b1ae8946901f19c03c6504718e9246100b17c02c5b00b15c02c5302edbe9136d02adae6136902ad9c06b6502ed8e9036100ad7c02b5d00ad6c02b57a3cd5402b53046d3c07b4b01ed1c0bb4300a9bc02a6e00a9b402a5f00a97802a5b01296402a5300a94802a5102a93c04a4b01e92807a4701e91804a4302a8fc04a3b02a8dc04a330065bc0196d02a5ad0316900659c01965a3858e8b16100657c0295b00655c0295300653c0794b00651c119430064fd6013b0064dc0b9330064bc0a92b00649c049230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c6b0420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b59c02d6300b19c02c6602b19407c5f01f1780ac5d00adbc02b6b00ad9c02b6301ed7c03b5b00ed5c07b5302ad3c06b4d02ad2c09b4902ad1c06b4502ad0c09b4100a9bc02a6b00a99c02a6300297c03a5b00e96803a5700e95804a5301e91c07a4601e9140aa3f0128ec0aa370128cc0196f00a5ac0196700a58c0195f00e56c0195701e54c0194f0065340a94b056524019470065140a94302a5040193f02e4ec0193702e4cc0192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085301e1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c07d6900b58402a6a00699801a5e01e9495f24a00691801a3e0128c80196e00a5a8019660065880795e00a5680295600a5480994e022528089460265080293e00a4e80a93600a4c80192e0324b40286a0021980085e01e148008290020840081d03206800819016060008160020540081400204402d6f02b5b802d6d00b1bc02c6d0131ac04c6900b19c02c6500b18c02c6100b17c02c5b01f16402c5700b14c02c51032dbc08b6d02edac09b69032d9c08b6502ed8c09b6100ad7c02b5b00ad5c02b5301ed3c03b4b00ed1c07b4300a9bc02a6d00a9ac02a6900e99c03a6500a98c02a6100a97c02a5d00a96c02a5702a95402a5300293c03a4b00e92803a4700e91804a4302a8fc04a3b02a8dc04a330065bc0196d0325ac0c96900659c0196503258e8816100657c0295b00655c0295300653c0394b00651c079430064fd5e13b0064dc0b9330064bc0a92b00649c049230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c078420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc0ad6b02f59c02d6300b1bc08c6b03719c02c6302b17c09c5d01316c04c5a02f15c04c5603715404c5402314c02b6f02edac08b6700ad8c08b5f02ed6c0bb5a026d6408b5702ed580ab53026d4403b4700ed1803b4500a9bc04a6b02a99c02a6300e95c03a5600e95408a4f01292c0da4a0129240aa4702e91804a430129040aa3f0128ec08a370128cc0196f0465ac0196700a58c0195f02e56c0195702a54c0194f03652c0194702250c0193f0224ec0193702e4cc0192f02a4ac0192701248c0086f0021ac1186a00219c0086600218c0085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f00f1780bc5d00adbc07b6b01eda807b6701ed9802b6300ed7c03b5e02ed7408b4f02ed2c09b49022d1c0ab43026d0402a6f0129ac07a6700a98c03a5f00e96c03a5900e95c03a5301294403a4700e91803a4502a8fc04a3b0228dc04a330065bc0796b00659c0296300657c0395b00655c0395300653c0b94b00651c0a9430064fc0893b0064dc0b9330064bc0a92b00649c049230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc07d6b00f59c02d6300b1bc09c6b0271a809c6704719802c6302717c0dc5e02717403c5b00f15c09c5502714c09c5200adbc02b6e026dac09b6a026d9c0cb6600ad8c02b62026d7c04b5e026d7404b5c00ed6c03b5a00ed5c03b56026d5404b53012d4809b4f026d3809b4d00a9bc04a6b02a99c02a6300297c03a5b00e95c04a5302693c09a4d01292c09a4702a91404a4300e8fc03a3d0128ec04a390268dc03a350128cc04a310065bc1196b00659c0296300657c0395b00655c0d95300653c0994b00651c099430064fc0193d0264ec139390064dc019350264cc099310064bc0a92b00649c049230021bc0086b2fc1a8008670021980086300217c0085e00216c0085700214c6a05200213c0084b00211c008430020fc0083d0020ec0983a0020e4058380020dc008360020d4008340020cc008310020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6e0235ac0bd6a02359c08d6600b58c02d6200b1bc07c6b00f19c02c6300f17c03c5d01316c04c5900f15c03c5502314c04c5100adbc08b6b02eda808b67022d9802b6301ad7c06b5e01ad7408b4f022d3803b4b00ed1c08b4302ed0802a6f0129ac0aa6700a98c06a5f00e97404a5b01296403a5700e95404a5301294400a4f00e92c03a4701290c06a3f01a8f404a3b01a8dc06a350128cc0196f0465ac0196700a58c0195f0065740895b022564019570065540895302e5440194f00e52c0194703650c0193f0224ec019370224cc0192f02a4ac0192701248c0086f0021ac1086a00219c0086600218c0085f0021740085b00216400857002154008530021440084f0021380084b00211c008430421080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f01f5ac03d6700b58c02c6f02f1ac11c6700b18c0dc5f00f16c03c5702f14c02b6f012dac0ab6700ad8c00b5f00ed6c03b57012d4c0ab4f012d2c0ab47012d0c01a6f0069ac11a6a00699c01a6600698c01a5f00697801a5b00695c01a5303694801a4f00693801a4b00691c01a4302e90801a3f0068ec0aa3a0068dc01a360068cc0296f00a5b81196b0325a8119670325980296300a5880195f0065780195b00656801957006558049530125480b94f0265381594b022528159470225180b9430265080193f0064f80393b00e4e8019370064d8019330064c80192f0064b80a92d0021bc0086b06a1a8008670021980086300217c0085e00216c0085700214c1585200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081d00206c0081900205c0081500204c0081100b5bc07d6b00f59c02d6300b1bc02c6e02b1ae8946a04719e8746600b18c02c6201317c04c5e01317402b6f02edac11b6700ad8c0db5fa18d7403b5b00ed5e8535502ed4c0ab4f01ad340bb4ba10d240bb47a0cd140ab43974d0402a6f0129ac0aa6700a98c03a5b00e96804a5900e95c03a5601294c04a5100e91c03a4600e9140aa3f0128ec0aa370128cc0196f0465ac0196700a58c0195f00e56c0195703654c0194f0065341594ba08524019470065140a9434005040193f5744ec0193702e4cc0192f02a4ac0192701248c0086f0021acbe06a00219c0086600218c0085f0021780085b00215c008531a41480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f00f16c03c5a00f15c03c5600f14c02b6f00adb807b6b01eda807b6701ed9802b6300ad8803b5f00ed7803b5b00ed6803b5700ed5803b5300ed4803b4f00ed3803b4d00a9bc04a6b01299c02a6300e97c00a5b00e95c03a5301293c04a4b01292404a4701290c04a410128fc04a3d0128ec04a390128dc04a350128cc04a310065bc0796b00659c0296300657c0395b00655c0395300653c0994b00651c099430064fc0193d0264ec0f9390064dc019350264cc099310064bc0492b00649c049230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083d0020ec008390020dc008350020cc008310020bc0082b00209c0082300207c0081b00205c0081301e9a801a6600697803a5202292801a460068f804a3200a5b80796a01e5980296200e5780395a00e558039520065380394a006518019420124f80493a0124d8049320064b80892d01e1a800866002178038520020a4008210020741081a002064058180020580081500205000811 19 524287 7 127 11 2047 22 4194303
def cc_40_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa85eb421d66975c957b8d2b10bbd604e54058880310fc08dd9fcb7d6d697c6ce2998038ac5f5512f294fad0fb4a0c263a7e2669ccb1779297324c0c48c1874f98b17110ab014f8c1e1780078 0xb5bc02d6b00b59c02d6300b1bc02c6d0031ac02c6702f19402c6302f17c07c5b01f15c09c5300adbc02b6e00adac02b6a00ad9c02b6600ad8c02b6202ad7c0ab5e01ed6c03b5a01ed5c03b5602ad4c0db5200ad3c02b4e012d2c04b4a00ad1c02b4600ad0c02b4200a9bc02a6b00a9a802a6700a99802a6302a97c04a5b01e95c04a5302693c09a4e01292c02a4701290c09a420268fc09a3e0268f40196f00a5ac0196700a58c0195f01e56c0195704654c0194f02e52c0194702650c0193f0064f40a93b02a4e4019370064d40a933afc4c40192f02a4ac0192701248c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c008531ec1480084f00212c0084700210c0083f0020f80083d0020f00083b0020e4008370020d40083302a0c8008310160c00082f0020ac0082700208c0081f00206c0081700204c02d6f00b5ac02d6700b58c02c6f0031ac02c6700b18c11c5f01f16c07c5702714c02b6f00adac02b6700ad8c0bb5f01ed6c07b57046d4c09b4f02ed2c0bb47026d0c01a6f0069ac02a6a00699c01a6600698c01a5f00697801a5b00695c01a5304694801a4f00693801a4b00691c01a4302690801a3f0068ec0ba3a0068dc01a360068cc0196f0065b80296b00a5a801967006598019630065881195f0365780795b00e5680795700e558119530365480194f0065380194b006528019470065180294300a5081393f0124f80b93b02a4e80b93702a4d8139330124c80192f0064b80992d0021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c7a05200213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081d00206c0081900205c0081500204c0081100b5bc02d6b00b59c02d6300b1bc02c6e00b1b402c67ae919402c6300b18811c5f01f16c07c5a01f15c07c5602714c02b6700ad9aba365046d7ec035e01ed6c03b5a01ed5c03b56026d4ea135200ad3c02b4e00ad3402a6f00a9ac02a6700a98c0ba5f01e96c07a5704694c09a4f02e92c0ba4702690c09a3f9848f40ba3b0128e40ba37af88d409a330128c40196f00a5ac0196700a58c0195f01e56c0195704654c0194f04e52c0194702650c0193f0064f41393baf44e4019370064d4099334e84c40192f02e4ac0192738c48c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c008531e41480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02d6f00b5ac02d6a00b59c02d6600b58c02c6f00b1b802c6b00b1a802c6700b19802c6300b18807c5f01f17808c5d00adbc02b6b002d9c02b6301ed7c08b5d00ed6c03b5a00ed5c03b5601ed5402b5300ad3c02b4d00ed2c03b4a00ed2402b4700ad1802b4500ad1002b4300ad0402a6f00a9ac02a6700a98c07a5f00e96c07a5900e95c07a530369440da4f02a9340da4b0129240da4702a9140da430129040fa3f0228ec08a3703e8cc0196f00a5ac0196700a58c0195f00e56c0795900655c079530365440194f0065340d94b056524019470065140d9430365040193f0224ec019370564cc0192f0564ac0192703e48c0086f0021ac0286a00219c0086600218c0085f0021780085b0021640085700214c078520021447805000213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081301f5bc08d6b01f59c08d6300b1bc02c6e00b1b408c5f01f16c07c5a01f15c07c5602314c00b6f002db800b6d002db009b5f01ed6c07b57026d4c02b4f00ad3802b4d0229bc08a6b02299c08a6302e97c07a5b01e95c0ba5302293c08a4b02291c08a430268fc09a3d0268ec09a3702e8d409a330065bc0896b00659c0896300657c0795b00655c1195300653c0894b00651c089430064fc0993b0064dc099330064bc0b92b00649c0b9230021bc0086b00219c0086300217c0085e00216c0085700214c0c85200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6d00b5ac02d6900b59c02d6500b58c02d6101f1bc03c6d02b1ac0dc6901f19c03c6502b18c0ac6100b17c02c5b00b15c02c5300adbc02b6d012dac04b6900ad9c02b6500ad8c02b6100ad7c02b5b002d5c02b53022d3c07b4b01ed1c0bb4301a99c06a6601a99402a5f00a96c02a5a00a95c02a5600a94c0aa4f02a93804a4b01e91c04a4303e90802a3f0128ec06a3a01a8dc06a360128cc0196f0065b40a96b03e5a4019670065940a96302a5840195f00a56c0195700a54c0194f01e52c0194704650c0193f0224ec0193702e4cc0192f02a4ac0a92900649c0492303e4840086f0021b40086b0021a400867002194008630021840085f00216c0285a00215c0085600214c0084f0021380084b00211c0084304a1080083f0020ec008370020cc0082f0020ac0082900209c008230020840081f00206c0081700204c08e7e00b9f407d7d0235e407d750475c402c7e00b1f402c6e0231a402c6200b18407c5a01f1580fb7d022de408b7503edc402b6d032d9401a7d0229e801a790229e001a760069d401a7400a9a801a6600697811a5202292801a460068f80fa320065f80197d0065f00196e00a5a8019660065881195e00e568039560465480194e00a528019460065080493e02e4e80b9360124c80192e0224b40087d0021e4008750021c40286a0021980085e032148008290020840081d0320680081901606000816002054008140020440fa4c02a9100f93c0124b0128280020900581800205001a4c0229000fa300125300a93803e4c01281800205002a6a00699801a5e04694808a4a00691801a3e03e8c80196e00a5a8019660065881195e01e568079560465480194e00a528019460065080f93e04a4e81293603e4c80192e0224b40186a00a1981185e01614800829016084008160020540081400b5bc02d6b00b59c02d6300b1bc02c6b00319c02c6302317c07c5b01f15c11c5300adbc02b6b00ad9c02b63046d7c07b5b01ed5c0fb5303ed3c08b4b022d1c0fb430069bc01a6b00a9a801a6700699801a6300697c01a5e00696c01a5700694c11a5200693c01a4b02292801a4700691801a430068fc01a3e0068ec01a370068cc0fa320065bc0196e00a5ac0296a00659c0196600658c0196204657c0d95e01e56c0395a01e55c0395604654c0d95200653c0194e00a52c0294a00651c0194600650c0194203e4fc0493eadc4ec0a93aad84dc0a93603e4cc049320064bc0192e0224b40086f0021ac0286a00219c0086600218c0085f0021780085b00215c008531d41480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082900209c008230020840081f0020740081bad40680081901606000817002058008150020500081300204402d6fae95b802d6d01f1bc03c6d0231aeb246901f19c03c6504718ebb46100b17c02c5b00b15c02c5300adbc02b6e00adb402b5f00ad7802b5bae8d6402b5300ad4802b51022d3c07b4b01ed2807b4701ed1811b4303e9beb926d0229ac04a6902299c06a6503e98c04a6100a97c02a5d00a96c02a57a3c95402a5304693c07a4b01e91c0fa4303e8fc08a3b0228dc0fa330065bc0196d0225ad5b16900659c01965ae058eb416100657c0295b00655c0295300653c0794b00651c119430064fc0893b0064dd481330064bd1412b00649c0f9230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c740420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b59c02d6300b19c02c6602319407c5f01f17808c5d00adbc02b6b00ad9c02b63002d7c03b5b00ed6803b5700ed5807b5301ed1c07b4601ed1402a6f00a9ac02a6700a98c07a5f00e96c03a5701e94c08a4f01a93408a4b01292408a4701a91408a4301290408a3f0228ec08a370228cc0196f00a5ac0196700a58c0195f00e56c0195701e54c0194f0065340894b05652401947006514089430225040193f0224ec019370224cc0192f03e4ac0192703e48c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085301e1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c07d6900b58402a6a00699801a5e01e94801a4e4c89091323a0068d80196e00a5a8019660065880795e00a5680295600a5480294e00a5280894600a5080493e02a4e80a9360124c80192e0324b40286a0021980085e01e1480082d0020940081d0020640081500204402d6f0235b802d6d00b1bc02c6d01f1ac07c6900b19c02c6500b18c02c6100b17c02c5b01f16402c5700b14c02c5100adbc02b6d00adac02b6900ed9c03b6500ad8c02b6100ad7c02b5d00ad6c02b57022d5402b53002d3c03b4b00ed2803b4700ed1807b430329bc0aa6d0329ac04a6903299c0aa6503298c04a6100a97c02a5b00a95c02a5301e93c03a4b00e91c07a4303e8fc08a3b0228dc0fa330065bc0196d0325ac0c96900659c0196503258eb116100657c0295b00655c0295300653c0394b00651c079430064fc0893b0064dd471330064bd1212b00649c0f9230021bc0086d0021ac0086900219c0086500218c0086100217c0085b00a168008570021580085300213c0084e00212c0084700210c078420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc07d6b00f59c02d6300b1bc02c6e02b1ac0cc6a02b19c0ac6600b18c02c6202b17c09c5e00f16c03c5a00f15c03c5602b14c0dc5200adbc0bb6b022d9c02b63002d7c03b5b00ed5c0bb5301ad3c03b4d01ad2c04b4900ed1c03b45012d0c04b4100a9bc04a6b03e9a80aa6702a99802a6302a97c0aa5e00e96c03a5701294c0da5201a93c06a4e01a93406a3f0128ec06a3a01a8dc06a360128cc0196f0465ac0196700a58c0195f00e56c0195703654c0194f0065340a94b02a524019470065140a94303e5040193f0224ec0193702e4cc0192f02a4ac0a92900649c0492303e4840086f0021ac1286a00219c0086600218c0085f0021780085b00215c0085304a1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082900209c008230020840081f00206c0081700204c02d6f01f5ac03d6700b58c02c6f0471ac08c6700b18c00c5f00f16c03c5703714c02b6f03edac11b6700ad8c0db5f00ed6c03b57036d4c0fb4f022d2c08b4703ed0c01a6f0069ac11a6a00699c01a6600698c01a5f00697801a5b00695c01a5303694801a4f00692c08a4a00691c01a4600690c01a3f0068f801a3b0068dc01a3303e8c80296f00a5b81196b0325a8119670325980296300a5880195f0065780195b006568019570065580d9530265480194f0065380394b00e52801947006518019430065080f93f0124f81593b02a4e81593702a4d80f9330124c80192f0064b80892d0021bc0086b06a1a8008670021980086300217c0085e00216c0085700214c1585200213c0084b00211c008430020fc0083b0020dc008330020bc0082b0020a40082700208c0082100207c0081d00206c1581a0020640581800205c008160020540081400204c0081100b5bc07d6b00f59c02d6300b1bc02c6e0231aeb246a04719eb046600b18c02c6203717eac45ea7517402b6f046dac08b6700ad8c03b5b00ed6814b5900ed5c03b56036d4e9d35100ed1c03b4600ed1402a6f03e9ac11a6700a98c0da5fa1897403a5b00e95e7925503694c08a4f01a9340fa4b0129240fa47abc91408a430129040fa3f0228ec08a3703e8cc0196f0465ac0196700a58c0195f00e56c0195703654c0194f0065341594bab852401947006514089435605040193f0224ec019375144cc0192f4444ac0192703e48c0086f0021acc206a00219c0086600218c0085f0021780085b00215c008531cc1480084f0021340084b00212400847002114008430021040083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f02317400c5b00316803c5700f15803c5500adbc02b6e01edac07b6a01ed9c07b6600ad8c02b6200ed7c03b5e022d7400b4f002d3800b4d00a9bc07a6b01e99c02a6300e97c03a5b00e95c03a5302693c08a4b02291c09a430268fc09a3d0268ec04a390268dc0aa350268cc04a310065bc0796b00659c0296300657c0395b00655c0395300653c0894b00651c099430064fc0193d0264ec139390064dc019350264cc099310064bc0b92b00649c0b9230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083d0020ec008390020dc008350020cc008310020bc0082b00209c0082300207c0081b00205c00813026d3809b4201e9a801a6600697803a5200693809a4202a8e801a3600a5b80796a01e5980296200e5780395a00e558039520265380494a012518099420064f80393a0064d8019320064b80a92d01e1a800866002178038520020b400825002074008190020540081100b5bc03d6b00f59c02d6300b1bc07c6b01f19c02c6300f17c0bc5d00316c03c5700f15403c5300adbc02b6e01edac07b6a01ed9c07b6600ad8c02b6200ed7c03b5e00ed6c03b5a00ed5c03b5600ed4c03b52026d3c09b4e012d2c04b4a02ad1c04b46026d0c09b4200a9bc04a6b01e99c02a6300e97c03a5b00e96803a5700e95803a5302693c09a4e01292c0aa4701290c09a4200e8fc03a3e00e8f40196f01e5ac0196700a58c0195f00e56c0195700e54c0194f02e52c0194702650c0193f0064f40a93b02a4e4019370064d40a933aac4c40192f02a4ac0192701248c0086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c02d6f00f5ac03d6700b58c02c6f01f1ac07c6700b18c03c5f00316c03c5700f14c02b6f01edac07b6700ad8c03b5f00ed6c03b5700ed4c09b4f02ed2c0bb47026d0c01a6f0069b801a6b00699c01a6300a98801a5f00696c03a5a00695c01a5600694c01a4f00693801a4b00691c01a4302690801a3f0068ec0ba3a0068dc01a360068cc0296f00a5b80796b01e5a80796701e5980296300a5880195f0065780395b00e56801957006558019530065480194f0065380194b00652801947006518099430265081393f0124f80b93b02a4e80b93702a4d8139330124c80192f0064b80392d0021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081900205c0081500204c0081100b5bc03d6b00f59c02d6300b1bc07c6b01f1a807c6701f19802c6300f17c03c5e05317403c5700f15403c5300f14802b6f00adb803b6b00eda803b6701ed9802b6300ad8803b5700ed5803b5500ed3eac34e00ed3402a6f01e9ac07a6700a98c03a5f00e96c03a5700e94c09a4f02e92c0ba4702690c03a3f00e8f403a3b0128e403a37aa88d403a3300e8c40196f01e5ac0196700a58c0195f00e56c0195700e54c0194f04e52c0194702650c0193f0064f40393baa44e4019370064d40393300e4c40192f02e4ac0192738448c0086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020f40083b00e0e8008390160e0008370020d8008350020d0008330020c40082f0020ac0082700208c0081f00206c0081700204c02d6f00b5b807d6b01f5a807d6701f59802d6300b58802c6f00f1ac03c6700b18c03c5f00f17403c5b00f16403c5700f15403c5300f14402b6f01edac07b6700ad8c06b5f01ad7404b5b012d6406b5701ad5406b53012d4403b4f00ed2c00b4700ed0c02a6f00a9b804a6b01e99c02a6300a98803a5700e95803a5500e93c03a4b00e92803a4700e91803a4301a8fc04a3b01a8e806a3701a8d804a330065bc0796b00659c0296300657c0195d02a56c0f95900655c0195502a54c0a95100653c0394b00651c039430064fc0893b0064dc0b9330064bc0a92b02a4a40192701248c0f9210021bc0086b01e1a8008670021980086300217c0085d00216c0085900215c0085500214c0085100213c0084e00212c0084700210c038420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081303e9300aa4403e4f00492c0160600081400693003a4003e8c00494c02a4e00f93000b5bc03d6b00f59c02d6300b1bc07c6b01f19c02c6300f17c03c5b00315c03c5300adbc07b6b01ed9c02b6300ed7c03b5b00ed5c03b5303ed3c08b4b022d1c0fb430069bc01a6e0069ac01a6700698c02a6200697c01a5b00e96801a5700695801a5300693c01a4b02292801a4700691801a430068fc01a3e0068ec01a370068cc0fa3200a5bc0296e01e5ac0796a01e59c0796600a58c0296200657c0195e00e56c0395a00655c0195600654c0195200653c0194e02252c0894a00651c0194600650c0194203e4fc0493ea984ec0a93aa944dc0a93603e4cc049320064bc0192e00e4b40086f0021ac0786a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020740081b002064008170020540081300204402d6f00b5b803d6b01f5a803d6700f59802d6300b58802c6f00f1ac03c6700b18c03c5f00f17803c5d00adbc07b6b01eda807b6701ed9802b6300ed7c03b5ea78d7403b4f00ed3803b4b00ed2403b4300ed0aa234100a9bc07a6b01e99c02a6300e97ea725d00e96c03a5900e95c03a5500e94c04a5100e93e8524d00e92c03a4700e91403a4303e8fc08a3b0228dc0fa330065bc0796b00659c0296300657c0195d00e56c0395900655c0195500e54ea415100653c0394b00651c039430064fc0893b0064dd441330064bd1012b00649c0f9230021bc0086b01e1a8008670021980086300217c0085e0021740085c00216c0085900215c0085500214c038520021440585000213c0084e00212c0084700210c038420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc03d6b00f59c02d6300b1bc07c6b01f19c02c6300f17c03c5e02317402b6f01edac07b6700ad8c03b5f00ed7809b5d052d7003b4f00ed3803b4d00a9bc07a6b01e99c02a6300e97c03a5b00e95c03a5302293c08a4b02291c08a430268fc09a3d0268ec09a3702e8d409a330065bc0796b00659c0296300657c0395b00655c0395300653c0894b00651c089430064fc0993b0064dc099330064bc0b92b00649c0b9230021bc0086b01e1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b59c02d6300b1bc02c6b00b19c02c6301f17c03c5b00f16803c5700f15800c5300ad9c02b66026d9407b5f01ed7809b5d01ed3c07b4e01ed3402a6f00a9ac02a6700a98c07a5f00e96c03a5701e94c09a4f02692c09a4702690c09a3f0268f409a3b0128e409a3702a8d409a330128c40196f00a5ac0196700a58c0195f00e56c0195701e54c0194f02652c0194702650c0193f0064f40993b04e4e4019370064d4099330264c40192f02e4ac0192702e48c0086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085301e1480084f00212c0084700210c0083f0020f40083b0020e4008370020d4008330020c40082f0020ac0082700208c0081f00206c0081700204c07d6900b58401a6d00a9a801a6600699401a5e01e94813a4a00691801a3e3808c80196e0065b40296a006598019650065900196201e5780295a00a558029520265380294a00a518029420124f80a93a02a4d8049320064b80c92d00a1a800866002178078520020a4008210020740c81a00206405818002058008150020500081100b5bc09d6e00b5b402c6f00b1b407c6b01f1a402c6700b19402c6300b18402c5f00b16c07c5900b15c02c5300b14402b6f00adb403b6b00eda402b6700ad9402b6300ad8402b5f00ad6c09b5900ad5c02b5300ad4407b4f00ed2c03b4a00ed1c03b46002d0c0ba6f02a9b40ca6b0129a40ba6702a9940ca6301298402a5f00a97402a5b00a95c0ba5500a94c07a4f00e92c03a4701e90c09a3f02e8ec0ba370268cc0196f0065b40c96b0325a4019670065940c963a805840195f0065740295b00655c0195500a54c0194f00e52c0194701e50c0193f04e4ec019370264cc0192f02e4ac0192737848c0086f0021b40086b0021a400867002194008630021840085f0021740085b00a16800857002158008550021500085300213c0084e00212c0084700210c078420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c00813 19 524287 7 127 11 2047 22 4194303
def cc_40_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf501f481f401f381f301e026e000db89db80da82da80d982d882c723c700c602c600c502c500c481c401c400bd0ebd00bd00bc81ba05a6a785c24d7112760024 0x2cc1343f44e006a4c0124800081400f5a402d61998d39ed342b8092adf2460128fade23db488d404a3200a5b80296a00a5980296200e5780295a00a55802952b745380694ab7051a67142b6c4dad21350124b80492d00a1a80086600217803852002076da01a00206405818002058008150020500081100a9b00ca6403697003a545908d2ca130b5049005828002092d613c012482d42400125000093c0124b003d6900b58401b6e00ada802b66006d8801b5e00ed6803b56006d4a6a34eb60d2806b46b5cd0a5524a8d491ad223e3a88f6d514ab4c5180493e0124f40492eb484a404922b2c486c812000a1a800866002178038520020f4008390020d4008319948f2d0134b388d0c8124b304f2c612400f16402c519948faca232012534029450124eac5136b244b80492d00a1680085600213803842b184c004a40320502c51240021300584000f5a402d61990d3804b42b3c93acd2420128f404a3a0128dacb235b208d00296e00a5a80296600a5880395e0125741195c00a5680295600a5540295400a54ac714e01252ac41460125080493e0124f4ea12e0124b40286a0021980085e00e1480081d0020640081500204402c5f00b16c03c5900315c02c5300b14402b5f00ad6c02b5700ad4c03b4f00ed2c03b4700ed0c02a5f00a96c02a5700a94c03a4f00e92c03a4700e90e6323f9488ee342377a08cc0195f00a56c0295700a54c0194f00a52c0294700a50f1213fc344ef01137ba04cee112fb644aed1127b0c48c0085f00216c0285a00215c0085600214c0084f0021380084b00211c0084300e1080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00f5b802d6d00b1bc02c6e00b1b402c5f00b17802c5b00f16402c5300b14802c5100edbf2e36d00edac03b6900ed9c03b6500ed8f2d36100ad7c02b5b00ad5c02b5300ed3c03b4b00ed1c03b4300e9bf2b26d00e9ac03a6900e99c03a6500e98c04a6100a97c02a5b00a95c02a5300e93c03a4b00e91c03a439888fe5123b8cc8dde72330065bc0396e0065b40196c00e5ac0396900659c0196500e58c03962c50586c216000657c0295b00655c0295300653c0394b00651c039430064fd6113b0064dd491330064bd1512b00649ce51230021bc0086e0021b40086c0021ac0086900219c0086500218c038620021840586000217c0085b00a168008570021580085300213c0084e00212c0084700210c038420020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081300b5bc02d6b00b5a802d6700b59802d6300b1bc02c6e00b1ac02c6a00b19c02c6600b18c02c6201f17c07c5e02717402b6f002dac02b6700ad8c02b5f00ed6c03b5a01ed6403b5700ed5807b53026d4402b4f00ad3402b4b00ad2802b4900ad2003b4700ed1803b4500ad0c02b4100a9bc02a6b00a99c02a6301e97c0ba5d00e96c03a5701e95407a5302e93c0aa4d03692c04a4902e91c0aa4503690c04a410268fc0ba3b02e8dc09a330065bc0296b00659c0296300657c0395b00655c0795300653c0194d03652c1594900651c0194503650c0d9410064fc1393b0064dc099330064bc0b92b00649c159230021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c0785200213c0084d00212c0084900211c0084500210c008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c00813026d3809b420069b802a6201e96801a5600693809a4202a8e801a3600a5b80296a00a598029620365780395a00e5580d9520265380494a012518099420064f80993a0064d8019320064b80a92d00a1a8008660021787d0520020740081900205400811 16 65535 7 127 11 2047 22 4194303
def cc_40_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0e68099064878b1e2c08a062808a020c77d19e837a01e807221c4167299c0650994065017872ec0b412c04b002b04ac029080e60204002 0x300240bfc532ef124bf45300296c03657002954bdc4f2f21340320600081400a5b00d96400a552f613cbc44d0168180020500094400a5b2f7164bd8570029545904d2eb01800205003c5900b1440285a0021580084e00e108c8130b8c4b2ce12000a5b2f2164bc4570029540124f2ed12cba806000814b184c003c5900b146ed13abbc4dae312e85c4880285a0021580084e00e10aed1340024900296c0325901695c00a552eb13cba84d00081400f5a402d61be0936ec24abf891afc245b888facd23200a5b80296d00a5b00296a00a59afb1650325900296200e57afa15d0465700295a00a5580295500a55002952be453af814d0124faf513dbd04f26713abcc4daf0135bb84d00493253c4baec12d00a1a80086600217803852002076e901a0020640581800205800815002050008110128e2e514cb944d2e3134b5849003d6900b58404b4a8dcd1801a6e00a9a802a6600698801a5e00e96803a5600694ae724e01292ae624601290804a3e0128f6e414eb885080493ab784e4049360124c404926b6c4940286a0021980085e00e1480082d0120a8008290160a00082600209400824002084fd124012902d014c 14 16383 6 63 11 2047 22 4194303
def cc_40_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d064bc2e5c032b0392834702638011b018c01c481923028e0337101b404d80268043400120808a0645001f830ec105e182f0016810b00458002c001481804a000020000 0x269732225400a5f00c9740465b002964c8453320144c7c4f00892c0160600081446092004a400068f003a380068d003a30c705200494002a4d0058380020d3181340129700a9340024931c24c02a9131b13c0124b00581800205001a4c00e92001a4400e901172383ac8c00494c02a4e317130c604f0009240160a000824012933172440465b002964c584f00a92c00b5bc02d6b00f5a400d6700b58c02d6100b1bc02c6b00b19c02c6300f17c03c5b00f15c03c5300adbc02b6b00ad9c02b6300ed7c03b5b00ed5c03b539acd3e5634b8f0d1def3430069bc01a6e0069ac02a6a00699c01a6600698c02a6200697c01a5e00696c03a5a00695c01a5600694c02a5200693c01a4e00692d6224a00691c01a4600690d4e2420068fc01a3e0068ed1623a0068dc01a360068cce92320065bc0196e00a5ac0296a00659c0196600658c0196200657c0195e00a56c0295a00655c0195600654c01952ca853c0994ec9c52c0894ac9051c08946c7850c09942c744fc0493ec684ec0a93ac644dc0a936c544cc049320064bc0192e00e4b40086f0021ac0286a00219c0086600218c0085f0021780085b00215c0085300e1480084f00212c0084700210c0083f0020ec008370020cc0082f0020b40082b0020a400827002094008230020840081f0020740081b0020640081700205400813002046e514c0021300584000f5a402d61006db802b6a00ad9801b62006d7803b5a00ed5801b5258cd3af834d9a88f404a39c4c8d404a31c4452b10149c1851af8141c184db0f135b904bacf12200a1a800866002178038520020f4008390020d400831bfc4d2fd14401a93004a400021300584000f5a402d61c4493b1024dc14916ec242b808ead523600a5b80296a00a5980296200e5780295a00a55802952c3c51b051450124f80693ac384d80493258c4baec12d00a1a8008660021780385200207400819002054008110129300084cc1010003c5900b1440285a0021580084e00e10806a4cc1c5300084cc0c10003c5900b14404a4d00e9170713ec004c80492a0124980285a0021580084e00e10800a4cc1c5000094cc109330324000213003d6900b58401c6e00b1a802c6600718801c5e00f16803c5600714b0534e53cd370c24ec2c9370a24c01292406a45c2490804a41c209030614ebe45370613ec144e6fe132bf04c6df12ab4c4980286a0021980085e00e1480084e0021340084c00212400845c0810800841016102c6124 17 131071 8 255 11 2047 22 4194303
def cc_40_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc6fcb2292f15a714a2011f10d090c810986078407800780010d01000081008000800001 0x2d6f00b5b802d6d00b59c03d6500b58c02d6200b19c02c6600f19402c5f00b17802c5d00adbc02b6b00ad9c02b6301ed7c03b5b00ed5c07b5301ed3eb234d01ed2c07b4901ed1c07b4501ed0ea134100a9bc02a6b00a99c02a6301e97c03a5b00e95c07a5301e93e8924d01e92c04a4901e91c07a4501e90c04a419b08fe5723b9108ddf92330065bc0296b71c5a40196700a58c0296100657c0395b00655c0795300653c0194d01e52c0794900651c0194501e50d891410064fd6713b0064dd521330064bd1912b00649cec1230021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c0785200213c0084e0021340084c00212c0084900211c0084500210c07842002104058400020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c0081302292801a460068f80fa3200a5b80296a00a5980296200e5780395a00e558039520065380394a006518019420124f80a93a02a4d8049320064b80892d00a1a800866002178038520020741081a00206405818002058008150020500081100b5bc02d6d00b5ac02d6900b59c02d6500b58c02d6100b1bc02c6d00f1ac03c6900b19c02c6500b18c02c6100b17c02c5b00315c02c5300ed9c03b6600ed9402b5f00ad6c02b5a00ad5c02b5600ad4c02b4f00ed2c03b4a00ed1c03b4600ed0c08a6f01a9b408a6b0129a408a6701a99408a6301298402a5f00a96c02a5700a94c03a4f00e92c03a4700e90c08a3f0228ec08a390228dc08a3303e8c40196f0065b40896bcbc5a401967006594089630225840195f00a56c0195700a54c0194f00e52c0194700e50c0193f0224ec019370224cc0192f03e4ac0192703e48c0086f0021b40086b0021a400867002194008630021840085f00216c0285a00215c0085600214c0084f0021380084b00211c0084300e1080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204c02d6f00b5ac00d6700b58c02c6f00b1ac02c6a00b19c02c6600b18c03c5f00f16c03c5a00f15c03c5600b14c02b6f00adb802b6b00ada802b6700ad9802b6300ad8803b5f00ed7802b5b00ad6802b5700ad5802b5300ad4803b4f00ed3803b4d00a9bc02a6b00a99c02a6300e97c03a5b00e95c03a5302693c09a4b02e92409a4702690c09a410268fc09a3d0268ec04a390268dc0aa350268cc04a310065bc0296b00659c0296300657c0395b00655c0395300653c0994b00651c099430064fc0193d0264ec139390064dc019350264cc099310064bc0b92b00649c0b9230021bc0086b00a1a8008670021980086300217c0085e00216c0085700214c0385200213c0084b00211c008430020fc0083d0020ec008390020dc008350020cc008310020bc0082b00209c0082300207c0081b00205c0081302ad380bb420069380ba4202a8e801a3600a5b80296a00a5980296200e5780395a00e558039520265380894a022518099420064f80393a0064d8019320064b80a92d00a1a80086600217803852002074008190020540081100b5bc02d6d00b5ac02d6900b59c02d6500b58c02d6100b1bc02c6d00f1ac03c6900b19c02c6500b18c02c6100b17c02c5b00315c02c5302adbc06b6d02adac09b6902ad9c06b6502ad8c09b6100ad7c02b5b00ad5c02b5300ed3c03b4b00ed1c03b4300e99c03a6600e99402a5f00a96c02a5a00a95c02a5600a94c02a4f00e92c03a4a00e91c03a4600e90c0aa3f02a8f804a3b02a8dc04a3302e8c80196f0065b40a96bcb05a4019670065940a96302a5840195f00a56c0195700a54c0194f00e52c0194700e50c0193f02e4ec0193702e4cc0192f02a4ac0192701248c0086f0021b40086b0021a400867002194008630021840085f00216c0285a00215c0085600214c0084f0021380084b00211c0084300e1080083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204d6625854494001a4c00e92001a4400e9032915802654008944c8c51002a6c0329900da5c002490058280020932925c0229532813c0264b32635cc94d4001a5c00e96001a5400e941652485409000995c0225232214000217005850c8c53000924 16 65535 7 127 11 2047 22 4194303
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_25 (Nat.sub p 800)) (cc_40_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_40_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_40_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_40_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_40_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_40_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_40_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_40_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_40_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_40_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_40_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_40_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_40_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_40_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_40_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_40_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_40_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_40_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xc5bcbcb4d84db6c26c396169b0936e2a53f284b99413cc54a5e4ad73256a18a947c8ca663e9531f2998f944c7c9e62a50f1527f8da4cc6c9e62a4ef1526f8c13cc592262c4f31526761161c4d1ad864ff0e49d8724dc38a361c4dac32778124ec0926e049330248581240c1ca06044fb0227381a4cc0d2060410ac326f7fa40bfca65d291afd29974a45ba4b2dd2576e929d7494dbd8b25ec572e927b7493cba49b5e2592f12b974935bbc9b5d24d2ed2697492dba89e5d44d2e903561933b89275c491ae52697114eb8c9a5c450ac325f6d24ab69235b48f6da29d6d146b689b5b406ac32576934ab49a15ac4f2d22956a240b48a35a44a6c324f68134b112759c8d2c44856613cb111ad928cac925d62234b10a758c4c2c524962146b0c91d84580018af5eb5eafc98d7a8d6bd27200b5bad230d68d66b44db5a163ad49dd6a4deb50355a161005abd5d1aab12c357466ab922d5c5240169f54b4eaac98d528d6a927200b4ba912ed4a4eea526f52151005a3d351569a6d550161a69b3534d7a9a6bb4e131a691ad344e4016874a25ea512752c5069448d4a1290052dd171868b6db45b61a2daad1658e8c29746147a2cb080295e828d544161a0a33504d76826ab41349a09a2d045240149f3ea4e9fca0cfa91a7d25200a4b9d9aececd467669b3b94b9dca3cec5440148f3a1619b9334dc97a6e49d381419b9234dc4a4014872cd6b98cb8cc84f6642733213599098cc84a6654793212198cb84b359e596d530161965b34b2d7a596a52d56b96d384b559e5927200a3f91ab5ca45c65326b2992994c92ca45c246acf2756b93cb849d59e4669d261619193348c97a47ad72427091eb3c8c4a401476fdd6b8fc9f47e4e63f265201308fc194691c23d2b91a1718d4a6c6a532352831c24c8d496c6c5023524b1a1707eeb3c644e5fb8d4fdc5287ab5c589c22c2f91617087ab3c544f21e2d70f167878afc4a9b2252790f15b88f3c43c55e212b90fa6487c9e43c54dfb282fe45b858b6c2c5b2162c30b92d85c92c2c581fc8af09d6984caf3f856e108c3081597f0abc155aa0d2c10556682a35415199fc29f0425d7f0a5c0d5a1fc28f0215c7f52abfa5a9fd2ccfe95e7f4aebfa4f5fd26afe1437eca00028ddc9ad6f956e7c8b73e45a5f5ad8f91627ccb03e4189e84f8f81347a0b8bdc4d1e9272f49297a492bd44a5e9248f4170726b3bcc585c94ccf195378c2d392991c94bcf00427252e392951dbad6ee17076eb3b92939d6ad6eba7075cb83ad59dc9252e545b748b0ba4581ca8aee7d6973caf39456dca296e596a72cb339450dc925000a336bab4b8d9e5ae69ee26796b9a5b7f9e5c0ad2e01656fd2835cd1dbbcf2de5696ed1c35cd0db247ed923b6da2c36c501b246ed9a546cc943648cdae2bcd714e6b8a335c4d8012b6d0b4f685a5b52575a9252d4250685a3b4add1a5470d0b43684a7342519a126c0094b67ca2ad2d3d9d26ab4b4b668aeb34555974a0cb95d65cae2d2d1d93470c993564c9a2d2d0d8a69ec534b6392831c5718a68ec5a3862c9a314d0d692d4c0a3f6051db0b1c185280c0a376093e3044a181466b49665fd282fcd156929eb494e5edaead251d6928cbc2505c62b2ec941716acb93445c92a2e4911712bcb493f5ae2d2d6d696d4a0b5b565acab2d24dd6926c00943552b5ac65356328ab213458c94ac49c154aceaa36757d382bd5d9546beaa357550b52a8599542bcaa152556b5aac5c155aceaa1360049da375ad4f49aa7a4553c972949c14a2faa596252c312945f11bace8dc6751abb28c5511b8be8dc5750c9a236dad412688db5b4f93827c5f13c6ec9e13446da9a365a9394e09bd654dc3d23659d1b2cc9a2704c73b2649c131aec8d95f46caf23655d2c2c89613446ca924b5ad286e094170496b3a4a9a9254b48d936486b5a445f121ace8d92d4793823c5f11cace8e15646c0d0024cceead68b93d45c9aa2c9c0eeace7746744d382255d8ee8be77457436b5a1c9c10dace7734e422b5a144d1094e0845673b9a120b5ad05ace7724a3b8b51dc598ee2bc771523eeb59f8df0fd2707e1703eeb39dc538f7ad67c1703deb39dc518f2ad679a703ccbe1e559cee284782703beb39dc068012566256b3a91a9d44b8e64e07412439cb11cc5f0c4ace72144312359c4510c48b66fa7037cbe1bb1d8dd28862453362b59b29c0d92f86c567311a71a55acd34f86a16c34cbe1a559cc448462166310af1995accd2e066567310a718b5acc78e06414031cb818b59cc56d462146004918fed3cc146a3fb432fda48fe93c7f4863fa3f1fd1d96c504b829e5c1432d8a016c1307f46e58a642c52e1624a0b10483fa332a9a795a940ad2b8553472a8a71544d87f2863f93b2949b14a058a50283f933285a7142508a10283f92b1fc9193c49480476402372009d9349448026e4ba4a25ca31004bc9528c4012b241a5120d209006248030200939169188b28c4594422c0c10048c80056430452182210c098800464123e20c221040c880036400131fc270021687c2623e03c1e91a8f44e4026b63ac601d80b0ec050752c201357009a78e48d4026863825c0092d8dc0d06c6c2361610092b8d4d240249e012430091f8048ec5e2823015b18e300c055c6029e30143178a00bc1300246e2ca641652e0b24a05904801233149a78aa940550b829347148a70a44d8022b62534f1352809a5704d0b825347128a70944d8022860113b100b38804d8442d4220661000b08216c410ae2001400899876d383d0281d9420ec0a0044ac392b8011230dc2480697c3424a1a02900d29864d400348a17a490bc2480657c032a615a620acb70064bc292dc0192b08db1046d80230621204508c1800649c1e4dc0f16e078b603c060032460cb61065368320f81904c0185305c370060ac0c2c40606e030368181b00c0ca0786c03c120181880c0aa0602600c1180c8f8062c40306201c3600c0c8030360206e00c09804158010840003f 10 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 fullMask g_40 ep_40 817 bds_40 (dagTraceF fullMask rootStock 10 f_40) (cur_40 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_25 : treeBlockF 800 817 (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nj_40_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_7 (fun _ h1 h2 => treeBlockF_at nb_40_8 h1 h2)
theorem nj_40_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_8 (fun _ h1 h2 => treeBlockF_at nb_40_9 h1 h2)
theorem nj_40_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_9 (fun _ h1 h2 => treeBlockF_at nb_40_10 h1 h2)
theorem nj_40_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_10 (fun _ h1 h2 => treeBlockF_at nb_40_11 h1 h2)
theorem nj_40_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_11 (fun _ h1 h2 => treeBlockF_at nb_40_12 h1 h2)
theorem nj_40_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_12 (fun _ h1 h2 => treeBlockF_at nb_40_13 h1 h2)
theorem nj_40_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_13 (fun _ h1 h2 => treeBlockF_at nb_40_14 h1 h2)
theorem nj_40_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_14 (fun _ h1 h2 => treeBlockF_at nb_40_15 h1 h2)
theorem nj_40_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_15 (fun _ h1 h2 => treeBlockF_at nb_40_16 h1 h2)
theorem nj_40_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_16 (fun _ h1 h2 => treeBlockF_at nb_40_17 h1 h2)
theorem nj_40_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_17 (fun _ h1 h2 => treeBlockF_at nb_40_18 h1 h2)
theorem nj_40_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_18 (fun _ h1 h2 => treeBlockF_at nb_40_19 h1 h2)
theorem nj_40_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_19 (fun _ h1 h2 => treeBlockF_at nb_40_20 h1 h2)
theorem nj_40_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_20 (fun _ h1 h2 => treeBlockF_at nb_40_21 h1 h2)
theorem nj_40_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_21 (fun _ h1 h2 => treeBlockF_at nb_40_22 h1 h2)
theorem nj_40_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_22 (fun _ h1 h2 => treeBlockF_at nb_40_23 h1 h2)
theorem nj_40_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_23 (fun _ h1 h2 => treeBlockF_at nb_40_24 h1 h2)
theorem nj_40_25 : ∀ i, 0 ≤ i → i < 817 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := block_join nj_40_24 (fun _ h1 h2 => treeBlockF_at nb_40_25 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 817 → (dagCheckNodeV4 fullMask g_40 ep_40 bds_40 817 (dagTraceF fullMask rootStock 10 f_40) cur_40) i = true := nj_40_25
theorem lb_40 : LowerBin fullMask rootStock g_40 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def wg : List Gate := [⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974162560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3974162560)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3974162560) = g_40 by decide]
  exact lb_40

end PEqualNP.Outside.L_meta_88047

theorem PEqualNP.Outside.L_meta_88047 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3974162560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974162560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88047.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3974162560) 12 PEqualNP.Outside.L_meta_88047.root_lb PEqualNP.Outside.L_meta_88047.wg 17 rfl PEqualNP.Outside.L_meta_88047.wfits PEqualNP.Outside.L_meta_88047.weval
