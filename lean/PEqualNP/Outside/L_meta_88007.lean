import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88007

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

def m_2 : Nat := 0xf000f0000000000
def s_2 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_2 : Nat := 0x100070000000000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_2 : ep_2 = edgePack 0xf000f0000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaaaa
def s_3 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_3 : Nat := 0x22a
def ep_3 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaaaa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcccc00000000
def s_4 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_4 : Nat := 0x44c00000000
def ep_4 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_4 : ep_4 = edgePack 0xcccc00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff0000000000
def s_5 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_5 : Nat := 0x170000000000
def ep_5 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_5 : ep_5 = edgePack 0xff0000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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
def g_6 : Nat := 0x4044404044444
def ep_6 : Nat := 0x400400000000440000040400004004000000000000404000404000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x5500550055005500
def s_7 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_7 : Nat := 0x1100150015005500
def ep_7 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x5500550055005500 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_8 : Nat := 0x40004004400
def ep_8 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_8 : ep_8 = edgePack 0xcc00cc00cc00cc00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf000f000f000f00
def s_9 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_9 : Nat := 0x100070005000700
def ep_9 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_9 : ep_9 = edgePack 0xf000f000f000f00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xaaaa0000aaaa
def s_10 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_10 : Nat := 0x20a0000022a
def ep_10 : Nat := 0x20000000000000000000000008000000280000020a0000020800000200000002200000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaa0000aaaa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccc0000cccc
def s_11 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_11 : Nat := 0x44c0000444c
def ep_11 : Nat := 0x400000000000000000000000004800000008000004080000000800000000000000000000044000004440
theorem epk_11 : ep_11 = edgePack 0xcccc0000cccc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0
def s_12 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_12 : Nat := 0x105000005070
def ep_12 : Nat := 0x402000000000000000000000004000000020000000000000000000001000000000200000105000005040
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_12_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_12_2 (Nat.sub p 64)) (cc_12_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 64 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 64 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 64 (dagTraceF m_12 s_12 5 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff00
def s_13 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_13 : Nat := 0x170000005700
def ep_13 : Nat := 0x400000000000000000000000000000000000000006000000020000001200000002000000140000005400
theorem epk_13 : ep_13 = edgePack 0xff000000ff00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaaaaaaaa
def s_14 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_14 : Nat := 0x2a022a
def ep_14 : Nat := 0x20000000000002a0028000000000008020800000000002002200000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaaaaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x5555555500000000
def s_15 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_15 : Nat := 0x1115155500000000
def ep_15 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x5555555500000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc00000000
def s_16 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_16 : Nat := 0xc044c00000000
def ep_16 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_16 : ep_16 = edgePack 0xcccccccc00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f00000000
def s_17 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_17 : Nat := 0x10f070f00000000
def ep_17 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff00
def s_18 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_18 : Nat := 0x15005700
def ep_18 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400
theorem epk_18 : ep_18 = edgePack 0xff00ff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_18_2 (Nat.sub p 64)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 64 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff0000000000
def s_19 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_19 : Nat := 0x1100170000000000
def ep_19 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_19 : ep_19 = edgePack 0xff00ff0000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff
def s_20 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_20 : Nat := 0x577f
def ep_20 : Nat := 0x28000000000000020800000000000002200000000000005440
theorem epk_20 : ep_20 = edgePack 0xffff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff00000000
def s_21 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_21 : Nat := 0x175f00000000
def ep_21 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_21 : ep_21 = edgePack 0xffff00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x5555555555555555
def s_22 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_22 : Nat := 0x1115155515155555
def ep_22 : Nat := 0x400400000000440000040400004004000000000000404000404000011101000101000000000000000000000
theorem epk_22 : ep_22 = edgePack 0x5555555555555555 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_15, s_15, 5, g_15)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_15
theorem sub_22 : ∀ b ∈ bds_22, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xaaaaaaaaaaaaaaaa
def s_23 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_23 : Nat := 0xa020a002a022a
def ep_23 : Nat := 0x2000200000020000000200000a0008002a0028000a020a0008020800000200002002200000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_14
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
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
def g_24 : Nat := 0xc044c040c444c
def ep_24 : Nat := 0x40040000000044000004040000c004800080008000c0408040c000800000000000000000000044004004440
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_11
  · exact lb_16
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x1fffdfdfe61f 4 15 3 7 6 63 9 511
def f_24 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 1 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 1 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f
def s_25 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_25 : Nat := 0x10f070f050f070f
def ep_25 : Nat := 0x40000000000060000000200000e0008000a0008000000000000000001000200000002000100040005000400
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_17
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
def g_26 : Nat := 0x1010105010305070
def ep_26 : Nat := 0x20402000000040000040400000004000200020000000000000000010101000103000201010105010005040
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 6, g_12)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 6 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff00
def s_27 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_27 : Nat := 0x1100170015005700
def ep_27 : Nat := 0x400400000000600000042000000000000000000000006000400020011001200100002001100140015005400
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff00 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_19, s_19, 5, g_19), (m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_8
  · exact lb_9
  · exact lb_13
  · exact lb_7
  · exact lb_0
  · exact lb_19
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_27 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 21 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 21 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 21 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 21 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff
def s_28 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_28 : Nat := 0x175f0000577f
def ep_28 : Nat := 0x4020000000000000000000000048000000280000060a0000020800001200000002200000145000005440
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 6, g_12), (m_11, s_11, 5, g_11), (m_10, s_10, 5, g_10), (m_21, s_21, 5, g_21), (m_13, s_13, 5, g_13), (m_20, s_20, 5, g_20), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_11
  · exact lb_10
  · exact lb_21
  · exact lb_13
  · exact lb_20
  · exact lb_3
  · exact lb_4
  · exact lb_5
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504404403e33a23811ce02d001 0xa15d4959415549513135685e585d585c3859585578523851385058354c5e835d43554949493a2136685e585d585c38595855885238513850481d5815525c585c3850495038503850645a445633564b4e495a21564939584d3849584538413839381938119347494b7147493b1137384b5847383b5837481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0x145745a3c35d128e516952e145626ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 11 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 11 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 11 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff0000
def s_29 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_29 : Nat := 0x111f0000153f0000
def ep_29 : Nat := 0x42000000000000000000000000e0000002a0000000e0000040c000011100000103000001110000015000000
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_29 : KnownBin bds_29 := by intro b hb; simp [bds_29] at hb
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_29] at hb
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_29] at hb
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_29_3 (Nat.sub p 96)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 105 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 105 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 105 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_3
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff
def s_30 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_30 : Nat := 0x153f577f
def ep_30 : Nat := 0x424000000000002a002800000000040c020800000000103002200000000015005440
theorem epk_30 : ep_30 = edgePack 0xffffffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_14, s_14, 5, g_14), (m_20, s_20, 5, g_20)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_14
  · exact lb_20
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 6 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff00000000
def s_31 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_31 : Nat := 0x111f175f00000000
def ep_31 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_31 : ep_31 = edgePack 0xffffffff00000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_19
  · exact lb_21
  · exact lb_2
  · exact lb_1
  · exact lb_4
  · exact lb_5
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 14 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 14 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def g_32 : Nat := 0x111f175f153f577f
def ep_32 : Nat := 0x42040200000064000004240000e0048002a0028000e060a040c020811101200103002201110145015005440
theorem epk_32 : ep_32 = edgePack fullMask g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 8, g_27), (m_28, s_28, 8, g_28), (m_31, s_31, 8, g_31), (m_26, s_26, 7, g_26), (m_24, s_24, 7, g_24), (m_29, s_29, 7, g_29), (m_22, s_22, 6, g_22), (m_30, s_30, 7, g_30), (m_23, s_23, 6, g_23), (m_25, s_25, 6, g_25), (m_6, s_6, 5, g_6), (m_18, s_18, 6, g_18), (m_7, s_7, 5, g_7), (m_12, s_12, 6, g_12), (m_0, s_0, 4, g_0), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_8, s_8, 5, g_8), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_17, s_17, 5, g_17), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_19, s_19, 5, g_19), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_21, s_21, 5, g_21), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_28
  · exact lb_31
  · exact lb_26
  · exact lb_24
  · exact lb_29
  · exact lb_22
  · exact lb_30
  · exact lb_23
  · exact lb_25
  · exact lb_6
  · exact lb_18
  · exact lb_7
  · exact lb_12
  · exact lb_0
  · exact lb_14
  · exact lb_9
  · exact lb_10
  · exact lb_8
  · exact lb_15
  · exact lb_11
  · exact lb_2
  · exact lb_1
  · exact lb_17
  · exact lb_4
  · exact lb_3
  · exact lb_19
  · exact lb_13
  · exact lb_16
  · exact lb_21
  · exact lb_5
  · exact lb_20
theorem sub_32 : ∀ b ∈ bds_32, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x812a3d8c5d460de306957321a5862ab7ed5656ab2015708ab8055c02a6214c1c9b6b46dba0ca8f2ce7805361817ec8a958492e1ed70cda452521e6b0a14822b800c20001 0x7b6e01ada806b66022d8804b5e03ad6807b56012d4803b4e048d2807b4600ed0806a660164f4059390164d40593101a1980485e01e11804e7e0139f40cd7e03b5f40cd6e0135a40cd6201358410c7d00f1e40cc7500f1c407b7e01edf407b7c01ade807b7901ade006b7601edd406b74032dc807b71056dc007b6e01ada806b66022d8804b5e03ad6807b56012d4803b4e044d2807b4600ed0806a660325f8059790325c8059710785c0059390164c40787e01e1f006866012178078460335f803d7d00f5d403d7200f5a80ed660331d803c750131b803c6a03b19803c6200f17803c5d01edf806b7a01add808b72012db80eb6a01ed9804b6200ed7803b5a00ed5803b5200ed3803b4d00ed3003b4a01ed2415b4800ed1807b4501ed1003b4200ed0403b4001a9d80594900e504059390164c40687601e1b80385600e1180784400f5e80ed760135b803d6d00f59403d6203f1f803c7a0331d803c7204319803c6500f17803c5d01edf80ab7a01edd815b72012db815b6a01ed9804b6200ed7803b5a00ed5803b5200ed3803b4d00ed3003b4a01ed2415b4800ed1807b4501ed1003b4200ed0403b4005a9d80594900e504059390164c4078760121b80385600e1180784400f5b403d6a01359803d6503b1f803c7a0331d803c720131b803c6d00f17803c5d01edf80ab7a01edd80eb72012db804b6a012d9804b6200ed7803b5a00ed5803b5200ed3803b4d00ed3003b4a01ed2415b4800ed1807b4501ed1003b4200ed0403b4002a9d80594900e504059390164c4078760121b80385600e1180784401b5bc06d6b01b59c06d6301b1bc06c6b01b19c06c6302b17c0ac5b02b15c0ac5301a99c06a6601a99406a5f01297806a5b01a96806a5702a95806a5301294806a4f00e93806a4b01a92806a4702691806a4300e9080696b01a58c0a95b02a54c1594b05650c0692b0164a40692301648407d6e0135a804d6601f58808c6e02318808c5e02317409b5d00ed6409b5500ed440eb4d056d1408a660165640595101e1980785e012138078360235bc08d6b02359c08d630231bc08c6b02319c08c6303b17c15c5b05715c0ec53022d9807a6f01e9b807a6d02297c04a5e02296c08a5a02295c1825602294c04a5202293c03a4e02292c08a4a02291c09a4602290c03a420225ac0896304656c0e95304652c119430224ac0592902248c0592101e1980785e01e1180ed6f0135ac0ed6701358c0fc6f03b1ac0ec6703f18c04c5f05716c15c5701314c16b6603e9bc08a6e03a9ac06a6a03a99c06a6603e98c08a6201e95c07a5601e95415a4f00e93815a4b02692815a4702691815a4300e9080e96b03e58c1895b01254c1594b05650c1592b0164a415923016484078660121780784601297009a5805495004a500271f003c7004c9f006a7801a9d009a700485c00787c0235b806d6a01b59808d6202717809c5d01ed7403b5901ed5403b51026d3409b450165640595103f5bc1456b04559c0fd630271bc03c6b02719c03c6302717c03c5b02715c03c530269bc08a6e0269ac06a6a02699c06a6602698c08a6202697c04a5e02696c09a5a02695c1025602694c04a5201e91c07a4601e9141996b03e58c1e95b07a54c0994b0265240394307a5040992b0164a4099230164840ac6f01b1ac06c6702b18c0ac5f01b16c06c5702b14c13b6f01adac06b6704ed8c0fb5f03ed7406b5b01ad5c13b5503ed4c0ab4f05ad2c15b4702ad0c07a6f01e9b807a5f01e97806a5b01e96407a5302294807a5101e93c07a4b05a92807a4701e91807a4301e8fc07a3b01e8dc07a3301a5ac1396301a56c0f95305a52c0a9430564ec1993301e4ac0792301e1b80685601e1380783601f1f80ac7a01f1d811c720131b818c6a01f19804c6200f1781ec5a01f15803c5205add805a7a01298805a5203e5f80597a0325d80597200e5780595a0425580395201e5380594d0525300594a0165240594801e5180594501e51005942016504059400124b4078760121b8078560160580781401f1f80ac7a01f1d80ec720131b804c6a01319804c6200f1781ec5a01f15803c5202add805a720129a80e97e0125e80c9760125c80395e0125681095600e5480794e0125341594c012528049490125200794601251407944012508049410125000492d01e1d80486e01e15807b6c056da007b64056d800786c01f1f815c7a01f1d811c720131b815c6a01f19804c6200f17803c5a01f1641ec5800f15803c5200f14403c50066dd805a720169a803a5a01690805a4003e5f80397a0325d8039720125b80396a02c5980396201e5380394d0565300394a00e5240394801e5180394501e5100394200e5040394000e4b40787601e1b80385600e0580781403f5bc1f56b07559c0fd6303f1bc1c46b05719c0fc6305717c1b45b05715c1a45301edbc07b6e01edac1936a01ed9c07b6601ed8c1736201ed7c04b5e01ed6c1635a01ed5c07b5601ed4c04b5201ed3c03b4e01ed2c0f34a01ed1c07b4601ed0c03b420389981996b03e58c0d15b03054c1594b02850c0793b0164e4079330164c40786601e178078460139f804e7d03f5f80fd7d03f5b804d6903f58804d610571f403c7904f1d403c7102edf40bb750169c805a7004e5f80597d0625f00597a0165e40597801a5d80597501a5d0059720165c4059700225b80596a01a598059620125780595a05a5580495200e5380594a062518039420164e80b93601e1f80787c00f9f803e7d05b5f404d7904f5d404d7103f1f80dc7d03f1b803c6903718803c6103716815c5602edf40bb7502edb40bb650169c805a7004e5f80597d0625f00597a0165e40597801a5d80597501a5d0059720165c4059700225b80596a01a598059620125780595a05a5580495200e5380594a026518039420164e80b93603f9f813e7a04f9d80fe7200f5b803d6d0371e815c760131b804c6d01317803c5901314803c5102edb40bb6502ed740bb550625f80597a02a5d8059720565b80596d0625b00596a0165a4059680265980596502659005962016584059600125780595a0625580495200e5380594a026518039420164e80b93601e1b80786c0175bc05d6e0175b408c6f0231ac08c6702318c08c5f02317408c5b01316408c5706315408c5301314408b6f022dac08b67022d8c08b5f022d7408b5b00ed6408b57026d5408b5300ed4416b4f036d2c18b47036d0c08a6f02299c08a5f02297408a5702e9540ba4f02e91c0ba3f02e8dc05d6f0175b805d6d01b1bc0ac6d01b1ac04c6901b19c06c6501b18c04c6101b17c06c5b01b15c06c5301adbc09b6d01adac03b6901ad9c06b6501ad8c03b6101ad7c06b5b01ad5c06b5302ad3c0ab4b02ad1c0ab4301a9bc0ba6d01a99c06a6501a97c06a5702a93c0aa4702e8fc0ba3703f5bc08d6e05b5ac06d6a05b59c06d6603f58c08d6203f1bc04c6b05b19c04c6301717c05c5e0171740fb6f036dac16b67036d8c18b5f026d740db5b00ed6418b57026d540db5300ed4404b4f036d2c18b47012d0c0ba6f02e99c0ba5f02e9740ba5702e95404a4f02e9340ba4702e9140ba3f02e8dc0fd6f0635ac18d6703f58c09c6f0231b809c6b01b1a809c6701b19809c6302318809c5f01317809c5b06316809c5702715809c5301314809b6f00edac09b6700ed8c09b5f00ed6c09b5700ed4c05b4f016d3805b4d02e9bc0ba6702e97c0ba5702693c0ba4d02691c09a4500e8fc09a3703f5bc18d6b02159c0fd6303f1bc0dc6b01d19c0dc6306317c0dc5b01915c0dc5302edbc0bb6702ed7c0bb5702ed3c0bb470165bc0516e0165ac0596a01659c0416601658c0596201657c0495e01656c0595a01655c0315601654c0495201653c0394e01652c0594a01651c0214601650c039420164ec0593a0164dc0b936d4517f4c45bc9515f14453c1cd7f0135bbe4d5ee6353b84d3ed134bad4d1eb0343aa097e872579ec93e562479248fe1023781856dac15362c52d7f14358c4ec951331c44ac6405f13c15c4804f0dc11c2f03f0800dc0902700407c0003f 17 131071 6 63 11 2047 22 4194303
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x92b145ce616df00ea7a58bab9dc0d4d33564553124171deb3d453b926cc51d6481f33f079c9bcdaa868542df913bd095223eef1f408f70c6362262e11c5064a8176c002e 0x2317c262d88c570f6be1ed5c3da984b4f2d6965ad1c25a188a5f114b62295c452984a4f2d4965a91c2521c623f8a477088ddf9198895b112a64652c24a19193b23266464ac8c91878560909c1e0f83c1308d6f11ada135ac46b396d650f8de1f1b83e3684c5f098bc22dbc45b588b67116c612d7cb5ad96b57096a622d3c45a688b4b0769222d1c4da288b4307682229bc453384a5f174ae2293c452688a4a1148e229185d22be2441747e2e8dc44b591969112c6225848cad84953112961652444a18594123276464cc5c9587866090bc1e1182422078361fade135acb6b384d63138de231b84e3586c6a138ce1b1984e3188c62078be0f1784db783b6b136ce0ed8c1dad96b5a136ae26d581da987b470f68c1ed145d378ba67094be2e95c4d2789a4d1348e2e9141d1f89a372d2d63e58cb4ad8495313296165244ca185941132760e4cc5c9587e7e15cf41f9d8b73903c7a158ec1f1b81e3696c6c078ca0f1881e3083c60098bc0f1741e2a83c521f6fc0ede855bb03b720f6cc0ed943db204b56076aa0ed381da68ba6d0f4ca0e8f45d1a859690b2c2164e41c9887876090dc121781c23038360f0683f9f8573d0ae761fce41f5f856bd07d762dae40f5b81eb683d6c098f45b1d81e3703c6d156f42add825b704b6d0f6bc26d744dae03b590f6a40ed441da804b4e0769212d081da084b40174da2e9945d2e87a550949a2e9142cb4859610b2b216544c4a4849410f0ec1e1b83c360485e0909c1e0d83f3f18e7a0fcec479c84e3683c690f8ca0f1845db687b6507484168e86cbf0597a152ec165c83cb70596d1b2d8165a82cb4859680f2cc165943cb2059620b2c21658024af0595a1b2ac125482c9d0b9360725a1e1d824370485e0f08c1f9f8c73d07e7623ce40f1b41e3483c65078c22edb43db285a720b4b40e9287cbf0397a152ec0e5c83cb70396d2d2d80e5a81cb4839680f2cc0e5943cb203962072c20e58024af0395a312ac0e5481c9d0b9360725a1e1d824370485e0708c0e0583c0a07d6f0fadc1f5ae3ab507d670facc1f58deab10fc6f098d65b19c26318fb6f2d6d65ad9c7db187b5f786ba1ed6c1dac87b570f6aa1ed4c1da884b4f76696e8d1c25a18ba6f174ce1e97c5d2e87a570f4aa1293c5d238ba3f1746e5a5ac7cb18795b0b2b21e54c2ca89894b09286e44edc0998b92b0f0cc121782427078361fcfc139f4273a84e721faec135d426b704d6d078ba0f1641e2a83c51116fc0ede835bb03b72096dc0eda825b303b62096bc0ed7425ae03b5a076b20ed6025ab03b552b6a80ed481da883b50094ba2e9541d1e8ba350b2b2125442c9c839310708c0e0d845b703b6a0d6cc0ed8825af03b5a2d6ac0ed481d1e8ba350727a164e42c9a839310708c0e0d8273f04e7d1fafc3f5f47eb704d691fac4135841e3e83c79078ea0f1c49dbf03b7d2b6f80ede81dbc83b780d6ec0edd435ba03b72076e20edc045b703b6a0d6cc0ed8825af03b5a2d6ac0ed485d3e8ba750747a2e8d46cbf05979272e4165c5a8b805939072621e1f83c3e038460706c135b41eb483d6507ac2231b8463688c5e118a40edb41db483b65076c20ed341da28ba6d174ca165a42cb08786e0706c0f5bc1eb703d6d118de231ac463388c63118be23174462d84c59118aecd154462984c51076d60eda41db383b63076c20ed5c1daa83b4f076960ed1c1da188a6f114da2299c5d3288a5f114ba2295c5d2a8ba4f1748e0e8fc1d1b8896b112c62256c2cac889530b2a23652c6ca18393b072662e4ac1c1b03d6f07adc0f5b436378ac6d0d8d6131a4363386c650d8c613184362f86c5b0d8ae1b14c1db783b6d076be0ed6c1dac83b53076a20ed3c1da583b47076861a9bc5d3686a670d4ca1a97c5d2e86a570d4aa2a93c552383a3f0746e1a5ac2cb4869630b2c21a56c34a98a94b152860e4ec1c998b92b1fade235b8aeb586d6a2bace1b5987eb188d621f8de131acb63384c63078be0f1781e2e83b6f076d60ed9c1db183b5f076ba0ed3c1da583b49076860ed045d378ba67174be2e9745d2b8ba550949e2e9345d238ba450747e0e8dc6cb58d9631b2b6165646ca9859511b2961250c1c9d83933172560e0d87eb7b656b68ace3f58c1e3783c6b078ce0f18c1e2f83c5b078ae0f14c1db7b236e076d60eda81db3b1366076c60ed881daf84b5e076b60ed681dabb0356076a60ed485d378ba67174be2e95c1d2783a470747e0e8f41d1b8ba351b2d63658c6cad8d953072960e50c1c9d85939072660e4c45c95838460706c3f5b826b107b6e0d6d41ad983db104b5e096b412d5825a903b4e1747a2e8d42c9c859311fcfc139f4273a84e721faec135d426b704d6d0f8fc1b1e8363b08c72098dc131a8263304c62098bc13174262e04c5a0f8b2b9160262b07c550f8a813148262884c50096ba0ed644daa83b51094ba2e9545d2687a450b2b2125442ca4859410f0fc12198242b078540709c0e0f83c130fd6e1fac41edb825b504b660f6c412d7845ad07b56096a40ed385d1e8ba350b272164c43c37078560709c0e0f83c1307c6e0d8d41b198463104c5e2d8b41f15826290ba4d0f48a165342ca4859450b2821e1b83c2b0384e0707c1e0982c0b04e7e09cfa3f5f87ebe8fd6e09ad23f58826b087c7e0f8fa1f1f0363d07c790d8f01b1d83e3a86c74278e41f1c5623807c6e0d8d41b198463104c5e2d8b41f158262909b7d076f226dd41db88ba7d174ea2e9343d229397e0b2f24e5c82cb8ab1700b292165043c3f0787c0f0dc1e1581c270383e0f04c1b5bc36b586d670dac61b1bc4e3686c670d8ca0f18c4e2f83c5b138ae0f14c35b386b660d6ca1ad7c25af06b5b0d6b41ad5c55ab06b53096a40ed3c1da706a6f0d4ce2a97c552b83a4f1348e1a8fc351e86a371746a1a5ac34b18a95b152a62652c1ca18693b0b2721a4cc2c988b92b0d0dc1e158341b038340f04c1f5b826b504d660fac4231b8463108c5e118ba26d741dac89b55076a22e9745d2a859590b2a21e17846b788d6b11ace2358c463788c6d078d62319c4e3289c5f078b62715c1e2987b6f0f6dc1edb445af84b5e116b622d6845aba8356116a612d481da783b4e114de2299c5d2f8ba570749e2691c451f88a3d1146e2e8d444b588963232b64654c4ca58394311276164e444998593117256169002d2419964070283f5bc7eb704d6b2dace1358c7eb109c6f078d62719c1e3184c5f138ba2715c4e2a83c531f6de22db8b5b586b6a2d6ce1ad987db188b620f6ae1ed583daa83b4f0769c2e9bc5d3384a5f174ae0e93c4d238ba3f1747a2e8dc5d1a9696b1f2c66256c24a98994b07286984ec2c9ca51330b2622e4ac3ebf0ad7a0faec475c826b718d6a0facc135885dae87b550b4f4129882d2905a5007484168e87cbf0597a272ec165c83caf0595d292b8165682cac859580f2ac165543caa059520b2a2165401ca70594a1328c0e5082c9d0b9360925a1e1f83c330385e0709c1e0d82c0b07814116dc1ada835b308b62096ac0ed385d1e8ba350b2c4125683ebf0ad7a0faec475c826b704d6a09acc135885dae87b550b4e4129a87cbf0497a272ec125c83caf0495d442b81256824ac849580f2ac125543caa04952092a2125401ca70494a1328c0e508249d0b9360925a1e1f824330385e0709c1e0d8240b078141fadeb55ad52b38fd630f8de1f1b83e35a946a0f8ce1f1983e31a74620f8be131783e2da445a0f8ae1f1583e2984c52136de0edac4db383b63136be0ed6c4dab83b53174de2e99c5d2f8ba570f49e2e9343d2387a450747e268dcccb58f963462b68454c3ca5859490f286165044c9d83933172561e1b83c2b0384e0707c1e098673f04e7d09cea139c866bb04d7509adc135b4262e83c59218aa0f1443dbf06b7a0d6ec22dc825b704b6a096cc12d8825af04b5d096b812d683dac95b58096ac1ed543daa04b52096a212d401da71434a0f68c0ed08353b05959092a2164e42c9886876090dc12178242e07846 17 131071 6 63 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5f2a0569470914c900584ed834679a777497701740c740073c1728567ac5a754eaf41b434b42ae727cc1cec0fb50371030102c102c002c00146014001400005 0x7d7e15afb815f026bc87d750fae4135c426b803c7d078f20f1d41e3883c6a0d8cc131781e2e83c55078a41edf81dbedf37c076f40ede41dbc06b76076ea1add01db903b71076e022db81db506b66076c42ad581daa83b4e0769a2e9f43d3a83a3d1746a165e42cb885939072621e1f83c37078560f04c231b8262f03c5a078ac1314835b506b66076b20ed4425a683b490968a0ed04552e8ba551749a2e9142ca4859410f0dc1e1583c1307d7e13afa275f036bd07d790daf01b5d83eba86d740fae4575c6eab808d6e0dad41b59846b10ac7d098f21f1d4263883c5e078ba26df41dbc87b75076e21ada835b304b5e096ba12d381da484b42076822e9f43d3a8ba5d174aa2a9345d22859790b2e2165642ca88787e0f0dc1e1183c1305a6a0b4b4169082d1d0596a0d2cc165681ca7039420b2742e4d8249685a68132d8165a0a4b2059600fafc2b5f6dabe04d790faea1f5c826b884d70b48fa0f1e43e3a83c71176fa1edd42d3504a520b484168e83cbf0597d292f8165e82cbc859780d2ec165d434ba059720b2e2165c044b70596a0d2cc165881ca70594a2b28c0e5082c9d0b9360925a1e1f83c37078560f06c365b02cb40a9640b2c0125706caa5857d09af21f5d426b889c7d078f21f1d41e388bb7d0f6ea0e9082d1d0797e0b2fa365f02cbd059790b2f01a5d82cba869740b2e4165c42cb80896e0b2d41a5982cb10495e0b2b43655824a90593a1726c0e4b43c3f0786e0f0ac1e0d82d3005a58a62d80e5a054b203960072b00e5403c0a0786c07add4d174262cd5455098a20ed545d2e8ba550f0dc1e1783c23078260f0894d5f036bc06d74a4ae01e152b2be84d790faea135c41e3e83c79078ea0f1c45dbe87b750b4e4169c02d3105a5a074941e5f81cbed417c072f40e5e41cbc06976072ea1a5d01cb903971072e0225b81cb506966072c4125781cad51156072a40e4e85c9b0392d0f0fc1e1b83c2b078360702c1e0503e37e346d0d8d6131a4363387c650f8c613184562f86c5b0d8ae2b14c3db7e136d0d6d60eda435b387b650f6c60ed847daf86b5b0d6ae3ed4c55a7de34bb868e2ad0c3d378ba6d0d4ce1e9945d2f86a571549e2e91c5d1f8ba370d2d6165a43cb1859610d2b63e54ec8a58a943ae277404cc5c958786e0f0bc1e1183c1304d6f09adc135b4263584c69098ce1318c263084c57098aa22dbc45b588b67116c622d7c45ae88b5b076b222d5c4daa88b53076a212d3c25a584b4709686229bc453388a5f114ba2295c552a84a4f0948e2e8fc5d1b8896b112c62256c2cac889530b2a21252c24a19193b232662e4ac26b784d6e09ada131bc263684c5f098b613164262984c510d6de26db435b583b690d6ce1ad9435b183b610d6be1ad6c35ab86b530969e12d2c25a384b430d4de2e9b4353386a650d4be1a95c252784a471747e2e8dc34b5859690d2c61658434ad86953092961250ccc9d99933172561a1b83c360685e0908c1e0984eb788d6e13ad61b5a84eb386d6613ac623588263784c6b098ce1318c1e2f83c5d136de0edac55b509b67136cc0ed8c25af84b5e096ba12d3c25a703b4b0768612d085d378aa67134be2e9744d2b89a550949e1291c1d1f89a37152d63e58c4cad85959132a61654424a584943132760e4cc5c958786e0908c1e0988ebf04d7a33aec135c8262e83c59138aa0f14425ae8bb5507484168e86cbf0597a152ec165c824b70496a092cc1258824af0495d092b8125682cac85958092ac165546caa04952092a2125402c9d0b9360725a1e1f82433048560f06c235b836b506d6611ac40f1741dae8ba5d174aa1e1b83c2b048460f04c475f826bd19d7609ae40f1741e2c83c55078a212d745daa85a72094d4129682d2c03a4a1f2fc0e5e854bb03972092dc0e5a824b303962092bc0e57424ae0395a072b20e56024ab03955942a80e5481ca883950072742e4d81c968787e090cc121583c1b038160f028135bc26b584d6709ac6131be723704c6b098d41319e6a3304c63098c43edbc55b58ab671f6c612d7c25ad84b57096a612d3c25a684b4b0769212d1e61a284b43076822e9bc553384a5f094ae1293c252684a471748a2e8fc5d1b8a96b1f2c61256c24a98494b0b2921250c24a0cb13b922662e4ac3c37048560908c1e09836b78ad6d0dace1b59426b186c670d8cc1b194262f84c5e0d6de1adac35b386b63096be2ad6c55ab84b530d69e1ad3435a583b490d68e26d1435a183b410d4de1a99c252f8aa570d49e1a93435238ba451747e2e8dc34b5869690d2c63e58454ad849530d2961652434a18594131276624cc5c958783c0f0482b1a03e3044458098a10c5003c2608a6c094b904952009407824 16 65535 6 63 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xba80b888ae69ad44ad40ac44ac40aa48aa01aa00a7c9a44e9a298df180f474b167b45a364eed4d4643a74341414841013f4734ea27b51a7515d2097204930012 0x3d6c05d6805d6403d6009b5c03b5004b407e26c1bd6f08d6e0ed6b06d6a0ed6706d661bd6308d620ec6f04c6b0ec6704c6305c5f05c5e05c5d7f36f0db6b0eb670db631bb5f09b5d0db5b03b591bb5709b550db5303b5104b4f0db4b7d34704b430b86f0b8670b85f0785d0b857078550484f0b8470b83f0b83708c6c0ac6809c6408c6004c5c7a45809c5404c5009c7c06c7806c747847009b7c03b70059700b87c03b4004c5c7645809c5404c5003b5809b5475254059580b85409c5d09c5508b6e06b6a06b6608b6209b5609b5503b4e05b4a05b4603b420783d078357b56f7956b775677456309c6f08c6e09c6b06c6a09c6706c6609c6308c6209c5f04c5e09c5b7345a09c5709c5609c5304c5209b6f03b6b09b6703b6309b5f03b5b09b5703b5305b4f05b4e05b4d0b86f0b8670b85f0b8570984f0784d09847078450383f098379456f9356b925678f5638c46f0dc6b8b4670dc638a45f0dc5b884570dc5305a6205a5a05a4a0596f8316e0596b0596a059678216605963059620595f0495e0595b0595a059577c15605953049520594f0394e0594b0594a059477214605943039420b86f0b8670b85f0b8570b84f0b8470581f0581d058170781504d6f04d6d07c6f07c6e07c6d08c5f08c5e04c5b04c5308c5213b6f09b6d13b6b03b6913b6709b6513b6303b6108b5f0ab5b0ab5708b5304b4f16b4b16b4704b430ba6f0ba6d0ba670ba6508a5f0aa5704a4f0ba470ba3f0ba371396b0596913963059610a95b089531694b049436b13b681330b92b0786e0786c078560484e0783603d6f03d6d09c6f16c6d09c6b04c6909c6709c6509c6304c6108c5f13c5b13c5708c5307b6f07b6e07b6d08b5f08b5e03b5b03b5308b5209b4f03b4b16b4a09b4709b4603b4309a6f0ba6d09a6709a6508a5f0ba570ba4f0ba4703a3f09a370996b0596909963059611195b089531694b169430993b039330b92b07d6d04d6916d6504d6103c7a0ac7603c6d03c6a03c6903c6807c6603c6516c6403c6104c5e03c5d03c5503c5208b7e03b7a06b7603b7207b6e03b6d07b6c03b6a03b6903b6807b6603b6513b6403b6203b6103b6015b5603b5503b4e03b4d07a6d0ba6503a3d0ba350596905961059390393107876078660485e03846038360783408d7e06d7a06d7608d7207d6e07d6d07d6c07d6a15d6913d6807d6609d6509d6407d6207d6107d6007c6d04c6916c6504c6103c5e03c5d0ab7a0ab7607b6d07b6a03b6903b6807b6609b6509b6403b6104b5e04b5d04b4e03b4904b4203b4107a6d0ba650ba5d0ba550ba4d0ba450596905961059590595107876078660785e0785c0484e0783607d6d04d6916d6504d6107c6d03c6916c6503c6107b6d0bb6505a7a05a6a05a6804a5205a4205a3a0897e0597a06976059720796e0596d0796c0596a05969059680796605965139640596205961059600394e0594a15946039420593a0b9360492d07876078660485e07846058160781405a700d97c059780d974059700787c07d6d04d696b56504d6107c6d03c6909c6503c6107b6d0bb6503a4205a3a0897e0597a06976059720796e0596d0796c0596a059690596807966059650d9640596205961059600495e0595a0d956049520593a0b9360392d07876078660785e078460786c6917c0397813974039700495c671540787c0781403c6007d6c13d6813d6407d6004c68674640785c07d6d04d696856504d6103c6d03c6903c6503c6107b6d0bb6505a7205a5a03a4a0897e0397a06976039720796e0396d0796c0396a03969039680796603965139640396203961039600495e0395a66156039520393a0b9360392d07876078660785e03846038160781408c6f13c6b13c6708c6307c5f07c5d07c5b04c5907c577045507c5304c5108b6f13b6b13b6708b6307b5f07b5d07b5b03b5907b576f35507b5303b5116b4f6e34b6d34716b4308a6f0ba6707a5f07a5d07a570ba550ba4f0ba470ba3f0ba371196b089630795b0595907953059516c14b169436a13b651330b92b07866078560784e0783604d6f04d6e04c6b06c6a06c6706c6604c6306c5706c5606c550ab6f06b6b06b670ab630ab5f09b5d0ab5b03b590ab5709b550ab5303b5104b4f0ab4b603490ab4704b430ab410aa6f06a670aa5f0ba5d0aa570aa5504a4f0aa4d0aa470ba450ba3f0ba370696b0a9630a95b059590a953059510a94b5b149049430a9415813b561330b92b06d6d03d6906d6503d6109c6e09c6d06b6d03b6906b6503b6106b5a06b5609b4d09b450ba6d0ba65059690596103d6f03d6e0ac6f06c6b06c670ac6309c5f09c5d09c5b04c5909c576245509c5304c5103b6b06b6a06b6706b6603b6306b5706b5606b5509b4f03b4b09b4703b430ba6f06a6709a5f09a5d09a570ba550aa4f0ba4703a3f09a370696b0f9630995b0595909953059515a14b0a9430993b039330b92b0786e078460782603c6a06c6603c5d03c5a0ac5603c5503b6a06b6603b5d03b5a06b5603b5506b5403b4e03b4d03a3d0ba35059390393103d6e09c5d04c5907c5504c5103b6a06b6603b5d03b5903b5503b510ba5d0ba5505959059510786e0784607826 16 65535 6 63 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc80bc80b794ac6da7d2a703a682a098999c8bb8806d752d693064d1601352b651454e0d426f36af2b6d280d1bf1180f1800180016470c29016b014001400005 0x140ad49f56601dac80ed440769a03b450353501a998094bc03a5901d2900e944074a004a4e4f1248129093a4820596202ca500e4e9a8aded056b66ab3b2558c078de03c6b01e3380f18c078be03c5b01e2b80f14d8e6de08b6e629b581ada9826ce06b665f1b1822d89786be04b5e5d1adaccd69626aeae356551a9812d49424cc9c25601d2700e8f80b2c40595a01ca502e1bc170ce0b85f05c2b80e13c0708e0b83f03c1e82e0dc0f06a0fd6e026b681359409ac40fc6602632813178098ba03b4d01da480ed140768204a4d05d228121340f092078450242083f1b00b2c00786c07e2f03f14809adc04d6d07e3703f1b41f8bc04c5907e29013144076da03b6901db280ed84174da0ba6502cb10165800f0dc0786d03c3601e1a40f0ca9906203c30a601801f8be9a45b4ba2b83f14c076be03b5b01dab80ed4c0769e03b4b01da380ed0c174be0ba5705d2782e91c0747e03a3703c2f81e16c0f0ae0785303c2781e12c0f08e0784303c1581e09ec0adf5a56ba6ab3d1558c078de03c6b01e3380f18c078be03c5b01e2b80f14e846df32367959afc88d5c0769e03b4702d31016968074940396f858b700e5ac072d403967850b300e58c072c40395f024af00e56c072b4039576b0ab00e54c072a40393b01c9d00e4dd3626c0392d3283794019c920be3805701c2780e11c1406e0381f01c0e80e0680702e0381603c0aa5805009cfc04e7d066bd0135e419aec04d71066b3033594218da03c690763280f1840b4e405a6202d300169680b4940897e02cbd01a5d80b2e40896e02cb68225b00b2d40596902cb402a5980b2ca0a96402cb10165840b2c00495e02cad03a558092a40394e02ca51ec518072840786d03c328160740f02a0ce7e0273e8139d409ce40cd76026ba8135b809ada04c5d01e2c843154078a205a72025350129680b4b005a4a044bf0165e80d2ec05972024b70125a8092cc04962024af012574092b80495a02cac816560092ac059550dcaa012548092a20495001ca7016528f228c039420242e81e1540b03a078150273f0139f419afc0ed7d066b70135a419ac404d610863e80f1e4198ea03c7102d390169c00b4c405a5a02d250325f80b2fa1b97c02cbd0165e40b2f00697602cba81a5d00b2e40597102cb80225b80b2d40696602cb10125780b2b40e956024a900e5380b2947714601ca10321f80f0fa0b87c03c3a8321c80b03a0781502d310129680b4940896e02cb501a5980b2c40495e024ad012558092a41094e02ca50265180b2840581d03c0a816988094b405a4202d1d0225b80b2d40696602cb1012578092b404956024a90125080727c0593a3a89b00e4c80b03a078150273e8139e819cec04e75076bf0135f409adc04d6d0262e813168078b20dc580262b043155228a803c51025ab240d500b4e404a6a0252d0169600b4940897e02cbd01a5d80b2e40496e024b5012598092c40495e024ae812570092b40595902cac0125580b2aa1b954024a9012544092a00394e02ca51d0518072840485d0242d0121580f0aa0b85402c0e81e0540b4e01b97c02cbc06e5d00b2e005a6202d290169280b4740896e02cb10165480b2948014602c9d0264d80b03a0781501f3f00f9f421ada04d69472b2813584198f403c790663b00f1c4198cc0cc65085b3234d900b4e405a6202d300169680b4940897e02cbd01a5d80b2e40896e02cb68225b00b2d40596902cb40425980b2ca1b96402cb10165840b2c00495e02cad1fc558092a40394e02ca5026518072840786d03c328160740f02a03e7e01f3e83b5f409af20cd75026b88331f81b8fa0cc6e01e34833188078c20dc5a0762b0169c80b4e005a6202d2d016928192fc0597d0dcbe0165e80b2f205978034bb0165d40d2e80597202cb88165c0112dc0596a034b3016588092bc0595a074ab0125480729c0594a04ca300e5080f0fa0787502c0e81e0541dafc04d7a066bb0135c807adc03d6d0263500f1a4098cc03c610262b0371540b4e404a6a0252d0169600b4940e97e02cbd02a5d80b2e40496e024b5012598092c40495e024ae812570092b40595902cac0125580b2aa1b954024a9012544092a00394e02ca5026518072840485d03c2a8160740f02a05a6202d2d0169280b4748516e02cb10165680b2947e14602c9d0264d80b03a078150873f0339e819cec11e7201eb700f5b41b8f40ec76026370131b4098bc03c590262900f144216dc8936c02d390169a80b4d005a5a02d252105f80b2f40a97602cb90425b80b2da1b96c02cb50165a40b2d00996602cb28265900b2c40596102cb00125780b2b47d156024a900e5380b2940994601ca101e1b40f0ca0581d03c0a8135b40bad204d6502eb08231b8118da08c5e04629026db4076d209b6501db08165880f0da07865046b62195a013ac808d6001db4026d910a4b805d6f02eb70175b4118de08c6b0463382318c118be08c5d0462d813164118ae8745504629813144116de08b6b045b3822d8c116be08b5d045ad80ed64116ae09b55045a980ed441d69e0db4b421a3836d0c110de088670442f81e174110ae0785505c2782e11c1707e0b83702eb78175b80bada06c6f0563681b1ac098d206c670363281b18c098c206c5f0362d81b15c0d8a606b6f04db681adac076d206b67035b281ad8c076c206b5f035ad81ad5c0d6a60ab4f055a582ad1c156860595202ca501a1bc0f0da068670343281a17c0d0ae0a84f0542382e0fc1706e08d6c40ab406f59011ac080264 16 65535 6 63 11 2047 21 2097151
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb66b60a87a619a698198096196094194076f7606e46e06e058b5805615414864614604604604414213e23c107b041002 0x8c7cbf474a637406a4c03a340b82410c54bb36804b60b6354bd254059580b854ad254bb46cb04649e36404a4c03a380b82406a54b835407824b956eb7562a536608a6e06a6a06a6608a62b6256b025503a4e0782db502ab4026078250782404b6cb0358ac350b226c08d6e06d6a06d6608d62b045eab45d03b5da4266af25e0785d07855ad25c0782404c6cac4649d364ab24c03a3405928059480782408c6003a600396003a60a946d9f465a836e03b6903b6203b6103b5d03b5508a6e03a6903a6203a6103a6008a5ea725908a52a6251a524aa424605962059520594a0393aa306ea20620782d078250594803b6003a60 12 4095 5 31 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07b0fd81ec0e44f107881bc2799bb05990c81640310558cac0540a31d180881401152ca804442008a185002801400124080001 0x78c003b6002cb03795a9baacc03c5901dac80ed440769adc2660252f36c9380f0c8d846c03c2e4215bc11add0656b036b540d59c0daccfe563046b13f51bc098d6f946a7ba33bc5198098c603c5f01e2f00f174076de03b6b01db380ed8c076be03b5d01da780ed2c0769203b4301da0bbc9bdd64cee925f7312eb9095d5c4aa04a4f70926b7c91db448a03a3f01d1b9981bca20ced905f03c2eb5c15c0f0aa0484f0c42380e0fc0706e0b02701d28022db0156d00ab64045b02e4d60096a0d526402cb001e0900748004b5c699ac348d50096a0d125402cac00e8d19e6f806b78035ba338dc13e4e80597005c3e013141704b003a4001e2c0431516e6d004b60025ae330d61966a804b506512a016560170a8c6378045b801ad91904c8c02646323e01b1d14e6e808a4c01d1c0164a188af8c35700863e022df00d6d0bf3606113e0165c0170f8c026c 13 8191 6 63 11 2047 21 2097151
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdabcc7c82c61c60b2ab209ea9e09e09e09a29627136e16266205e25e04c94c04444214202302201e21c11a106a060003 0x473e4059d1eaae806c6c0262e00f1500769004b4480122016521fe08806d78046b800f5b007ad006d6401eb03f1190078c00596002ca40235b811ac4fc46602632bed178098ba03b4901da0812935f448a08d7c01ebc00f5d007ae006d68046b00131a0098c0059707c03e00ed800b0c003c6002cb00135b809ada08c6e01e3480f188078c203c600462f3d9164118a4f545101db480ed85e84dadd26502cb1016581e60dcf206201e300235b019ad00cd64046b00131a1e08c803c54045223b95f00daf006d7476ab80131e1ba8e8a42546e1223b01f0078b0af2646d92a3a81100f08808c6e0363501b198118c403c5a01da680ed240768a03b417012b2bc9180f09ae804a7382301e1140f088e546c5792e0165800b25004c6a71a33389178098ba03b5d01da480ed040948c0484a0242300f5a1c04b804a4c 12 4095 5 31 11 2047 21 2097151
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7431c0c606c94b202c80b20294da502901924a4419102287880a18286021417d212b313dc4810e1034107181c0070004601000010000000 0x4855b811ada08c6e04636823178098b208c520262880eda4076c32026d881328165880b2c00f86e8f83101e1b009ada03d6901eb280f584118dc08c6d0462f023148076da03b6901db280ed863a4db0f26502cb103e1b80f0da0786c03c32c7018a34adc08d6d8ca36c41194076d203b6101daa8229b8114bd0e24607c374601881f04a0786c01eb4c591b4098d30f4650263080edb4076d203b6501db08229b8114bd0d24607c3701e1b40f0d8078658a83103e0940b2c008c7c89a3a0231b0098d1124640263003e110076c005960035b601e1b0098c008d7c882ba0235b01dad10f564046b04389d21a4c803d6f01eb700f5b4118de08c6d0463582319e3c8ca08c630462f823174118b604c590462bc6d154118a604c5101db580eda4076ce03b6301db080ed5c076aa03b4f01da580ed1c0768608a6f0453682299e2e4ca08a5f0452e82295e284ab1124f8612380e8fc0746e0886f0443382217c0f0ba0885703c2a83e13c1f08e0383f01c1b83e09c07ade03d6e01eb681b1bc158da06c6b0263481b19c0d8ca06c630263081b17c158ba06c5b0362b81b1540d8a603b6f01db680ed7c076b603b5901da980ed440769e03b4b01da380ed0c0d4de0ca6d0353381a9940d4be0ca5d0352b81a9541549e0aa4701d1f80e8dc0b2c40596002ca90165280d0de0786d0343381a1940d0be068570542782a11c0707e03837064138165820eaf008d70036b2425192048c90767c0373a3d95d0118d803c5801e280235f00dad10156082a3e0165c2080f90246c 14 16383 6 63 11 2047 21 2097151
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa28b430a86050819b193506680ca0c8a2913061c2c08c6378c6017852c0c5800a43120a16382c004f249c0900e200036286c00cc300e401000200001 0x7cf808a6c9c03e4d41c00f0d806b6c03c3601e1b007ad2ee46d02634cf5194098c203b65931234f01b80f0da0786c03c32cec188270c803d609c9be00edc00b2e13807c01c3c01a1d0070e00786c09c3203e1700d0a8a302402ca9016528072740786e01c3681e1b0070d40786601c3284e190070c40885e01c2d01a158070a40484e01c253b0118070840381d03c36056db0076c00596003c3600e1802b8f803c7002d384d45f0072f00697401cb84605b00d2c8a213403c3e4d005282afa04d7993aba8135c6808fc03c7d9fa3e00f1e4078ea03c7201e3880f1c0078da03c6508dbf046dba4a6ac05a7202d380169880b4b403a4a9f0bf00e5f6742f80397a01cbc80e5e00d2ec03975034ba00e5c8072e203970044b700e5b62e2d80396a034b300e5940d2c803962024af00e569d62ac0395201c9aa844d00725b3707e03c3ecd81f00f0eb330720cc1a80e074070340381603c0a82e0500b4e13117c01cbc01a5d0072e11316c034b2012571c62a80b81402d31016968094940396a054b3026578072ba0494e01ca100e4b407034038160463701b1a80d8cc08c6201e2d00ed34094ac0784d0c4254b81180f08a0784402cb1012568072740f86e01c3502a198070c40485e01c2d012158070a40784e01c2685a130070940784601c2281e110070840381d08ebf0135ea60aec04d7201e3680f194078ba03c5a01e2c80f160098ac03c5597a2a00f144096cc04b5602d390129a8094b405a5801d254445f8072f40a97601cb90125b8072da0496c01cb5012598072cae116401cb1012578072ba0495c01cad00e564072b00495601caacb4550072a40395101ca800e4b4090ba0485a0242b01e156580a80381d01c0d00e0580f02a0b81402d2c0125b1bc2c80695c01cac4a8550072a0a013405c0a01e1b0138f803c7002d384a05f0072f00697401cb84405b00d2c80495c6e8aa27c4d00f0f80b814026b84985f00d2e90e16c034b203a571482a80494c6e0a202e05007ad92446c701360479fa52cf52767608f3900f1b4078d203c6501e3080f174078ab25376025b7012d780b4e405a5a01d254305f8072f40a97601cb903a5b8072da0e96c01cb500e5a4072d12316601cb2ab8590072c40396101cb0012578072ba0495c01cad37c558072aada15401ca900e4d5382680392d03c3681e1940703a0381a01c0b01e0541702805960 15 32767 6 63 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xed97d323a40f0cfc76b8526f84de82bd017906caa5901ac97435a840cfc39a16f8f1c6ab7076d04c5558612ad84aac5aecb2093ca105e1430184000c 0xb4e15f17c01cbc01a5d0072e00896c034b2012571f82a80787c07c0a0125b1f42c80c95c01cac348550072a0d113405c0a01e11009ada04d6501e3700f1a80d8cc03c620262f00f168078ac03c5201da6d70935a448a0784d03c228479f809cfa04e75027395795d809aea04d6e026b680f174078b203c5501e28812d76ba6aa05a72025350129680b4b003a4a044bf00e5e80d2ec03972024b700e5b4092d80396a024b300e595f22c803962024af00e574092b80395a01cac80e560092ac03955ad8aa00e548072a20395001c9d3404d80725a0485d03c2a80e074070340381603c0aa680519e2f803978064ba00e5c2402d806964024ae3d05501702803e7c026b600f580118d803c6002cb854c1f2a00e00786c035b601e1b00f0d804d6d01eb480f59407ac208c6d01e3480f194078c203b6567936d5c9940b2c40595202ca500e4eaac0dc0786d03c3601e196aa0c403d6002cb854c1f0070f00687401c3801e1b0270c80f85c0342a012131e60880595202ca500e4e80f0dc0386d03c3600e1a80f0cc0386509c3200e188110bc0385a0342b00e1480909c0384a7c02300e108070540b82601c0e81e1b00b2c00786c01c300169c2a02f803978034ba00e5c23e2d806964024ae3c85500f0f94f0140273f0139f423afc11d7d08eb70135a423ac404d6101e3e80f1e4078ea03c71ac9bec9cdd40b4e405a7002d31016968074955817e01cbed505f0072f40397901cbc01a5d8072ea0697401cb900e5c4072e00896e01cb6c785b0072d40696601cb281a590072c40495e01cae812570072b4f715601caabc4550072a40393a6689b00e4b6a40fc0787da883e01e1d69c0e40381d01c0d00e0580f02a9701402d310129680b4940896e01cb501a598072c40495e01cad012558072a40994e01ca680e4e82126c0392d01c0e80e0680702c0781507c0a03a570072b0cb15401ca800e4e1942680b8145c22c0131400b4c404a5a01d1d0225b8072d40696601cb1012578072b40495601ca903a538072954a14601ca100e4b40703a0381a01c0b01e0541f02804b4403c220135b409ad411d66026b28231b8078d403c6601e31013178078b403c5601e2900ed369049acb24502cb10125680b2940393a03c268621283308c0784503c22016588092b40393a0443700e1a80d0cc038620242f00e168090ac0385203c2700e1342d0980384a03c2300e1140f0880384201c1502e0980703a04e7d0273d0479d809cea11d7e026be8135b809ada03c5d01e2d00f164078b004c5601e2ad31150078a204b5d025ad012d5a966ab4935402d390129a8094b405a5801d250225f8072f40697601cb90125b8072d40496601cb1012578072ba0495c01cad00e564072b00495601caad1c550072a40395101ca800e4e99226c0392d0242e812168090ac07855a302a00e074070340381603c0a83e0500f0d94417c01cbc0325d0072e00896c054b2012571e02a80787c05c0a0475b409ad343565026b080f1f4078ea03c6d01e3480f194078c211b7608db30169c80b4b403a4a044bf00e5f4112f80397a034bb00e5d4192e803972044b700e5b4112d80396a01cb480e5a0192cc03965064b200e588072c203960024af00e569de2ac0395201c9681e1b40f0ca0381d01c0d00e0580f02a0b81402d30016962322f806974770b600e5a0152c80396001cac00e541522680b81401ebe0169c0072f006974034b22a04d2720f81587002d310169480b4940396a034b3026558072aa0494e01ca100e4b40703403816 15 32767 6 63 11 2047 21 2097151
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cc7922b90868f8484eb834682057dd17c4670706e486a1165d1583756864d264b864a06468e3aef3985360e2aed29c427c827811de710f410810d8c00750001 0x138d803c6006cb60165a0152c80596003c360139f809cfa11d7a026bc8475d809ae211d66be2b28271b4078d209c6501e30846db6fc6ca03a4202d1d0225f80b2f40697602cb90225b80b2da0896c02cb50165a40b2d00a96602cb282a5900b2c40596102cb00125780b2b40d956024a90164e81b26c0392d03c3681e1940b03a0781502d380365f00b2f00697402cb801e1f0192b80595806caa01654023cfc04e7d0273a8139caf8aec04d75026b70135b4098ba03c5904e2a80f144096bb7b35501d210168e8112fc0597a034bb0165c8092dc0496a024b3012588092bc0495d024ae0125680b2b205958024ab0165541b2a804952024a88125400b2740d93601c968121740f0aa0581d03c0a8169c01b2f805978064ba0165c01b2680597006c3e0161e00d0e80587001c990164a80f0dc0586a03c33016188110bc0585a0342b0161480909c0584a06c230121080b0540b82601c0e8169c01b2f805978034ba0165c00f0f804e7e0273e8475f823afa11d6e026b484758809ac209c7d01e3c8271d4078e37937db31ba8169c80b4e003a4202d1d0365f80b2fa0d97c02cbd0165e40b2f00697602cba81a5d00b2e40597102cb80225b80b2d40696602cb10125780b2b40d956024a90164e81b26c0392dbc03f01e1f6ee0f807875bb0390160740f02a05a5802d1c0365700b2b00d95402ca80164e01b26805a4a01d190225b80b2d40696602cb1012578092b404956024a90365380b2940d94602ca100e4b40b03a0781501c990164a8110dc0586a03433016188090bc0485a0242b0121480f09c0584a03c230161080b0540b82601c0e8139f409cf411e760273a8475f809afa04d6e026b6813174098b403c5901e2c013158138aa09c5401e28812d74096b404b56ba1aadccd50094b405a5801d210168e8112fc0597a034bb0165c8092dc0496a024b3012588092bc0495d024ae0125680b2b205958024ab0165541b2a804952024a88125400b2740d93601c96812174090b40485603c2adc81500b03a0781502d380365f00b2f00c97402cb801e1f023ada04d69b82b2813584138fa09c7504e3680f1a4138ca03c6108dbb046d98074840897e02cbd01a5d80b2e40896e02cb68225b00b2d40596902cb40325980b2ca0c96402cb10165840b2c00495e02cad036558092a40392d03c3681e1940b03a0781506cb60165a0152c805960024ae036550216f80db7006c3e0161e00d0e80587001c9901e1b80b0d40786602c310221780b0b40685602c290121380b0940d8460242100e076dcafa04d79b32ba8135c4218fc09c7d04e3e00f1e4138ea0dc7201e3880f1c0138da09c6508dbf046dbaca6ac03a4206cbf0165f41b2f80597a02cbc8165e00d2ec05975034ba0165c80b2e205970044b70165a80d2cc05962024af0165681b2ac0495201c96db41f80f0fb6c07c03c3a8561c82b06a0581d03c0a8169c01b2f805978034ba0165c0072640d86e02c3502a1980b0c40485e0242d012158090a40784e02c2501e1180b0840381d08ebf0135ead4aec04d7202636827194098ba04c5a01e2c80f160098ac09c5504e2a00f144096cc04b5601d210365f80b2f40a97602cb90125b8092d404966024b1012578092ba0495c024ad0165640b2b00495602caa836550092a404951024a800e4b4090ba0485a0242b01e156d20a80581d03c0a81a5700b2b00d95402ca80271f0078e005a7006cbe0165e00d2e80597003c3e0135c023cfd6767ab333b0479c8138da03c6904e3280f184138ba09c55b29bb012db8096bc03a4206cbf0165e8152ec0597206cb70165b41b2d80596a02cb48165a01b2cc0596506cb20165880b2c205960024af0165681b2ac0495201c9681e1b40f0ca0581d03c0adf55bef4ad775567b8ab18271bc078d609c6701e3182717c078b609c5701e29dbcdbed66cf6835fb21ab80ed3c1368e03a4202d1d0165bc1b2dc0596b02cb501659c1b2cc0596302cb101657c092bc0595b02cad01655c1b2ac05953024a90164ec0b2740593706c9b00e4b4d40de570672582f8e415c0709e098470ac1b81607c0b03a0581703c0a81e170138d803c6002d300225f0152e96216c01cb402a590072c0d513403c3602e05009cfc04e7d08ebd0135e423aec04d7108eb3579594078da03c6901e3280f184236db6136502d390169880b4c005a5a01d250225f8072fa0897c01cbd01a5d8072ea0a97401cb90225b8072da0896c01cb500e5a4072d00a96601cb282a590072c40396101cb0012578072b4fd15601ca900e4e9a826c0392d03c3681e1940703a0381a01c0b01e0541f0280786c 16 65535 6 63 11 2047 21 2097151
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xca88ca80c651b9b3b902b0e1b042afc2af81a5a8a190a180a00692f5872f7a737a4079446f6861f65d91517150c24e4a44a73871354c28351bf1180f0d2c0034 0xb4d005a4004cb60165a0292c80596001ca60265100b2d40595a024a10164c80f0dc0586a03c33016188110bc0585a0342b0161480707c0583a0841b00e0c80903a0ad7e056bee7d5f009af20ad75056b90135c409ae19e47d01e3c82b1d4078e39d46d0563282adf8156dc0ab5602d3d0169e00b4d404a5202d2102a5f80b2fa1497c02cbd0165e40b2f00697602cba81a5d00b2e40597102cb80225b80b2d40696602cb100e5380b2941094601ca10124b4150fc0787dce03e01e1d4150e41683502c0e81e05413288149340773f02b9e815cec0ee720763680f1a72e8ca03c610262ee69154156ec04b6e025af0169e80b4c405a60025290169081d2fc0597a054bb0165c80729c0594a084a300e5080b26a149340249681e1b40f0ca0581d03c0a8169200b29005a6002cb001717023afc0ad7a056bb0475c809add9856acbab3013588076bc03b4e02d3d0129880b4a405a5001d216485f80b2f40c97602cb96585780b2ba1495c02cad0165640b2b00995602caa8265500b2a40595102ca800e5380b2940994601ca10124b40f0ba0785502c0e81e0540bad20ec6d0263483b194098c209b6d01db4826d94076c208a6e0452f03a9181b47c0786d03c3283e094118d99346804e32023180092d00594002eb78175b80bada08c6f046368131ac118ce14c650262d813164116de08b6b045b3822d8c116be08b5d045ad80ed64116ae09b55045a980ed440969e0db4b0a5a3812d0c114de08a670452f822974114af942550252783a91c1b47f9223702cb5016568092b00494202c990164a8110de088670442f81e174110ae078550242783e11c1b07e0f83707c138175bc0badc05d6d026318131840d8be0ac5d0362b81b154098a606b6f04db681adac076d206b67035b281ad8c076c206b5f035ad81ad5c0d6a604b4f055a582ad1c0968606a6f0653681a99c0d4ca06a5f0352b81293c1548e0ca3f0651b81a1bc0f0da068670343281a17c0d0ae0484f054238360fc2706e0c8270a6b78135ac29ace04d6304e378231b8138d606c6a04e3381b198138c608c6201e2980f148136de03b6b04db380ed8c076b60db5a04dab826d58076a605b4f02da7016d34214de10a670252f84295c1349e10a4d04d238269140747e09a3702ca1012500072640592a0ac3785619c090be1485704c2781e1341308e0784501c1f8260dc2104e08b6cc71b4052d90116c00ed6f026b583b59c09ac78d46f06e3583b19c1b8c604c5f06e2d85315c098a614b6f045b703adac0d6d40eb67035b3052d8c116c40db4f01da7052d2c1369414b4704da3036d0c0768414a5602d1f02e1bc170ce0485f05c2b82e13c1708e0b83f03c1e82e0dc0f06bab56f026b5ea159c09ac7a546f06e35e9119c1b8c604c5f06e2de8515c098a7a036fcd9b3812d7f326ae0db4fca9a38169a8094a405a4202d1d0165bf222dc0596b02cb501659f202cc0596302cb101653c0729c0594b02ca501651f1e28c0594301ca10164ec0b27405937c609b0124b4d80de590670242f86215c1b09e230470681b81607c0b03a0581703c0a80f5b809ad404d6601eb1013174156d40ab66025ae80ed640d6aa03b510752e83a9540b2c40494a03c2e81e15407cfc03e7d026b68135a409aca04d610563d00f1e4158ec03c710563302b1941d6fa0ab75075b683ad940b4e404a5a044bf0125f4112f80497a034bb0125d7082e804972044b70125b4112d80496a024b48125a0232cc04965c50b2012588092c20496001ca70125281328c039420249d03a4d80925a0786d03c328120740f02a04c5c01d260231b80d8d406c66046310131580769205962024ad01e1340f08a0ed7e056bd02b5d81dae404d6e026b501359809ac403b5e01da70169c8094d40e97e024bd0325d8092e58815e024aee1c570092b404959024ac026558092aa09954024a9012544092a00394e024a50265180728404935c089a0124b40f0ba078550240e81e05409ade04d6e026b68131ac098d204c6702631813184098ae04c55045b7822db4116d608b67055b2822d8c116be08b5d045ad80ed64116ae09b55045a980ed440969e04b4b025a3812d0c114de08a670452f822974114ae0aa550252781291c1b47e0ea370443782219c110be0785d0442b81e1540909e0484706c1f83e0dc1d04e06d6e08eb6813164098a203b6901db081ad580d6aa0ca6d035328165880929404d6f026b70135b4098de04c6d0262f81316c098b204c530262881adbc136da06b6b01db481ad9c0d6ca06b6301db081ad7f086ba06b5b035ab81ad540d6a604b4f025a5812d1c0968606a6f0653681a99c0d4ca06a5f0352b81293c0948e0ca3f0651b8165880b2c005952024a501a1bc0f0da068670343281a17c0d0ae0484f024238360fc2706e0c827026b78135ac09ace04d6304e378231b8138d606c6a04e3381b198138c608c6201e2d80f168136de03b6b055b5026d9c136cc03b63025af812d78076b603b53025a9012d3c0969c04b4d0753782a99c094be04a5704d278429341348e09a4501d1f8268dc2b0de0a8670242f81215c1309e0784d04c2381e1140707e098370841382b1a8158cc04c5e0262900e9380949203a420252080e9000747c0ea3901d190368c40b2c40495a026b78135ac09ace04d630763782b1ac158ce0dc630262f81316c098ae04c53075b7822db8156d606b6a055b381ad981d6c608b6206da780ed381d69609b4a075a3826d181b68603b420553301297b0248c04a3e02cb1012568170de0a8670242f81215c1709e0b84705c1f81e0f41706e07835026b78135ac09ace04d63c4a3782b1ac158ce0dc630262f81316c098ae04c53075b782ad9c096be04b5706da7e18d1c0b4c404a5a024b7e145b8092d60496a024b3e0c598092c604962024a780e538092960494a024a3e0851809286039420249d8124e80926f801360249685a1bc150ce0485f0242b83613c4208e0c0370240f8120740902e07815 16 65535 6 63 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf513ea03ca2f940f203e403ac77445e881cb1b96072c0dca5b903700ee00d4217dae8fb472b8b8b0549b3635c2680e9fc4d999ac1320e33c41350009 0x8a6e03a959bb25500e93809a4a02691803a4201e0b407825012db1bb35803ad41bd26c01658003c5001b5a9bb45e03b17409b5d00ed6409b5500ed440eb4d6e8d15b925e0165480595001e1740785503717009c546bcd5003a4c0168e003b5c026d200db406d89700595002e17008d6e0235880eb5d6c0d540eb4d6d0d1404a5e01696404a5201694404a50012939b32490129080ea410165480785d01e15405a500231b808c626c5169b045600e93805a4900e90805a4100e90003a3e6bc8e403a320368c40594201e134078450235bc0cd6b03359c08d630231bc0cc6b03319c08c6303b17c0dc5b70115c0dc5303ad7c04b5e6fcd6dbe35a6f0d5db835603ad4c04b52036d3c03b4e6dcd2c09b4a6d4d1c09b46036d0c03b420229b9b22566b891805a3e0221bc0b86702e17c0b85702e13c0b84702e0fc0783d02e0dc0783503e09408d6f80d5ae0156702358c08c6f0371ae0046702318dfe45f03716df645703714c08b6f7d0d9ded35f7a8d5c0db4f788d1c05a6a01694805a420168e80595f0125780595b0165680595771c558059530125480594f00e5380594b0165280594770c5180594300e5080593b0164e8059376b44d80592d0221bc0f86703e17c0f85703613c0f84703e0dc0581f0160740581701e05404e7e0139f404d7a0135e40ad760135c40ad6601359411c6d00f1a40ac6500f18404c5d68d1540eb6d02ad9405a7a0169a805a6801294805a420168e80897e0165f40897c0165e8069760165d40a9740165a8059690165a00394e0165281494600e5080593a03a4d80492d01e1b407865016074078150169e00997c0165e00d9740165c00595a012508059320164a80786e0161a8078660161880885e01a1580585200e0f80583a0520d8038320160a80b82601207404e7e0139f40ad7e0135f40ad6e0135a404d62013585aa47d00f1e40ac7500f1c40eb7d02add405a720169c005a6a01294805a420168e8059720165c4059700225b80596d0525b006966016594069640165880394e0165281494600e5080593a03a4d80492d02a1f80787d6a41f00787502a1c80581d01e05405a700165c005a680168e01096c0165a0149640165800593800f9f803e7d0475b404d6969d59404d6102b1e803c7902b1d803c7102b1980ac65046df59d375046db5a63650169e805a6a0169a004a5200e90805a3a0225f80597a01a5d8059720225b80596d0225b00596a0165a40596804659805965052590059620165840596000e5380594a026518039420164e98d1360124b40786d01e1940581d01e05403e7e00f9f40ad7d0135e40ad750135c40ac7e0371f40ac6e00f1a40ac6200f1840ac5a02b1580eb7d02add40eb6d02ad9405a720169c005a6a01294803a420168e80a97e0165f41497c0165e8059790165e0069760165d4069740165c8059710165c00896e0165a8069660165880394e0165280994600e5080593a03a4d80492d01e1f4078750160740781500f5a005a600168e00d96c0165a01096400e580059380479f80ae7a02b9d811e7268d5f804d7200f5b803d6d02b1e80ac760131b804c6d01317803c5901314803c51688db597365012d759a3550169e805a6201698004a5200e90805a3a0525f80597a02a5d80597200e5880396100e5800394e0165340394c02651805945026510039420164e8149360124b40786d01e1940485d0621540581d01e0540ed6d0135a40ed6501358411c7d03b1d411c6d00f1a40ec6500f1840ab7602ad9805a7a0169a805a6801294805a420225f80597a01a5d8059720225b80596d0225b00596a0165a40596803259805965032590059620165840596000e5380594a042518039420124b40786d01e1940581d01e05405a6a01696805a420165a8069660165680394e00e5080492d 15 32767 6 63 11 2047 22 4194303
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x97132d0632a430d86010c0218042c177b8ea15d4036906d00d611ac0354161a4c3016682c815882b0055041b7b32905b2892903fa07800d080a40005 0x2b9e007ad9e046c04dae036d43be4d80596002ca803e1b00926008c6e02631775178098ba03b5901da8812d181b68a0ea5d0752a8129341d48a0596a024a90125280b2900393202c950121340f08a0ae780473800f5b00bad005d6401eb0026d70076a004b4c025a0016580092a00494002c940235bbb4ad208d62ecab080f1780b8b203c5202e2880f140156d40ab66025af012d77b069c03b4906da100ed07ae4bbc9255ea126ee89140b2d40595202ca100e4c80b2540785d03c2a817163724c9cd25402cb0016500118dc04c6a026330231880b8b40eb5dea1aa826d340769209b4501da083a95b7248c0da3e03c2681e117a48d9b925c02cb00165400b26008c6e02631741178098ba09b5d04daa812d379e68a04a4602cb50125480928405932024268121280908c0784507c220235b811ac405c59075aef24d541369a09b450553301297b9a49c0596a02ca90165080b2640785d03c2a8164e00b6a805c5004e3672d1a0138c9ca4600262e7251500b2c005940026b58135a8118de08c6e0263581318c118c405c5f02e2f017174116de0ab6b055b3822d8fc26be09b5d06dad80ed67bc6ae09b5506da980ed440969fdc34d06da5f6cd1fac68a04b430453782a99faa4bfd325de892bee09540949fce24d07523f309141b47fc823702cb50165480b2a00494202c990164a8110de0a86707c2f81e1741f0ae078550242783e1341f08e0f84506c1f83e0dc1f04e04c5c06e2c027150078a003b5804daa0165000b26009c7c01e3c01b1d01b8e009b7c01db80165c00b2800593007c3e027174138aa08b6e01db500ed98116c409b5604daa80ed380b69405b4601da10428f42146a0394202c9501e0f40f06a08d6fe32b5f1559c11ac603c6b01e3502717c098bc09c5be222d02715c138ac09c5302629022dbc116dc03b6b01db1822d88136be03b5b06dad026d5c136ac03b5302da7816d380b69a08a6f0853384297c214ae09a4f0852682691c1348a03a3f06d1e8268dc1346a0594202ca000e4c80b2600592a0443783e19c1f0be0f85704c2781e1341308e0784501c1f8360f41306e0983507c1380e9500b469c236c04db4026d93826c004b5cdd1aa6c0993684a80ec6cdda326ccd900949805a38 15 32767 6 63 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2eb7f1ae85db86b1975e16bc053cf887f0821bd537806c0cd8019c533805f208dc51a021872ae255009a4134020983f087e00dc804dc01200200001 0x11afc04d7a036bb0135c807adc03d6d0263500f1a4098cc03c610262b037154096da0eb65025ae83ad540b4f404a620252d0169600748405a3a024b70125b4092d80496a024b3016597b82c804962024af012574092b80495a02cac816560092ac05955ff8aa012548092a20495001ca70165281328c0394202c9d03a4d80b25a0485d03c2a8160740f02a08d7c02d380165e0132e9da16404ca20129880b4a403a4202d1d0165a8152cc0695602caa8165281328c0592d036be0169c00b2f009974ec8b20265100b4c005a38e10b60165a0212c805960024ae75c550072980994402c9c0175b0078b804c50025ae00ed400dacc03c5d0262c80f154098a204b5d01dac812d54076a3c225dfc12afcc937d848a0785d03c2a8239f80dcf5fd679fe33c01b9d811ce5fb6710473800f5b807ada0ac7a0563b0131b8098da04c5e01e2c813148078a3fa36df31b2fc8d77d66aa05a7a02d31016980094a403a4202d1d7e45b80b2dbf716c02cb50165a40b2d00996602cb28265900b2c40596102cb00125780b2ba0495c02cad76c5580b2abd6154024a900e5380b29a0394c02ca50265180b28a0994401ca10164eb8026c0592d03c3681e1940b03a0781502d34016900132d80396806cb20165800729809944056be8135e40daea04d71036b4823587ea8fa03c790363a80f1c4118da06c65035bf01adb8156ac05a7a02d3c0169a80b4a405a42034bf0165f4372f80495e02cad02a558092a40394e02ca5042518072840592d0343f01e1f41f0f806875034390221b40d0ca0f83502c0e81e057e62d809964024ae7bc550072980994402d30016903e22d80596804cb2016580092b9cf15401ca6026510098d404c5a025aefbcd541369a03b4904da280ed04094ac0596a024a9012508092800593203c2681e11411afc04d7a036bb0135c8098dbf24650262e80f167e08aa03c51025b3012d580b4f404a62025290129400b4840496e024b68125b0092d40496602cb2f38590092c40495e024ae812570092b40595902cac0125580b2abee154024a9012544092a00394e02ca5042518072840592d0242e812168090ac0785507c2a0160740f02bec16c04cb203a573742a80394c04ca26d04d011cfc06e7a0373b0239c81d8da03c69f323280f1841d8bbeb455055bb012db8096bc05a7a02d31016980094a405a42074b70165b41d2d80596a02cb48165a01d2cc05965dc0b20165880b2c205960024af016574092b80595a074ab016557982a80495201ca70165282128c0394202c9aec84d00b25a0786d03c328160740f02a05a4801cae0265539629805948f48a20165036226806e7804738016983ce2d80596804cb2016580092b9c915401ca60265136026805c5c01d2601b198098bdcb45af222b013148076920784d03c228235f80daf406d76046b90135bbd0ad5e6566026b100ed780769c05a7a02d310169480b4a003a42024b70165ab902cc04962f28af016577c62b80595a02cac816560132ac0595504caa0165480b2a20595001ca7016534072980594a04ca3016514132880394202c9aeb84d00b25a0785d03c2a8160740f02a03c6c02e2c0131401b6d009b64ec1aa0165800b29005940 15 32767 6 63 11 2047 21 2097151
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8319c6f98ce90238f048e048d048c048c008b438b408b408a83839c76f3760375c1693368c15fa553ef4f5243af392a2c342a0825d11ba919c70fe805a90016 0xed6f8a55b804d6b03b59c04d6389958809c6f00f1ac09c6700f18c04c5f02717409c5702715403c5388cdbc08b6e03adac06b6a03ad9c06b66884d8c08b62026d5c09b56026d5403b4f00ed380e96b7a058d9815b01254c0994b00e50e2013b0164e61f1330164c40b86f02e19c0485f02e15c0384f02611c0b83f01e0f40b83701e0d40b81f0275bc08d6e0275ac06d6a02759c06d6602758c08d6203b1bc04c6b03b19c04c6302717c09c5e87117409b6f00edac09b6700ed8c09b5f026d7809b5d012d3c03b4b00ed0c09a5e03a5ade616302656c0595902654c0595165c52c049430264ec0393302e1bc0b86702617c0785d02615c0785501213c0b84700e0fc0983702e07c0ed6e01358804c5d02715408b6e01ada806b66022d8804b56026d54059390164c40783d01e0d40ee7e0139c809d7e02b5e809d7603b5c804d6e0135b404d6c0135a804d6602759409d640131b409c6503adf804b7a032dd804b72012db804b6d026d7804b5d870d7003b4e00e97803a4e026566171510164e40493102e174098550120f4078350169221617c01a5d0059480169200897c0325d0059480169200496c850590049480169200496c84c590059488591e008c7001b19004c6c851162134500275fa1a57a0275da195720275ba1856a02759a1756200ed7803b4e0169c805a6a01696805a5801692a1517e0165e80c9760165c80496e0165aa121660125880592d02e17409855016074078159215be4556b90559e3c5630271be3a46e8e51ae3846a02719e364668d118e3246202717c04c5e8a916e1e45a02715e1d45686d14c04c52026dbc03b6b026d9c03b63026d7c03b5b026d5c03b5300e93803a3e82c5ade216365456d8615302652c0594984450c059410264ec0393302e1bc0b86702e17c0b85702e13c0784d02611c0784500e0fc0983702e07c06d7c0165e0099740175b008e7e01b9e80ae7901b9e006e760239ca0f6710479c003d6e00f5b406c7a01b1d804c6e0131b404c5e00f16404c5200f1440eb6d03ad940ab5d03ad5405a7201696a0e16e0165b41196c0165a8059690165a00996601659409964016588059610165800495e0165680a9560125480394e0165280994600e5080593a03a4d80592d01e1b4078650160740781501717008d7e01b5e806d760235c804d6e03b5a80ed6601358803b5e00ed3805a720169a80496e0165a80e96601258a0c15e0165741195c016568059590165600995601655409954016548059510165400394e0165280994600e5080592d01e174078550160740781501358c04d620131ac06c6a01b19c06c6601318c05c5f01717805c5d02adbc06b6b01ad9c0ab6302ad7c09b5d02ad6c03b5902ad5c09b5502ad4c03b51012d3c0ab4b02ad1c04b4302a9bc06a6702a97c0aa5d02a95c0ea5501293c0aa470368fc0ea3702a1bc0686702a17c0785d02a15c0785501213c0a8470360fc1683703a09c06c6a01b19809c5d02715403b6e01ada806b6600ed8809b56026d5403b4e016d2805b4600ed080ea3d03a8d40783d01e0d40ad6f01b5ac06d6702b58c03c6300f18809c5f01317809c5b82516809c5702715809c5301314803b6b01ada806b6701ad9803b63026d7c03b5b026d5c03b53016d3c05b4e016d340ca6f01a99c0aa5f03a95c09a4f04293409a4702691403a3f0268dc1186f01a19c0a85f05615c0984f01e1340984701e1140383f0260dc1082702b5bc06d6b01b59c0ad630331bc06c6b01b19c0cc6302b17c0dc5b03b15c0ac5302ad7c04b5e032d6c0cb5a032d5c0eb5602ad4c04b52032d3c03b4e032d2c09b4a032d1c09b46032d0c03b4201a99805a3e0165880595a02e1bc0686702a17c0b85702e13c0b84702e0fc0783d02e0dc0783502b5bc06d6b01b59c0ad630471bc06c6b01b19c0dc6302b17c0dc5b83515c0ac53032dbc06b6702ad7c0eb57036d3e0b34701698805a5a01657c0495e01656c0595a01655e0a15601654c0495201653c0394e01652c0594a01651e0814601650c039420164ec0593a0164de071360164b41186f01a19c0a85f05a15c0d84f06611c1983701607c0581d01605c0781501b5e005a50036570059580265500395000e5300994401b5b804d6201316809b4d00ed2409b4500ed040ca4d0329140596a01254804942012500059320164a80784d01e11406e7e0139f404e750139c806d760135d404d6e0135b406c790231c404c5d00f1660545500f14408b7d01add404b5d032d5405a7a01298804a5201294005a420168e80496a01259804962012558059558105500394e016529c614600e5080593a0324d80592d01217407855016074078150169e00997c00e5e00d9740165c00394c02651004e7e0139f406d7e0235f406d6e0135a406d620135860247d00f1e406c7500f1c40cb7d01add405a720169c005a6a01294805a420168e80697e0165f41497c0125780595a0125480394e016529c514600e5080593a0324d80592d01a1f80787d03e1f00687501a1c80581d01e05403e7e00f9f40ad7d0135e406d750135c406c7e0231f406c6e00f1a406c6200f1840ac5a02b1580cb7d01add408b6d01ad9405a720169c005a6a01694803a420168e80697e0165f40d97c0125780595a02a5580495200e5380594a00e5080593a0324d80592d01e1f406875016074078150131a803c5e01316804c5600f14804b5a012d5805b4d00ed2409b4500ed0404a5d03a9540ea4d03a9140596a0125480594a00e4c80592a01e13407845 16 65535 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x801a7c106dba69125d6f5521496f4358353933862b6127501baf1a841a8019451748170114c914810be3088d0880088004510440044002090200010400c10003 0x22db806b6a01ad9808b62012d7804b5a8c0d6627358012d5804b52012d4404b4e00ed2803b49012d1804b4200ed0403b4003a93803a4903a90803a410164e40593101e0f4078350231b806c6a01b19808c6201317804c5a01315804c5200e93803a3e016534059490165140594101e134078450139f404e7a0339d804e7503b5f804d7d0135b804d6d0231f806c7a01b1d808c720131b804c6a8bd1a62646801319804c6201318404c6001317804c5d01317004c5a9011663f45801315809c5502715004c5201314404c50012d7404b5a00ed6403b58012d5809b55026d5003b5101295a3e25400e93803a3e012568059598f456004956012544059490165040485d0121680485601e1540b85401e134078450135b408d6901359408d610231b808c6d02317808c52026db403b69026d9403b61026d3409b450165a40596101e1b4078650235bc08d6e0235b408c6f0231ac08c6702318c08c5f02317408c5b01316408c578ed15408c5301314403b6b022d9c03b63022d5c08b56026d5409b4f00ed2c09b4700ed0c08a560225ac0896302256c0595902254c0595104652c0e9430264ec039330221bc0886702217c0785d02215c0785502e13c0b84700e0fc0983702e07c09d7e0275f409d7c01b5d809d7501b5d00cd720275b80ed6a0275980ad620271f409c75026dd809b75012db80cb6a03ad9804b62026d780cb5d022d7003b4e00e97803a4e0265661a1510164e40593102e1740985501e0f40783501b5bc06d6b01b59c06d6301b1bc09c6d01b19c06c6500f18c09c5f00f16c09c5700f14c06b6701ad9806b6501ad7c04b5e01ad6c06b5a01ad5c0ab5601ad4c04b5200ed3c03b4e01a5ac0696302a56c0a95302652c0394301a4ec0593901a4cc0593101a1bc0686702a17c0a85700e13c0984701a0fc0683d01a0dc0783502e07c06c5f01b16c06c5701b14c06b5f00ed6c03b53026d3c03b4b026d1c03b4301a56c0695302a52c0a9430264ec0393301a17c0685702a13c0a84700e0fc0983702e07c06d6f01b5b806d6d01b1bc06c6e02b1b63746c01b1ac04c6901b19c06c6501b18c06c6201318404c6001b17c06c5b01b15c06c5301adbc06b6e026db406b5f00ed6c03b53026d3c03b4b026d1c03b4301a9b80696e01a5ac0596901a58c069620165840596001a56c0695302a52c0a9430264ec0393301a1bc0686e01e1b40786c01a19c0686501a1880685f01a15c0a84f02a11c0383f0260dc0b81f0131b006c680271900cc608891600ec500235f809d7d0235f00cd7a0275d809d750275d009d6e8b95a809d6603b58809c7d0271d409b7e026df404b6e8acdaa35366012d8809b5e032d7406b5c00ed3803a5e00e93809959864544059390164c40b85d0261540783d01e0d408d6e0135a804d6602358808c6e02318808c5e02317409b5d00ed6409b5500ed44059590165440785d01e15408d6f0235ac08d6702358c08c6f0231b403c6b02319c09c6502717c03c5b02715c03c53022dbc08b6e022db408b5f012d7808b5b022d6808b578ccd5808b53012d4803b4f00ed380896b02258c1195b03a54c0994b00e50c0893b0164e4089330164c40886f02219c0b85f02e15c0384f02611c0883f01e0f40883701e0d40b81f0275b009d64026d9004b5c0135b009d6402719004b5c8c099008c7c0331d004b6c888d9006b4c012d200cb44022d0003b5003b1e008c700231b00ec6801b19004c6000eda009b648b49900ab5c8c59fa2f6720275f80ed7a0275da2e5720135b809d6d0275b009d6602759409d6401358809c6d0271962c37e032de80cb768acdc809b66026d9404b5e012d7404b5c00ed3803a5e00e93809959860544059390164c40b85d0261540783d01e0d404d6e0135b409c5d0271562536d01ada806b6603ad9409b5d01ad6806b56026d5406b5403b5b804d6d01317404c5a01315809c5502715006b6a01ad9804b568a0d5404a5689c9500495a0125580485a01215a2557c0275b004d6000f1a009c6403ade008b7001ad92242640231f00ec74888d9006b4c01690005a488505900b814 16 65535 6 63 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xda496c2234d2981cac0c05fc16f90b6c21a89b4f0aa4e55208d8c483fec9e82eec10689b32049615e97b2401799acc9f5c4f0123c78caa8630429901088824c00f06000f 0xad6e0435b408c6e0231880ec5903b1440ab6e02ad8806a5601a9540ea4e03a90809a3d0268d40a86e02a1880784d01e1140cb4e032d0809a5d01a96806a560269540ea4e03a9080ac6e02b1a40ac620431865d460012da404b6102ad640eb5102697406a5a01a95809a5502a95004a4e0129340ea3e03a8c80a86e02a1880ac6f0231b804c6b0131a406c6702b18c0ac6201318404c6002b17c08c5e01b16c0ac5901b15c0ac530231480ec5102adbc0ab6e012dac04b6901ad9c04b6302ad8804b6102ad7c04b5b01ad5c04b5302a9bc06a6b01a99c0aa6302a97e5e25d01a96c06a5702a9540aa5303a93c0ea4b03a91c0ea430128fc0aa3d02a8ec0aa379708d404a3301a5ac0a96301a56c0a95303a52c0e94302a4ec049335944ad2512302a1bc0a86e01a19c0a86202a17c0685702e13c0784d02e11c078450120fc0a83702e0bc0b82702e07e5a36c0169800396000e5300994400e5b00996400e530099440524d00ee7e03b9e80ee7603b9c80ec6d0371a6594650371840ec5d9611540eb76012db804b5e01698805a6003a5f80597a02a5d80597203a5580595506e5500394e0165281094600e508059350524d00592d02e1b40b8650160740781503b5be7a56e03b5ae7956a03b59e7756603b58e7656203b1bc04c6b03b19c04c639c8dbc0eb6b03ad9e6a36303ad7e6935d9a0d6c03b59994d5e1d35503ad4c03b51012d3e6434d988d2e6034797cd1404b4396c99804a5e0129380e96b7a858e5715b0165640e9530165459914b01250d6413b4884cc0b86f02e19c0b85f01e1740b85701e1540484f02e11c0b83f02e0dc0b81f0139f804e7d0335e804d790335d804d710335980cd6500f1b403c6900f19403c61022df803b7a01add803b72022db803b6d022db003b6a00eda403b6802ad9803b6502ad9003b6200ed8403b60012d7803b5a03ad5803b5200e91803a360165a4059610164e40393101e1b40786500e0f4078350339f804e7d0139d404e720335d804d750135b804d6d00f17403c5900f15403c51022df803b7a01add803b72012db803b6a012d9803b62012d7803b5d012d7003b5a00ed6403b58012d5803b55042d5003b5200ed4403b5000e91803a36016564049510164e4039310121740785500e0f40783500edb403b6a032d9803b6500e9b403a6a01a99803a6501a99003a5a01a95803a4a03a91808b6e00eda806b6600ed8804b5e00ed680eb5600ed4803a4600e8d80393d0164e40593500e4c40383d01e0d404e7e0139f40cd7e03b5f40cd6e0135a40cd6201358403c7d00f1e403c7500f1c40cb7e00edf410b7c00ede803b7900ede006b7600edd406b7400edc803b7100edc008b6e00eda806b6600ed8804b5e00ed680eb5600ed480ca7e94c9f003a4600e8d80c97e0165e40c9720165c6521700164e4039310321f80787d02e1f0078750321c80383d01e0d40eb4e00ed3403b4500ed0808a6e00e9a806a6600e98804a5e00e96804a5600e94804a4e00e93404a4c00e9280ea4600e91403a420164a40392100e0b407825022db803b6a01ad9803b62012d7803b5a012d5803b5200e91803a3600e4f4059390164d40393100e0f4078350139f404e7a0339d804e7503b5f804d7d0135b804d6d00f17403c5a00f16403c5801315803c5504315003c51022df803b7a01add803b72012db803b6a012d9803b62012d7803b5d012d7003b5a00ed6403b58012d5803b55042d5003b5200ed4403b5001295a5025400e91803a360125680595993c560049560125440593900e4c40485d0121680485601e1540b85400e0f4078350135b403d6900f59403d610231b808c6d02317808c5200edb403b6900ed9403b6100ed3403b450165a40596101e1b40786500f5bc03d6e00f5b408c6f0231ac08c6702318c08c5f02317408c5b01316408c5793515408c5301314403b6b00eda403b6700ed8c03b6100ed5c03b5500ed3c03b4b00ed1c03b430225ac0896302256c0595902254c0595103652c0d94300e4ec039330221bc0886702217c0785d02215c0785502e13c0b84700e0fc0383702e07c03d6f00f5b803d6d01b1bc0ac6d01b1ac04c6901b19c06c6501b18c04c6101b17c06c5b01b15c06c5300edbc03b6d00ed7c03b5b00ed6403b5300ed4403b4f00ed2c03b4700ed0c0696e01a5ac0596901a58c069620165840596001a56c0695302a52c0a94300e4ec0393301a1bc0786d01a19c0686501a17c0685702a13c0a84700e0fc0383702e07c10d6f0235b80ed6b01b5a80ed6701b59810d630235880ec6f0131ac0ec6701318c03c5f00f17803c5d00edbc03b6b00ed9c03b6300ed7c03b5d00ed3c03b4b00ed2403b4300ed040d96b03658c0d95b0165640d9530165440d94b01250c0393b00e4cc0b86f02e19c0b85f01e1740b85701e1540484f02e11c0383f00e0dc0b81f9555be5456b94559e4e56300f1bc03c6b00f19c03c6300f17c03c5b00f15c03c5300edbe4c36e00edac03b6a00ed9e4b36600ed8c03b6200ed7c04b5e00ed6c03b5a00ed5e4a35600ed4c03b5200e91803a360365ac0d96303656c0d95300e52c0394300e4ec0593900e4cc0393102e1bc0b86702e17c0b85700e13c0384700e0fc0383d00e0dc0783502e07c04e7e0139f40cd7a0135e40cd760135c40cd6603359408c7e01b1e806c760231c808c6e0271b408c6c02b1a80ec6902b1a00ac6602719409c6402318a2b46102318004c5e03b16a314598a51600ec560131480ec5101314009b6d00eda409b6500ed8403a4e00e8f805969016584059490165040786d01e1940784d01e11404b5c0335b804d62022db806b6a01ad9808b62012d7804b5a012d5804b5200ed38059390164c40783d01e0d40ce7e0139f404e750139c80cd760135d404d6e0135b408c7e01b1e806c760231c804c6e0131a804c6601318804c5e01317404c5c01316a4745991916004c5602715409c5401314804c5101314004b5d00ed6409b5500ed4403a4e00e8f805959012544059490165040485d01e1540784d01e11406b5c00e9700cd6e03358808b6e012da804b66022d8804b5e022d6808b56012d4803b4e00e938059390164c40783d01e0d408c6e01b1a806c6602318804c5e03b1680ec5601314803a4e00e8f80594d016524059450165040592501e134078450139f804e7d0335f80ed7d0335b804d6903358804d610331f809c7d0271f006c7a0331e406c7801b1d809c7501b1d00cc729111c6434700231b806c6a01b19808c620131780ec5a03b15804c52026df403b79026dd403b7100e93803a3e0325f8059790325c8059719085c0059490165040c87e01e1f40b87c01e1d40c87201e13407845012d7003a5c00e8f008b6e01ada806b66022d8804b5e012d6804b56012d4803b4e00e93803a3e0164e40593101e0f407835 17 131071 7 127 11 2047 22 4194303
def cc_32_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1add4f3cddcbff8b3f0a82fa21893f986b5868081947c556f746f406f406ad26ac066d066c0619553f747b13e263e003c0832e527ec26071baa188c0bb4002e 0x9d6f02b5ac09d6704358c04c6f0131ac04c6701318c04c5f04317804c5d026dbc03b6b02ada809b6702ad9803b63012d7c04b5e012d7404b4f00ed2c03b4900ed0c03b410129180a96b7c858c0995b04254c0494b01250c0993b00e4cc0b86f02a19c0b85f02615c0484f012128048470121180383f0260dc0b81f0275bc08d6e0275ac06d6a02759c06d6602758c08d620131bc04c6b01319c04c6300f17c03c5d026dbc03b6b02ada809b67026d9803b63012d7c04b5e012d7404b4f012d3803b4b00ed0c04b4202a5adf016302656c0595902654c0595101252c049430264ec0993900e4cd2f13102e1bc0a86702617c0785d02615c0785501213c0484700e0fc0983702e07c04c5f01316c04c5701314c07b5f01ed6c07b5701ed4c0fa5f02a96c0aa5703e94c04a4f01292c04a4701290c07a3f01e8ec07a3701e8cc0a85b03e14c0484b01210c0783b01e0cd6902b4b008c04d6f0135ac04d6701358c04c6fa191b804c6b0131a804c67a1519804c6301318a8336f02adac0ab679fcd8c04b5f012d7404b5b012d5e7e355012d4c04b4f012d3404b4b00ed2404b479f4d1404b4300ed0404a560129180a96b7b458c0495b01254c0494b016524049430125056813b4ac4cc0b86f02a19c0485f01215c0484f0121340484a01211c0484601e1167c04402e0fc0b83702e07c08d6f0235b808d6d0131ac08c6701318c08c570231580cc55022dbc08b6b022d9c08b63022d7c08b5d022d6c03b59022d5c09b55022d4c03b51012d3c0eb4b03ad1c04b4302299808a560225ac0896302256c0595902254c0595103a52c049430464ec119330221bc0886702217c0785d02215c0785501213c0b84702e0fc0b83702e07c06d6f02b5b406d6701b59404d6301b19c06c6601b19404c5f01317806b6f01adac06b6701ad8c04b5f02ad6c0ab57012d4c06b4f01ad3406b4b00ed2406b47026d1406b4300ed040696b01a58c0a95b01254c0694b016524069430165056713b4a44cc0686f01a19c0485f02a15c0684f01a1340684701e1140b83f02e0dc0b81f01b17c06c5b01b15c06c53026d7c04b5b026d5c04b5301ad3c04b4b012d0c0995b02654c0694b01a50c0a93b0124cc0985f02615c0684f01a11c0483f02a0dc0b81f01b5bc06d6e01b5b406c6f01b1b80ac6d01b17c04c5b01314c06b6f01adb809b6d9e0db006b6b00eda406b6701ad9406b6301ad8803b6100ed8006b5f01ad6c06b5701ad4c04b4f02ad2c0ab47012d0c06a6e01a5b80696b0165a40696301a588059610165800695b01a54c0a94b01250d6613b49c4cc0686f01a1b80786d01e1b00686701a1940686201a17c0685701213c0a84702e0fc0b83702e07c08d6f0235b404d6b02359c0ed650231bc08c6e0231b404c5f01317808b6f022dac08b67022d8c04b5f03ad6c0eb57012d4c08b4f022d3408b4b00ed2408b47026d1408b4300ed0408a6602291804a440225ac0896303a56c0495302252c0594902250c059410464ec119330221bc0886701217c0b85702213c0784d022128088470221180784501e1100b83f02e0dc0b81f01b5b403d6901b59403d610431b80ec6d03adb806b6d01adb003b6901ad940eb6200ed8409b4d026d167526e0165a40596101e1b4078650231b808c6202317804c5902314804c5101314010b5e012d640eb52012d440ea4e02693409a4503a90809a3d0268d4059490165040784d01e11403e7e00f9f408d7e01b5e806d760235c808d6e03b5b408d6c03b5a80ed6903b5a010d6603b596745640235880ed610235800ec6d0131a40ec650131840ab7a00ede40ab7600edc40ab6602ad940eb5e026d7409b5c00ed6409b5503ad4803b5100ed4009b4d026d140aa769789d010a669cc99004a5e01293805969016584059590165440786d01e1940785d01e15408d6e01b5a806d6602358a7145e03b1740eb5e00ed7403b5900ed5403b5200ed4403b509c0978059590165440785d01e15408c6e02318803c5e00eda80ab6600ed7403b5503ad3803b4900ed0803b4102a99a6e25e0129380784d01e11408d6e02358803b6d00ed940eb5e00ed6403b5200ed4403b4d00ed1404a5e00e96403a5200e94403a5001293a6c2490129080ea4101e174078550239f806e7a01b9d808e7200f1f403c7a02b1d803c7503b1b803c6d03b1b003c6900f19403c6200f18403c6000f17403c5503adf803b7d03adb803b6d03adb003b6a00eda403b6803ad9803b659bcd9003b6200ed8403b60012d7803b5d012d7003b5a03ad5803b559b4d5003b5200ed3803b4d02a9d804a6e01297803a369ac8d0059690165840593900e4c40786d01e1940383d01e0d40ed6f0135ac0ed6701358c09c6f0231b809c6b01b1a809c6701b19809c6302318803c5f00f17809b6f026db803b6b026d9c03b6303ad8803b5b03ad6809b57026d5803b53026d1c09b46026d140e96b03a58c0e95b01254c0994b016524099430165040993b00e4cc0b86f02e19c0485f02e15c0984f01e1340984701e1140383f0260dc0b81f03b9f80ee7a03b9d80ee7203b1b803c6d03b1b003c6500f18803c6100f18003c5d00f1540eb7e00ede80ab7600edc80eb6600ed9409b6403ad5803b55042d5003b4e00ed340ea760129b804a5e00e8da632340365a40d9610164e40393102e1b40b86500e0f40783503b5b80ed6203b17809c5d03b1480ea6601297a6723603b9f80ae7a02b9d80ee7203b5f80ed7a03b5d80ed7200f5b803d6d00f5b010c6e03b1b66646c03adb80eb6d03ad7809b5d026d7003b5903ad4803b5103ad4009b4d03a9d810a6e9849b004a5e012938059690165865915903a5440786d01e1940b85d02e1540ed6f02b5ac0ad6703b58c04c6f0131ac04c6701318c04c5f03b17804c5d026dbc03b6b026d9c03b6300ed6c03b59026d5c03b5300ed4404b47012d1810b4502a99804a5e02a5ac0e96303a56c0e95301252c0494a012518049430264ec0393302e1bc0a86702e17c0b85701213c0484700e0fc0983702e07c0eb5e00ed4803b5100ed3403b4501a9a806a6603b9f80ae7a02b9d80ee7200f1e80ac7603b1b803c6d03b1b003c6500f18803c6100f18004c5e00f17403c5500f1480eb7e00ede80ab7600edc80eb6600ed9409b64012d5803b55042d5003b4e00ed340aa760129b804a5e00e8da632340165a4059610164e40393101e1b40786500e0f40783501b5a806d6603b1b80ec6203a93809a4d03a90804a3d0165240594101e1340784503b9f80ae7a02b9d80ee7203b5f80ad7a02b5d80ed7200f5b803d6d00f5b00ec7e0131e80ec760131c803c6e00f1b40ab7a02add804b6e012db40eb5e026d7409b5c00ed640eb5200ed4403b50012d3804b4d012d3003b49012d0803b4102a9d810a6e9849b004a5e01293804a4c0165a405961016564059516685240494101e1b40786501e174078550121340b8450275bc0ed6b02759c10d6303b1bc0ec6b03b19c0ec6300f17c03c5e026dbc03b6b03ada809b6703ad9803b63012d7c04b5e012d7409b4f03ad3803b4b00ed2403b4303ad0803b4197099810a5e0129380e96b7ac58c0995b04254e5814b03a50c0993b00e4cc0b86f02e19c0b85f02615c0b84f02e11c0383f0260dc0b81f 16 65535 6 63 11 2047 22 4194303
def cc_32_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdfb3d626d153ccd2c90fba3cb3d9a6b59879970597008e248914835781097dcd70766b5466545f5c5a54574c4c2d3dba31ef2533209214ef14c010d00cd00033 0x3d6f00f5b806c6f01b1ac06c6701b18c06c5f01b16c06c5701b14c06b6f01adb810b6d01ad7c06b5e00ed6c03b5900ed4c06b5200ed4409b4f00ed2c0ab4a026d1c0ab4600ed0c06a6e01a9780aa4601a5b80696b01a58c0696201a56c0695302a52c0a9430264ec0393301a1bc0686701a17c0685e01a15c0685202a13c0a84700e0fc0983704e0940b81f02b5f404d7901b5d404d7100f1f403c7900f1d403c6d00f1a806c6600f19406b7e00edf410b7c01adb803b6d042db004b5e00ed680ab5600ed4803b4e00ed3406a7e01a9b80aa560165e4059710164e40393101a1f80787d03e1f00687501a1c80383d01e0d40f82500f1a806c6600f17403c5a02b15803c5500edb403b6a01ad9803b6500ed7403b5a01ad5803b5501ad5003b4e00ed340593900e4c403d6e02717404c5902715404c5100eda806b6600ed7403b5900ed5403b51012d3803b4202a918059590165440785d01e1540ad6e0235b40ac6d02b19403b6900ed8403b5d00ed6806b5600ed5408a6e02a9180a86e02a1880f82502b5f80ad7da715f004d7902b5d40ad720135c404d7000f1f403c7900f1d403c7100f1b403c6a01b19803c6502b19004c5e00f17403c5500f1480ab7e00edf69b37c00ede803b7900ede006b7600edd406b7400edc803b7100edc008b6e00edb69a36c00eda806b6600ed9406b6400ed880ab5600ed5403b4e00ed340aa7e02a9b80aa560165e4059710164e40393102a1f80787da341f00787502a1c80383d01e0d4168250231b804c5e00f16803c5601314809b6d01ada806b66026d9404b5e00ed6404b5200ed4404b4d00ed2404b4500ed040aa6e02a95a5d2540165240594101e134078450560940ad7e0275f409d7c01b5e80ad7901b5e006d760275d406d7402b5c810d71a615c008d6e01b5a806d660235880ac7d0131e40ac750131c403c5e00f17409b7d00ede409b7500edc409b6d01ada806b66026d940ab64012d7804b5d012d3803b49012d0803b4102a9f80aa6e02a91a5c2440165e4059710165640595102a1f80787da301f00787502a1c80785d01e1541582501adbc06b6b01ad9c06b6301ad7c06b5b01ad5c06b53022d3c08b4d022d2c08b4702ad1408b4301a9bc06a6b01a99c06a6301a97c08a5d01a96c06a5701a95406a5302293c08a4b02291c08a4302a8fc0aa3b02a8dc0aa3301a5ac0696301a56c0695302252c0894302a4ec0a9330464ac1192301a1bc0686e01a19c0686201a17c0685702213c0784d02211c0784502a0fc0a83702e0bc0b82702e07c05a680169000396800e5300994402b5f406d7901b5d40ad71a551f406c7901b1d40dc71a511b406c6501adf806b6e02ad5805a7a0169e005a6a01694805a420125780595a02a5580495200e5380594a042518039420164b40687e02e1f68f07c01a1d406872a241c0138350160740781500f1b80bc6601f18803c5e02ad3404b4902ad1404b4102e9a80ba6601a96806a5601a91806a4502a8f80aa32016124058410420a53902100eda80bb6600ed7403b5a01ad5803b5502ad3803b4201e9b80ba6600e98806a5e00e97404a4e00e9280aa4600e90803a3e00e8f40d83900e0c40582900e08406c6e03f1b403a6900e98406a4601a9140696e01e5780a9360165a80595a016508059320121380584a02a1180484200e0f80583a0420d80383201607406b6f02adb406b6b01ada406b6701ad9406b6302ad8407b5f02ad6c0ab5701ed4c06b4f01ad2c06b4701ad0c06a6fa489b406a6b01a9a406a6701a99406a63a4498407a5f02e96c0ba5701e94c06a4fa4093406a4b01a91c06a4501a90c0aa3f02a8ec0aa3702a8cc0696e01e5780694e02a4d80686b01a1a406863a3c1840b85b01e14c0684b01a10c0a83b02a0cd6d02b4dc08c03b5a01ad5804b4e00ed3403b4500ed0807a6e00e9a807a6600e98808a5e00e96806a5600e9480aa4600e91403a3e00e8f40582900e08407c6e01f1a807c6601f18808c5e01b16806c5602314803b4e00ed3406a5a01a95804a4e01293404a3e00e8e404a3200e8c40584901610407b5f01ed6c07b5701ed4c0ab4f01ad2c06b4702ad0c07a5f01e96c07a5701e94c0fa4f01a92c06a4703e90c0aa3fa348ee8c23702a8cc0785b01e14c0684b03e10d9c03b02a0cd6c02b4d808c03c6d00f1a806c6600f1940ac5e00f14806b6e00edb404b5e00ed680ab5600ed4803b4e00ed3406a6e02a9580d94900e5040593900e4c405a6a01694805a420125780595a02a5580495200e5380594a042518039420164b406c6f02b1b406c6b01b1a406c6701b19406c6302b18406c5f01b16c06c5701b14c06b6f056db406b6b01ada406b6701ad9406b63a28d8406b5f056d7406b5b01ad5c06b5501ad4c0ab4f02ad2c0ab4702ad0c06a6e01a9780aa4601a5ac0696901a58e8916101a56c0695302a52c0a9430564ed3313301a1b80786c02b1bea746d01b1ac04c6901b19e7746502b18c04c6102b17c06c5b01b15c0ac53a98dbea436d01adac03b6901ad9e36365a8cd8c03b61a84d7e9f35d01ad6c06b57a78d569d35302ad3e9934ba5cd1c0ab43a589ba9625e96c9180696b0165a6931630165840695b7d054d9b14b02a50d6b13b4c84cc0b86fa381b80786da2c1b00686701e1968806202e17c0685702a13c0b84702e0fc0b8370380940b81f0135bc04d6e0135b404c6b0131a404c6701318c04c6101315c04c55022dbc08b6b022d9c08b63022d7c08b5d022d6c03b59022d5c09b55022d4c03b51012d3c04b4b012d1c04b430225ac0896302256c0595902254c0595101252c049430464ec119330221bc0886702217c0785d02215c0785501213c0484702e0fc0b83702e07c04d6f0135b804d6d0131bc04c6d01317c04c5b01316404c5301314406b6f026db406b6b00eda406b6701ad9406b6300ed8406b5f01ad6c06b5701ad4c04b4f012d2c04b47012d0c04a4601a5b80696b0165a40696301a588059610165800695b01a54c0494b01250d6a13b4c04cc0686f01e1b40686701a1940685f01a15c0484f01211c0b83f02e0dc0b81f0135b403d6901359403d610131b404b6d00eda406b6500ed840ab5a02ad5804b4d026d1404a460165a40596101e1b40786500f9f803e7d0135b404d6901359404d610231f804c7a01b1d804c720231b804c6d0231b004c6a0131a404c6804319804c65a1119004c6201318404c6002ade803b7902add803b7102ad980ab65012d7409b55012d3403b49026d1403b4101295804a460165a4059610165240494101e1b4078650121340484a0121180784503e11008c6e01318a8245e01317403b6a02ad9803b5d00ed5403b4900ed0404a460121340484a0121180784503e11008d6e0135a804d6601358803c5d00eda80ab6600ed7403b5900ed5403b51012918059590165440785d01e15408d7e0135e806d760135c803c7d00f1e80ac7600f1d403c6d00f19403c5d00f16403c5500f1440ab7e00edf404b6e00edb404b6c00eda804b6600ed968136400ed8804b5e00ed7404b5c00ed6803b5900ed6004b5600ed568035400ed4803b5100ed4003b4e00ed3404a66012958059590125440593900e4c40485d0121680485601e1540f85400e0f407835 16 65535 6 63 11 2047 22 4194303
def cc_32_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa18326a38921122f328b21629868a602278485691f4c274719ac4b64cc97fa757d0545b34c0ad19ad404c4e5b736c54c0b5298d48cb31d8b46a97144cc39300c63c19b005a18002d 0x1b5a806d660131a804c6600f17803c5d00ed7803b5d00ed2403b4102a8f40ea350275bc08d6e01b5ac06d6702b58c08d6202b1bc04c6b01b19c04c6300f17c03c5e00f17403b67026d9803b6500ed7ebe35e00ed7403b4f012d3803b4b00ed1c03b4300ed080aa6f01a99c0ea5f02695c04a4f02a9340aa4703a91403a3f00e8dc0696b02a58c0995b03654c0a94b01250c0393b00e4cc0d92b02a1bc0686705617c0985701213c0a84700e0fc0383a00e0dc0383603a09c0d81f00f5bc03d6e00f5b409c6f0231b804c6b0131a406c6702718c09c6201318404c6002717c08c5e01b16c09c5901b15c09c5302314809c51026dbc09b6e012dac04b6901ad9c04b63026d8804b6102ad7c04b5b01ad5c04b5300ed3c03b4e00ed3409a6f01a99c0aa5f03a97406a5702a95409a4f02691c04a3f02a8f40aa3703a8d40996e01a5ac099630265880695b02a54c0994b02650c0a93b0124cc0e92b0261bc0686702a17c0685702613c098470120fc0a83703a09c1581f0435bc08d6e03b5ac06d6a03b59c06d6604358c08d6203b1bc04c6b03b19c04c6300f17c03c5d026dbc03b6b026d9c03b63012d7c04b5d012d3c03b4b00ed0eaa26e02695a612460268d80e96b7e858c1095b01656410953016545a214b01250c0993b00e4cc8912902e1bc0b86702e17c0785d02e15c0785501213c0b84700e0fc098370560940b81f0169c005a58ae05f00697401656004c540169c005a580225f00a974016562b85780235c006d64026d9009e7eae99e809e76ae59c803d6e00f5b40dc7a0271d804c6e0131b404c5e00f16404c5200f14410b6d026d9410b5d042d5405a720169a805a6801696805a4aadc5f80597a02a5d80597200e5680494a0164e8109360164b41586d0261940581d01e05409d6fb3d5bace56bb355a809d67b2d59aca563b2158ac646f0131aebf46701318c03c5f00f17803c5d026dbc03b6baf4da809b67af0d9803b63012d7c04b5e012d7404b4f012d3803b4b00ed2403b43012d0803b41aa49be9726704297ebb25d02695e1d25501293e7e24d98091e5f24500e8fc09a378345adf616302656c05959ad854c0595168452c049430264ec039332204ac6d06f17019c1585f01e1740985701e1540484f0e811c0383f0260dc1582701807c03d6f00f5b803d6d0131bc04c6b0131a404c6701318c04c6101317c04c5d01316c04c5901315c04c5501314c04c5100edbc03b6b00eda403b6700ed8c03b6100ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed3c03b4b00ed1c03b430229bc08a6d02299c0aa6502297c08a5d02295c0aa5501293c04a4700e8fc03a370225ac0896302256c0595902254c0595101252c0494300e4ec039330364ac0886f02219c0885f01e1740885701e1540484f01211c0383f00e0dc0e82703607c03d6f00f5b803d6d0131bc04c6d0131ac04c6901319c04c6501318c04c6101317c04c5b01316404c5701314c04c5100edbc03b6d00edac03b6900ed9c03b6500ed8c03b6100ed7c03b5b00ed6403b5700ed4c03b5100ed3c03b4b00ed2803b47012d1803b4301a9bc0ca6d01a99c06a6501a97c0ca5d01a95c06a5501293c04a4700e8fc03a3701a5b80696b0165a40696301a588059610165800695b01a54c0494b01250c0393b00e4cc0c92b01a1bc0786d01a19c0686501a17c0685701213c0484700e0fc0383703209c0d81f0135bc04d6b01359c04d6300f1bc03c6b00f19c03c6300f17c03c5d00f16c03c5700f1540eb6f022db80ab6b01ada80ab6701ad980eb63022d8804b5f012d7803b4f00ed380aa6601297803a4e00e8f80a96b03658c0495b01254c0394b00e50c0d93b0164e40d9330164c40b86f02a19c0485f01215c0384f00e11c0b83f01e0f40b83701e0d40b81f01317c04c5b01315c04c5300ed7c03b5b00ed5c03b5300ed3c03b4b00ed1c03b4301e97c07a5b01e95c07a5301293c04a4701290c03a3f00e8dc03a3302e57c0a95701253c0494700e4fc0393701e4bc0792702a16c0d85301212c0484300e0ec0383301e0ac0782302e06c04d6f0135ac04d6701358c03c6f00f1ac03c6700f18c03c5f00f17403c5b00f16803c5701315803c5500edbeb436e00edac03b6a00ed9eb336600ed8c03b6200ed7c04b5e00ed7403b4f00ed3803b4d03a9bc0aa6701297c04a5700e93c03a4700e8fc03a3d00e8deb223502a5ac0d96301256c0495300e52c0394300e4ec0593900e4cc039310364ac1686f02a19c0485f01215c0384f00e11c0383f00e0f40383a00e0dc0383601e0d6b103406809c0d81f0135bc04d6d0231bc08c6e0231b408c5f02317804c5b01314c08c52032dbc09b6d032dac03b69032d9c09b65032d8c03b61022d7c0ab5b02ad5c08b53012d3c0eb4b03ad1c04b4302a9580c96b0165a40c9630165840a95b02254c0e94b01250d7013b50c4cc0b86f0321b80786d01e1b00b86701e1940c86202217c0a85701213c0b84702e0fc0b83702e07c03d6f00f5b408c6f0231ac08c6702318c08c5f02316c08c5702314c03b6b022da803b69022d9c08b6600ed8c03b61022d5c08b56032d5409b4f00ed2c09b4700ed0c08a660229580896b02258c0895b02254c1194b03a50c0993b00e4cc0886f02219c0885f02215c0b84f02e11c0383f0260dc0b81f0335bc0cd6e0335b40ac6f01b1ac06c6702b18c08c5f02b16c0cc5702314c08b6f022db808b6d022d7c03b5b00ed6403b5300ed4409b4f00ed2c0eb4a026d1c0eb4600ed0c06a560325b80696b03258c0c96203256c0895303a52c0a9430264ec0393302e1bc0686702217c0b85702a13c0b84700e0fc0983702e07c03d6f00f5b409c6f03b1b409c6b0131a409c6702719409c6301318408c5f03316c0cc5702314c08b6f022db808b6d022d7c08b5e00ed6c03b53022d4809b4f00ed2c0eb4a026d1c09b4600ed0c0996b0165a4099630165840c95b02254c0e94b03a50c0993b00e4cc0986f01e1b40986701e1940885f02e15c0b84f02e11c0383f0260dc0b81f03b5b404d6903b59404d6100f1f403c7a02b1d803c7503b1d003c6d00f1a803c6900f1a00cc6600f1940ec6400f18404c5e00f17403c5500f14808b7e00edf408b7c00ede806b7600edd40cb7400edc808b6e00edb408b6c00eda803b6900eda00cb6600ed940cb6400ed8803b6100ed800eb5600ed5403b4e00ed340aa7602a998059690165840593900e4c40786d01e1940383d01e0d410c6d01b1a806c6603b19409c5d01b16806c5602715406c5403ad740eb550269b409a650269740ca5a03295809a550165640595101e174078550235f806d7a01b5d808d720235b809d6d0235b00cd6a03b5a40cd6803359809d6502759008d6204358408d6003b1b404c6903b19404c6100f17803c5d026df40ab7a02add809b7503add009b6d032da803b6900eda00cb66026d9409b6400ed8404b5e012d7404b4e00ed2404b4200ed040aa7602a99810a5eaa897005969016584059590165440786d01e1940785d01e15408c6f0331ac0cc6702318c08c5f9e91740cc5b0131640cc57abd15408c5301314408b6fab8db40cb6b032d9ead365022d8c08b5f8e8d740cb5b00ed640cb57ab0d5408b5300ed440eb4faacd2ea934703ad0e96266a589580c96b02258c0c95b01656408953016545a014b03a50d6f13b5084cc0886f02e19c0885f01e1740b85701e1540b84f02e11c0b83f02e0dc0b81f0135bc04d6e0131ac06c6a01b19c06c6601318c06c5701b15806c5502adbc06b6b01ad9c0ab6302ad7c09b5d02ad6c03b5902ad5c09b5502ad4c03b51012d3c0ab4ba70d240ab47012d0c0ab4101a5ac0a96302a56c0595902a54c0595102a52d9f14901250c0a9415b84ed4113302a1bc0686702a17c0785d02a15c0785501213c0a84702e0fc0b83702e07c03d7e00f5f403d7c00f5b80ac7d01b1e406c7502b1c40ac5d0131640ac5501314406b7a00ede406b7801add806b7501add003b7101ada806b6601ad9406b6401ad5806b5502ad380ab4201a9f806a6e02a91806979a545c405959016544109395004c40687e02e1f69207c01a1d4068720561c00785d01e1541382501b5b403d6901b59403d610271b809c6d026db806b6d01adb003b6901ad9404b6200ed8406b5a01ad5804b4e026d3409b45012d08059690165840786d01e19403d6f00f5b80ac6f01b1ac06c6702b18c09c5f02717409c5b01316409c57a9515409c5301314403b6b01ada806b6701ad9803b6301ad5c06b5601ad5409b4f026d3803b4b026d1c03b4302ad080696b7d458c0995b016564099530165459e14b02a50c0993b0264e4039334fc4c40b86f01a19c0985f01e1740985701e1540a84f02e11c0383f0260dc0b81f02b5f406d7901b5d40ad7100f1f403c7a00f1e403c7801b1d803c7501b1d003c6d00f1a806c6600f19406c6402b17803c5201adf803b7d026df006b6e00edb410b6c012d7803b5a02ad5803b5200ed3803b4d01a9f806a6e02a958069790365c40d94900e5040593900e4c40687e02e1f69107c01a1d406872a281c00383d01e0d41382501b1a806c6601b19404b5e02ad680ab56012d4803b4e01a9b80aa560164e40593101e0f40783503e09406d7e0235f6a257c00f5b803d6d02b1f404c7901b1d404c710231b406c6901b19408c6102317404c5902b15404c5100ede406b7500edc406b6a00eda406b6601ad9406b6400ed8406b5601ad5406a7e01a9b808a6c02a918059790165c406969022584059590165440687e01e1f40f87c01a1d4068720221b40686501e1740785503e09406c6501a9b80aa5601a1b80686203e09410d6fa815b810d6d02b1bc06c6b01b19c0ac6302317c0ac5b04315c08c5300edac03b6901ad9c03b6300ed8406b5701ad5806b55026d3c03b4b026d1c03b430229ba5e24601a5ae9416304256c0895367452c0a9430264ec0393302e1be9006e01a19c1586202217c0b85702a13c0b84700e0fc0983703e0940b81f 18 262143 7 127 11 2047 22 4194303
def cc_32_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9385a431688d0207387fc41f5937412dad46631098c006241987835bcc54f40510592838432dce9c635a98b73f26edc91941b12c6a0412cf84885100443f810fa082e21088600044 0xf1a806c6601317803c5d00f15403c52022db803b6a01ad9803b62012d5803b5500ed3803b4d00e8f40ea3500e4f4059390164d40393100e0f40783500ed6806b56012d3803b4d00ed1403b4201e9b803a6a01e99803a6202297803a5a01a95803a5201291803a4500e8f803a3d00e4b40b9250160a4038210139f804e7d02b5f804d7d02b5b804d6901358804d6102b1f803c7db7d1f003c7900f1d403c7200f1c403c7000f1a806c6601317803c5d00f15403c5202adf803b7db40df003b7a00ede403b7801add803b7501add003b7200edc403b70022db803b6db68db003b6a01ad9803b6501ad9003b62012d5803b5500ed3803b4d03a9f40aa7500e8f40ea3502a5f80597902a5c805971b785c00593900e4c40a87e01e1f6dd07c01e1d40a87200e0f40783500f5bc03d6e00f5b40ac6f0131ac04c6901b19c04c630131840ac5f01316c06c5701314c03b6f02adb803b6d00ed7c08b5e00ed6c03b5700ed4c03b5200ed1c09b4600ed140aa6f01a99c0aa5f03a97406a5702a95404a4f02a91c03a3f00e8dc0a96e01a5ac0a96302a5880695b02a54c0a94b01250c0393b00e4cc0d92b02a1bc0686702a17c0685701213c0a84700e0fc0383703a09c0d81f02b5b808d6d0231b804c6d01316404c5100eda403b6100ed6806b5603a9b40aa6502a5b80a96202a1b80a86200f5b80ec5d0131640ec5501314403b5d00ed6403b5500ed4408a6e0229780ea4600e8d8059590165440d92901e1740785503e09403d6f00f5b803d6d0231bc08c6d0131ac08c67b6919404c6302317c08c5d01316c04c5902315ed045501314c04c5100edbc03b6b00eda803b6900ed9c08b6600ed8c03b6100ed7c03b5d00ed6c03b5a00ed6403b5800ed5c08b5600ed5403b5300ed4403b4f00ed2c03b4700ed0c08a6f0229b408a67a6899408a5f02297408a57b6495404a4f03a91c03a3f00e8dc0896b02258c0895b016564089530165440d94b01250c0393b00e4cc0d92b0221bc0886702217c0785d02215c0785501213c0f84700e0fc0383703e09c0d81f00f5bc03d6e00f5b406c6f02b1b404c6b0131a406c6701b19404c6301318406c5f02b17404c5b01b15c06c5501314c03b6f00edb403b6b00eda403b6700ed9403b6300ed8403b5f00ed6c03b5900ed5c03b5300ed4403b4f00ed2c03b4700ed0c06a6f0329b406a6701a99406a5f03297406a5701a95404a4f02a91c03a3f00e8dc0696b0165a4069630165840695b01a54c0a94b01250c0393b00e4cc0c92b01a1bc0786d01a19c0686501a17c0685701213c0a84700e0fc0383703209c0d81f0275bc08d6e0275ac06d6a02759c06d6602758c08d620131bc04c6b01319c04c6300f17c03c5e00f17403b6f00edac03b6a00ed9c09b6600ed8c03b5f012d7803b5d00ed3c04b4e00ed2c03b4900ed0c03b4200ed040ea6f02a99c09a5f04297409a5702695404a4f01293404a4704291403a3f00e8dc0a96b03658c0995b016564099530165440494b01250c0393b00e4cc0d92b0561bc0a86702617c0785d02615c0785501213c0484700e0fc0383704209c0d81f00f1a00cc6403ade008b7001ad92d52640231f00ec7401ad300ed6f0135ac0ed6701358c03c6f00f1ac03c6700f18c03c5f00f17403c5700f15403c53b50dbc08b6e03adac06b6a03ad9c06b66b4cd8c08b62042d5c09b5600ed3c03b4e98c95803a4e00e8f80d96b03658c0d95b01254c0394b00e50c0d93b0164e40d9330164c40b86f02e19c0485f02e15c0384f00e11c0b83f01e0f40b83701e0d40b81fb815bc04d6bb7159c04d6300f1bc03c6b00f1a803c67b6d19803c6300f17c04c5e00f17403c5700f15403c5300f14803b6fb60db803b6b00eda803b67b5cd9803b6300ed8803b57b58d5803b5500ed3c03b4e00ed36ab26fa6499c04a5f98895c03a4f00e91c03a3f00e8f403a37b488d40d96b03658c0d95b01254c0394b00e50c0393b0164e40393300e4c40d92b1b81bc5e06701217c3b05700e13c0384700e0fc0383d00e0dc0783506c09c0d81f0135b403d6901359403d610231b804c6d02317804c52012db403b6901ad9403b61022d6808b56012d3409b4503a9b40ea650165a40596101e1b4078650235bc08d6e0235b408c6f0131ac08c6701318c08c5702315ad0455022dbc03b6b022da808b67022d9803b63022d5c08b56026d5404b4f00ed2c09b4700ed0c08a6f02299c08a5f02297408a5704295404a4f03a91c03a3f0268dc0896b02258c0895b016564089530165441194b01250c0993b00e4cc1092b0221bc0886702217c0785d02215c0785501213c0f84700e0fc0983703e09c0f81f0279f809e7d0279f006e760279d406e7402b9c80ad7d02b5d403d6e00f5b409c760271d409c6e02b1b408c6c01317803c5a00f15804c52026df406b7a01add809b75026dd004b6e012db404b5e00ed6404b5200ed4404b4e012d3404b4c00ed2404b4501ad0803b4100ed000ea6d0269940aa5d03a9540aa4d03a9140a9797f45c409969ae8584059490165041586d0261940784d01e11406d6f02b5b404d6b01b59c06d6501358c06c6701b19806c6501317c04c5e00f16c03c5a01b15c03c5601314c04c5201adbc09b6d00edac06b6701ad9403b63012d7c03b5b026d5c03b53012d3c04b4d00ed2c03b4901ad1c04b4500ed0c03b4101a9bc06a6701297c0aa5701a93c06a4d01a91c0ca4500e8fc09a3701a5ac0696901a58dfc16102a56c0495301a52c0594901a50c059410264ec039330324ac0686f01a19c0485f02a15c0684f01a1340684701e1140383f0260dc0c82704e07c06c5f01b15c06c5302ad7c0ab57012d4c06b4f012d2c06b47012d0c09a5f02695c03a5301a93c03a4b01a91c03a430128fc03a3b0268dc03a3303256c0c95301a52c0694302a4ec049330264ac0392303217c0c85701a13c068470120fc0a83700e0bc0982704e07c06d6f01b5b806d6d01b1bc06c6e02b1b406c5f01316c06c5701314c06b6f01adb809b6d01ad7c03b5b01ad5c03b53012d3c03b4b026d1c03b4301a9bc06a6e0329b6cc26c01a99c06a6501a98806a5f01a95c04a4f02a91c03a3f0268dc0696e01a5ac0596901a58c069620165840596001a56c0695302a52c049430264ec039330324ac0686f01a1b80786d01e1b00686701a1940686201a17c0685701213c0a84700e0fc0983703209c1381f0239f809e7d0239f00ae7a0279d809e750279d2c757db155d403d6e00f5b409c7e0271f409c6e02b1b406c6c01317803c5a00f15804c52026df40ab7a026dd809b75026dd004b6e012db404b5e00ed6404b5200ed4404b4d02ad2803b4900ed2009b46012d1404b4400ed0410a6d02699410a5d04295410a4d0429160f1797ec5c409969ae4584059490165040f86d0261940784d01e11408c6e0131780ec5a03b15804c52022db409b65026d3403b49026d1403b410229b80ea5602293803a3e0165240594101e1340784503e09408d6f0235b404d6b02359ec456501358c08c6f0231b808c6d01317c04c5e00f16c03c5a02315c03c5601314c04c52022dbc08b6d00edac08b6a022d9c08b66026d9403b63012d7c03b5b026d5c03b53012d3c04b4d00ed2c08b4a00ed2408b47022d1804b45012d1003b4300ed0408a6f02299c04a5f03a95c08a4f02293408a47b2491403a3f0268dc0896b0465a4089630225841195b01254c0894b016524089430165040993b00e4cc1192b0221bc0886701217c0f85702213c0784d02211c0784500e0fc0983703e09c0f81f0239f009e7401b1b009b740139f804e7d0235f806d7a02b5e40ad7801b5d808d72b1d5c408d700235b809d6d0235b00ad6a00f5a403d6801b59809d6501b59003d6200f58403d600131e804c7902b1d804c7102b19804c6500f17803c5d02ade80ab76026db40ab6a00eda403b6802ad9809b65026d9003b61012d7804b5d012d3803b49012d0803b4103a9b40aa6503a9740ea550129340ea450165a4059610165640595168c5240494101e1b40786501e174078550239f009e7401b1b009b7cb0c5c008d6e0135b40ac6e0231b404c5e01314809b6d026d9406b4a012d180a96e0165a40a962016586c216002a1b80a86201b1b006b4a012d1808d6e01b5a80ad6901b5a006d6602358ac3561b095800ac6e01318803c5e00f17406b6a01ad9804b5e012d7404b4e00ed2404b4200ed040ea5d03a95404a4d03a9140595d016564059550165440594501e174078550121341684501f1b807c6a01f19807c6202317806c5a01b15808c5200ed3803b4d01a96806a5601293804a4d0128f803a390128c803a3102e5340b9450124f40b935016124058410139f804e7d0235f809d7d0235f003d7a00f5e403d7801b5d809d7501b5d00ad7200f5c403d700235b806d6a02b5a406d6801b59808d62b15586c456002b1f804c7d02b1b804c6901318804c6100f17803c5d02adf809b7d026df003b79026dd40ab7200edc403b7001ada806b66012d7804b5d012d3803b49012d0803b4103a9f40aa7503a9740ea550129340ea4502a5f80597902a5c805971b045c0059590165440a87e01e1f6c007c01e1d40a87201e1740785501213416845 18 262143 7 127 11 2047 22 4194303
def cc_32_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x91ac22ab8858a5f4447829dbe456cc599ea964e5989155cab5622151ed527c04980d1e8f47a011c843df28f5053c420f1003b818d4b32d6f893c41bd24573010e9c2243014e8000a 0x3d6f00f5b40cc6f03b1b40ac6b0131a40cc670331940ac630131840ac5f01b16c06c5702b14c09b6f022db409b5f00ed6c03b53026d3c03b4b026d1c03b4301a99806a5602a93809a360325ac0596903258c0596101a56c0c95303a52c0a9430264ec0393302e1bc0786d02e19c0786502e17c0685702a13c0b84700e0fc0983702e07c06d6e0175b003c6f00f1b803c6d01adbc0ab6d01adac06b6901ad9c06b6501ad8c0ab6101ad3c06b4b01ad1c06b4301a9bc06a6e0269b406a4f01a93803a4b00e92403a4301a90803a410268fc03a3b02a8e809a370268d803a3301a5bc0c96d01a59c0696501a53c0c94d01a51c0694502a4fc0a93700e4bc0992701a1bc1386d01a19c0686501a13c0684702a0fc0a83700e0bc0982703205c03e7e00f9f40ad7d01b5e406d7502b5c406c7e0271f406c6e00f1a406c6200f1840ac5a0271580cb7d01add40cb6d01ad9405a7a0169e005a6a01698805a5a01694805a4a00e90805a3a00e5a80495e0165680a9560125480594a0164e80c9360164b41387d01a1d40582d0160740781500f5bc03d6e00f5b406c6f02b1b406c6b01b1a406c6701b19406c6302b18406c5f01b16c06c5701b14c06b6f01adb809b6d01ad7c06b5e00ed6c03b5900ed4c06b5200ed4409b4f00ed2c0ab4a026d1c09b4600ed0c06a6f0329b406a6701a99406a5f03297406a5701a9540aa4f02a91c03a3f0268dc0395b01a55c0595302a53c0594b02a51c059430164ec0993700e4cc0592b03249c0686f04e1b40686701a1940685f01a15c0a84f02a11c0383f0260dc0c82701607c1381702b17c06c5b01b15c0ac53026d7c03b5b01ad5c03b53026d3c03b4b026d1c03b4303297c06a5702a93c0ea4700e8fc09a3700e56c0595701654c0594f01652c0594701650c0593b0164dc039330164ac0592704e17c0685702a13c1684700e0fc0983705609c0581f01605c03d6f00f5b803d6d02b1bf0046d01b1ac04c6901b19ecb46502b18c04c6102b17c06c5b01b15c0ac53026dbeff36ebc4db409b5fbfcd7803b5b00ed6403b53bc8d4803b51026d3c03b4bb6cd2809b47af0d1803b430329befe26d01a99e3626503297ead25d01a95e9e25502a93c0ea4700e8fc09a37bf45b80696b0165a6fc163bec58805961be85800695b80054da414b02a50c0993b00e4cc8b12b04e1bc0786d01a19c0786504e17c0685702a13c1684700e0fc0983705609c0701f01b5b804d6200f1b803c6a01319803c6201317803c5a00f15803c5200eda806b6600ed3403b4900ed1403b410329340ca450165240594101e1340784501b9f804e7d0139d404e7201b5d804d750135b804d6d00f1f403c7a01b1d803c7500f17403c5900f15403c5101adf803b7d012db803b6a012d9803b62012d5803b55be0d5003b4e00ed3404a5d03295403a3d0328d4069790225c4059590125440593900e4c40485d01e1540383d01e0d404d6d00f5a403d6500f58408c6d00f1a403c6500f18406c5e01b14803b6d00eda403b6500ed8403b5a01ad580ca6d032994059690165840786d01e19404d6901358403c6d00f1a806c6600f19406b6e00edb404b5e00ed680ab5600ed4803b4e00ed3403a3d0328d4059390164d40393100e0f4078350139f804e7d01b5f808d7d01b5b804d6901b58804d6100f1f403c7900f1d403c7100f1b403c6a01b19803c6501adf803b7dbd8df006b6e00edb404b5e00ed680ab5600ed4803b4e00ed340ca7d01a9d403a3d0328d40697e0165e4069720165c6f51700164e40393101a1f80787d03e1f00687501a1c80383d01e0d403c5f00f16c03c5700f14c0ab5f02ad6c0ab5702ad4c06b4f01ad2c06b4701ad0c0ca5f03295c06a4f01a91c0aa3f02a8dc0d95b03654c0694b01a50c0a93b02a4cc0c92b03e17c0f85701a13c0684702a0fc0a83703209c0d81f00f5bc03d6e00f5b406c6f01b1ac06c6701b18c06c5f01b16c06c5701b14c03b6f01adb803b6dbccdb003b5f01ad7803b5d00ed3c03b4b00ed2803b4702ad1803b4301a9bc06a6701a97c06a5702a93c0aa4700e8fc03a3701a5b80696b01a58c0696201a56c0695302a52c0a94300e4ec039330324ac0686f01a19c0685f01a15c0a84f02a11c0383f00e0dc0c82703607c03d6f00f5b803d6d0231bc06c6b01b19c08c6302317c08c5d02316c04c5902315ed045502314c04c5100edac03b6a00eda403b6701ad9803b6300ed8403b5701ad5803b5500ed3c03b4b00ed1c03b430229bc08a6d01a99c10a6502297c08a5d02295c10a5502a93c0ea4700e8fc03a3701a5ac0896302256c0595902254c0595103652c0a94300e4ec039330364ac0886f01a19c0885f01e1740885701e1540a84f03e11c0383f00e0dc0f82703607c03c5c9c09926e2440235b804d6a01359808d6200f17403b5d00ed6403b5500ed467025603a918059590165440785d01e156ee46c03adb003b609c097008d6f0235b804d6b0135a80ad6701359808d6302358808c6f0231b804c6b02b19c04c6302318803c5f00f17803c5d00edbc03b6b00eda803b6702ad9803b6300ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed3c03b4b00ed2403b4700ed0c03b410229bc0aa67bc097eef25dbb495e6f25501293e8124d03a91e6d24500e8fc03a3702a5ac0896303656c0595903654c0595103652c0494300e4ec039330364ac0886f02a19c0f85f01e1740f85701e1540484f03e1340f84703e1140383f00e0dc0f82703607c0ec6c9c519004b4c9b099003a3c022db80eb569c4d5403b4e0164e40593101e0f40783503b1b003c60012db27135803ad42e926c0235bc0cd6b03359c08d6300f1bc03c6d00f1ac03c6700f19403c5f00f16c03c5700f14c08b6f022db80eb5f012d7aeb35bba8d6ae83579bcd580eb53012d4803b4f00ed3808a6e9ac95803a4e00e8f80c96b02258c0d95b03654c0394b00e50c0d93b0164e40d9330164c40886f02e19c0b85f02e15c0384f00e11c0b83f01e0f40b83701e0d40f82502e07c08d6fbdd5aef456702358c03c6f00f1b403c6b00f1a803c67bc919803c6500f17c03c5b00f15c03c5300edbef136e00edb403b5f012d7803b5b00ed6803b57bb0d5803b5300ed4803b4f00ed3803b4d0229be9d2679fc97e6a25700e93c03a4700e8fc03a3d00e8dee72350365ac0896303656c0d95300e52c0394300e4ec0593900e4cc039310364ac0886f03e19c0f85f03e15c0384f00e11c0383f00e0f40383701e0d40f82703607c04d6f0135b804d6d0131bc04c6b0131a404c6701318c04c6101317c04c5d01316c03c5901315c04c5500f14c03c51022dbc08b6d00edac08b67026d9403b63022d7c08b5d00ed6c03b59022d5c09b5500ed4c03b51012d3c03b4b012d1c03b430229bc08a6702297c08a5d02295c0aa5501293c04a4700e8fc09a370225ac0896302256c0595902254c0595101252c049430264ec0393303a4ac0886f02219c0885f01e1740885701e1540484f01211c0383f0260dc0e82703e07c04d6f0135b804d6d0131bc04c6d00f1ac03c6901319c04c6501318c03c6101317c04c5b01316404c5701314c04c5101adbc09b6d00edac03b6901ad9c06b6500ed8c03b6101ad7c09b5d00ed6c06b5701ad5403b53012d3c03b4b012d2804b47012d1803b4301a9bc0ca6d01a99c06a6501a97c06a5701293c04a4700e8fc09a3701a5ac0596901a58c0596101a56c0695301252c049430264ec039330324ac0686f01a1b80786d01e1b00686701a1940686201a17c0685701213c0484700e0fc0983703209c1381f0135bc04d6b01359c04d6303b1bc08c6e02b1ac06c6a02b19c06c6603b18c08c6200f17c03c5e026dbc03b6b026d9c03b6300ed6c04b5700ed4c09b47026d140aa6601297804a4e0268d80a96b03a58c0495b01254c0e94b0165240e9430165040993b00e4cc0b86f02a19c0485f01215c0b84f01e1340b84701e1140383f0260dc0b81f01317c04c5b01315c04c53026d7c03b5b026d5c03b53012d3c03b4b012d1c03b4303a97c0aa5701293c04a4700e8fc09a3701657c0595b01655c0595301253c0494b00e50c0593b0164dc039330164ac0592705a17c0a85701213c0484700e0fc0983705609c0581f01605c04d6f0135ac04d6701358c04c6fb951b804c6b0131a804c67b9119804c6301318803c5f00f17803c5d026dbc03b6b026d9c03b6300ed6c04b5a00ed6404b57012d5803b5300ed4404b47012d1ad634503a9bc0aa6701297c04a5d01295e6425501293c04a4d01291ee324500e8fc09a3702a5adfe16301256c0495301252c0494a016526e2148012518049430125040993b00e4cc8a12b05a1bc0a86701217c0485701213c0484d01211c0784500e0fc0983705609c1881f0139f804e7d0135e804d7902b5d804d7102b59804d6500f1e80ac7600f1b403c6a00f1a403c6802b19803c6502b19003c6101317803c5d00f15403c52022df803b7d022df003b7a01add803b7502add003b72022db803b6d022db003b6a00eda403b6802ad9803b6502ad9003b6200ed8403b60012d5803b5500ed3803b4d03a9b40aa6500e8f40ea350165a4059610164e40393101e1b40786500e0f4078350135b403d6500f1a403c61026d9803b6500ed6806b56012d1803b45 18 262143 7 127 11 2047 22 4194303
def cc_32_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9508639b58be522f0188c6223008664e06277ca9ddf276e72da5296685982af5aeb9542f54e054a9252211470351a0523c642ac8eac0340d4adc52272071311769c3c43069100034 0x4c5f01316c04c5701314c08b5f02ad6c09b57022d4c04b4f012d2c04b47012d0c08a5f02a95c04a4f01291c10a3f0268dc0a95b02254c0494b01250c0993bc7c4cc9112b02217c0a85701213c0484703e0fc0983703e09c0f81f0135bc04d6b01359c08c6f0231b804c5f01317808b6f02adac0ab67022d8c04b5f012d6c04b57012d4c0eb4f026d340eb4b00ed240eb47026d140eb4300ed0408a6e02a99804a5e01295804a4e9408fa3e23602a5ac0896301256c0495303a52c0594903a50c059415d04ed4b1332404a40886f02a19c0485f01215c0b84f01e1340b84701e1140b83f02e0dc0f82502e07c0eb4e00ed3403b4500ed0808a6e00e9a806a6600e98804a5e00e96804a5600e9480ea4600e91403a3e00e8f40592900e4840382d01e09404a5c0231b806c6a01b19808c6201317804c5ac6d1662745801315804c5201314404c5000ed3803b4d03a9380ea4d03a8f803a3903a8c803a310165240594101e1340784501698804a5a01690805a3a0225b80596a01a598059620125780495a0125580495200e4f80593ac644d8039320164b40581d01e05404c5f01316c04c5701314c08b5f02ad5c08b53012d3c04b47012d0c08a5f02a96c0aa5702294c04a4f01292c04a4701290c0ea3fc708ef1a23703a8cc0a95b02254c0494b01250f1813b03a4cd7312b52448c0885f02a15c0484f01211c0e83f03e0dc0f82f03e09c0f81f01317c04c5b01315c04c53022d7c0ab5b02ad5c08b53012d3c04b4b012d1c04b4302297c0aa5701293c04a4793c8fe3d23701657c0595b01654c0494f01252c049430164fc0593b0164dc059330164ac0592702217c0a85701213c0484703e0fc0f83703e09c0581f01605c04c5f01316c04c5701314c07b5f01ed5c07b53012d3c04b47012d0c08a5f02a96c0aa5702294c04a4f01292c04a4701290c07a3f01e8ec07a3701e8cc0895f02a55c0494f01251c0793f01e4dc0b92f02e49c0a85b02214c0484b01210c0783b01e0cd7202b51808c0b81b0135bc04d6d0135ac04d6a01359f2356601359404c6fc891b804c6d01317c04c5e01317408b6f02adac0ab67022d8c04b5f012d6c04b57012d4c04b4f012d3404b4b012d2803b49c84d2004b47012d1b20345c78d1004b4300ed0408a6f02a99c04a5f01295c04a4f01293404a4a01291c04a46c74917172449388fe3c23702a5ac0896301256c0495301252c0494a01652716148012518049430125057113b5144cc8f12b0221bc0a86701217c0485701213c0484d0121280484701211807845c541100f83f03e0dc0f82703e07c03e7e00f9f406d7e0135f404d750135c804d6d0135a404d6501358406c760131d408c66013196f646401317804c5d01ade803b7901add803b7101ad9806b65012d3403b49026d1403b410229f406a750229b40ca650129340ca450165a4059610165240494101e1b4078650121340784500f5b803d6d02317404c5902b15404c5101ada803b6901ad9803b6101ad5806b550229b406a650229740ca55016594059590165540595101e174078550139f804e7d01b5f808d7dbe15f003d6e00f5b406c7e0231f406c6e0131a406c6201318408c5d0131640ac5501314409b7d00ede406b7500edc406b6a00eda406b6600ed8406b5601ad540ca7d01a9d408a6d01a99408a5d0329540697e0165e4069720165c7121700165640595101a1f80787d03e1f00687501a1c80785d01e15403e7e00f9f408d7e0135c808d6e0135b408d6c01359404d6201358404d6000f1f804c7a01b1d803c7202319804c65b4119004c5e01317408b7a00ede408b7600edc408b66026d9404b5d026d5404b4d00ed2409b4500ed0408a7d02a9d408a6d03a99404a4d03a91411969022584059490125040886d03e1940484d01e11404e7d00f9e406e7500f9c404d7e0135f404d7c00f5b803d6d0231f808c7d0231b808c6202317808c5d02317004c5902314804c5102314009b7d00ede406b7500edc408b6a00eda408b6600ed8408b56026d540ab54026d3409b450429f410a750229b410a6502297410a550165e4059710465640895101e1f4078750221740f8559d49d004d6d0235a404d6502358408c6d026db403b69026d9403b61026d3409b459d49980ea4600e8f8059690165840786d01e19410c7c026df003b709d49b005a700465500f8140169e004d6f0135b403d6b00f5a40ad6701359408d6300f58408c6f0231b808c6d02317c08c5e01316c0ac5701314c08c52026dbc09b6d00edac03b69026d9c06b6500ed8c03b61022d7c03b5b02ad6809b5702ad5803b53012d3c09b4d00ed2c09b47026d1403b43c389bf0d26dc3099e7426502297c0aa5701293c0ea4700e8fc09a37c2c5ac05969c2858c0596102a56c0895369c52c049430264ec039332384ac0f86f01e1b40f86701e1940885f02a15c0484f03e11c0383f0260dc0f82703e07c03d6f00f5b808c6f0331ac0cc6702318c10c5f0431740ec5b01316410c579d11540ec5301314403b6b026d9c03b63026d5c06b55026d3c03b4b026d1c03b430229b808a5e9cc91809a360325ac0896304256c0595904254c0595169852c0e9430264ec039332344a40886f02e19c0b85f01e1740b85701e1540b84f02e11c0383f0260dc0f82502e07c03d6f00f5b803d6d0231bf1346bc4519c08c6302317ecf45dc4116c04c59c3d15f0945502314c04c5100edaf0636a00eda409b67bfcd9803b6300ed8409b57bfcd5b05355026d3c03b4b026d1c03b430229beae26da8499e9f26502297e3a25d04295f08255a0c93e7224700e8fc09a370465ac0896304656c0595902254c0595169452d891430264ec039332304ac0886f03e19c0885f01e1740f85701e1540f84f03e11c0383f0260dc0f82703e07c03d6f00f5b803d6d01b1bc06c6b01b19c06c6302317c08c5d02316c08c5702b15408c5300ed9c06b6600ed9403b57022d5803b55bccd5003b4f00ed2c03b4700ed0c06a6f01a99c08a5f02295c0aa4f02a91c03a3f00e8dc0696b01a58c0895b02254c0a94b02a50c0393b00e4cc0c92b01a1bc0686702217c0885702a13c0a84700e0fc0383a00e0dc0383603209c0d81f00f5bc03d6e00f5b406c6f02b1b406c6b0131a406c6701b19406c6301318406c5f01b16c06c5701b14c03b6f01adb803b6d00ed7c06b5e00ed6c03b5900ed4c03b5200ed4403b4f00ed2c03b4a00ed1c09b4600ed0c06a6f0329b406a6701a99406a5f03297406a5701a9540aa4f02a91c03a3f00e8dc0696e01a5ac0596901a58c069620165840596001a56c0695302a52c0a94300e4ec039330324ac0686f01e1b40686701a1940685f01a15c0a84f02a11c0383f00e0dc0c82703607c0ad6f0135b806d6b01b5a806d6701b59804d630135880ac6f0131ac06c6a01b19c06c6601318c03c5f00f17803c5d00edbc03b6b00ed9c03b6300ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed3c03b4b00ed2403b4700ed0c03b4102a9bc06a6702a97c0aa5d02a95c0ea5501293c0aa4d02a91c0ea4500e8fc03a3701a5ac0a96302a56c0595902a54c0595102a52c0d94901250c0a94100e4ec039330364ac0a86f01a19c0a85f01e1740a85701e1540484f02a11c0383f00e0dc0e82703607c0ad6f01b5ac06d6702b58c03c6f00f1b403c6700f19403c6300f17c03c5b00f15c03c5301ad9c06b6602ad7c04b5e032d6c0cb5a032d5c0eb5602ad4c04b5200ed3c03b4e01a99803a4e00e8f80696b03258c0d95b02a54c0394b00e50c0c93b0164e40c9330164c40b86f01a19c0a85f02e15c0384f00e11c0b83f01e0f40b83701e0d40b81f02b17c06c5b01b15c0ac5300ed7c03b5b00ed5c03b5300ed3c03b4b00ed1c03b4301e97c06a5b01a95c07a4f01e92c07a4701e90c03a3f00e8dc03a3302e57c0695702a53c0b94700e4fc0393701e4bc0792701a16c0d85303612c0a84300e0ec0383301e0ac0782302e06c0ad6f01b5ac06d6702b58c03c6fc191b803c6d00f19c03c6500f18c03c6200f17c03c5b00f16803c57af515803c5300ed9f0536600ed9403b5f012d7803b5b00ed6803b57c10d5803b5300ed4803b4f00ed3803b4d0329bc06a6702a97c0ea5700e93c03a4700e8fc03a3d00e8df0323501a5ac0d96303656c0a95300e52c0394300e4ec0593900e4cc039310364ac1386f01a19c0a85f05a15c0384f00e11c0383f00e0f40383a00e0dc0383601e0d70203407009c0d81f0135bc04d6e00f5ac03d6a01b59c03d6602b58c04d6202b1bc04c6b01b1a806c6701b19804c6301b15c06c5601b15409b6f00edac06b6700ed8c09b5f022d7403b5b00ed6409b57026d5403b5300ed4404b4f026d3403b4b026d1c09b4500ed0c0aa6f01a99c0aa5f03a9740aa5702a95404a4f02a91c03a3f0268dc0696b02a58c0a95b0165640a9530165440a94b01250c0993b00e4cc0e92b02a1bc0686702a17c0785d02a15c0785501213c0a84700e0fc0983703a09c1681f00f5bc03d6e00f5b403c6f00f17c03c5e00f17406b6f01adac06b6701ad8c06b5f01ad6c06b5701ad4c08b4f022d3408b4b022d1c0ab45022d0c06a6f01a99c06a5f02297406a5701a95408a4f02291c0aa3f02a8dc0696e01a5ac0696301a5880695b01a54c0894b02250c0a93b02a4cc0c92b01a1bc0686701a17c0685702213c0884702a0fc0a83703209c0f81f 18 262143 7 127 11 2047 22 4194303
def cc_32_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9806be1f5f01af80d7c06b01f148976a7b58bd7e5ea23b5081a3c951e028f0131ac87e23f09de428e9916fca37e01bf00cf21599c24510fd4a603d209f0c284139c0013 0xcfd1f003c70cf8df003b7801add33107cca41c003c7801b1d33c470cecdf33a370cc01f3280700135bc04d6e0135b406c6f01b1b80ac6d01b17c06c5e01316c04c5901314c06c5201314406b6fd04db406b6b01ada406b6701ad9406b63d00d8406b5f01ad6c06b5701ad4c04b4f02ad2c0ab47012d0c06a6f0329b406a6701a99406a5f01a95c04a4f02a91c0ca3f0328dc0495b01a55c0595301652c0a94701250f3d13f0164ef391370164cc0592b03249c0686f01a1b81386dcbc1b00686701a19406862c9c1800685f01a15c0484f02a11c1383f04e0dc0c82701607c1381702b17c04c5b01b15c04c53c48d7c06b5b01ad5ef5353012d3ede34bb04d1c04b4303297c06a5701293c0ea479488fe4223701256c0595701654c0594b01651c049430164fc0593b0164dc059330164ac0592704e17c0685701213c168470d40fc2b03707809c0581f01605c03d6e04f59807d6201317403c5901315406c51022d7403b5902ad5404b5104e9a813a6601a95806a5501a92806a4602a8e80aa360325740c9550161640585100eda813b6600ed6806b5600ed280ab4601e9b813a6600e98806a5e00e96804a5600e94804a4e00e9280aa4600e90803a3e00e8f40392d0324940582900e08404b5f01ad5c06b5301e97c0aa5701294c06a3f0128ec04a3301e57c0d95b04e55c0795301a4fc0693b01a4dc069330124bc0a92b02a49c0492301e17c0b85701a0fc068370120bc0a82703207c0c8170160c00596a0165880595a0165480594a0125080593a0164c80592a0121680584a00e0f80583accc0d8038320160a80c82601607404c5f01b15c06c5301ed7c0ab57012d4c06b4f012d2c06b47012d0c07a5f04e96c13a5701e94c06a4f01a92c06a4701a90c04a3f02a8ec0aa370128cc0795f02e55c0694f01a51c0493f02a4dc0c92f03249c1385701614c0484b01a11c058430160ec0a8370120cf3102f0160af3002701608c0581b03205c04c6f0131b804c6d01317c06c5701b14c06b6f01adb80ab6d01ed7c0ab57012d4c06b4f01ad3804b4b012d2404b4301ad0804b4101a9bf3626d01a9ac06a6901a99c06a6501a98f3526101e97c13a5b04e95c07a5301a93c06a4b01a91c06a430128fc0aa3b02a8dc04a3301a5bc0c96d01a59c0696501e57c0b95701a53c069470124fc0a9370324bc0c92701a1bb3406c01a1ac0686901a18c06862cc81872f06004e16c0785301a12c0684302a0ec048335e00ad5202303206c04c5f01b15c07c5301ed7c07b57012d4c0ab4f012d2c06b47012d0c07a5f01e96c07a5701e94c0fa4f01a92c06a4703e90c04a3fb748eec02370128cc0795f01e55c0b94f01a51c0493f02e4dc0b92f02e49c0785b01e14c0684b03e10da903b0120cd7702b54408c0b81b01b5b806d6200f1a806c6600f1680ac5601adb803b6a012d9803b62012d7803b5a02ad5803b5200ed3803b4d00e8f40ca350164e40393101ad3c04b4b012d0c06a4f01a92c06a4701a90c04a3f02a8ec0aa370128cc0694f01a51c0493f02a4dc0c92f03249c06d6e0135a406d6201358405a6a01698805a5a01294805a4a01690805a3a0125a80595a00e5380594a056518039420164e80c9360164b406c5f01b17804c5b01316404c5301b14804c5101ad7c06b5b01ad5c06b53012d3c0ab4b02ad1c04b4301a97c06a5701293c0aa470328fc0ca3701256c0695701654c0594b02a51c04943ca44fc0593bca04dc059330164ac0c9270135bc04d6e0135b406c6f01b1b80ac6d01b17c06c5e01316c04c5901314c06c5201314406b6f056db406b6b01ada406b6701ad9406b63cb0d8406b5f01ad6c06b5701ad4c04b4f02ad2c0ab47012d0c06a6f0329b406a6701a99406a5f01a95c04a4f02a91c0ca3f0328dc0696ecac5b00696b01a5a40696301a58b2a161c9c5800695b01a54c0a94b01250d7613b5384cc0c92b01a1b80786c0135bc04d6e0135b40ac6fd2d1bb2246d02b17f4b45e01316c04c5901314f234520131474a36fd24db406b6b00eda406b67b2cd974836300ed871135f01ad6c06b57bd0d4c04b4fb70d2ebf347012d0c0ca6fd1c9b406a679dc9940ca5f01a95c04a4f03a91e5123f9048df4516e01a5ac05969d0858f381620165873716001a56e011536a052c049435d44ed4d1332484ac1386fcb81b80786dcb41b00686701e1972606204e17c0685701213c168470d00fc2a03707409c0801f01317c04c5b01315c04c5302ad7c0ab5b02ad5c0ab5301ad3c06b4b01ad1c06b4302a97c0aa5701a93c06a470328fc0ca3702a5780a95b02a54c0a95201a52c069430464ec119330324ac0a85f02a1780a85702a1480684f01a11c0f83f03e0dc0c82703e07c04d6f0135b804d6d0131bc06c6e0131b72446c01317c06c5e01317406b6f01adac06b6701ad8c06b5f01ad6c06b5701ad4c04b4f012d2c04b4a012d1c04b46012d0c06a6f01a99c06a5f01a95c04a4f01292804a470129180ca3f0328dc0696e01a5ac0696301a5880695b01a54c0494b0125280494601250c1193b0464cc0c92b01a1bc0686e01a19c0686201a17c0685701213c0484a01211c0484603e0fc0f83703209c0f81f0135bc04d6e0135b404c6b0131a804c6901319c06c6601318c04c6101315c06c5601315408b6f01adac06b67022d8c08b5f022d7408b5b00ed6408b57026d5408b5300ed4404b4f012d2c04b47012d0c08a6f01a99c08a5f02297408a5702a95404a4f01291c0ea3f03a8dc0696b02258c0895b016564089530165440494b01250c1193b0464cc0e92b0221bc0686702217c0785d02215c0785501213c0484703e0fc0f83703a09c0f81f01317c04c5b01315c04c5300ed7c03b5b00ed5c03b5300ed3c03b4b00ed1c03b4302297c0aa5701293c04a4700e8fc03a3702a56c0895301252c0494300e4ec039330364ac0885f02a15c0484f01211c0383f00e0dc0f82703607c04d6f0135ac04d6701358c08c6f0231b803c6b00f1a809c6700f19808c6302318804c5f01317803c5b00f16804c5700f15804c5301314808b6f022db803b6b02ada809b67026d9803b63022d8804b5f012d7803b5b012d6804b57012d5803b53012d4804b4f012d3804b4d0229bc0aa6701297c04a5702693c10a4d02691c09a4500e8fc10a3d0268dc09a3502a5ac0896301256c0495302652c0594902650c059410264ec0993900e4cd4c1310424ac0886f02a19c0485f01215c0984f01e1340984701e1140383f03e0f4098370260d40f82703e07c05a6201296805a4a0225b80396a01a598059620125780395a012558049520164e8109360164b40581d0160680581601e0540f814 17 131071 7 127 11 2047 22 4194303
def cc_32_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1ab47c8d9dcafab46338448b223fabdbf7cc6b2565a22b10e16858b027c90cee0620a2d870c948326400320000 0x4d6f0135b803d6b00f5a809d6700f59808d6301358808c6f0131ac0ac6701318c09c5f02b17404c5b00f16409c5701b15403c5300f14408b6f022db803b6b026d9c03b63022d8808b5f022d7808b5d012d3c03b4b02ad2809b47026d1803b430229bc0aa6702697c0ea5d02695c09a5501293c0aa4700e8fc09a3702a5ac089630265780995b01656409953026548059510165400a94b01250c0993b00e4cc0e92b0221bc0a86702617c0785d02615c0785501213c0a84700e0fc0983703a09c0f81f0135bc04d6e0131ac0ac6701318c0ac5701b15408b6f02adac0ab67022d8c0ab5f026d740ab5b00ed640ab57026d540ab5300ed4404b4f02ad2c0ab47012d0c08a6e0229780aa4602a5ac0896302a56c0595902a54c0595102a52c049435f84ed611330221bc0a86702a17c0a85e01e1740785c02a15c0785502a1480484f02a11c0b83f02e0dc0f82502e07c04d6f0135b804d6d0131af5046a0131a40ac67d2d19804c630131840ac57d2d15b4f455022dbc0ab6b02ad9c08b63022d7ecf35d02ad6c03b5902ad5f53355022d4c03b51012d3ee034bb18d1c04b430229bc0aa6702297e7a25d02a95f5225501293c0ea479548fe4823702a5ac0896302a56c0595902254c059516ac52c049435f44ed601332504ac0886f02a19c0885f01e1740a85701e1540484f03e11c0f83f03e0dc0f82703e07c04d6f0135b804d6d01319c06c6601319404c5702315804c55c9115006b6f01adac06b6701ad8c08b5f022d6c08b57022d4c04b4f012d2c04b47012d0c06a6f01a99c08a5f02295c04a4f01291c0ca3f0328dc0696b01a58c0895b02254c0494b01250c1193b0464cc0c92b01a1bc0686702217c0885701213c0484703e0fc0f83703209c0f81f0135bc04d6e0135b404c6f01b1b804c6d01317c06c5e01316c04c5901314c04c5201314406b6f026db406b6b00eda406b6701ad9406b6300ed8406b5f01ad6c06b5701ad4c04b4f012d2c04b47012d0c06a6f0329b406a6701a99406a5f01a95c04a4f01291c0ca3f0328dc0696e01a5ac0596901a58c069620165840596001a56c0695301252c049435f04ed5e1330324ac0686f01a1b80786d01e1b00686701a1940686201a17c0685701213c0484703e0fc0f83703209c0f81f0135bc04d6b01359c04d630271bc03c6e01b1ac06c6a01b19c06c6600f18c03c6201317c04c5e00f16c03c5a01315c03c5601314c04c52026dbc03b6b01ada806b6701ad9803b63012d7c04b5e00ed6c04b5700ed4c04b52012d3c04b4e012d340ca6f01a99c04a5f01295c09a4f04293409a4702691403a3f0268dc0696b81458c0495b01254c0994b016524099430165040993b00e4cc1092b04e1bc0686701217c0485702613c0784d02611c0784500e0fc0983704209c1581f0135bc04d6701358c06c6701b19804c5f0131780cb6f01adac06b67032d8c04b5f012d6c04b57012d4c0cb4f026d340cb4b00ed240cb47026d140cb4300ed0406a6601297804a4e01a5ac0c96301256c0495303252c0594903250c059415ec4ed5d13302e1bc0686701217c0485702e13c0784d02e11c0784502e0fc0b83702e07c04d6fd415b804d6d01359c04d6501358c04d6201319f4f46601319404c5f01317804c5dc4cdbc06b6b01ad9ef7363012d7c04b5b012d5c04b53012d3c04b4d012d2c03b49012d1f4e345012d0c03b410329bc06a6701297c04a5701293c04a4d01291f4d2459508fe4523701a5ae0316301256c0495301252c0594901250c049415e84ed5a13324c4ac1386f01a19c0485f01215c0484f0121340484701e1143603f0b40dc1f02706207c04d6f0135b804d6d0131bc04c5f01317804c5d01adbc06b6b01ad9c06b6301ad7c06b5b01ad5c06b53022d3c08b4b022d1c08b4301a9bc06a6701a97c06a5702293c08a470328fc0ca3701a5b80696b01a58c0696201a56c0695302252c089430464ec119330324ac0686f01a1b80686701a1880685f01a15c0884f02211c0f83f03e0dc0c82703e07c03e7e00f9f403e7c0135f804d7d0135b403d6901359406d6101b1f80ac7d0231b403c6902b19404c6101b17804c5901b14804c5101ade803b7901ade006b7601add406b7400edc406b6601ad9406b5a01ad580ab4a02ad180ca7d01a9d40ca6d0329940697ed185f00697901a5cb44171d045c0059690165840687e04e1f73607c01a1d4068720561c00786d01e19404d6f0135b403d6b00f5a406d6701359409d6300f58409c6f0231b403c6b00f1a409c67b4119404c6300f1840ac5f01316c06c5701314c06b6701ad9806b65026d7c03b5b01ad6806b5701ad5803b53012d3c03b4bb7cd2809b47026d1803b430269bc09a6d02699c10a6503297c06a5701293c0ea4700e8fc09a370265ac0596902658c0596101a56e021536a852c049430264ec039330424ac0986f01e1b40986701e1941385f01a15c0484f05611c0383f0260dc1082705607c04e7e0139f406d7e02b5f406d6e0135a406d6201358403c7d00f1e803c7900f1e006c7600f1d406c7400f1a806c6600f1680ac5601adf803b7d026df006b6e00eda804b6600ed8804b5e00ed680ab5600ed4803b4e00ed340ca7d01a9d403a3d0328d40697e0365f00697901a5c80d971d005c00593900e4c40687e04e1f73507c01a1d406872cb01c00383d01e0d404d6f0135b40cc6f0231b40ac5f01316c04c53032dbc09b6d032dac03b69032d9c09b65032d8c03b61032d7c06b5b01ad5c0cb53012d3c0eb4b03ad1c04b4301a99806a5603a91a5323e0325ac0596903258c0596101a56c0c95303a52c049435e44ed5913302e1bc0786d02e19c0786502e17c0685701213c0b84702e0fc0b83702e07c04c5d00f16404c5501b14408b5d00ed640ab55012d4406a5601a95406a4a01a9180aa3a02a8d80c95d0325540785d01e15406d6e0175b004c6f0131b804c6d01adbc06b6e02adb406b4f01ad3804b4b012d2404b4301ad0804b4101a9bf4626d01a9ac06a6901a99c06a6501a98c0da6101a93c06a4b01a91c06a430128fc0aa3b02a8dc04a3301a5bc0c96d01a59c0696501a53c069470124fc0a9370324bc0c92701a1bc0686e04e1b73406c01a19c0686501a18b2b06001a13c068470120fc0a8370360bc1382703205c05a780169c00397800e5300994400f1e009b7c036dc0059700165033307c0561c004e7e0139f406d7e02b5f406d6e0135a406d620135874447d01b1e406c750371c40cb7d01add405a7a0169e005a6a01698805a5a01294805a4a01690805a3a0125a80595a00e5380594ad0c518039420164e80c9360164b40687e04e1f73207c01a1d406872ca81c00582d016074078150135b403d6901359406d610231b403c6902b19404c6101b17806c5201ad9806b6501ad6806b5602ad280ab460329b40ca6500e5a73e1650165873f13dcec4d40786d01e19404d6901358403c6a01b19803c5a02b15806b6e00eda804b6600ed8804b5e00ed680ab5600ed4803b4e00ed3403a3d0328d40394dce851405939cf04d40393100e0f407835 17 131071 7 127 11 2047 22 4194303
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_26 (Nat.sub p 832)) (cc_32_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_32_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_32_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_32_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_32_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_32_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_32_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_32_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xd49aaea4954018bfa6d6ed363369ad174d48a00c5bc9a2f64cdbf266db93363c9936e8c9b7262dda1c7dd0ca364c58f396db9cb61cfa3e67cdf33927f9d470ce9be674dc33926f93162c98b065e9b72f4c39786cccc1b65e1873005f98027cbc3064c1bb260d993b61c9cb664e5872827f94137c9cb064c188018af9246cc56b362b1bb156918ab45c7c99e2ad131548b8c23bc6e2ce308df1926d8c13bc552262a5231508800c53c2235e245c3088cf8445bc222be149bf0a4db85267c28b5e1458f088ab84255005afe051bb026cd81356c091ae040d0016b77d46dbe9af5f49b6fa2dd7d163be8b15f4580016af7c354b9eb5deadf2f52e173d67bcdb65cf19ae76dd76a5fbb52eddd1b2ed4af73b56ba1addd0d6ae94d974357b9d1a802d4ee28dd71466b8922dc45200169f6956fb763e5ba5c2dd0f969567b4a335b3196d94ab6936eb49b35a4d5ad54c969b6fb4db1da48d40169768455adab756d5aeb6ad56626cadab356d58ec948b5b562b1eb8d6d1bec0ac360560b0ab0d85582c02e16007cada33d7cd7ab66d55b366ad92ed6f9eab7ce55c578adcbf56c54c0168f58b6eac5b35628d6b106800b43aa62ad52db6a96cb54b55aa5a5d54972a968e00a5fa2236d10dbea58ab4436da21b1d455f2886bf5056ea21aed10d56886a74d57ca69be534db2886974c570a21a3d1097a948fb4a46da20b1d1e9b68f4c347a4da3c30d101ba8c47746237a2036512d86892c3440620052bcf91ba7c8cd424649f1b7d0517a806c9403549f1b1cf8d567c68b3e04400527caf5ba57ad53c36c95eb34af58a754dd39d649cd324aedbe708bd3825e9adb24dc97a6b6a9362499ad1a4aed8e576bb2bb5b99d1b4cd1b2576af2bb4d98d1a4aed2e614d92bb4795da2cb89765d8c12e23595d334b4db2588cb2c45595cad80291e4aadf2556b9493e4a45c24aacf27a5493cac49558e4d8ab2536e929b3494d580147f08d6f91a2cc8d16211ad72147190a384845c211acf1ec598f62c47a9523d2b108d638ee2ac231ba118d708c6a8de3642319a356cd08c638cdab42318a2bcfd182648af394575ca2d4c915b7e8adb942316e1fadd13b5589d2a43f58a24af91226487db7c44d921f6c70f93b87c99c2316a118ad0e35c84629c255ea12ae50956a84ab142d1e2122fd09c5884e2842459a1128600a3783b38c1c5ba078af0615e81da3c0e55a098b50394681c9b00256e048ab021546b6b5c051f5adaced6c677fcaa35b17df7cf2fbe787df38beedb5f72dcfc2557dcb635b15df58fad6b677ccb63dd195f12d8f74557bdaabdc551ad6bef616c7ae2ab5ad5de9288f1d6a79cb63c7599e32bcf245678cae35ad1dc86beefc6c77d36390d5ddd8bce434d721a3baf5a5d7ac2ebb4e75d2eb90d15c84beea3557212eba51b1c84aee7c5e73da2b90935cd49ce424572634393181c98a8e42376b4ab3895adc4acee245a6b4a3382db1c16c0d74576b9adb5cd69bd4d8d73576e62f372d15b94bcd73566b9a5b6c971ae68ed9b456cd24b5c959af8b4d7c566bd1cb5c919ad26c00953632b7b531f5a90f8c656769ab2b4cd958c8dec646768abf344db58c8aec636f672be3391f59c8dace07c631b3b351558c6aecb56a65ab332c5798c68ec925564e343248dd8c2dcc6166630a331cda18d8dec6136004a5b14591808dec395e61cae300d1d802dcc235d600b33005198148cc0136004a1afcd9564adebdd765edaaac95ad766fabb07e5d83e2ec1c964aceb93555c9aa2e415164ac6b8565591b7ad95f56c0fcb607c591b3ad35d9690a8b235f5973d2cb9d9656ecb23570049dac45b1616ca4b56f57cbe2b75d95b6aaae24d56caa12d5ad4e6faa717e55532aaa1b9550c4a717c54c3e29c1f94e0f8a797c53c0a29c1c896acea3454519aaa94519466a8a424d518aa28c15096ac6a217c50eb292cdbd33afa99c7e4ce3e2665f93b8ca9d86e4ec312665f1386f89c07c4cc3f2661f1342f89a0144cc3912cd9d312f8965764b22a25c1192c2a896054259afa5455123cf49417c48f3b24c5f1236ec9246c48cb312cd5d1fadc8fa6d47c312191951c4da8e0624322aa315b9188da8c06243132a2b1b5150c48625544a3a2251910c49e86d74436b221a9d10d4c886247258b712c599098c86bd6f41f3e1af5ad048f88207c35eb3a051b0ffce87fa443fc221af58cd78de7d4663ea2f1f4914d78d47c07c35e339e5164f28a27926d3c8371e4188d78cc7846435d379d95f0ecae07607c35d339d4110d74be7384a39c231ae974e58d86ba5738a331c5178d749a7025c35d239b75a8dbacc6da6636d271ae914d70be6c46c35c2b92c558d54c84e56f345ac1a2d50d14a84e56b339be19cdc09cace65358329aa1949509cac664264271b798d1f09c6d66157c30ab81849f09c6ce6026c2fe3a138d8cbd4a84e35f2ee36138d6cb4adc5c3542d2b1168958b40545a026271ad1649b09c6ae57c5e2bd2f138d58ad4b855c642ad26138d4ca28da5136e2892c944944a249451246288371441889c4cc4ed6a276b313a9249d4824e2562589b12f16c980c44c06025e2b92c050012663956f1cab58e559c908a8483541cab191b5948d6c83946f1ca338e517c896d8394572122a90b5a0854b8423471c8b70e459880ad0402641f5b78fc9b07d68e391561ceb78f516073ad63c4701ceb38eb160754a839d631ce2d0e45180125632c55195aa8cad2c6568e3294b1aeb28ca4ec692f83356519e320cc558652660085f142368c5154506da2fd7c17dbe0a0d2c5dae02834716abe0b51f4502962c57d1409d8a35f4558aa2897c14abe0a55c0512ac281330042b8931b8498cc24b451249d894550492660084f0e2b507e8fc3f47621c5810ca007e8dc404a8201280fd1987c91038ac41c35d0e1a5870d1c382761c133004238615ac352e0185670ce2a860db8306cc183560041f85d16021ad615c700acb804359c218d4143560863104a4ec2526610c5a084ad844570212a60083702ab583c5c00aace0546b02a2d81514c0a6d40c256029b1014d68154a80856b0493e0245c010ace08256029a50149980a2b60515302cb301450c0104e0156700a3380515c022dc01166008ab0045180103e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 fullMask g_32 ep_32 852 bds_32 (dagTraceF fullMask rootStock 10 f_32) (cur_32 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_26 : treeBlockF 832 852 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nj_32_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_18 (fun _ h1 h2 => treeBlockF_at nb_32_19 h1 h2)
theorem nj_32_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_19 (fun _ h1 h2 => treeBlockF_at nb_32_20 h1 h2)
theorem nj_32_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_20 (fun _ h1 h2 => treeBlockF_at nb_32_21 h1 h2)
theorem nj_32_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_21 (fun _ h1 h2 => treeBlockF_at nb_32_22 h1 h2)
theorem nj_32_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_22 (fun _ h1 h2 => treeBlockF_at nb_32_23 h1 h2)
theorem nj_32_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_23 (fun _ h1 h2 => treeBlockF_at nb_32_24 h1 h2)
theorem nj_32_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_24 (fun _ h1 h2 => treeBlockF_at nb_32_25 h1 h2)
theorem nj_32_26 : ∀ i, 0 ≤ i → i < 852 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_25 (fun _ h1 h2 => treeBlockF_at nb_32_26 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 852 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 852 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := nj_32_26
theorem lb_32 : LowerBin fullMask rootStock g_32 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def wg : List Gate := [⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [12, 3]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3938494592)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3938494592) = g_32 by decide]
  exact lb_32

end PEqualNP.Outside.L_meta_88007

theorem PEqualNP.Outside.L_meta_88007 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3938494592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88007.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3938494592) 12 PEqualNP.Outside.L_meta_88007.root_lb PEqualNP.Outside.L_meta_88007.wg 17 rfl PEqualNP.Outside.L_meta_88007.wfits PEqualNP.Outside.L_meta_88007.weval
