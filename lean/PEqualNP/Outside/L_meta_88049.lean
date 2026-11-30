import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88049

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

def m_0 : Nat := 0xaa000000aa00
def s_0 : List Nat := [0x220000002200, 0xa0000000a00, 0xaa00]
def g_0 : Nat := 0x20000002a00
def ep_0 : Nat := 0x280000000000000000000000000000000000000002000000080000000200000020000000000000000000
theorem epk_0 : ep_0 = edgePack 0xaa000000aa00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaa000000aa00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xcc000000cc00
def s_1 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_1 : Nat := 0x40000004c00
def ep_1 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_1 : ep_1 = edgePack 0xcc000000cc00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0000000f000
def s_2 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_2 : Nat := 0x100000007000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_2 : ep_2 = edgePack 0xf0000000f000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x4444444400000000
def s_3 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_3 : Nat := 0x4044400000000
def ep_3 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x4444444400000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000
def s_4 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_4 : Nat := 0x10007000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_4 : ep_4 = edgePack 0xf000f000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f0000000000
def s_5 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_5 : Nat := 0x100070000000000
def ep_5 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_5 : ep_5 = edgePack 0xf000f0000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_8 : Nat := 0x4444444444444444
def s_8 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_8 : Nat := 0x4044400044444
def ep_8 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x4444444444444444 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_8 : ∀ b ∈ bds_8, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaa00aa00aa00aa00
def s_9 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_9 : Nat := 0x20000002a00
def ep_9 : Nat := 0x28000000020000002a000000000000000000000002000000080000000200000020000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc00
def s_10 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_10 : Nat := 0x40000004c00
def ep_10 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f00
def s_11 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_11 : Nat := 0x100070001000f00
def ep_11 : Nat := 0x8000000060000000e000000000000000000000000000000000001000200010000000100040001000000
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f000
def s_12 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_12 : Nat := 0x1000100010007000
def ep_12 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaa0000aaaa
def s_13 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_13 : Nat := 0x20a00002a2a
def ep_13 : Nat := 0x2820000000000000000000000008000000000000020a0000080800000200000020200000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaa0000aaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc
def s_14 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_14 : Nat := 0x44c00004c4c
def ep_14 : Nat := 0x480000000000000000000000004800000000000004080000080800000000000000000000044000004040
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_6
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0
def s_15 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_15 : Nat := 0x105000007070
def ep_15 : Nat := 0x602000000000000000000000004000000000000000000000000000001000000020200000105000004040
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff00
def s_16 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_16 : Nat := 0x170000007f00
def ep_16 : Nat := 0x680000000000000000000000000000000000000006000000080000001200000020000000140000004000
theorem epk_16 : ep_16 = edgePack 0xff000000ff00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_7
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_16_1 (Nat.sub p 32)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 43 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 43 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 43 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := nj_16_1
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555555500000000
def s_17 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_17 : Nat := 0x1115155500000000
def ep_17 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555555500000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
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

def m_19 : Nat := 0xf0f0f0f0
def s_19 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_19 : Nat := 0x10307070
def ep_19 : Nat := 0x60400000000000200000000000000000000000000000103020200000000010004040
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
def g_20 : Nat := 0x10f070f00000000
def ep_20 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00
def s_21 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_21 : Nat := 0x11007f00
def ep_21 : Nat := 0x6e000000000000000000000000000000080000000000110020000000000011004000
theorem epk_21 : ep_21 = edgePack 0xff00ff00 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff0000000000
def s_22 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_22 : Nat := 0x1100170000000000
def ep_22 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_22 : ep_22 = edgePack 0xff00ff0000000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff00000000
def s_23 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_23 : Nat := 0x175f00000000
def ep_23 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_23 : ep_23 = edgePack 0xffff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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
def g_24 : Nat := 0x1115155511155555
def ep_24 : Nat := 0x400000000440000044400004004000040000000404000004000011101000111000000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_17
  · exact lb_3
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
def g_25 : Nat := 0xa020a002a2a2a
def ep_25 : Nat := 0x2028200000020000002a00000a0008002a0000000a020a0008080800000200002020200000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_13
  · exact lb_0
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
def g_26 : Nat := 0xc044c000c4c4c
def ep_26 : Nat := 0x48000000044000004c40000c0048000c0000000c0408000c080800000000000000000000044000004040
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_14
  · exact lb_18
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x1fffdfdfe61f 4 15 3 7 6 63 9 511
def f_26 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f
def s_27 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_27 : Nat := 0x10f070f010f0f0f
def ep_27 : Nat := 0x8000000060000000e00000e0008000e0000000000000000000001000200010000000100040001000000
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_20
  · exact lb_5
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
def g_28 : Nat := 0x1010105010307070
def ep_28 : Nat := 0x20602000000040000060400000004000200000000000000000000010101000103020201010105010004040
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f0 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_15
  · exact lb_19
  · exact lb_4
  · exact lb_2
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5fb8b60ea1cc598330641c8188710620c4170ee05c0b43682c0d80b0160291d20a4148290520948a4419801 0x2f45e2e4522c1521f14a0393a1a1222b05e2a05a26056220520383a038362102e080221f01d160540603405034040340d0440303418034161401404c13044120340f0340d0300b05c0a05409034061420513a0404a030321d2521c24a1b15a1a1421905e1705a15056110521004e0e04a0c046080420383d0383a038360703502034df34fd634bbb3479a3439624f912478823f7c2377414b6a1435e13b4d1330492b4704b3f0433003b1e0330382b010130001f 11 2047 5 31 11 2047 20 1048575
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c118211401801001d1ba0740e05b0b60644c8098120240480710e01c0380700e01062004008004608010001 0x331348c0523048e80d3902c9c073603480073304a800cbe45ef514bc15a7c50bb05ee016b7056d4148383d0e0e83836d00d72034c40b8e0227c076d1349c052925ca05427050940d2402c8c0720134 11 2047 5 31 11 2047 18 262143
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf37a2e83a0e4790e0780e0380d4f41d0322c8311c423e8c23080e008013d4c121444f23c0f03840e 0x3425a9e908263aca57b115ac255b0152094e825369e4b4e021be0647011a44d2c924b64d2c950ae4d2b12caa062812ca450a813aa04d2ea529e92ae15eb456ac156a8548253d094e82536a64d689349e4b67019100466234964e1183880549e14a074e8d92294139c04a921195042070e81c36900b8b82280075384082072084a5a0ca08348056961428c139a84a8a1191042070f41c3a070da2035860d2102e2208a001d 10 1023 4 15 10 1023 18 262143
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d82f65e0bc1706e05a1ac5581b83606c0d81b0360606c0170ae021e400610c018018c3006000600000000 0x7f3508745e8645a82456804527e2567d24e7d23e0494904941038490384103829561386d12c6d1426913a7b4597a4516c2526824a7914e6214a781465a1420493d0493a0493677135761346c12d75019170117024c591406f0406d23473459724516c25a5d24204a3a7114e6014a6e146541420493a049366c12d1d0216b019110116913456124672445614866048641345912c63018 11 2047 5 31 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a609c567b6606606224ac4a04a04624602ec2e02e02e02a22a02a02432210ac0a00a00a00a00a0043040002000 0x2323c039289e1249d0289c024b345db145ab8456b5455b435eb335db234eb134d8a23db023aaf236ae235ad2347a15972151aa13aa9139a8138a6136541313d0492e041a103aa00399f0389b036220318525c980508734d99349973458a34192256922468923e04949049410384903841038297f234941389535d8f35982355933519225e9224e7e23604959049510492903859038518525c8e1507f2348c1388b038852449035e8f35a8d3568a3528925e7d2467d23604939049310492903839038318525c84150830507f23481038 12 4095 5 31 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198311357680d0181300600b09602c0580b01129a4340680d01a02484809012010a2004008010001000000 0xbd34eb9342d445eb245dd535eb435dd534ed4349b8342b5341d325ed225dd125c82255d0252ce15e62159cb152ca151c8150c405e38059bf052be051bc050ba35cb9050b735cb61507f234ac13804934a503803834ab128a7124a40289e024ac238ab234a30389d0345623c04928a7124a20289c024a5238a4234a3138a2134 11 2047 5 31 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c0751e43c8190320621861005f0b646c0d8162ac044a88110185300600a1140280500528a014028050005 0xba344b73548525c59150270507f2345613823038d8034de45edd45dd4455b1452dc356d4355db34eb134d8f23dda2357b15973151d91395a131d70392a031bd050c9150cf15ccd150c705cc30508525c0495ccc1500385cc20505945ccf15c04950c605cc1050c945ccd25ccc250c505cc0050c9349b63412745cc715c03950c605cc5050bd35cc325cc2250c115cc0150 11 2047 5 31 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208820180010 0xe2134db45eb345dde35add359d5356b3351d5346dc3458724de3245e114960141e0049350413e0392f031 10 1023 5 31 11 2047 20 1048575
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_7 (Nat.sub p 224)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xe048bc44d380a4f00490169faf17b5e2eebb56d769dae8d75c9cec034d707202d2ef1a75e349bc4bd78976f12e5e252cf2b97857b312e66250bc2a57854725a4de150c52b98a17314285e05ec04b98094300ae60150bc0a578146f5a75e0500168f72d72e4284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b46d368d66d1a55a38ab469364ea6c9ccd938a7249364da891c51234a2271444d26c1d4d8399b0713849270144e0249b06c02d0e5da4cc0509768a0293e49aeca138926a3249380523c4b5e896b51c54225ab459388b07112d4a252f00a3f7d8bcfb16a0d2e41950830a0fb15a041c3ec527f6a0fa959f51f00a37758b2eb145d4a73a9467526aea4d1d40c8094b6b8b2d7145aca737a4c6f080d6519b51a3592d6b0320250da49a2fa5a66488cc1217caf3193463030be5697cab2f9525f032024ed39292715e5b2689c56964a82715655268aa4b1540c271524e26aa4509389a281344e25a9c0640499a5a344b2709013920232402e010968013900232003540068800b9041a2001d0108663178c6291895a310bc720d0e4161885a310ac6c0d0c4291883533094620d0c4170083b1f8bc3f148b49a0f9521f0bc3e1689d2e13950270a03e1588c1a1182c230383e1487c17101341f03a020cc09290124a022b404508082f0c034020b42c500082b0904c12088240d008290104e0f06804128341801046090b812150241a010420206a065080c9d0184a03064040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 228 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 228 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 228 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_7
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff00
def s_29 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_29 : Nat := 0x1100170011007f00
def ep_29 : Nat := 0x68000000060000006e000000000000000000000006000000080011001200110020001100140011004000
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff00 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 7, g_16), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_10
  · exact lb_11
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 7 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff
def s_30 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_30 : Nat := 0x175f00007f7f
def ep_30 : Nat := 0x6820000000000000000000000048000000000000060a0000080800001200000020200000145000004040
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 7, g_16), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_14
  · exact lb_15
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 7 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x113f7f7f
def ep_31 : Nat := 0x6e4000000000002e000000000000000c080800000000113020200000000011004040
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_4
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x111f175f00000000
def ep_32 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_5, s_5, 4, g_5), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_23
  · exact lb_5
  · exact lb_3
  · exact lb_6
  · exact lb_7
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 14 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 14 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 14 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 14 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x111f175f113f7f7f
def ep_33 : Nat := 0x2068200000064000006e40000e0048002e0000000e060a000c080811101200113020201110145011004040
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 8, g_28), (m_30, s_30, 8, g_30), (m_29, s_29, 8, g_29), (m_32, s_32, 8, g_32), (m_26, s_26, 7, g_26), (m_16, s_16, 7, g_16), (m_24, s_24, 6, g_24), (m_27, s_27, 6, g_27), (m_25, s_25, 6, g_25), (m_31, s_31, 6, g_31), (m_8, s_8, 5, g_8), (m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_9, s_9, 5, g_9), (m_21, s_21, 5, g_21), (m_3, s_3, 4, g_3), (m_20, s_20, 5, g_20), (m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_6, s_6, 4, g_6), (m_10, s_10, 5, g_10), (m_18, s_18, 5, g_18), (m_14, s_14, 5, g_14), (m_4, s_4, 4, g_4), (m_15, s_15, 5, g_15), (m_23, s_23, 5, g_23), (m_12, s_12, 5, g_12), (m_22, s_22, 5, g_22), (m_5, s_5, 4, g_5), (m_1, s_1, 4, g_1)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_30
  · exact lb_29
  · exact lb_32
  · exact lb_26
  · exact lb_16
  · exact lb_24
  · exact lb_27
  · exact lb_25
  · exact lb_31
  · exact lb_8
  · exact lb_13
  · exact lb_19
  · exact lb_9
  · exact lb_21
  · exact lb_3
  · exact lb_20
  · exact lb_11
  · exact lb_17
  · exact lb_6
  · exact lb_10
  · exact lb_18
  · exact lb_14
  · exact lb_4
  · exact lb_15
  · exact lb_23
  · exact lb_12
  · exact lb_22
  · exact lb_5
  · exact lb_1
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7f1bb72af31a2f19cd890b1837583408148737871487140704470016b145fed556a50d243b53fcf33b13245324031442e8b28592609219216eb08b900610001 0x2f9f80fe7a03f9d80be7203f1d804c6e01317805b6d016d9405b5d016d541397e02a5e80a9760325c81096e0325b41396c01e5a80996901e5a00796603259407964032588099610265800495e032568139560125480593a0164d80392d00e1e80c8760321b80386d0261b00386900e1940386200e184038600121780385200e1140504400e08408d6f0235b808d6d0231bc08c6b02319c08c6302317c08c5d02316c04c5902315c13c5502314c04c51022dbc08b67022d7c07b5d022d5c07b5503ed3c13b470169bc05a6701697c05a5d01695c05a5501693c05a470168dc0386f00e1b40386b00e1a8038670221980386500e16c0385a00e1640384f00e12c0384700e10c0383b00e0dc0382b00e09c06d6f01b5ac06d6701b58c06c6f01b19c0ac5f02b15c05b6f016d9c05b5f016d5c05b4701a59c0696601a5940695f0125780695b01a5680695702a558069530125480694b01a5280694701e5180593b0164e8059370164d80692d00e1bc0386b00e18c0385f00e16c0385700e14c0384b00e128038470261180383b00e0dc0381701a0580381501b5bc06d6e01b5b406c6f02b1b406c6b0131a406c6701b19406c6301318406c5f01b16c06c5701b14c06b6f01edb406b6701ad9406b5f01ad5c0ab4f02ad1c05a6f0169b405a6701699405a5f01695c05a4f01691c05a3700e18c0386100e17c0385d00e15c0385500e14c0384f00e12c0384700e10c0383b00e0e8038370100d80382b00e09c08d6e0135a804d6602358808c6e02318808c5e02317407b5d01ed540cb4d032d1405a5d01695405a4d0169140386a0221980385d00e1640385500e1440384d00e11408d6f0235ac08d6702358c08c6f02319c0cc5f03315c05b6f016d9c05b5f016d5c05b470225bc0896e0225b40895f0125780895b02256808957068558089530125480894b01e5280894701e5180593b0164e8059370164d80892d00e1ac0386a00e19c0886600e18c0385f00e16c0385700e14c0384b00e11c0383b00e0dc038170220580381503f5bc04d6b03f59c04d630331bc0cc6701317c0cc57016dbc05b67012d7c05b57016d1c0996f0225b80996b01a5a80996701a598099630225880995704e5580995502652c0794a02651c079460164ec0593a0164dc059360264b40386f00e1ac0386a00e19c0986600e18c0385f0121780385b00e14c0385200e12c0384a00e11c0984600e0ec0383700e05c0981600e05406d780235c007d6c05d5a013d6401f5800386802619013d6f0235b80fd6b01b5a80fd6701b59813d630235880fc6f0131ac0fc6701318c09c5f02717809c5d058dbc0fb6704ed7c07b5d04ed5c07b55012d3c13b470169bc05a6701697c05a5d01695c05a5501293c05a4d01691c05a450168dc0386f00e1ac0386a00e19c0d06600e18c0385300e1480385100e13c0484e00e1340384700e1140384300e1080383b00e0e80383700c0d80382b00e09c0896c01e5a00a96401e5800495c044550038680261901317c01a5e00697401e5c006c580235b806d6a01b59808d620451b813c6201f17807c5d01697405a5501693405a4500e1a80986600e1740385900e1540385100e134038450515bc13d6b04959c13d63016dbc05b67016d7c05b5701e5bc0896e01e5ac0696a01e59c0696601e58c0796201e57c0495e01e56c0795a01e55c1015601e54c0495201e5140593b0164e8059370164d80792d00e1bc0386b00e1a8038670261980386300e17c0385b00e15c0385300e0ec0383700e05c0781600e05413d6f04f5ac13d6704f58c07c6f01f1b807c6b01b1a807c6701b19807c6302318807c5f01317807c5b03316807c5701f15807c5301314807b4e0169bc05a6701697c05a5701693c05a4d01691c05a4500e1bc0386b00e1a8038670321980386300e17c0385b00e15c0385300e0d40382b00e09c03d6e00f5b409c6204f18408c5e02314804b69012d8409b4e026d340ca6d02699407a4d01e9140594d0165140593d0164d403d6f00f5b803d6d0271bc06c6b0131a406c6702718c04c6102b17c06c5b01b15c0ac53026dbc0cb6d01ad9c09b6502ed7c06b5702ad3c0cb470169bc05a6701697c05a5701693c05a470168dc0996202618c0886202617c0885e02617406857026154098530221480984f02612c0984a02611c0d04602610c0983b0260e8098370320d80582b0160a8058270160980381d0135b804d6d00f1a403c6101316404c5101edb406b650261b406865012128048460160a80582600e07404d6f0135ac04d6701358c04c6f0131ac04c6a01319c0b46601318c03c5f00f17803c5d032dbc0ab67012d7c04b57012d3c04b4d012d1c0cb450169bc05a6701297c04a5701293c04a470168dc0494a0261bc0986b02619c0986301217c0485d01216c0485a01215c048560261540484b0121280983b0260dc0582b0160a8058270160980381d02b1a007c640131400986802a19007c7c0211c00687801a1d00ac5601ad9806b65012d7804b520261680a8560260d40582a0160980381d02ada807b66012d7803b5900ed4803b5100ed4004b4e01ed2404b4201ed0405a4d016914079320261a80a86601e1780985d01e15407852026128138460160a80582600e07406d6e01b5b40ac6d01b19409b6102a91803a3e0165b40596501b5a806d6602717809c5d02ada809b6604ed4809b51012d3804b4204e95813a4600e8f80595d0165540594d016514098320255bc13d6b01d59c13d6301f1bc09c6b0191a807c6702719809c6301f17c04c5e02716c07c5702714c04c52014d5803b4e0169bc05a6701697c05a5701693c05a470265080986f0261ac0986a02619c0406602618c0985f02616c0985a02615c0305602614c098350160ac0582a01609c0582600e0742356f04f5ac2256704f58c2046f07d19c13c5f07915c05b6f016d9c05b5f016d5c05b4704e5bc1d16e0265ac1c16a04e59c1b16602658c1916204e57c0495e02656c1815a04e55c1515602654c0495202652c0f14a03251c0e1460164ec0593a0164dc0593600e4b40386f00e1ac0386a00e19c0c06600e18c0385f0281780385b00e15c0385300e1480384b00e128038470081180383b00e0dc03821e7517f9345bde515f66453d4cd7f45357cf4d3f05347b7097ed3257b2c93e9d2479fc8de7515b87454def14b77850dc213b0164adb405f00e16d8905700e14d6b04f00e12d4e04700e10c0383b1b00dc0382b09009c0101f00e04c0003f 16 65535 6 63 11 2047 22 4194303
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a008a008886888088808880888087c387c087818159757071506435604f543152c55185518050845080508050804e884bcb412b32f925f418f417460bee002f 0x7e2b8f85503ca23d1340703026051cab438560130b8d84d24a2fc845b8e8af0d14e10afc115b802aef054dd8a7ba14b6e28ed450c1c2f8385b070b40e15c4c2b038530709e0e12c1c23838430703e0e05c1c09d656fa8ad74959e72b187c6f0f8dc1f1ac363507c670d8cc1f18c463107c5f098bc1f16e522d07c570f8ac1f14c262907b4e0f49c165ac2cb18595b0b2a6165382ca5859490b2861e5082ca0b4140070de0e1ac1c3503867130cc0e18c1c2f8385b070ae0e14c1c278784e0709a0e07c1c0983d6e07ada131a426308cb6d136ca265b8dcb68895e112a4265184ca28793a0f26c160642c0883d6f07adc0f5b44e3786c6b098d21b19c4e3184c61158be1b16c362b8ac53136de32db435b389b65196be1ad5c55a78cb47134de229b84d2f88a5e0d4b6269644d2988a52134a22693c4d25b224a1348e269184d2189a3b19474268dc4d1b0996e0725c161ac2c318585b0b0a61612c2c218583b0b056160a42c118582109adc135b41e3483c61098b2131443db686b650d4d226984252504a460725c160a42c1084d6f09ad61359c26b184c6f098d6131a82633b0466098c60f17c1e2f03c5d196de2ad9c25af84b570969e12d3425a38cb45134de269ac4d3389a63094b6129684d2c84a57094ac1294c252884a470948c268ec4d1b849460725c161ac2c318485b090a61212c24218583b0b056160a42c1185821158d01f19026280aa68134c813170262807b54374b0269503e3e2c4700d4f01a9d026302a4580f8a81ed50dd2c09a54522a8a0160562b06b660d6ca12d7825a90aa5a134ac268e41c97058290b042b95bd6ab5ab5674eac61f1bc4e35a646a0f8ce271984e3187c5f098bc2716c3e2b89c53098a446d581da709a6f134d6729a84d3389a66134c62697c4d2d9ca5a134ae269584d2989a391329c0e4b82c35858630b0b61614c2c25858430b056160a42c1185821d6adfa95af4ab3e6563398de7319ce62f9cc57136df90db8ddb5e336a136cf88d98ddb1e0362136be12d78ddaddf35a136af78d58dda984b52196975cd284da3b33460747c165ac2cb18595b0b2a61652c2c9d859390b266164c41c378386b070d40e19d883303863070bebc1781c2d83857070a60e1481c258384a0708e941181c148381f07026139f8273e8bd7a09af22f5d826b88bd661faca2f1b47e3285b6d0b6ca225f834bd06976112e4225b85cb68896c152d4265a44cb40a9661f2ca2a59044b109961112c0125787cad0f956092a4505289ca30593a0b26c0e4b41c3d0a876070da0e1a81c3483868150cc0e1944c3203861090bc0e1481c250904607042139f8273e8bd7e17afa2f5b826b48bd6209ac2431f47e3a85b7d0b6ea3e5f89cbe9397c0d2f4265e434bc069761f2ea1a5d07cb909971132e0225b834b506966112c4125787cad0f956092a4485289ca30593a0b26c0e4b47c3f0387d130f80e1e41c3a83872070e20e1c01c3506866090bc0e1481c2507046070424e5f04cbc13974132e0261f01c380bd6d09ad28559426b08bc76178cc16df42dba85b6d0b6ca225f834bd06976112e41e5b85cb68796c172d4265a44cb40b966192ca4e5903cb1099610f2c01257864ad16156092a4164e82c9b0392d070f42e1d81c368386a070d20e1a05c3303865130c80e184642f03852070423f5f426bc8fd7509ae22f1f85e370fc560b6fa16dd42db685b651f2fc325f49cbe0697a132f21a5e034bb0c9750d2e8325c84cb889970112dc1a5a834b308962092bc325687cab049520b274164d81c968387d070f40e1e41c3c06876070ea261d01c388386a0d0cc2a1781c2903821 16 65535 6 63 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8dd61c68311f857e01f8075252ab41250403a1ce803514cc22f10b421f387811e006c309481c207001c007001c0070004600040000000000 0x4eb788d6e13ad61b5a84eb386d6613ac6235887e3784c6b1f8ce1318c4e2f89c5e378ba32dbc65b389b5f0f6ba26d5c3daa84b4f1968e269782cb5859630b2b6165642ca9859510b2961250c2c9d8386f070d60e1a81c3389866070c60e17c4c2f0385d0709e121381c2583843070840e0ec1c1d038371306c0e07c1c0988a6c0f4d02a9903d3003868130c8129703d2c0ca54094a01f1f0653e06a780d4e81e9c03e2a5a354094b81e960652a04a50b22b00e1604c2a5d56fb8ad76d59ec2b187a6f114dc1e9ac353507a670d4cc1e98c3d3107a5f094bc1e96c3d2d07a57194ac1e94c252907a450b2d61658c2cad859530b292164ac2c94859230b2420e1bc1c358386a070ce321981c318385f070b60e15c1c29838450703e0e04c3e360ac680f8c8231826a2c04c50922800e1a04c3206c78118e013172aa2c07c54098a1205003e3e06c780d8e94d1c238a045130070601ada261ac04b408c2602e53228a006c78118e12d1a0263004c5ca28b01f150262807b54a04a93c56218a003858130a81ad503e2a4c254130a9355ba5ab108b6e0d6d41ad9845b107b560f6aa164e42c988386a130cc0e1741c2a8383d070720e0d41c1883858130a81ed12312245148882880e1204c2209854 14 16383 6 63 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfc0cfc0ce46cdc2cdc0cdc0cd81ca4dbc78b850b219b200b200afc9afc0ad0ba8539b748c7c7f7471f664f45d9d57d7487e435437312af11eb11a120db20036 0x1f95f0f4280068783e83801e120f20801396c03c9a02f18007adc03d6d04cb11ec548f42940986e0442f022148f20947804602c150160980f03a03d6f01eb700f5b4138de8746d0363581b19c138ca09c630562f81b16c0d8ae0ac5303db7822db80f6be08b5e035ad826d64136a608b5204da881ed3c136968534a03da3826d181368609a6e4212300e8f8132de0e96d034b38265941d2be06957054a783a51c1327e0e93d03c9b8264d40d0d60986904c31a001840d0b67f0533e02582a10c0f0760983904c199dc0c40b0360ad6d036b281b1980d8ca03c5a01e2b026d240d6820aa5601d1f01a5341d28a0686909c3084e1240d0820ac6a04e3300f1641f6dc04b6201da700ed34154d407a660252f00e964074a403a5101d280129380947c07a39025190128c41d29a099450249e83a4d4130920f84109f3c03e5801f0d8098640242e1cc150e40980784403c1a02ad68136ac04b4e025a103e9180747c099390ec989c04a41f0a40f84a05635027198098bc04c5207dab00ed381f2c40f95a0343501a198070b40984e04c210160b40b0540582607c129bc0901303a09d6f04eb59d55a813ace09d6604eb183f1bc098d60fc670263180f17c078bc03c5d03db7826dac156d407b6704db3026d8c096be04b5e025a7812d381369609b49025a1812d081368209a5e3a12300e8f81d2de0e96704caf83a574132ae09955024a783a51c1327e0793707c359c418c130b60985904c299b8144270960484303c1d8260cc0b0374d56fa42b5cfd59e66ac607c6f98a374bd1ae588d407c6793a3349118e448c407c5f0262f46d16e1a8b407c5785a2b42514c098a50835601da73fc9bdfc4cefc25f7a12b83a93dc249a07a4719922b7c5ad902c6c515b5e8a981e52c1e292ae143440a08164ac070de0386b01c3500e19cec0cc0386301c2f80e16c070b4038573682b00e14c070720382b01c1500e09c4a04c0381f0100f00e04c0702404e7e0273e8375e809af20dd76026b88375981faca0dc6d07e32822df80d6f406b76045b9022db8136da08b6c055b503eda4156d00ab6604db2826d90116c40db61045b0012d781f6b40fb56025a9174d28ac68c03a3e02cb48165840b2720593101c3d02a1d8070da0386a01c3480e1a0150cc0386504c3200e184090bc0385201c250b8118070520de7e0273e8139d409ce40fd76026ba8135b809ada04c5d0862a822df80d6f406b76045b9012db8096d404b66025b1012d78096ba04b5c025ad06ed64376b004b5604daa826d50096a404b51025a8170d28a868c03a3e02cbc8165c40b2b20495102c9c8164c4070f4068760243700e188090bc0385d0242e00e164070aa0385201c2880e140070942d04601c148139f809cfa0dd7e06ebe8375b809ad20dd62026b08431f41f8ea0fb7e04dbe826df00d6f40fb79035bc01add8136ea06b7407db906edc4376e008b6e035b501ad98116c404b5e07dad03ed58096a45b34a291a300e8f80b2f20597102c9c8164c41f0fc0387d04c3e00e1e4070ea0387201c3880e1c0070d4068660242f00e148070942b04601c148229b80d4d406a6604531012978094b404a56025290129380749403a4901d2300e9080748203a402d11d1408d80b2520592101c3502a198090bc0385206c2700e124070840384101c1d0a40d8116dc06b6a035b3022d88096bc04b5a025ab012d48b26944f34601d1f02e4f4272720b93509c9882e494070d40a8660242f00e148070942804601c148139f409cf40de760273a8375f809afa04d6e026b6813174098b404c560862a873150116fc06b7a035bb022dc8096dc04b6a025b3012d88096bc04b5d025ae012d68376b21bb58025ab026d54136a804b52025a8812d40b06944e3460252b1a09500747c0597902cb88125680b2b267158024ab0125440b2720593101c3d02a1d8090dc0386201c2e80e168070b2038580242b00e154130a80385101c2509c1180705204d6d046b481359411ac208c6e04636823178118a407b6d03db28165a40b2c20386d01c3480e194070c20385a0442b00e1340708a08d6f046b70235b4118de08c6b0463382318c118be08c5d0462d813164118ae6545504629813144116de08b67045af81ed74116ae07b55065a7832d1c114ac0596b02cb181656c0b2b20595302ca881652c0b2860593b01c3580e1a8070ce0886601c3180e15c110ac0385501c2780e12c0708e0384301c1d80e0dc0703e03813036b781b5ac0dace06d630363781b19c158be0ac570353381a9980d4ca06a5f0252f01a96c0d4b406a570552b01a94c094a406a4b0352501a91c0f48c0596b02cb181656c0b2a60594b02c958164a40b2460592101c3780e1b4070ce0386501c3180e17c070b60385701c2980e12c07094038470e42300e0ac070520381f01c0981b5bc0dadc06d6d0363782b1b40d8d604c690363381b1940d8c604c610362f81b16c0d8ae06c53035b781edb40d6ce06b65035af81ad5c1569e0ab47035370165ac0b2d20596302cb081656c0b2a60594b02ca18164ec070de0686e01c3680e17c070b60385301c2780e12c0708e0384301c1d80e0e80706e0983601c0f80e04c11adc04d6a026b3023588118dc08c620462f0231740f6ba07b5502cac816544070d40886601c2e80e164070aa03851046b78235ac11ace08d630463782319c1f8be1cc57045378229b8114da08a5f0252f02296c114b408a573092b02294c094a408a4b03d2502291c0f48c0596b02cb181656c0b2a60594b02c958164a40b2460592101c3780e1b4070d60386a01c33822198070ca0385f01c2d80e15c070a60384b01c2380e0ac070540382901c0f80e04c1fade04d6b07eb381358c398de0fc670262f87315c374de08a6e07d3581a9a81f4ce06a660dd31822988134ae09a5604d2a86e92c0f4941ba4703d230165ac0b2c60595b024a981652c0b2560592902c91816484070de0386b01c3500e19c640cc0386301c2f812178070ba0385701c2a80e14c070a40384b01c2500e11c3908c0382b01c1500e0a40703e03813 16 65535 6 63 11 2047 21 2097151
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb606d80b212c80ad16b40ab0aac0a90aa40a902809a0027049c0240c900228689062408901ece4fb0e953a00acf175058116004c30538005 0x991649e27c06a749d13c0892c07a709b2600897c06968981609916c971540896c9716408a7c982741396c9616403954951449413c0692c0381813a6c8b2649213c0492c0896e0696a0696608962139568b1550593a059369012d0386a790660381907a688e2580496c8b158139500986c08c6008d6e06d6a06d6608d6213c6a8c4668b45e13c5d05a5d05a550386a780668a05e0385dad56f13d6ba856713d6305b6f05b6705b5f05b57a3262a125a9f16f0896e9c16b0696a9a1670696693163089621395f0495e9115b8f15a8d1578915613953049520593b0593a05937059360792d0386f0386b0386a0386777066038630385f0385b03857038530383b038370382d03d6a03d6606c6a06c6606c5606c5509b5909b5109b4909b410aa5e0aa4603a3e0e95d0a9550a94d0e9450a8597d0517e0490a84103d6e03d6d09c6e09c620ac5e0ac5209a6e08a5e08a5207a4607a450e92d0e925860297902103d6e03d6d07c6e07c6909c6207c610ab6d09b6507a5907a5103a4903a4107a3907a310e96d099650a93d0e93509869830618204418b5082244068508335603b4e0696a0a952099420592a0386a7d05a810560984e098420582a058260681d7b1401387c078480884007834 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb5a5f4911a30588120c57f11fc07b11ec07b01ec07519d017401c044c910c942050804200f843524d403308cc032046d719081930600006 0xbc6e0ac6a0ac660bc6204c5e04c5a04c5604c5204b5603b4ec224d14a49c024514a410495a0386a0a8660385a04856038390382abf0260bd7e0ad7a0ad760bd7204d6e04d6a04d6604d6204c6603c5e05b5d05b5504a6a0f97e0497a0f97604972c415e0495dc315c0495a049590495807956049550795404952049510495004945079440493d0493a0593604935be1340492d0387a0a8760386a04866038490383a058360381d0381a0381903818048160381509814038119d248b717c0697408948098740982c942480897c0f9740694803848922480496cb01640494807a5807a5407a44079240982407a5807a54049240982cb747808c7006c64098640496cb5164b415c03944b3134038181395c04c6cb045813c500986c07d7ebc57a07d76bb57207d6eba56a07d6613d6207c6603c5e05b5d05b55b9272b826a07a5a07a58b617e0f97a0f976b21720496eb116aaf166049620593a059360792d0387a098760386a09866038490383a058360382d0982ca22600897c069740896c0a9680a96408960038680986406924049640895403944aa134ac270ab17c0697806974a91700896c069640495c8c15403828a5024a514413d6913d61a225aa7256a624507a44a016d0696a069669b1650593a059360792d0692a0692607925069240386a7b0660382d0382aa40260382507a440792413a6ea22620696a069660495e1395d8e155049520593a059360792d0492a0492607925049240386a7a0660382d03825a027007a609e178089700696409864 14 16383 6 63 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1031cac50b140b932e40b026b82ad06b40a1327c29d0a7409d0274090364008d0e1c6850a0054ad928042203f30d0808b02000800104001 0x13e7008c7c06c7407954d014c08948de14408940038180981407a440692406e7808e70dc260db16c0796807964089600495cd615407944038180981403c60d916c079640495cd5154d114c07944038180981408b5403b4408c5007c6cd046807c64d746004c5cd645407b64d5354a714003868098647305408b5c03b4806a4007944d145606b6604b5ed035acf35604b5205a3d05a350385a72056038390382a05826cd35c06a50b415c03c50a6240079480894003818ca01403b40a5130a42500885808850ca0440381c13e7913e7108d7e06d7a06d7608d7204d6edd56ada56604d62d846603c5e05b5d05b550fa7ab9252a325005a3a0496ec616ad416604962d315ed215dce15c0795a089590795807956cc15507954b21520895108950cb145079440593a059360f92d0387a7f0760386a71066038490383a058360381d0381a0381903818c9016038150981403811a2250c715c0795807954089500794403818098140bd7e0ad7a0ad760bd7204d6e13d6a13d6604d6213c6603c5e05b5d05b550fa7a04a62b8252a125005a3a1397e0f97a0f976c61721395e1395d1395c0795a1395907958079561395507954b1152139518f1500593a059360492d0387a7c0760386a13866038490383a058361381e0381d0981c038190381503812038110381004b5c03b4808b6e06b6a06b6608b6204b5605a3d05a350495a0386a0a86603839c114014940 14 16383 6 63 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ee13035fd93f807b10f601d853a437480e709699ab475680ac054e2a9815282a01540027c14f8096252c0228c45007650ea09d0130a634b46410032 0xfd7d04d790fd7504d710dc7e07c7d07c7c06c7a0ec7906c7806c7607c7506c740dc720ec710dc7008c6e06c6a06c6608c6204c5e0fc5a0ec5604c520fb5603b4e0fa7e0fa6e0fa56059790597105949059410387d0387a0387903878068760387509874038710386a068660385a0e856038390581e0381208b6e06b6a06b6608b6204b5604a5605939059310386a0a866038390581e038120fd7e04d7a0fd7604d720dc7e0ac7a0ac760dc7204c6e04c6a04c6604c6204c5e04c5d04c5c04c5a0ec59fd45804c5607c5507c5404c5204c5104c5004b6611b6404b5607b5403b4e04a6604a56059590495105949059410387a0a8760386a048660385d0385a038590385804856038550985403851038390581e0381207c6cfb46807c6408c6007b64e424c03868098640ac7808c7007c5cf945807c5408c5004a54e324c038580985407b640eb54f623407b64f6234fa67e0fe7a0fe76f86720dc7e0ac7a0ac760dc720ec6e07c6d07c6cf746a0ec69e74680ec6607c6507c6414c620ec6114c6004c5ef545a0ec5604c5211b5611b5403b4e0fa7604a6e04a5e0ea4ee224c059690596105949059410387a0e8760386d0386a03869038680e8660386509864038610385a0e856038390581e0381208b6c0ab680ab6408b60e426c038680986404a4c04b5cf23580eb5404b50f125403b4406a640eb7c06b7806b74ef370ee27c04a4c07c5404b5cec3580eb5404b50eb254ea158038580985408b6e06b6a06b6608b620eb560eb55e823605939059310386a0e86603839e445de645511b560ea6d06a6a06a660ea6507a5d06a5a06a5607a5506a5405959059510386a0e8660385d0385a0e8560385507a5409844e456ee356206a6a06a6604a5e07a5d04a5c07a5504a5204a4e0ea4d0ea4504a4205959059510386a0e8660385d03855f356ff056bed567e95630eb6f08b6e0eb6b06b6a0eb6706b660eb6308b620eb5f04b5e0eb5be735a0eb570eb560eb5304b52e526ee225607a360596b059630595b059530593b059390593305931059290386f0386b0386a038670e866038630385f0385b0385703853038250381f0381306b5c038380fe790fe7108d7e06d7a06d7608d7204d6e0fd6a0fd6604d620fc6603c5e05b5d05b550fa720fa6a0496e0f96a0f96604962e015e0b95d0b95c0795a0695906958079560b955079540f95206951069500593a059360f92d0387a068760386a0f866038490383a058360681e0381d0981c0381903815038120381103810 15 32767 6 63 11 2047 20 1048575
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf109f002ed85d62fcd91cd80c315c300be89be80bc05bb02ba81b30fb281ab0faa0290b3898e713169105032294e28812488238223801d0d1d001d0019870033 0x3f1e0118e007c6c07e3401b190098c007b6401c34026190156b803838491280125400f2880381804c0a4859fa40ce407d7e07ebd01f5da3eae404d6e03eb681f5b00facc07d6503eb20135880f8cc07c6401e2f478df81f6f40fb768e9b901ed980f6ca04b5e025ae812d700769203b480752e81e9541d47a0ea3503cacae854638272b113101c3d0261d8070da0986601c32826190070920383901c150260981303c03812026b70135b62e6da06b6a035b303ed940f6ba06b5a035ab01ed540d6a80386a0543300e174070b40a85601c2a83f5b809ada04c5603e2a01ada80d6cc04b568c9aa812968094ac0f96909cb0812568092ac0386a0543300e174070b40485601c2a8261522eaf807d6c026b001f1901f6f008b70035b200e1a0130c808c7c07e3a454d900d69803838075b23a0911d047808b6e035b501ad98116c407b567b12b3a08f80b2720593101c3503a1980707a0383901c1a80e0c52048013a5a044b701a5a80d2cc0896203cad0164e80b26c9012d01c352181980703a0381901c0a80e04520490b016407eb7c695b809ad60fd67026b1c6158a2c6de08b6e07db581ada81f6ce06b668a1b1822d880f6ae07b5603daac009bc1f4ce04a5f7a92bc4c8fdce47b122378891a83e5adba2c61395b024a9c404ee1e2730e133478988164ac070de0386b01c3500e19d0a0cc0386301c2f80e174070ae0385501c2980e0ec070720382b01c1380e07c07026dc26209d2d0225b80d2d406966044b104e5680b2740593603c9680e1a8130cc0382d01c0e81f5bc0fadc07d6b036b501f59c0dacc07d63046b103f1bc098d60fc670263181f17c0f8bd0a45d03daf03a9bc1d4ce07a5f0752e81e95c0f4aa04a4f0752383e5adb42c60795b03cac81e54e182a21394b024a18164ac070de0386b01c3500e19c130cc0386301c2f81e178070ba0384f01c2580e10c070560382701c0f80e04c1fadc04d62045b701ada80d6cc08b62025ab01ed541d47a0ea3509c9c84e4c4070d40986601c2e80e1541fcfc04e7203ebf02b5e80faec0fd72026b70135b409ad804d6a026b301f5940fac804c6603e3200f1781f6fc04b7a07dbb012dc8096dc04b6d03daf012d76146b803b4501da203a9740f4aa04a3d0751a81e564272a2139390249880e1e8130ec0386d01c35012198070ca0986401c2480e0e8070720383801c150260981303c0381203eb781f5ac0face07d6307e378131ac1f8ce04c6303db781edac156d407b6703db301ed8c096be04b5e01dad80ed64076ae03b5301da900ed44076a004b4f025a701ed2c0f69203b47025a1812d080f68211a6f07d3381e97c0f4ae04a4f08d2684691c2348a07a3f03d1b83e5adb02c60795b03ca984e52c092860793b03c998164ac070de0386b01c3500e19d080cc0386301c2f81e178070b60385901c2b80e14c070a40385101c2780e12c07094038473a02300e10c070560382a01c138460980703e0501e01c0980e0480768807c7c8123c01f1d20e8e007b747312600e1e0130e807b640351e0471580d6cc04b5e811ad410d58096a40593902c9880e1681d0ac0383902c0f00e0480f8c808b6c811b4404d90116c00386804c323e95b409ad306565026b08231f80d8f406c76046390231b80f8da07c6c82a3503b1a6068d00ec6603e3281f190118c40ec610463001317a008b40ec5602629046d980f6c811b5601da703e9d81f4cc0ea4e729260165a40b2c20594902ca080e1e81d0ec0386d01c3500e1a4070d00e86601c32826190070c20385a0742b00e0e40b03c03812 16 65535 7 127 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5c1d2e0295053e989cc54e602730137059b804aa663c32fbc578ca364c5ad0ac1aa5d86ad039326c8d183f4e9da40d03a4840220410810575a229204d901c14090a0009 0x78b804b5c01da44f44c00706004c56045b701ada80d6cc08b62025af012d68096ac04b5201da4bb08f67846a1393909c9880e1a8150cc0385a0242b00e124070720382a1501304e0780702407c5c7622c01f1501b8a0eb24c2812200e160130a8038281481201b1a0118c04c458026284e0500116dc06b6a035b3022d88096bc04b5a025ab012d481b69d3934a9b9a3036d08094ac03a3e09c9c84e4c4070d40a86601c2d012158070953604601c1484e0780702408c6e0363501b198118c404c5e0262d013158098a404b5601da73a89349e48a0b94d09ca482e514272820386a0543300e168090ac0383901c150a00982703c038120273e8139e81fcec04e7507ebf0135f409adc04d6d0463f01b1e80d8ec08c72026370131aa408d31846802633013188098c204c600262f013174098b804c5a9f22cced160098ac07c5503e2a013148098a204c50025b3012d580f6a803b4e0252e812968094ad3a2559a92a3a49349c48a0f97909cb8812568272b334158024ab012544272921394101c3d02a1d8070d40486601c2e80e168070b2038580242b00e154130a80385101c1c80e0a84e04c1381e01c090135b411ad204d65046b081f1b80f8da08c5e046290369b41b4ca0b96905cb080e1b4070d20386501c3080e168110ac0384d01c2281f5bc11adc07d6d046378231ac118ce08c6303e2f81f1740f8b604c5903e2bcc91540f8a604c5103dab0229bc114ce07a5f03d2e81e95c1b4aa0da4f06d238225ac112c60795b05cac81e54c0f2a20b94b05ca18164ac070d60386a01c33822198070c60385703c2b00e1540709e0384b01c2380e10c070560382701c0f80e04d3a4a00895003ca200e0601302807d7e03ebe81f5f00daec07d75036ba03f5c80fadc0fd6a03eb302b5880f8cc03c5e03dbb01edd4096dc0fb6a07db3012d880f6bc0fb5d045ae03a9740f4aa0ea3d0751a81e565782a33013907c9880e1f40d0ec0387504c3a00e1a8130cc0384901c1c80e0a81304c0981e01c0901ad98096bc0ab5a055ab012d480d4cc06a3e02c9c8164c40707a0383901c1a80e0c40d4d405a3a034b5012578152b40a956024a90164e80b26c0692d01c0e80e0640702a03811036b781b5ac0dace06d630562b01ad9c0d6cc06b65035af812d780d6b606b5a035ab82ad580d6a604b520353781a99c154be0aa570351f81a8f40d46f2e235034b581a58c152b60a9530349dcb44e40d2660693102c9580e1bc070da0386701c3280e18c070be0385b01c2d00e15c150ac0385301c1d80e0e4070560382a01c138980980703e0601e01c0980e0480d8be06c5b0362b81b14c0d4be06a570552782a91c0d2b606953054a582a50c0b2560385f01c2d80e14c0709e0384b01c2380e10c070560382701c0f80e04c0d8be06c570362982ad7c156b60ab57055a981ad3c0d69606b47035a183a56c1d2a60694b034a182a4ec152660385f01c2b80e14c0709e0384b01c2180e0fc070760383701c1980e07c0702606a6a0353102a968154a405a3a034b5012578152b40a956024a90164e80b26c0692d01c1680e0840703a06c5f0362d81b15c0d8a606a5f0352b82a93c1548e0695b034ab81a54c1529e0a94b054a382a50c1d2560e92701c2f80e16c070a60384f01c2580e11c070860382b01c1380e07c0702e03813036b781b5b80dada06c6f0363702b1b6568d806c6b0263481b19c0d8ca06c6303631013184098c006c5f0362d81b15c0d8a606b6e03da301a9bc0d4dc0ea6d9513601a99c0d4ca06a620352f81a95c1549e0aa47034b701a5ac0d2d206963034b14a4586502c00695b034a982a52c152860592b01c3781a1b8070da0385f01c2d80e14c0709e0384b01c2500e11c1308c0384301c1580e0a80704e0982601c0f82607807026038120263601b1a00f8c80fc608aa2c03f140070d0098644a12801a540130380381003ebf01f5f40faf80fd7a03ebb01f5d40fae807d6e8fab501f5981fac407c6601e2f01edf80f6fa04b6e8e9b5498d98096c407b5e07dae81ad701d4ba07a550751e83a8d40f2b2bb1519289cac84c4070fa0387a04c3b00e1d4130e80386a04c3300e124070740383901c1c00e0a81304c0981e01c0901f5b809ad404d6603eb10231b8118c408c5e0462e8369741b4aa0b95905ca880e1a8110cc0385d01c2c80e154070a208d6f046b582359c11ac607b6f03db701edb4116be04b5e045ad822d68116af23356045a9812d48114de08a6706d2f83695c1147e08a3d0451b8368d4112d60896305cad82e54c112760b939044998224c40b2560386f01c3680e1ac070d4038670443300e194070be0385b01c2b80e14c070760383a01c1c80e0ac0704e0381f01c0981f5b00fac807b64025ae02619009ad807d6403e32012d70130c808c7c07e3a012db22a6c806b4c025a403ed101168003838 17 131071 7 127 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa9acfab67a0738899c404ac6e54052608835fc140e0804f3226b5cb4e197c569ac73ce1170ecb6045b00294893c1c6376308218400c2004832240010040800037120037 0x3f5bc09ad60fd67026b183b1bc118dc0ec6b0363503b19c0d8cc0ec630463100f16c078b40fb6f07db3812d7c1f6ae0eb4f03da683ad1c0f68a0fa5604d230165ac0b2c60595b024a981652c0b2920594302ca08164ec070de0386b01c3500e19c1d0cc0386301c2f812178070b60385301c2900e13c0709a0383b01c1d00e0dc1d06c0382501c0f80e04c1fcfc0ae7a0573b03f9c81bafc0ad7a056bb0375c807ad403d6901eb400f178078ba10b6d085b283ed741d6aa04b4d0bda282a9d8094dc0ea5e07d2e0129380b2d20596102cac816544070f40a8760743700e1b4130d80386901c3100e184070c00485e01c2e812138070920384201c2080e0e81d06c06e780353003e5b011ae003d6007d280125b0112b0089500549600e062b002804d690463703f1a4118c40fc610462f00f164078a403c5101e2803ed35ac68a05a4d02d2282a5a81f2840592a01c3502a19ab40bc0385901c2900e1440909c0384d01c1d1cc0d8078a0048400473803e980092c0088680443003e172b00a80381c0473f01b9e81fcf213e780373b0239c81fce208e70026bc8135c407adc03d6d07e36b691940b6da05b650553d03e9881f4c005a3a07cb703e5b41f2d80996a044b48225a0132cd5c16504cb203e588112c208960024af03e574092b80f95a07cab56c556b22a804952084a50425180b274059360549680e1e8150ec0486e01c36812178070b20385201c2880e128e208c0381d01c0d00e064070315701601c0a826050070227004404c1600e080132800984c07e2f81316c1f8ae04c5307daf83ed5c0969e0fb4707d2f83e96c1f4ae0fa5307d25d548eea846e0f95207ca500e17c070b60385a01c2b83e158070a60384f0242700e12c070860384201c1d80e0e80706e6f03601c178760b81fade04d6b07eb381358c1f8de0fc670262f83f15c0b6de05b67025af816d5c0b68e0fa6207d2d03e5bc112dc0f96b034b503e59c0d2cc0f963044b100e56c072b40f94b03ca503e51c0f28c0593d02c9d8164e80b26e0593607c9ad4c4d01325a0386f01c3580e1a8070ce0f86601c3180e17c090bc0385b01c2980e148070960384a01c239b8118070760383701c1680e07c0703a08d6c07eb402759011ac00386804c3202f9f827cf40ce7605f3900f5b807ada05b6d02db28168eaa22fc0a97a054bb0425c8192dc1096d07cb60265a80f2d20796804cb3032594132c80c96203cb081e580092bc1095a09cab0125480b2740593601c3d0321d8090dc0386d0242f00e164070a40385101c0e80e0640702a0381101eb780f5b807ada09c6f046370131ac098d206c6704e31827188098c204c6004e2f8231780d8b609c590362b82714c118a409c5104db7826db8096d604b69035b3812d8c136c404b61025b002ad7c096b606b57025a980ed3c0769c03b4d04d378329b40d4ce09a650552f81a95c1349e0ca4d04d238269140947e0aa3704cb781a59c152be0695704ca783a5341328e099450249f82a4dc1924e0686b04c3181a16c150a60984b04c2482610c1f0820a83b024198320ac0b03609d6fb52b703f5aed0ad409d67b2ab303f58ec8ac40fc6f0263583f19c098c603c5f01e2f00f176c46de0fb67065afd84d74136af0b355025a7d80d1ebe4de0fa670752fd78974134ae5e25502527d7491c2f46e0f96bab0b182656c302b20f953a90a884e52c092875013b02c9580e1bc070d60386a01c33d3c198070c60385f0242f00e1740709e0484e01c2580e124070860384201c2080e0ec07074038373681b00e0ac0704e0381f01c098139f809cfa0fd7a026bc83f5d809ae20fd6607eb28231f80d8f406c76046390231b80f8da07c6c0563503f1a4158d00ac6603e3281f190118c51d461046300131781f8b5214598d22c03f158098a40fc510262803ed580769cfa26d07d32bcc934ac48a0f969630b08505255a2820387a0543b00e1b4070d40386901c3402a198070ca0986401c3080e1681f0ac0383901c150b80981203c03812025ae00ed201fadc04d6203db701ada80d6cc07b62025af012d68096ac04b527911ed2c8d4272721393101c3501a1980707207c5c7922c01f150298a0f124c01c2c0261501fcfc04e7d0273a8139c81faec04d75026b70135b4118fc06c7a0363b0231c8098dc04c6a02633013188098bc04c5d0262e01316a988b34a4580262b01f1540f8a804c5202628813140096cc04b5603daa00ed38094bb49255781269509141f2f21397109cac812544272921394101c3d01a1d8070d40486601c2e80e168070b2038580242b00e154130a80385101c1c80e0a85a04c1381e01c0901ad70070700fd6e07eb103f1580f6dc04b6a025b301ed88096bc08b5a045ab012d49de47b46235a289caa44c4070d40686601c2d03e158070740383901c150b00981003c0381203e3e50d1e00f8e8ef47003dba3b8930070f009874561285045700f2b007954548a801e510070400381804c0a0139f809cfa0fd7e07ebe83f5b809ad20fd62026b083f1f80f8fa07c7c0363d03f1e40d8f006c7603e3a81b1d01f8e547471a22380231b80d8d406c66046310131781f8b40fc560262903ed580769d4227d07d3abb4934a448a0f979a00b8848525502820387d01c3d00e1e4070f00687601c3a8261d0070e20386a0343300e1681f0ac0383901c150ac0980e03c03812 17 131071 7 127 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3896c0bb30619487c94264a0325018a11c4815fa56ca676481b2405881693634784a380d101a5d570dc278dc3a4458a90bc12541422aecca96630425190c6c4345e0034 0x26b68131b4078d203c6501e3081edb40f6ca0aa5602cb4816584070da0386901c3280e184070940484602c0f00e04809ada04d69026b2813584118fc04c7a0363b0131c8118dc04c6d046360131a8098d204c68bfa33013196fc8c804c6202630813180078bc03c5d0bdbe82add4216da10b65025a6846d14154ec0aa6602cb48165840b2920494101c3680e1a4070ca0386101c2d00e164090ac038510242300e1140b03c03812076b78235b815ad606d6a056b381b5981dac608d62026378131ac098ce04c6301e2d80f1642f6de0ab67075af81ed741d6ae07b55025a7812d1c154cc04a5e025270165ac0b2c60595b02cac81654c0b2a20494b024a18164ec070de0386b01c3380e18c070ae0385501c2580e11c070860383b01c1b80e0940703e03813064b601e5a00f2c808960024ae5e05500f2880496c044ac0125401525804d690463701318af28bc04c5d025a6de0d140949a05a45054b50164a8070b2038510242300e1140705405826024b602a4b009ad404c6902630813174078b203c5501e2881ed740f6aa05a5d02d2a82a5a80b2540385d01c2c80e154070a20384a0242300e0a80b04c04e79027388235f809af406d76026b900f5b807ada04c5dbda2a812d740b6aa0aa7a02d1d0125b8092da0496c024b501259af42cb77164024b1012578092ba0495c024ad022564112b004956bb0aadd4550092a404951024a80425282128c0593a02c9b02a4b4070d4038690243300e184090ac0385501c1d0160d80703a0381901c0a80e044092497326803cb65c85a0272c807960026b78135ac09ace04d63b8a3782b19c098be04c5702db7816d9c096be04b5702da382a9a8094a405a3a09cb78225b8152d60696a054b381a598272c60896201ca980e548272960794a09ca381e5180b2760593a02c9b8164d80925a0386f01c3580e19c070c60385b01c2b80e14c070960384701c1d80e0dc0705a0381f01c0e8625f00d2f00697403cb800e1a0118d804c68b7232013180070d00986405ebf0135eadeaec04d7201eb700f5b4096ba05b5502d1d5b45f8152f40a976084b90125b8092d404966024b1012578092ba0495c024ad01e5640f2b004956084aa862550092a404951024a80164e80b26c0386a01c34812198070c20485601c2a80e0e80b06c0381d01c0c80e0540702204d6f026b581359c09ac604c6fc42370131ac098d404c67c2a3301318c098c403c5f01e2f00f177026de0ab67025af812d5c0969e04b4d025a3e00d16fa4de0aa670252f81295c0949e04a4d02523df09142f46e0a96bba0b181256c092a60494bb80a481250c092836c13b02c9580e1bc070d60386701c3180e16c070b40385901c2b812158070a60385101c238121180708a0383b01c1b80e0ac07054038271781300e07c1403c0381301c090235bc11adc08d6d01e378131ac118ce04c630462b8231581f8aa08b6f045b3822d7c0f6ba08b5703daa812d3c1968e08a6f0453382297c114ba08a5706d2a81293c1b48e0ca37044b582258c112b60b959044a9822544172960494305c9d8164ac070de0386b01c3500e19c110cc0386301c2b822158070aa0384f01c2580e11c070860383b01c1b80e0ac0704e0381f01c0981b198098bc0ac5a0562b0131480f69a07b450353301a9380b2920594101c2680e1240708a0384101c1d03a0d80dade0ad6d01eb581b59c0daca04d630363381b1980d8ca04c5f0262f00f16c078b403c5701e2b00f14c078a406b6f035b3812d7c156ae06b4f035a681ad1c0f68a06a6f0353381297c154ae06a4f0352681a91ed248a17a37034b581a5a40d2c613961054ad81254c0d29613949034a181a504272760592b01c3780e1b4070d60386701c3280e18c070be0385b01c2b80e14c0709e0384d01c2580e1240708e0384501c2180e104070760383a01c1b9d40d8070560382701c0f80e04c0d4d406a620552d0129481949405a3a034b502a5680f2940794602c9d0164d80d25a0384a04c2300e0b4070420381d0362f81316c078ae04c53035af81ad5c0969e0ab470352f81a95c0949e0aa470651b81a56c0d2ae06953054a582a51c092860c93b0649b83a4ac1d24e0385f01c2d80e15c070a60384f01c2580e11c070860383b01c1d00e0dc1306c0382b01c1380e07c0702e03813036b781b5b80dada06c6f0363702b1b40d8be04c5b01e2b81314c0d6de07b6d035b381ad940d6be06b57025a782ad1c0d4de0ea6d0353381a9940d4be06a570252782a91c1946e0696e034b581a5a40d2c606962b38b0d985800d2b606953054a581250c192760592b01c3781a1b8070da0385f01c2d80e15c070a60384f01c2580e11c070860383b01c1d00e0dc1306c0382b01c1380e07c0702608d6f046b68135ac11ace0fd6501eb18231bc118dc08c6d0262f813178078b603c5a01e2b80f158078a603c52045b7822d9c096be0fb57045a781ed341168e07b450453782299c094be0da57045278229341148e0da4506d1b8225ac172d208963044b082e56c092a60894b05ca482250c112820b93b02c9580e1bc070da0386b01c3500e19c110cc0386501c3180e17c070b60385701c2980e13c0709a0384b01c2500e1240708e0884601c22812110070860384101c1d80e0dc070560382701c0f80e04c172d80996804cb203e58011afc06d7a036bb0235c80fadc09d6d03eb603f5a819ad20fd68066b302759413ac807d62066b081f5801f8da04c6907e32813184078bc03c5d055bb02ad982f4fa0fa750853685e9941f4ba0ca55b18b4842584192b20f95101c3d02a1d8070da0386a01c3480e1a0190cc0386504c3200e184090bc0385d0242700e124070840384107eb78135ac1face04d6303e378231b80f8d606c6a03e3381b1980f8c607c6201e2d80f1680f6ac07b4607d3783e99c094be0fa5703d2781e9340f48e0ca4507cb583e58c1f2b60495303ca58325240f2860794102c9580e1bc070d60386a01c33832198070c60385f01c2d80e14c0709e0384d01c1a80e0ac0704e0381f01c0983f9f815cf40ae7607f390335f815af40ad7607eb900f5a807ad203d6807e3f0131c8078bc03c5d055bb012db8196bc07b5c025a705e9b4214ca0fa5d0652a8129342f48a1096909cb08325641f2a20387a0543b0321b8070da0986c01c3480e188070c2038600242f00e1740909c0384901c2100e1040706a74034046bf01b5e80daec08d72046b70275b411ad80fd6a076b483f5a01dacc09d6504eb20235881dac208d6007e368131a41f8ca04c6101e2f00f1742f6fa0fb75085b6842d941f6ba0eb550553b02a9980b2d20596102cac816544070f40a87601c3680e1a8070d2038680743300e194130c8038610242f00e1740909c0384901c2100e104070740e836 17 131071 7 127 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4c25981ecb036501adc9d6a0ab40340b39fc14a0be431b1e868f4045251ef74f4867a403d005de14d6b15ddb26318ed886f0f32c990328810036941a02870c0026c0002 0x2a9b3244c80a93c0249601b9e00d4c00aa50024b6648560152a00986c4101a0261400dad40ad69c922f02b1740f6ba07b55055a6e70d140b4ba05a55034b502a5480d2a00494202c9566c178070ba0383a4081b01e9501927807948056b781b5ac0dace0ad6305e3781b19c158bf9f45702db7816d9c0b6be05b5702da381a9a8154a405a3a01cb580e5a8152be0495ecf0ade4456b3a2af9a156054a981254b322960794acc0a381e5180b2760593a02c9b8164d80d25a0386f01c3580e18c070be0385b01c2b80e14c070960384a01c23a00118070760383701c1680e07c0703a0796c03ca200f9f807cfa0ad7d026bc81b5d409ae206d69046b0e591f40d8ea05b7d02dba816db40b6ca06a6a02d1d01a5f8112fa1397c024af022568152ac04952044a50425180b274059360349681a1f8070fa0686e01c3480e188070c20385a0542b00e128fe08c0383a02c1b0220780703a0881c01c0c80e04807022038100353502a9680b4740696a034b301a5680b274059360249680e128fc08c0381d01c0a81e5b0192d00c96403cb00260700702006a6a025290168e8112dc0396a01cb300e588152ad9215503ca501e5180b274059360549680e128fa08c0381d01c0c80e0540702203e7e01f3e82b5f815afb9457c026bc82b5d415ae404d71026b864d1f4158ea05b7d02dba81a9a8094a405a3a054bf04e5f4272f80697a054bc81a5e00d2ec0a975034ba02a5c8272e391170044b701a5a80d2cc08962084a50425180b274059360249682a1f8070fa0a86e01c3480e188070c20385a0542b00e128f808c0383a02c1b04e0780703a0981c01c0c80e054070240381101c080625b00f2d00a96403cb00125731a2a806c580c6be01b5e00dae98e570036b40235831a8f804c7004c2e00e14007cfc03e7dc7abe8135e419aea04d7102dbe816dd40b4740c97e084be8625f00d2f407979034bc01a5d8192ea06974064b901e5c40f2e00896e034b501a598112c40495e084ad630558092a40593a02c9b02e1f8070fa0b86e01c3480e188070c20385a0642b00e0e80b06c0781e01c0e826070070320381501c0900e0440702003d6f01eb700f5b4078de03c5f01e2f00f1740d6de06b6b035b381ad8c0d6be06b5b035ab81ad4c1169e08b4d045a5822d1c1568a08b430353781a99c0d4be06a57045278229341148e0ca450551f82a8dc0d2de06967034af81a55c1129e0894d044a38365141527e0a9370649381a1ac0d0c60685b0342982212c17092088430442082a0ec150660b82b02c0d80f5bc07adc03d6d05637ecd1b40d8d604c6903633d95194158c604c610562f81b16c0d8ae0ac53065b7ec8db40d6cf27365d81af81ad5c1569fab34707537ea89b40d4ce62265d492f81a95c1549fa52470bd1b81a5ac382d3a4163cb8b081a56f2a2a79014b054a1e2c4ec0b2560386fc503700e1b4070bf8a05e01c2d80e164070a60385201c2880e13c070960384a01c23d3c118070860383b01c1d00e0dcec06c0382b01c1500e09c6204c0381f0600f00e04c0702404d6f026b70135b4078de04c6b0263481319c098c604c6101e2f80f174078b603c590262b813154078a603c51045b7822d9c116be07b5d045ab81ed540969e04b470453782299c114be08a5d0452b82a9540949e04a4706d1b8225ac112c60895b054ac82254c112a20494b024a182e4ec0b2560386f01c3680e1ac070ce0386501c3180e17c070ba0385b01c2c80e15c070aa0385301c2880e13c070960384701c2180e0ec0706e0382b01c1380e07c0702604d6d026368131a4098ca04c6103db681ed940d4cc06a5602cb4816584070da0386901c3280e18409ad204d61035350168e8092d40495e024ad012558092a40794a03ca30164e80b26c0692d01c1080e074070320381501c088135bc09adc04d6d026378131b4078d603c6901e3380f194078c603c610262f81316c098b203c57026298131440d6de07b6d035b381ad940d6be06b57025a7812d1c0d4df8726d0353381a9940d4be06a570252781291c2f46e0696b034b481a58f0c2c20695b034a981252c092876f13b02c9580e1bc070da0386b01c3480e19c070ca0386301c3080e17c070ba0385b01c2b80e154070a60384f01c2580e1280708e0484601c2180e0ec0706e0382b01c1500e09c6004c0381f0580f00e04c0702404d6d0263680f1a4078ca03c61055ab05e9b42f4cb72169c20b080e1b4070d20386501c3080e1280908c0382a064130320780702573258024ae5c8560172a804950026b68135a409aca04d610463f0131e80d8ec04c7203e370131b40f8d804c6a026348131a0218cc04c65c1a32013188098c204c6001e2f00f174156ec0ab660bd3e82a9d4214da17a650252685e917042d210961b88a4812504070da0386901c3280e184070b4038590242b00e1440908c0384501c150320981903c0381203eb781f5b80fad606d6a03eb381b5980fac608d62026378131ac098ce04c6301e2d80f1640f6cc04b5e025a70469bc154ce07a5f0652e81e95c0f4aa04a4f0252382a5aef62c60795b03cac81e54c192a20494b024a18164ac070de0386b01c3380e18c070ae0385501c2580e1280708e0484601c2180e0d4070560382a01c138320980703e0c81e01c0980e04809af80aa54 17 131071 7 127 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1596fe1b4b698cb2ba97d70ca8a5d4304a0034aea6197ce7ca669ab0e4d595cac804ecf2760132127bbb319892cc0930640921cc7070ec0e540681034001a0009080009 0xf5ac07ad207c6f0663681f1ac098d207c6703e3281f18c098c208c5f07e2d83f15c118a607b6e03daf01ed180f4de0ca6d03d3381e994114be0da5707d2783e91c0f2d60796903cb1832584172b60895307ca583e50c0b2560386701c3280e16c070b4038570642b00e14c0709e0384b01c2380e10c0706a0382b01c1380e07c070260897c034ba0225b01f2d00f964044b000f9f807cfa08d7e036bd01b5d811ae408d6e03eb681f5b019ad40fd6907eb40335980faca07d64046b103358411ac00cc6d0263483f194098c20ab76065b301ed90096bc04b4e0653683e9942f4ba10a5507d2685e9141f2d20c961084acef4544070f4038790543b00e1c4150cc038650642f00e174130b80385901c2a80e148070a20385001c1a80f5ac07ad20dc6f06e368371ac098d20dc6707e3283718c098c208c5f06e2d83715c118a60db6f03db6836d9c0f6ca08b5f06dab83ed3c1f68e08a6e0452f03e9180b2d60596902cb18165840b2b60595302ca581650c0b2760386701c3280e16c070b40385706c2b00e14c0709e0384b01c2380e10c070760383701c1280e07c0702603e7e01f3e8235f80daf406d76046b90235b81bada08d6c06eb503f5a41fad00dd6607eb283f59011ac40dd61046b00371b4098d20fc6502630836db41f6ca10b5d085aa83ed342f68a0aa7606d3303e990094bc04a4e02cb48165840b2b20595101c3d00e1e4150ec038710543300e194070ba0385901c2a80e14411ade0bd6b05eb382358c118de0bc6707e2f83f15c0b6de05b6702daf816d5c0b68e08a6207d2d00e58c072c40b95f024af02e56c1f2b40b95705cab02e54c092a40b94b03ca502e51c0f28c0593b02c9d0164dc0b26c0892d01c3580e1a8070ce0b86601c3180e17c070b60385701c2980e12c0708e0383b01c1b80e0b40703e0381d01f3f00f9f417ada04d6907eb2813584178da0fc6502db6816d94154f40ba6a07d340129480b4740897e034bd01a5d8112e40896e05cb68225b0172d40f96907cb402e5981f2ca0f964044b102e584112c01094a084a30164e80b26c0492d01c3d00e1e4150ec038710543300e1940703a0381901c0a80e044312f80797807cba01e5c00daf008d70046b603f5a01fac808d6001f3f00f9f417ada04d69dbab28135840b6da05b6502d1d0225f80d2f406976044b90225b8172da0896c05cb501e5a40f2d00b966084b283e590112c40796103cb0012578212b5b6156024a90164e80b26c0387a01c3c82e1d8070e20b86601c3280e074070320381501c0880f5bc07adc03d6d0463783f1ac1f8ce08c630462fda91741f8b604c5907e2befd154118a604c51045b783ed9c116bf3135d065abef8d541f69fbc3470453783699c114be6425d06d2beec9541f49fba2470bd1b82e5ac112c60b95bdc8ac82254c322a3b814b07ca1ed44ec0b2560386b01c3500e1a4070cf8a06601c3180e184070af8a05601c2a80e13c070960384701c2180e0ec0706e0382b01c1380e07c0702604d6f026b700f5ac07ad403d6701eb300f58c07ac403c6f0263581b1a80d8ce06c660263181b15c0d8ac06c55055b781ad9c156be07b5d055ab81ed540969e0ab470553781a99c154bfa725d0552b82a9540949e0aa4d05523e989142f46e0696b054b182a56c152b20a953c88a882a52f2829204943054a0e3c4ec0b2560386f01c3580e19c070c60385f01c2e80e16c070b20385701c2a80e14c070a20384f01c2680e12c0708e0384501c2180e0ec07074038374381b00e0ac0704e0381f01c0980f5ac07ad40ac6f0363581b19c158c607c5f03e2e81f16c098b207c570662a81f14c098a206b66035ab0469bc0d4ce07a5f03d2e81e95c194aa0aa4f08d2381a5af2c2c60795b064ac81e54c0f2a39314b054a18164ac070de0386b01c3180e17c070ba0384f01c2580e1280708e0c84601c2180e0d4070560382a01c138320980703e0c81e01c0980e0480d8cc04b5e055ad02ad58096a40da3d06d1a82e4e4172620686e01c3100e168150ac0383a01c1c80e0a81904c0b81e01c0900f9f807cfa06d7e046beec55f0158fa04c790363a8131c40d8d208c610462e813164158aa04c51035b301ad581b4fa06a750453681a994114ba0da55034bc82e5c4172b2089510343f00e1f40d0dc0386901c3100e1840f0bc0385d0442e00e164070a40385101c2800e1281508c0382a0641302e0780702407c6e01e3500f198078c404c5e035b302ad18096880aa5d0bd2a85e9342f48baf149d00a082a1b8070c40385a0542b00e13407094038490642300e114110880384101c1a80e0a81904c0c81e01c0968c9c35a2f806978034ba6805c0112d80696401c0c02605007cfc03e7d056bf01f5f40faf806d7a056bc81b5e00daec07d75036ba02b5c821ae3ae570046b701b5a80dacc08d620563e8131e4158ea04c71035bb01edd00d6cc04b5e025a705e9f4154ea17a5d0852a82a9342f48a0a979cf8b8842567582a20a87e01c3e82a1b8070d20386201c3080e174070b40385901c2c01e158070aa0985401c2880e1281508c038354201a00e0a81904c0c81e01c0900f5ac07ad40ac6f0363581b19c158c60ec5fd3a2e82b16c098b20ec570762a82b14c098a20db6f035b383ad7c0f6ba0eb5703daa82ad3c2f68e06a660352b0165ac0b2c60595b02cac81654c0b2a20594b02ca18164ec070de0386b01c3180e17c070ba0384f01c2580e11c070860383b01c1d00e0dc1d06c0382501c0f80e04c07cfc03e7d036bf0235f437af80ac7d0263c81b1d4098e208c6d03632823174098b20ac5502628846df40d6ea08b6d035b2822d74216aa06a660352b0165e40b2e20596902cb08165640b2a20687e01c3e81a1b8070d20386201c30822178070ba0885c01c2c80e148070a20385001c2502a118070740e83602c0f00e0480dac80ec64055320235b807ad403d6601eb103b158158aa07b5d03daa81a998154ac0595902ca880e174070b20385501c2880e0e81d06c06c6a0363301b1580f6ba07b550353302a9580949c0594902ca080e1340708a0383a0741b00f9f807cfa0ad7ed42bee9d5f00daf40ad79036bc01b5d815aea06d74056b90535c429ae008d6e036b501b59811ac40ac7e0563ee991f0098f20ac75056390131c4098e011b7d055ba842d74216aa0ab4d0bda281a998094bc04a4e02cbc8165c40b2b2059510543f00e1f4150dc0386901c3100e184070ba0385a01c2c80e1601d0ac0385504c2a00e144070940a84601c1d03a0d80b03c0381201f3f00f9f415afa06d79036ba82b5c4198fa06c7502dbe816dd40d4f406a780353502a9480b4740396a024af02a568152ac04952064a50325180b274059360349681a1f8070fa0686e01c3480e188070c20385a04c2b00e1281308c0383a02c1b00e0b4130580981e01c0e8220700d24803964024a26844d011029a3260d10b601e5a00f2c9a0160024ae6705500f28883044 17 131071 7 127 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc75b5e8a6f00963a9b180d8a069c5345129e094d23e3569130f85093ccb9cf2ed0ae5e14aca4d395899864b43202b0fb0c7a8632d518e10c10c4c291a578b04446240046 0x135bc09ad604d67026b1fb51bc158ce04c5f0262b816dbc0b6ce04b5f025ab816d1c094b40496ff60b70125ac092d404967f50b301258c092c40494b024a501251fd228c0493d0249d8124e80926e059360249af804d00925a0f86f01c3582a19c070c60485f01c2d81215c070a60384b5e82380e0ec0b06e0481f0240e80e06c0703204817ef80a80e04c0702204e7e0273e82f5e809af20bd76026b882f59bb8aca05b6d02db28168e8112fc0697a034bb0225c8112dc0b96d044b602a5a80f2d207968054b3062594152c80896203cb081e580092bdcb15ae40ab0125480b2740593605c3680e1a4190ca038610a00e80e0678a02a038110c4be01a5e00d2e80797005f3f0139f409cea04e72ee2bb0135d409adc04d6d025ae816d540b4740897e034bd01a5d8112e40496e024b5012598092c40495e024ae812570092b40795903cac012558312aa18954024a9012544092a00593a02c9b012174070b20c85501c2884e074070321381501c0881f9f0312f804e7e0273e82f5f817afa0bd6e026b482f58809ac205b7d02dba8168ebb42fc1897d0c4be01a5e80f2f206978034bb0625d40d2e9d917203cb881e5c0112dc0696a034b3022588092bdca15ae38ab0125480b274059360643e80e1e4190ea038710900e80e0678802a0381106da7076928112dc0696a034b3022588092bc0495a024ab0125481b29c1d94a0eca30365082703a0381909c0a80e044114dc06a6a03533022988094bc04a5a0252b0129480b47405a3605ca28164e80b26c0492d09c1680e0a42704a0382102c950221b80d0d40686604431012178090b404856024290321381309409846064210160a80b04c04e7d0273d02f9d809cea0bd7e026be8135b809ada04c5603e2a012d74096b404b5602daaf5cd50094b5d625802d1d0225f80d2f406976044b90125b8092d404966024b1012578092ba0495c024ad01e5640f2b0049560c4aa862550092a404951024a80164e80b26c0485d0242d00e164070b0048560642af54150070a21381d01c0c84e0540702204d6d03eb48135940fac208c6e04636823178118a405a6d02d328164a8130da0386904c3280e1840f8be03c5b0462b82314c116be08b5b045ab822d4c1369e09b4b04da3826d0c0b2be0595702ca781651c0b27e0593703eb781f5b80fada08c6f0463582319c118c608c5f0462e82316c098b208c57e9a2a82314c098a205a6f02d3381697c0b4ba05a5702d2a81693c0b48e0592a0443780e1ac110ce038630442f822174070b60885a01c2c80e160110ae0885604c2af48150070a603851b682780e12ea208e0384301c1581609c0d8be06c5b0362b81b14c0b4be05a5b0352b82a93c154960aa470552181a17c070b60685701c2982a13c070960a84701c2183e0bc070560f82701c1181b5bc0dad606d67036b1816dbc0b6ce05b5f02dab81a59c0d2cc06965034af8125780d2b60695a034ab82a5580d2a604952034a28164f40b2760593a02c9b8164d80d26bd01340349681a1bc070d60686701c3182a17c070b60a85701c2980e0ec0b06e0681f0340e80e06c070320681704c0a80e04c0702206d6f036b701b5b40d8de0ac6d036358131a40d8ce06c65036318131840d8be06c5b0362b81b14c0b4de05a6d02d338169940b4be05a5702d2781691c0d0de0986d01c3580e1a40d0ce0686501c3180e1840d0be0385b0342b80e14c1509e0384b0542380e10c0705605827046b70135a809acc08d62046370231880f8bc07c5d02d2e8169540b49a05a4502c95026174070b20985501c288421342108a08d6f046b582359c11ac605b6f02db3816d7c0b6ae05a3a03cb78225b80f2da0795f024af01e56c0f2b407957e68ab01e54c092a40794502c9d8164e80b26e0593603c968221bc070d60886701c3184217c070b61085701c2980e0ec0b06e0781f03c0e80e06c070320781704c0a80e04c070220897c034ba0225b00d2d00696403cb00225f00d2f00697403cb80225b00d2c9cb56f026b5f2959c09ac605b6f02db3812d7c0b6ae05a3a03cb78225b80f2d60696a03cb381a5980f2c60796203cab8625580f2aa0794502c9d8164e80b26e0593603c968421bc070d61086701c3181217c070b61085701c2980e0ec0b06e0781f03c0e80e06c070320781704c0a80e04c0702206d78046b80235b00dad006d6403eb00235f00daf006d7403eb801b5a011ac018d6f046b70635ac0dad418d67036b306358c11ac5c846f02635f1d19c098c607c5f03e2f01f1740b4de05a6702d2f8169740b4ae05a550252781691c0b255b606f01c35e3019c070c61885f04c2e80e16c070b21885704c2a80e14c070a20484f01c2584e11c070860382b02c138225b0152d009964044b00265f00d2f006974084b80261f0070e1c556f09eb5f1159c27ac605b6f02db3816d7c0b6ae0996f044b70265ac0d2d409967034b302658c112c40995f024af02656c212b40995704cab02654c092a40593b02c9d0164dc0b26c0386f01c3580e19c070c60385f01c2d80e15c070a60383b01c1b80e07c0f03c0381deeab7f6d5afb0acfd456302db7816d9c0b6be05b5702d1d0625bfa22dc0796be78b506259f9c2cc07963e60b106257c092bc0795be48ad06255f8c2ac07953024a90164ec0b2740593702c9b6d41bc070d78b06701c31db017c070b75005701c2980e0ec0b06e0781f0780e80e06c0703210817e180a80e04c0702204d6d046b481359411ac208c6d03db681ed941f4cc0fa4602cb4816584070da0386901c3280e184070b40a85607d2d0225b8092d404966044b10225680f2940794602c9d0164d81f25a0386a0543300e0840703a0381901c0a80e04409ade04d6d01eb580f5a407ace03d6501eb180f584118de08c6e0463682317c118bc04c5b01e2b81314c118a40fb6f03db683ed9c0f6ca08b5f055ab812d3c1f68e0fa6fe093683e99c1f4ca08a5f0552b81293c1f48e17a3707cb583e5a41f2c7c0161054ad82254c1f29604943db89d8164ac070de0386d01c3580e1a4070ce0386501c3180e184070be0385b01c2d00e15c150ac0385301c2780e134070960384701c2280e10c070760383701c1580e09c0703e03813 17 131071 7 127 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fe79e469e4099158c738ac689c489c088468783874185877da07369673159f5574a4c2d3f733cca2ff4256a2540211121001c921c80198c198014160cdd0033 0x139e404e7102ade804b62016d2808a7e02e9f408a7c02a9e80aa7604e9d413a747d896813a5601692805a460128f40b97e02e5f41396602e5960016402e569ff1560165280594602a4f40a93c02a4b80a92d01a4b01382d00e0a41382500e0840b81d00e0641381500e0440ae780239c1f426001e591fc15401e51004d6a0135a404c6901318804c6101ed7407b55012d35fc34501697405a5501293405a450225a80592a02617403859026154038510121340f8450135ac04d6902359c04d6301358408c6f02319c04c5f7f515c05b6f016d9c04b5f016d5c05b470229a805a3a0225bc0896e0225b4089577ec5580895502252c0794a02251c079460164ec0593a0164dc059360224b40886f00e1ac0886700e18c0485f00e16c0f85700e14c0384b31811c0383b0160dc0881f0220740381b00e064088170260540381300e0440ba7c01a9d018a640124d00692802e4900ba7c01a9d00795401e4b008a7c02a9d1f423c7dc5900795401a4b007b5406299013a5401a49013a6e7d098813a4501a5a8069660164e8059367e4de804b62016d2813a7e7e09e813a767d89c813a5501e95005a4a01691804a3d02e5f80a97a02a5d80b97204e5981896506259013955016528059467d44f5f313c04e0b40382904e0940382104e0740381904e0540381104f5bc04d6b04f59c04d6301f1bc07c6e01f1ac06c6a01f19c06c6601f18c08c6201ed5807b4e0169bc05a6701297c05a5701693c05a4d01691c05a450164a81086f00e1ac1086700e18c0485f00e16c1085700e14c0784f0261340384b00e1240784701e1140384300e1040382b01609c0fd6f0135ac0fd6701358c0cc6f03319c04c5f03315c05b6f016d9c04b5f016d5c05b470265bc0896e0265ac0696a02659c0696602658c0896200e54c0395202652c0794a02651c079460164ec0593a0164dc0593600e1bc0386b00e19c0386300e16c0385a00e15c0985600e14c0384b00e11c0383b00e0e8038370160d80381f0260780381d8715bc04d6b86959c04d638491be0d46701317e0a457016dbc05b67012d7c05b57016d1e0926a01294805a3a04e5be0716e8105ae0316a04e59e021667f858dfa1627c852dc914a04e51df11460164ec0593a0164dc059360124b5b806f00e1ad9006700e18c0485f00e16c1385700e14c0384b31411c0383b0160dc1381f0600740381b00e064138177c00540381300e04404d6a0131740ab6601697405a550125280985d00e1640985500e14404d6d0135a404d650135840ac7602b19805b7d016dd405b6d016d9404a5a0225f80497d0225f00497a01a5d8049757ac5d00497201e5b80496d01e5b00496a0125a40496802e598049657b859004962012584049600124f40493a0164d80493579c4d00492d02e1b40386903e1940386101207403819032054038110135bc04d6e0135b404c6b0131a404c6701318c04c6101315c04c55022dbc08b6d022d9c0ab65022d7c07b5d022d5c07b55012d3c04b470169bc05a6701697c05a5d01695c05a5501293c04a470168dc0886f0221b40386b02219c0a86500e18c0885f0221740385b00e164088570261540385300e1440484f00e12c0484700e10c0383b03e0dc0382b01609c06d6e02f5b404c5901314406b560169b405a650125280b85d03e15404d6f0135b804d6d0131bc04c6d01317c04c5b01316404c5301314406b6f01edb406b6701ad9406b5f7acd7406b5701ad5404b4f012d1c05a6f0169b405a6701699405a5f01695c04a4f01291c05a370125280686f0261b40386b00e1a40686701a1940386300e1840685f03e1740385b01a15c0685500e14c0484f00e12c0484700e10c0383b03e0dc0382b01609c04d6f0135ac04d6701358c07c6f01f1b807c6b01b1a807c6701b19807c6302318807b66012d7804b4e0169bc05a6701297c04a5701693c05a4d01691c05a4503e1bc0386b02a19c0386301217c0385b01215c0385301e13c0984d00e12c0384901e11c0784500e10c0384101e0d40382b01609c04c5d01316404c550131440ab6602ad580ba6d02a9940ba5d052965e825502e9440494a02e1740385903e1540385102b5b80bd6d0131540bb6d02ad940bb5d798d540aa6a02a9a40aa6602e9840aa5602a9540494a02e1740385903e1540385102f1b80ac6a02b1980bc6201316814b4e0528e40495a790134038493001140384102edb80ab6a02ad980bb62012d69e234a300d1803a3e00e8f40495a00e1a80a8660121780385200e128bf0460520f80383d0520b80382900e0880382101317c04c5b01315c04c5379cd7c0ab57012d3c04b4779497c0aa5b02a95c14a530528ede32370125280f85f00e16c0a85700e14c0484f00e12c0484700e10c0383b2f80dc1482f00e0ade102700e08c04d6f0135ac04d6701358c0cc6f02b19c04c5f01315c05b6f016d9c04b5f012d5c05b470265bc0896e0265ac0696a02659c0696602658c0896200e56c0395a02652c0794a02651c079460164ec0593a0164dc0593600e1bc0386b00e1a8038670261980386300e17c0485e00e16c0385300e1480384b00e128038470261180383b00e0dc0381f0120780381d 16 65535 6 63 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cdac7ada1159068479543c609d61aeb0074c1ba601c914e1866655332019508ca806206abea55f00af014e921e918dc3052b728c112e30704e1fb1041782000021c0002 0x235bc0fd6b03f59c08d630231bc0cc6703317c0cc57016dbc05b67016d7c05b57016d1c0396b00e5a80995f0125780995b87c56809957026558099530125480994b01e5280994701e5180593b0164e8059370164d80386f0221b80386b00e18c0386200e17c0385b00e168038570261580385300e12c0384a00e11c0984600e0ec0383a00e0dc0583600e07c0881e00e07408d6f9c95ae705699b959c08d639b558408c6f9b119e6945f96115c05b6f016d9c05b5f016d5c05b478989a805a3a94c57c0495e02256dfa15a93455e3c15602254c0495202252dcc14a8ac51e271460164ec0593a0164dc059368984b40886f00e1ad9506700e18d7405f00e16d5605700e14c0384b32011c0383b0160dc0881f0640740381b00e066200178780540381300e04404e7e0139f404d7a0135e40ad760135c40ad660135940bc6d02b19404c5d83115405b6d016d940aa7a02a9a80aa6801294805a3a0225f80b97d0225f00697a01a5d80a97502a5d00696a02a5a40696872c528139460164e8059360124b40b86d00e1a40a86500e1840385900e1440f81d00e0640f81500e0440797c02e5e01397401e5c004e7e0139f40ad7e0135f40ad6e0135a404d620135861b47d02b1d405b7d016dd40aa728149c006a6a01294805a3a0225c80b9710225c00896e04e5b41396c01a5980a96501a59008962728528139460164e8059360124b40f87d00e1e40a87500e1c40f81d00e0640f81500e0461727001e5c008a6e0229880495e02e5740b9550125480593a0164d80792d0124a80492601e4940492402e5921713c01e4b00696602e5580b9550164e8059368544b40981d00e0640981500e0441096c0265a0099640425800981c00e0400bd6d0135a6195650135840ac7602b19805b7d016dd405b6d016d940aa7a02e9aa1826801294805a3a0225f80697a01a5d80897201e5b80b96d01e5b00b96a8585a61416802e5981396504e5900796202e584079600164e8059360124b40b86d00e1a61306500e1840c81d00e0640c81500e04404a3c8445900a93c01a4b006a6a01294805a3a0225b80a95683c5540593a0164d80a92d026074038190260540381102b5f404d7902b5d404d7102b1f80ac6e02b15805b7d016dd405b6d016d9406a6a01294805a3a02a5f81397d04e5f00697a02a5e40697801a5d80a97501a5d00a9728405c60e1700225b80696a01a598089620164e8059360124b40f87d00e1e40a87500e1c40c81d00e0640c81500e04407a4402f9f80ae7a02b9d80be728315f804d7202b1d804c6e01317805b6d016d9404b5d016d540aa7a82c989f326001294805a3a04e5f80a97a02a5d9fd17204e514079440164e8059360124b41386d00e1a41386500e18413845032074038190320540381102b5bc04d6b0135a406d6701358c04d6102b1bc06c6701317c0ac57016dbc05b67012d7c05b57016d1c0aa6f0229b813a6d01a9ac06a6702a9940aa63022989f924b04e91c05a3b0168dc0495f0125780a95d01a56c0a95702a554049530125480694b02a51c0593b0164e8059370164d80a92f0224b40492b0124a80a9270124980a9250124900692302a1bc0386b01a19c0386301217c0385b02a15c0385300e12c0f84700e0ec0583703e0bc0382b03e09c0382301a07c0381b02a05c0381302317c03c5b02315c08c53022d7c04b5b022d5c09b4f012d2c09b47012d0c08a5f02295c09a4f02691c04a3f0328dc0595f01655c0594f01651c0493f0164dc059270235bc08d6e0235b408c6f0231b404c6b02319c13c6501316c04c59022dbc08b67022d7c07b5d022d5c07b55012d3c13b470169bc05a6701697c05a5d01695c05a5501293c05a470168dc0896a022568049580164a80886f00e1ac0886700e18c0885f0221740385b0221680385900e16008857022158098558201500385300e1440484f00e12c0f84700e10c0383b04e0dc0382b01609c0795801e52004d6901358413a6d01a9980aa650168e805a360125a80593a0164d80382900e08404e790139c406b7a012d8805b4a02a9f813a7d04e9f006a7602a9d406a7402a9c9f825a04e95805a4a01691804a3d02a5d80a97502a5980a96502e5900a95a8185580594a0165180a93d8144f00b92e02a4b40892c03e0b40382903e0940382102a0740381903e0540381101b5bc04d6b0135a404d6301358406c6f01b19c04c5f02b15c05b6f016d9c04b5f016d5c05b4701a59c0696601a5940695702a5580695501a52c0694a01a51c079460164ec0593a0164dc0593601a4b40686f00e1ac0686700e18c0485f00e16c0a85700e14c0384b03e11c0383b0160dc0681f01a0740381b00e064068170260540381300e04406d6f01b5b806d6d01318c04c6101b17c0ac5d01b15c06c5501314c06b6f01edb406b6701ad9406b5f01ad5c04b4f02ad1c05a6f0169b405a6701699405a5f01695c04a4f01691c05a3701a1bc0986d00e1ac0386901a19c0686500e18c0386101a17c0385b01a15c0385301213c0384b02a11c0384300e0ec0f83700e0ac058270135a40aa6a80494805a3a0225b80b96d04e595f714a04e5180593a0164d80492d04e0741381501a56007948 17 131071 7 127 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa50d441a15d4280848305120a041408280ff19fe03e077c00f609e22bc407802ea19ce1b1e06284c309705a32c2aee4d2096112c020943c142550012 0xf5b008c5c00f140038680261915a04402b9e003d6c88d1b00a960026170038500135ac04d6a0135a408c6f0231b804c6b0131a404c6302318804c6102317c08c5e02317408b6f02ad9e4c35f01ed764935701ed5404b4f91cd36453478fcd1405a6f01699c05a5f01697405a5701695404a4f01693405a4701691405a3702a5a80592a0221bc0386b02a19c038638f817c0985d00e16c038598f415c0985500e14c0385101213d7704d00e12c0f8475641140384300e0ecd403700e0ac058278ec59008c7c8c85b22f16401252006e788e0db006a608dc5b23606c00e18008e700131823426001e5a0089608c45722e15402358004b508c91a004c6001f1523136401ed5004b500235c004c6c8bd16004c5001edb22e35400e560038180260523a6790239c404d6e8e55aa3556601358808c7e8cd19808c5e016d7405b55016d1408a7a0168ea3016e0225aa2d1660225880894901e5200593a0164d80892d8b0174038593301540385132c1140881d00e0662101500e04407c5401ed5007c7c01edf008b6e01ed5807b550168f405a350164a8078450260f4038390260d4038310235be2a56b8a559c08d6301f17c04c5e01f16e2845a01f15c07c5601f14c04c5201edb807b5601ed3805a6f01699c05a5f01695c05a4f01693405a4701691405a350164a80886f00e1ac1086700e18c1085f00e16c1085700e14c0784f0261340384b00e1240784701e1140384300e1040783500e0ac0582701b5bc06d6b01b5a406d6701b58c08d6101b1bc06c6702b17c0ac57016dbc05b67016d7c05b57016d1c06a5f01a96c06a5701a94c06a4b01a91c05a3b0168e805a370168d80895f02256c0895a02255c0a95602254c0894b02251c0593b0164dc0686f00e1ac0686700e18c0a85f00e16c0a85700e14c0384b03e11c0383b0160dc0682f00e0ac0682700e08c0881f00e06c0881700e04c0fa6c88c9900897c00e5d00492c00e4a00392400e48007a5400e4a008d700125b00396800e5900396088c560049500261b0038605601500395801e5200985c00e140ca04404f9e408e71022de805b4a00e9e804a6e8949a95c26601298a2425a33095805a4a0169180f96e0225aa221660225880895a8845580594a0165180893d00e4b80392d00e4b00887e00e1c80386a55c1980385a3241580384a0161180882e00e0b40881e00e0740881c00e0640381200e044038100225b80396a00e598039620265580995501e528079460164e80593600e1740385500e1280984600e0740381900e05403811 15 32767 6 63 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd0bec2f02fc00ea1b849aadea80a41a8c19e15d2a7209b846e019c76118cee300cc003000a4729006ce1b004c813004c013004c01300013 0x8d6c012d7006a6001e59006d6601316405a5d01695405a4d0169140985d00e1640985500e144d90358dc5b00495c0125125b13400e0600c8140265b008968042590089600125724015401e5100981c00e04008e7e01b9ea686799999e006e760239ca656710239c004d790135c40ac760131b804c5e016db405b65016d7405b5502a9ea6226297c98005a3a9785ba5d16d9705b00796a0225a40796801e59a3516501e5925a1620225840896001257a5615d012571fd15a91455a4f1558fc550049528cc514079440164e80593602a4b65906d00e1a4da06500e184d804503207403819032054038110239c2572600225a0089607f05523114401a49006e780239c25526001e590079440239f804e720139c404e7001b5d804d6e0135b404c6d95919404c5d95115404b6d016d9404b5d016d5408a7a0168e80496a0225a4089680125980496201258404960012558089557ec5500894a8c05180593a0164d80892d0121b40f8650121740385903e154038510220740381903e05403811012570079440125b0089580125400a92c0239c2502600225a0089600125722e14402a4b00496c00e5a00396400e5800381802605004e7a0139e404e780235f804d790235c804d710235c008d6e0235b65246d8d51965145d93d15405b6d016d9405b5d016d5408a7a0168e80496e0125b40496c0125780895a02256408958012548089510225400894a8b45180593a0164d80892d02a4b24e06d00e1a55c06500e1857a05d56c1540881d00e0662201500e04408c5801ed924235402b9e22f46c01ed724b26c02a5824a06c00e18004d690231b804c6292117804c5d012d1805a5d01695404a4d0169140a96a0164a80484d03e1140ae780239c007d680131e004c7001ed7004b4c91858008d6e9115a408d6290d58404c690231640ab66012d7a4234e01697405a5501693405a4502a5aa411520164aa4005d358154d5035 14 16383 6 63 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0ec94b193c3938187ef7b7278ca6ee8632f55b654c35052456c4387392a3882302223b21b611ac2170f0bed0a460a40084806c6068106410487048004800012 0x4d6f0135b804d6d0131bc04c6701317c04c57012dbc04b67012d7c04b57016d1c04a6a0129680496f0125b40496b0125a8049670125980696501256c0495a01a52c069470164ec0593701a4b40486f00e1ac0486700e18c0485f00e16c0485700e14c0384b03e11c0383b0160dc0681f00e06c0681700e04c04d6f0135b804d6d0131bc04c6701317c04c5a01315c04c56012dbc04b67012d7c04b5a012d5c04b56016d1c04a6a0129680496b0125a8049670125980496301255c0495602a5540694b02a51c0593b0164dc0892d0121bc0386b01219c0386301217c0385b012168048570121580385300e12c0f84700e0ec0583701a07c0381b02a05c0381301b5f00797801e5d006d6c0239f806e7a02b9e406e7801b9d808e729f19c40be700135e404d7101b1d804c6e01317805b6d016d9405b5d016d540aa7202a96a7b16e02a5b40b96c01e5a80696901a5a00796602a5940796402a5880696101a5800495e02a5680a9560125480593a0164d80a92d03e1b40386903e1940386103e1140a81d00e0640c81500e04404d6301358804d610131ac06c6a0131a406c6701b19804c6301318406c5f01b17806c5d02adbc06b6702ad7c07b5d02ad5c07b55012d3c0ab470169bc05a6701697c05a5d01695c05a5501293c05a470168dc0a86f00e1ac0686700e18c0a85f0261740385b00e1640a8570261540385300e1440484f00e12c0a84700e10c0383b03e0dc0382b01609c06c6601ad9807b5601ed5405a3d0168d40983d00e0e40983500e0c40ad6f01b5ac06d6702b58c07c5f01317807c5b9e116807c5701f15807c5301314806b6601ad3805a6f01699c05a5f01695c05a4f01693405a470169140b86f00e1ac0686700e18c0a85f00e16c0f85700e14c0784f0261340384b00e1240784701e1140384300e1040382b01609c0ad6f01b5ac06d6702b58c0bc6f01b19c0ac5f03315c05b6f016d9c05b5f016d5c05b4700e58c0396202657c0495e02656c0f95a02655c0995602654c0495202652c0794a02651c079460164ec0593a0164dc0593600e1ac0386a00e19c0686600e18c0385f00e16c0385700e14c0384b00e11c0383b00e0dc0381f01a0780381d02b5bc06d6b9f95a406d6702b58e7d56102f1bc06c6702b17e7a457016dbc05b67016d7c05b57016d1e262628249680a95f0125780695b80c5680a9579e4558069530125480694b73c5280b9479dc5180593b0164e8059370164da2612d02e1bc0386b01a19c0386302a17c0385b03e15c0385300e12cdf04700e0ec0583701a07c1c01d00e06c0381902e05e7601500e04c038119549400795401e51006d6e01358804d6101316808b6d01ad9407b4d01ed1405a4d0169140696a0164a80886d01a1940984d00e1240984500e10406e7e0139f404e750139c804e710139c006d760135d404d6e0135b408c7d01b1d404c5d9d115405b7d016dd404b5d016d5406a7a01a9e005a3a0125a804966012588049560225567315402252a2a1460164e80593601a4b40887d00e1e40687500e1c40485d00e1640f85500e1440881d00e0640f81500e04405a3a0125880894a8ec5180692d022074138150135bc04d6e0135b404c6f01319c04c5f01315c04b6f012d9c04b5f012d5c05b470168e80496b0125a8049670125980496301255c049569c45540894b8e851c0593b0164dc0692d0121bc0386b01219c0386301217c0385b01215c0385300e12c1384700e0ec0583702207c0381b04e05c0381301e5f0079440139f804e7d0139f006d7e0235f406d6e0135a406d620135866f47d01b1d405b7d016dd406a6a0168e80697e0225f41397c0125780895a0125480894a8a45180593a0164d80692d03e1f40387901a1d4038710220740381903e054038110135bc04d6e0135b404c6f01319c04c5f01316804c5701315804b6f012d9c04b5f012d6804b57012d5805b4701296805a3a0125bc0496d0125ac0496a01259c049660225940495b0125680894b02251c0593b0164dc0892d0121bc0386b01219c0386301217c0385b012168048570121580385300e12c1384700e0ec0583702207c0381b02205c0381302b5f404d7901b5d404d7101b5a408d6101b1f806c6e02b15805b7d016dd405b6d016d9406a6a0168e80697e0225f41897c0125780895a02a558049520164e80593601a4b40f87d00e1e40687500e1c40881d00e0640c81500e0440495c02a4b004d6901358404c6a01316804b5601297405a5501693405a4502a5a80592a02613403849026114038410139e404e710235f804d7a01b5d804d7201319804c56012db405b65012d7405b5502a9e805a3a0125b80496d0125b00496a01259a5116591c590049620125780495d0125700495a0225640895801255a6b1559a855004952012544049500164e80593602a4b40485d00e1640f85500e1440c81d00e0640c81500e04408d7c9909c00797801e5d24416401e51004d6e01a94805a3a02a5a80a96601a55a6715501a4b406d7c98c9c00797801e5d24316401e5100692401e4926467898d9c007a6801e9924125401e910079240135a404d6195c975f425a91895a502558d09166116d01a5a8069669805940593a0164d80792d01a4a80692601e49406924 16 65535 6 63 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0aca336992898048daa8d418d0183287f107b106df56a4e5fab55694aab470e4292376d35c6340729e9284626c61c2b1b041a0418861880188016490bab002e 0x379f80ae7a02b9d80de72a7d5f80fd7a03f5d814d7200f5b803d6d00f5b00ec6e0531b41bc6c046db40eb65052d7417b55052d3417b4503e9d80ea6e03e9b004a5e01293805969016584059590165440387a03a1d80e86e00e1b40e85e00e1740985c00e1640385200e144038500121380384200e0e80e836b215bec656e0535aec556ab1159ec356605358ec1562b011bc04c6baf919c04c63adcdbeb4367052d7eb335dac0d5e87355012d3eaf34daa4d1ea5345a8499804a5e0129380596b01658c0595b016564059530165440594b01250c0593b6e81bc0386b69419c0386305217ea005d00e16c03859a7815c5e05500e14c0385101213c0384b57411c0384300e0ecf403701607c038130139f804e7d0375e804d790375d804d7103759a9b5650231f806c7a01b1d808c720231b807c6d01f1b00ac6a05f1a40ac6802b19807c6501f19008c6203718408c6001317a8c45aa2515804c520165a405961016524059410321b40386903219403861a18134038491581140384101f1f006c7801b1d017c700379f804e7d0139d404e72a6d5d804d750135b804d6d0231f806c7a01b1d808c720131b804c6a01319804c6201317804c5d01317004c5a05f16417c5801315807c5501f15004c5201314404c500165e40597101656404951016524059410121740385903215403851a14134038491501140384105f9f007b7c0139f804e7d0375f80dd7d0375b804d6903758804d61a651f807c7d01f1f006c7a05f1e406c7801b1d807c7501b1d29847205f1c417c700231b806c6a01b19808c6201317a8b45aa2115804c520165e405971016524059410321f4038790321d403871a101340384914811403841022db806b6a01ad9808b62012d7804b5a012d5804b52012d380da4e0164e405931a0c0f4038391400d4038310231b806c6a01b19808c6201317804c5a01315804c5202e5341d94902e5141d941a081340384913c114038410139f404e7a0379d804e750375f804d7d0135b804d6d0231f806c7a01b1d808c720131b804c6a01319804c6201317804c5d01317004c5a05f16417c5801315807c5501f15004c5201314404c50012d5807b5401295a962540165e40597101256805959a5456004956012544059490165040485d0121680385900e160048560321541785400e1468104d00e1244e04500e10404d6d0235a404d6502358407c6e01f1b408c5e023148059690165840986d00e1a40986500e18407d6f0235b807d6d0231bc08c6b02319c08c6301f17c07c5d01f16c04c5901f15e9345501f14c04c5101ed5807a560165ac0596301656c0595901654c0595101652c059430221bc0386b02219c0386301e17c0785d00e16c0385901e15c0985500e14c0385104213c0384b04211c0384301607c0381301b5bc06d6b01b59c06d6301ad9c06b6601ad9406b5f012d7806b5b01ad6806b5702ad5806b53012d480596b01658c0595b01654c0593b0164e4059330164c40686f00e1ac0686700e18c0a85f00e16c0a85700e14c0683f01a0f40383b00e0e4068370260d40383300e0c40581f00e04c06d6f01b5b806d6d01b1bc0ac6d01b1ac04c6901b19c06c6501b18c04c6101b17c06c5b01b15c06c5301adb806a6e0165ac0596901658c0596101656c0595301652c0594301a1bc0986d00e1ac0386901a19c0686500e18c0386101a17c0385b01a15c0385302a13c0384b02a11c0384301607c0381301f5b804d6a01359807d620231b808c6202317808c5d01656405951026174038590261540385102317c08c5b02315c08c5301e97c03a5b02295c08a5302693c09a4b02691c09a4301616c0585301612c058430160ac058230235bc08d6b02359c08d6301edbc07b6e01edb408b5f012d7808b5b022d6808b57a3cd5808b53012d480596b01658c0595b01654c0593b0164e4059330164c40886f00e1ac0886700e18c1785f00e16c1785700e14c0883f0220f40383b0220e80383900e0e0088370220d809835a380d00383300e0c40581f00e04c08b7c01add007b6c01ada006b64022d8004d6001edf006b7801add008b70022db006b64a315bc04d6ba2d59c04d6305edbc08b6e05edac06b6a05ed9c06b6605ed8c08b6201ed5c07b5601ed540596b01658c0595b01254c0593b0164e4059330164c41786f00e1ac1786700e18c0485f00e16c1785700e14c1783f0260f40383b00e0e4178370260d40383300e0c40581f00e04c06d780235c007d6c01b5a006d6402358007d7c01b5e006d740235c006d6802358007d6f01f5b807d6b01b5a807d6701b59807d6302358a8946f0131ae8846701318c07c5f01f17817c5d01ed7807a5e0165ac0596301656c0595901654c0595101652c049430421bc0386b04219c0386301e17c0985d00e16c0385901e15c0785500e14c0385101213c0384b04211c0384301607c038130231b009c6802b19008c6001317009c5804315004c500431f006c7801b1d009c700261f00387001317009c5804315004c5001ed5283254a08560038580261528656fa155ae84567a0558c09c6f0231b809c6b01b1a809c6701b19809c6302318809c5f01317809c5b02716809c5704315809c530131480596b01658c0595b01654c0594b016524059430165040386f00e1ac0386700e18c0385f00e16c0385700e14c0384701e1180384500e07c0581e00e04c03812a715be9a56ba5d59e9456301f1be9246e05f1ae9146a01f19e9046605f18e8d46201f17c04c5e05f16e8a45a01f15e8745605f14c04c520165ac0596301656c0595301652c0594901650c0594105e1bc0386b05e19c0386305e17c0385b05e15c0385304213e8004d00e12c0384901e11c3304500e10c0384101607c03813 16 65535 6 63 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9a9f803f800f30af300f202ea8fd6a8d484ce8cbaa8a629a385a184921f81227f837e827d037c81780962ab610361005f044da3490946063f8d1cc604310008 0x139f804e7d0235f80dd7d0235f008d6e01b5a80ad6901b5a008d6205358414d6002b1f804c7d02b1b804c6901318804c61046df40ab75052d7688355012d36ac34502a9fabf27c01a99804a5e012938059790165c4059590165440e87d00e1e40a87500e1c40f85d00e1640f85500e14407d7c0371f2ba27c01b5b40dc6e0371b6bc26e0165a4059610261b4038690261940386101f5f2ba27c0231b808c6201f17804c5901f14804c510131400db5e012d640db52012d44059490165040c84d03211408d7e01b5e806d760235c807d6e0375b407d6c0375a814d690535a00dd66af5596bb56401f5880dd6101f5800dc6d0131a6b94650131840ab7602ad980aa76a909d00da66ae099004a5e01293805969016584059590165440d86d00e1a40e86500e1840c85d00e1640c85500e14406d640471900aa6401297008d6e0471580ac5501a9980aa56012938059590165440985d00e1640985500e1440ad7ead95f6b557c01b5e80ad7901b5e006d7602b5d406d7402b5c814d710535c008d6e01b5a806d660235880ac7d0131e40ac750131c40ab7e02adb80ab46046d1006a6602a99004a5e012938059790165c4059590165440e87d00e1e40a87500e1c40c85d00e1640c85500e14414d6f0135ac14d6701358c07c6f0231b807c6b01b1a807c6701b19807c6301f18807b5601ed180596b01658c0595b01254c0594b01652405943016504059390421bc0386b04219c0386301217c0385b04215c0385301e13c0784d00e12c0384901e11c0984500e10c0384101607c0381302b5e008d7001b59007b64aac97007d7c01b5a00dd6001edf00de7e02b9e80ae760379cab257e0535eab15760535c811c6e0531b417c6c046db811b5e01ed72a32760469baaa26c01297804a4e0165a4059610165640595103a1b40386903a194038610521740385905e154038510535bc0ad6b02b59c14d630131bc04c6b01319c04c6301317c14c5e01317404b4602a99804a5e0165ac0596301656c0595301252c0494303e1bc0386b02a19c0386305217c0385b05215c0385301213c0384b01211c0384301607c0381301f59007b64aac97007b6402a99014c6001edf2a727c01b15006d6a01b59aab46e05318811a4e016524059410321340c8450379f80ae7a02b9d80de72ab95f80ad7a02b5d814d72ab51f804c7aab11d804c7202add804b6e046d7807b5c012d3804b4c02a9d811a6eaa89b004a5e01293804a4c0165a405961016564059510165240494103a1b40386903a1940386103217403859032154038510121340384905e114038410460d407d6401ed900aa6401f5f014c6001edf2a727c01f5bc11d6b01f59c11d63aa11bc14c6ba9919c14c63046d9804b5e046d3aa226604697804a4e0165ac0596301656c0595301652c0594305e1bc0386b05e19c0386304217c0385b01e15c0385305213c0384b05e11c038430460d40581f00e04c0ad6e0375b408c6e02318814c590371440ab6e02ad8806a5601b5e00dd7001b5a00dd600131c017b5c02b1b80ac6902b18811c61012da404b6102ad6414b5101a9580aa5401293811a3e03e0940ac6f0231b804c6b0131a406c6702b18c0ac6201318404c6002b17c08c5e01b16c0ac5901b15c0ac5302314814c5102adbc0ab6e012dac04b6901ad9c04b6302ad8804b6102ad7c04b5b01ad5c04b5302a9bc06a6702a97ea425d01a95c0aa5505293ea32470128fc0aa3d02a8dea22350165ac0596301656c0595301652c059430164ec049330164ac0a86f00e1ac0686700e18c0a85f00e16c0685700e14c0f84f00e12c0f84700e10c0483f00e0ec0a83700e0cc0382b03e09c0581f00e04c09d6f0235b809d6b01b5a809d6701b59809d630235880fc6f0131ac0fc6701318c03c5b00f1640cb6f032d9c09b5f01ed7409b5701ed5404b4f032d1c0596b01658c0595b016564059530165440594b01250c0593b00e1bc0386b00e19c0386300e15c0985600e1540384b00e128038470261180384300e0ec0383700e07c0581e00e04c0381202b5e008d7000f5b003d6801b59003d6000e1a009864 16 65535 7 127 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x91a9458d611eafcb17d053bfa5cec4dee26a54b1dd57662adb650f7a57c126948a6440d19dbacd36a5c752e2016824a14c4dcb20f80d6c4584c206f0d2c031e003560006 0x8d6e00f5a803d6600f58809c5602715407b5d01ed54059590165440385d00e1640385500e1440384d00e1140383a0260d803d6b00f5a808c6f03f1ac0fc6702318c09c5fb7917409c5b01316409c5702715409c5301314408b6f032d9c09b5f01ed7409b5701ed540cb4f032d1c0596b01658c0595b016564059530165440594b01650c0593b00e1bc0886e00e1ac0386300e1880385f0221780385d00e13c0384b00e128038470261180384300e0ec0383a00e0dc0983600e07c0581e00e04c038120231bf0346bc0919c08c6302317ec645dc0516c04c59c0115efa45502314c04c51022dbef936dbe0d9ef6365022d7e9235dbc0d5eec355ba4d3ee3347b5499ad52560165ac0596301656c0595901654c0595101652c059430164ec0886f00e1ada906700e18c0885f1901740385b00e166df057b741540385300e1457d04f00e12d5f04700e10c0383b3fc0dc0581f00e04c04d6f0135b804c6b01b1a806c6701b19804c6301b15c06c5601b1540ab6f01ad9c0ab5f01ed740ab5701ed5404b4f02ad1c0596b01658c0595b016564059530165440594b016524049430165040593b02a1bc0386b01a19c0386302a17c0985d00e16c0385902a15c0985500e14c0385101213c0384b02a11c0384300e0ec0f83701607c0381301b5b407c6e01f1b406b560165a4059610261b4038690261940386102b1bc06c6b01b19c0ac6301f17c07c5d01f16c04c5901f15eda45501f14c04c5101ad9806b560165ac0596301656c0595901654c0595101652c059430164e40d86f00e1ac0686700e18c0785f01e1740385b00e164078570261540385300e1440a84f00e12c0f84700e10c0581f00e04c0dd6f0375b80dd6d02b1bc06c6b01b19c0ac6301f17c0ac5b03715c07c5301ad5808a6ea909180596b01658c0595b01654c0594b01650c0d86f00e1ac0686700e18c0785f00e16c0d85700e14c0a84f00e12c0f84700e10c0581f00e04c06c6f01b1ac06c6701b18c06c5f01b16c06c5701b14c06b6e01ad780ab4601a9b806a5e02a9180596b01658c0595b01654c0594b01650c0686f00e1ac0686700e18c0685f00e16c0685700e14c0a84f00e12c0a84700e10c0581f00e04c0ad7e01f5f407d7c01b5e80ad7901b5e006d7601f5d406d7402b5c811d710375c008d6e01b5a806d660235880ac7d0131e40ac750131c406b6602ad9004b5e012d380aa7e02a9b80aa46a88910059790165c4059590165440c87d00e1e40a87500e1c40e85d00e1640e85500e1440f83501adbc06b6b01ad9c06b6301ad7c06b5b01ad5c06b53022d3c08b4d022d2c08b4702ad1408b4301a9bc06a6701a97c08a5d01a95c06a5502293c08a4702a8fc0aa370165ac0596301656c0595301652c059430164ec059330164ac0686f00e1ac0686700e18c0685f00e16c0685700e14c0884f00e12c0884700e10c0a83f00e0ec0a83700e0cc0382b03e09c0581f00e04c03d6b00f5a409c6f0271b409c6b0131a409c6703f19409c630131840ac5f01b16c06c5702b14c09b6f01edb409b6701ed940cb5f01ad5c0ab4f032d1c0596b0165a4059630165840595b01654c0594b01650c0593b00e19c0686600e1940385b00e1680385701a1580385300e13c0384b00e11c0384300e0ec0383700e07c0581e00e04c0381202b1bedb46d01b1ac04c6901b19ec346502b18c04c6102b17c06c5b01b15c0ac53036dbed936d01ad9e90365036d7ed835d01ad5ed735502ad3ed6347b549bad525ea849180596b0165a4059630165840595b01654c0594b01650c0593b0361bed406d00e1ac0386901a19c6206500e18c0386103617c0385b01a15c0385302a13c0384b03e11c0384300e0ecfe03701607c038130135bc04d6e0135b404c6b0131a404c6701318c04c6101315c04c55022dbc08b67022d7c07b5d022d5c07b55012d3c04b470165ac0596301656c0595901654c0595101252c049430164ec0886f00e1ac0886700e18c0885f0221740385b00e164088570261540385300e1440484f00e12c0484700e10c0383b03e0dc0581f00e04c04d6f0135b804d6d0131bc04c6d01317c04c5b01316404c5301314406b6f01edb406b6701ad9406b5f01ad5c04b4f012d1c04a460165ac0596901658c0596101656c0595301252c049430164ec0686f0261b40386b00e1a40686701a1940386300e1840685f00e16c0685700e14c0484f00e12c0484700e10c0383b03e0dc0581f00e04c04d6d0131b40ab56012918059690165840986d00e1a40986500e18404d6d0135a404d6501358408c7e0131e806c760131c807c6e0131b407c6c0131a804c690131a00dc66013196d046401318804c610131800ab7602ad9804a5601291805969016584059490125040d86d00e1a40e86500e1840484d00e1240c84500e10407d6f02b5ac07d6704758c04c6f0131ac04c6701318c04c5f04717804c5d02ad9804b5e0129180596b01658c0595b01654c0494b01250c0f86f00e1ac0a86700e18c1085f00e16c0785700e14c0484f00e12c0484700e10c1183501607c0381301f5bc07d6e01f5ac06d6a01f59c06d6601f58c08d620131bc04c6b01319c04c6301ed9804b5e012d380596b01658c0595b016564059530165440494b01250c0593903e1bc0386b02a19c0386301e17c0985d00e16c0385901e15c0785500e14c0385101213c0384b01211c0384301e0d40581f00e04c04d6f0135ac04d6701358c09c6f0231b809c6b01b1a809c6701b19809c6302318803c5b00f1680cb6f02ad9c04b5f012d5c09b4f01ed3409b4701ed140596b01658c0495b01254c0594b016524059430165040593b00e1bc0386b00e1a8038670261980386300e17c0485e00e16c0385300e1480384f0121380384d00e0ec0383a00e0dc0983600e07c0581e00e04c038120135bc04d6b01359c04d630131bed246e0131ac04c6a01319ed146601318c04c62b3cdbc0ab67012d7c04b5d012d5ece355012d3c04b4d012d1ecd34501295804a460165ac0596301256c0495301252c0594901250c049410164ec0f86f00e1ac0a86700e18c0485f00e16c0485700e14c0484f0121340384b00e12404847b301140384300e1040383b3f00dc0581f00e04c14c590231480dc5102314007b6d01ed96ca26e02a95804a4e0379f80de7d02b5e814d790535e00ad760235c80dd710235c00ad6602b59406d6403719814c65b251900db6d046d9414b5dac8d5414b4daa0d140aa7602a9980aa6401297804a4e0165a405961016564059510361b40386903a1940386105217403859a7c154038510135b404c5201edb407b65022958059690165840986d00e1a40986500e18408d6f0235b808d6d0131ac08c6701318c08c5702315ac7455022dbc08b67022d7c07b5d022d5c07b55012d3eae34702299808a560165ac0596301656c0595901654c0595101652c049430164ec0886f00e1ac0886700e18c0885f0221740385b00e164088570261540385300e1440484f00e12c0f84700e10c0383b3e80dc0581f00e04c06d6f02b5b406d6701b59404d6301b19c06c6601b19404c5f01317806b6f01ad9c04b5f02ad5c06b4f01ad3406b4701ed140596b0165a4059630165840595b01254c0594b016524059430165040593b01a1bc0386b01a19c0386301217c0385b02a15c0385301a13c0684d00e12c0384901a11c0984500e10c0384100e0ec0f83701607c0381302b9f80ae7d02b5f80dd7d0235f00ad6e01b5a80ad6901b5a00ad6205358414d6002b1f80ac7d0371f011b7d02add414b5dac4d540ab4da98d140aa7eafc9f006a6601297804a4e0165e4059710165640595103a1f40387902a1d40387103e1740385903e1540385101b5bc06d6e01b5b406c6f01b1b80ac6d01b17c04c5b01314c06b6f01edb406b6701ad9406b5f01ad5c04b4f02ad1c06a6e0165ac0596901658c0596101656c0595301652c049430164ec0686f0261b40386b00e1a40686701a1940386300e1840685f00e16c0685700e14c0484f00e12c0a84700e10c0383b03e0dc0581f00e04c08c5f01316c08c57022d7c03b5b022d5c08b53012d3c09b4b026d1c04b4302297c08a5701293c0ca470268fc09a3701616c0585301612c048430160ec058330160ac08d6f0235b404d6b02359c14d650231bc08c6e0231b404c5f01317808b6f022d9c04b5f052d5c08b4f01ed3408b4701ed1408a6602291804a440165ac0596901658c0596101656c0495301652c0594901650c059410164ec0886f00e1ac0886700e18c0485f00e16c0f85700e14c0884f0221340384b0221280384900e1200884702211809845b081100384300e1040383b3e00dc0581f00e04c04e7e0139f406d7a02b5e40ad7801b5d808d720375c408d7001b5980ad6501b59004c7a0131e40ac760131c40ac660131940db6d02ad9414b5da24d5404b4dab4d140aa7602a9980aa6401297804a4e0165a405961016564059510361b40386902a1940386103e1740385903e1540385100e124038410135b406c5a02b16414c510128f6a7235 17 131071 6 63 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xde01b717681ec04c06160827144d828a451012200430485830711d2f37ca6e84db09615ab8252148090fc11d4939067200c480deb188c31005240029 0xbc91f007b6c02a9f2fe07c00e1c003e7c00e1e00987400f9f2e147c0261b0038600135bc04d6d0231bc08c6e0231b408c5f02317804c5b01314c08c52bfcdbc07b6dbf4d9c07b65022d7c0ab57012d3ee634702a9580596b0165a4059630165840595b01654c0594b01250c0593bbf01bc0986d00e1ac03869bec19c0986500e18c0386102217c0385b02a15c0385301213c0384b03e11c0384300e0ed0603701607c038130231bc08c6b02319c08c6301f17c08c5b02315c07c53022d9808b5602299808a560165ac0596301656c0595301652c059430221bc0386b02219c0386301e17c0385b02215c0385305e13c0384b05e11c0384301607c0381301b5f808d7d05f5f00ac7d0131e406c750131c408c6d01b1a406c6502318408c5d0131640ac5501314406b7e01adb808b6c02ad1806a6601a99006a560165e4059710165a4059610165640595103a1f40387901a1d4038710221b40386901a19403861022174038590321540385102314006a540475bc11d6e05f5b40ac6f01b1ac06c6702b18c08c5f02b16ef745702314c08b6e046d1806a560165ac0596301656c0595301652c0594303e1bc0386b01a19c0386302217c0385b05e15c0385302a13c0384b03e11c0384301607c038130235f004d6cbd11a2f2464bd15f004d7001f1d007b4402317004e7cbc91b004c6001edf2f547d0131e411c750131c408c5dbcd166f145502314408b7e022db808b6c022d7807b5c046d1808a66022958059790165c4059590165440593903a1f40387903a1d4038710221740385905e154038510460d408d6e01f15807c5501656405951026174038590261540385101e0d407c7401ed1007e7c01edf007c6fbbd1b407c6b0131a407c6701f19407c6301318408c5fbb916eed45702314c07b6e01ed7807b460165ac0596901658c0596101656c0595301652c059430164e40786f0261b40386b00e1a40786701e1940386300e1840885f00e16c1085700e14c1084f00e12c1084700e10c0783501607c038130135f00aa540135b404c6d012d180aa560165a4059610261b403869026194038610135b404d6901359404d610231f804c7a01b1d804c720231b804c6d0231b004c6a0131a404c68bad19804c65ba919004c6201318404c60012d5804b4602a9d80aa660165a405961016524049410321b403869032194038610121340384903a1140384101f19006a4c01b19804c5e0165240594102613403849026114038410460d407d7c01edf2e525c0471b406c6a01b19811c6501f17406c5a01b15807c5501b152ab35db94d5411a56016564059510321740c8550235f806d7a01b5d808d720235b807d6d01f5b2e856a0475a6e756804759807d6501f59008d6204758408d60ab91b404c69b9919404c6102add811b74046d9807b64012d7804b4e02a9d80aa6604697ae425c0165a405961016564059510321b4038690321940386103a1740385903a154038510460d404d6c00f5a003d6400f5800fc68b8519004d7c00f5e003d7400f5c2e145c0131400987c00e1c003e7a00f5b803d6d00f5b2e246d0131a40ec6501318408c5d03f166e045502314408b7d05edd411b6d03ad9408b5d05ed5408a7602295805969016584059590165440887e00e1c80886e00e1b40885e00e1740885c00e1640385200e1440385000e1280e84600e0e80e83601607803812 15 32767 6 63 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc28b830af645ec0bb89587eac15580aa054f169c0d380a50945168a050c2a181430286050429c133412621c22969ea9cdd2061b242448258c0320001 0x9909c313258c6c5f0069740225600886c02a19004c5498c9c30d2580225f00a97401a56003858c741531b5780235c006d6401ed9007e7ec799e807e76c719c807c760131b804c5e016db405b65016d7405b559889c807a6a01e9a20b25ac685f80a97a02a5da5a1720164e80593601e4b41086d00e1a40786500e1840784503207403819032054038117d09800a964c5c9c00b97c9849c007a60c505e00897001a59310164c509f006a74c4c4f00892c01e9c2602600225f006968c3c5831016cc300500896cc3059008a7cc3c9d00496c0125530e144c344f00692c00e0630b0140424f00392c00e0a00982400e4b00981c00e0431856f0135af1656701358c05b6f016d9c04b5f016d5e5f2627cc96b1516f0225bb1216b01a5ab1116701a59b0a1630225880593b0164e8059370164d80792d6f41bc0386b6b019c0386301217c0385b04e15c0385300e0ec05837c2407c0981d00e06c03819c2005c0981500e04c038110275bc08d6e0275ac06d6a02759c06d6602758c08d6203f1bc04c6b03f19c04c6300f16c03c5903a9bc0ea6702697c09a5d02695c0ea5501293c0ea4703e5ae5916302656c1095902654c0995104e52c049430164ac0386f0261b80386b00e19c0386300e1880385701e1580385500e12c0384a00e11c0984600e10c0382b00e0a8038270260980381f0260780381300e04807d6fced5bb3956bcd95a807d67cc559b2d563cad58b2946f0131af2446701318f23366012d7804b4eb8c9bed626704697f1f25d01e95e8725501293ece24daa491ea52459e85ae5816301e56dc9159c6454f0715182852c049430164adbc06f00e1adab06700e18c1085fc181740385b00e1640785742c1540385300e1440484f00e12d6004700e10d0803500e0ac1c82707807c038130131b406c5e01314807b6d01ed9406a560165a4059610261b4038690261940386101b5f804d7d0135d404d720135b404d6501358406c760131d408c660131970446401317804c5d022df406b75022db6ee365012d3411b4501a9d806a660165e4059710165a405961016524049410221b40386903e194038610121340384903a114038410139f804e7d01b5f808d7d0535f006c7e0231f406c6e0131a406c6201318408c5d01316404c51046df406b75022db406b65022d76ed35501a99806a560165e4059710165640595103a1f40387901a1d4038710221b4068650221740385903e154038510235f804d720235b804d6d0235b004d6501358804d6101358006c7602319804c65b1d19004c5e01317408b7d02add408b6dbccd9404b4d046d1408a7602299805969016584059490125040886d00e1a40f86500e1840484d00e1240e84500e10404e7d0135f804d7d0135f008c7e0231f408c6e02318808c5e02317408c5c01316408c5201314408c50046df411b75022db6f7365022d76f135502299808a5602a950059790165c4059590165440e87d00e1e40e87500e1c40885d00e166e005500e14407b74 15 32767 6 63 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2d95acd6cb174db0a582cd8aa5f1b288e8818c0675f320eb1d6f8c30ae58304be865b08a7cb9263077383ac197ab8ba06580a2a8314420775617c80b4105a002b04002b 0x4d6f0135ac04d6701358c09c6f0231b809c6b01b1a809c6701b19809c6302318803c5b00f16804b5603a9bc0aa6701297c04a5702693c0ea4d02691c09a4502a5ac0f96301256c0495302652c0994902650c0f9410164ac0386f00e1ac0386a00e19c0986600e18c0385f0121780385b00e14c0385200e13c0484e00e1340382b00e09c0381f00e04c04d6f0135ac04d6701358c04c6fd111b804c6b0131a804c67d0519804c6301318804b56012d1ae926f02a99c04a5f01297404a57abc95404a4f01293404a47d009140a96b9a458c0495b01254c0494bcfc524049430125040592b03e1bc0386b02a19c0386301217c0385b01215c0385301213c0484d00e12c0384901211f3e04500e10c0384100e0ac1c82704e07c038130135b404c5201ed580da6d0369940b96902e5840986d00e1a40986500e18407d6f0235b807d6d0131ac08c6701318c07c5701f15b3c45501ed9807b560229bc08a6701e97c07a5d01e95c0da5501293c0da470225ac0896301e56c0b95901e54c0795102e52c049430164ac0886f00e1ac0886700e18c0785f01e1740385b00e164078570261540385300e1440484f00e12c0f84700e10c0382b03609c0b81f00e04f132600225800495c0625500794401f9f807e7d01f9f006e7601f9d406e7402b9c80ad7d02b5d407c7601f1d407c6e02b1b408c6c01317806b7601edd004b6e012d7804b4e012d3011a6d01e9940aa5d0469540aa4d0469140a9799a05c407969c785873a14902a5040f86d00e1a40786500e1840a84d00e1240c84500e1040783501b19804c5e02b1680ac5601314806a6601a938059490165040984d00e1240984500e10406a6a0168e80696a0125780a95a02a558049520164e80593601a4b40981d00e0640981500e04406d6f02b5b406d6701b59404d6301b19c06c6601b19404c5f01317806a6f01a99c04a5f02a95c06a4f01a93406a47ce09140696b01a5a4069639985840a95b01254c0694bcdc5240694301a5040592b01a1bc0386b01a19c0386301217c0385b02a15c0385301a13c0684d00e12c0384901a11c0984500e10c0384100e0ac0f82703e07c0381301b17c06c5701b14c0ab5f02ad5c04b5301ad3c04b4b012d0c1195b04654c0694b01a50c0a93b0124cc0f85f00e16c0f85700e14c0684f00e12c0684700e10c0483f00e0ec0a83700e0cc0f81f00e04c06a6a01a9880aa5a01294805a3a01a5a80a95a0164e80593601a4b40f82d00e0840981d00e0640981500e04406c5f01316c04c5301a97c06a5701293c0aa4701a56c0695701a54c0a94b02a51c049430464ac1192701a17c0385b01a15c0385301213c0384b02a11c0384300e0ac0f82703e07c0381b03e05c0381301b17c03c5b01b15c06c53026d7c03b5b026d5c04b5301ad3c04b4b012d0c0995f02655c0694f01a51c0493f02a4dc0985b02614c0684b01a10c0a83b0120cc0581b01b5bc06d6e01b5b406c6f01b1b80ac6d01b17c04c5b01314c06b6e01a9bc06a6e0469b73526c01a99c06a6501a98806a5f01a95c04a4f02a91c0696e01a5ac0696901a58c06962cd05873316001a56c0695302a52c049430164ac0686f01a1b80986dcc81b00386b00e1a40686701a1940386301a1880386100e1800685f00e16c0685700e14c0484f00e12c0a84700e10c0382b03e09c0f81f00e04f0d26001a58007e7c01f9d00ab6c00ed3007a7401e8d007d6e02b5a807d66026d7403b5901ed540cb5101e99804a5e01293807a36046574079550465341194501e1671d05101f9f807e7d01f9f00ae7a01f9d807e7501f9d32a57dca15d407c7e01f1f407c6e02b1b406c6c01317807b7601edd004b6e012d7807b46012d1011a6d01e99411a5d04695411a4d0469167c1799945c407969c70587301499685041086d00e1a40786500e1840c84d0421280384900e1232f0460321172e04400e1040783502317c04c5b02315c07b5f00ed6c08b57022d4c04b4f026d2c09b47012d0c0895f02255c0494f03651c0993f0264dc0885b02214c0b84b01210c0983b0260cc0581b0235bc08d6d0135ac08d67c9d59407c6f01f1b807c6d01317c04c5e022d9808b46012d1008a6f02299c04a5f03695c08a4f02293408a470369140896b02e5a4089630225840b95b01254c0894b02e524089430225040592b0221bc0386b02219c0386301217c0385b03e15c0385302213c0884d00e12c0884a00e1240384802211c088460261172c04400e10c0384100e0ac0d82702e07c0381301f9d006c6c01edd004e7e0139f406d7a02b5e40ad7801b5d808d72ca95c408d7001b59807d6501b59004c7a0131e40ac760131c40ac660131940ab7602ad9807b64012d7804b4eab89b40aa65c8897689255012936ad24502a5a5fd16172c56718151830524049410321b40386902a1940386103e1740385903e154038510121340f84503e0d407e7c01b1b007b7c0235b804d6d02b1b808c6d01317804b4602a5a40b9610221280884601f5f017d7801f5d00dd70c84972a724401b9e00be700135c3172600625b00796801e5900b9600139f804e7d0235f807d7d01f5f008d6e01b5a80ad6901b5a008d62ca15872756002b1f804c7d02b1b804c6901318804c610131800ab7e01edf006b66012d7804b4ec989f40aa75c8097688255012936ac24502a5e725171728567161510321f40387902a1d40387103e1740385903e1540385103e0d407c6f01f1b804c6b0131a406c6701f18c07c6201318404c6001f17c07c5e01b16c07c5901b15c07c5302314807c5101edbc07b6e012dac04b6901ad9c04b6301ed8804b6102ad7c04b5b01ad5c04b5301e9bc06a6702a97c11a5d01a95c0aa5501e93c07a470128fc0aa3d02a8dc11a3501a5ac0796301a56c0a95301e52c0794302a4ec049330164ac0786f03e1b40386b01a19c0786500e18c0a85f00e16c0685700e14c0784f00e12c0784700e10c0483f00e0ec0a83700e0cc0382b03e09c0f81f00e04c0ad64aac9b00dd7cc849f011d6f0235b811d6b01b5a811d6701b59811d6302358b2246f0131af2046701318ee426e01e95aaa2460165ac0596301656c0595901654c0595101652c049430164a41786f00e1ac1786700e18c1185f0261740385b00e164118570261540385300e1440484f00e12c1784700e10c1c82501607c03813 17 131071 7 127 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd28dd202d182d141cdcecd03cc04c030b56bab299df590b5847177356caa64a063846380618861025b575a4459054e6b41f2347628af254d215015700aea002b 0x4d6d0235a404d6502358407c6daf099aba2460165a4059610261b403869026194038610371f2bc26c8549c00b9548549e21725a0168e80896e0125a8049660225880795a0164e8059368544b40981d00e0640981500e04403e7c00e1e00987400f9f010c7c0261b0038600135bc04d6d01f1bc07c6e01f1b408c5f02317804c5b01314c08c5202ad5b5f26fd789b75d267aec99408a5f02a95c04a4fae491f5c16b8505a75b163d685840a95b02254e1914b01250c0592bd641bc0986d00e1ac03869d6019c0986500e18c0386102217c0385b02a15c0385301213c0384b03e11c0384300e0ac1c82708407c038130231bc0dc6b03719c08c6303717c0dc5d03716c04c5903715ebb45503714c04c510229b807a5eae09180596b01658c0595b016564059530165440594b01650c059290221bc0386b03619c0386303617c0985d00e16c0385903615c0985500e14c0385105e13c0384b05e11c038430720940581f00e04c08d6f02f5ac0bd6702358c05b6f016d9c05b5f016d5c08a628609680b95f0125780b95b8505680b95702e5580b9530125480593b0164e8059370164d80792d0221bc0386b02e19c0386360817c0385b58c15c0385300e0ec0583702e07c0981d00e06c0381902e05c0981500e04c0381100f5ac03d6a0231bc0fc6b03f19c08c6302717c10c5d02716c04c5902715c09c5502714c04c510229bc0da6702697c0ea5d02695c09a5503a93c0ea4702e5ac0896302656c0995902654c1095184c52c0f9430164ac0386f0221b80386b00e18c0386200e17c0785e00e1740384f00e12c0384a00e11c0984600e10c0382b00e0a8038270260980381f0260780381300e04808c6fd911af6246702318c07c5fced1776145b01316760457d5d15407c5301314751366d44d5808a6fbe49b40da67b6099407a5fa489740da57d58956cf24fadc91c0b96b02258c0b95bd54564079537305461214b7b450c0592b0221bc0386b6c019c0386301e17d3105d00e16c0385904215f5405500e14c0385160413c0384b58811c0384300e0ac1c82708007c038130135bc04d6e0131ac06c6a01b19c06c6601318c06c5701b15806c5502a9bc06a6702a97eb525d02a95c0aa5501293c0aa4701a5ac0a96302a56c0a95902a54e0e15102a52c049430164ac0a86f00e1ac0686700e18c0a85f0261740385b00e1640a8570261540385300e1440484f00e12c0384902a11c0384300e1040382b03e09c0f81f00e04c06b6f01adac06b6701ad8c06b5f01ad6c06b5701ad4c07b4f01ed3407b4b01ed1c0ab4501ed0c06a6f01a99c06a5f02297406a5701a95407a4f01e91c0aa3f02a8dc0696b01a58c0695b01a54c0794b01e50c0a93b02a4cc0592b01a1bc0386b01a19c0386301a17c0385b01a15c0385301e13c0384b01e11c0384302a0fc0383b02a0dc0383300e0ac0d82702e07c038130471beb546d02b1ac04c6904719c11c6502b18c04c6102b17c06c5b01b15c0ac5301a99806a5602a9380596b0165a4059630165840595b01654c0594b01650c1186f0261b40386b00e1a4118670261940386300e1840d85f00e16c0685700e14c0a84f00e12c0f84700e10c0382901607c0381302b5f406d7901b5d40ad7101b1f806c6e01f15805b7d016dd405b6d016d9406a7a01a9e006a6a02a94805a3a0125780a95a02a558049520164e80593601a4b40f87d00e1e40687500e1c403821032074038190320540381102a9b20f26402a4f00492c01b9e006a6002a9400496c83c5600a950d341b00386000f1700a85001b5a80ad6983d1780ac5d01697405a5501693405a4501a5a80a95201a540049420164ab4b05e0261740985c00e1640985503e1480385100e1400a84d03e1140f93c00e4b00382802609003a3000e4b0038300260700381002b5bc06d6b01b59c0ad63016dbc05b67016d7c05b5701a9a80aa520168e80a95f01257b4e15b83856b4c157d285580a9530125480593b0164e8059370164d80692d02e1bc0386b01a19c0386302a17c0385b03e15c0385300e0ec0583700e0874901f0260740381b00e067480170260540381300e04403d6b00f5a409c6f0271b409c6b0131a409c6703f19409c630131840ac5f01b16c06c5702b14c0fb460269bc09a6d02699c0ea6503a97c06a5702a93c0ea470265ac0f96902658c0996101a56c0f95303e52c0a9430164ac0386701a1980386500e16c0385a00e15c0685600e14c0384f0261380384b00e11c0384300e1080382b00e09c0381f00e04c0ac6fd491b406c6b0131a406c67cc51940ac630131840ac5f01b16c06c5702b14f5136ed44d7b233460469bf5026d01a99e90265be097ef625d01a95ed725502a93eb424701a5adcf169d3c58f4716101a56e6c15383452c0a9430164ac0f86fd181b40386b00e1a40686749c1940386300e1840f85f00e16c0685700e14c0a84f00e12c0f84700e10c0382b07209c1f01f00e04c04d6f0135b804d6d0131ac04c6901319c04c6301318404c5701315408a6f02299c08a5f02297408a5702a95404a4f01291c0896b02258c0895b02a564089530225440494b01250c0592b0221bc0386b02219c0386302217c0885d00e16c0385902215c0985500e14c0385101213c0384b01211c0384300e0ac0d82702e07c038130135b404c6d0131a404c6501318406a6601a958059690165840986d00e1a40986500e18404d6901358406a6a0168e80496a0125780495a012558049520164e80593601a4b40981d00e0640981500e04404d6f0135b804d6d0131bc04c6d01317c04c5b01316404c5301314404b4601a9bf4326d01a99c06a6501a97c06a5701293c04a4701a5ac0696901a58f4216101a56c0695301252c049430164ac0686f0261b40386b00e1a40686701a1940386300e1840685f00e16c0685700e14c0484f00e12c0484700e10c0382b03e09c0f81f00e04c04d6f0135ac04d6701358c11c6f0231b80ac6b01b1a80ac6701b19811c630231880aa6601297804a4e0165ac0596301256c0495301652c0594901650c0594103e1bc0386b02a19c0386301217c0385b01215c0385304613c0984d00e12c0384904611c0984500e10c0384100e0a40581f00e04c04d6f0135ac04d6701358c05b6f016d9c04b5f012d5c0aa6a01294805a3a04e5bc0896e02a5ac0696a02a59c0696604e58c089620164ec0593a0164dc059360124b40f86f00e1ac0a86700e18c0485f00e16c0485700e14c0383b0160dc0382104e07c0981d00e06c0381904e05c0981500e04c03811 16 65535 6 63 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x84c06110483a15f53374521b23e68685843b594f96089518d5400c4b29d1235448010a1042800fd1a3a69ccf3531848b2a722f387b21153344e8c0ee98358c0908c12a3002900001 0x794803e4f00392c00e0a00982400e8c00392c00e0c00981c00e0400ad6f0135ac04d6901358c04d6102f1bc06c6701317f25457016dbc05b67012d7c05b57016d1c06a6a81496805a3a0125ac0496a02e56c0895adfc52c0794adf851c079460164ec0593a0164dc0593601a4b40b86f00e1ac0686700e18c0485f00e16c0f85700e14c0384b50011c0383b0160dc03821df407c0981d00e06c03819df005c0981500e04c038110135bc04d6d00f5ac03d6900f59c03d6500f58c03d610271bc08c6d00f1ac03c6900f19c03c6500f18c03c6102b17c04c5b00f15c04c53026dbc07b6d026d9c07b65032d7c06b57012d3c0cb470269bc09a6d02699c0ea6503a97c06a5701293c0ea470328dc0996b03e5a4099630265840695b03e54c0f94b01250c0c93b0164ac0386701a1980386500e17c0385b00e1680385701a1580385300e13c0384b00e128038470261180384300e0ec0383700e0ac0382a00e09c0982600e07c0981e00e04c038120135bc04d6e0135b40ac6fe491bb7646d02b17f9245e01316c04c5901314f774520131478f36fe34db406b67cc4d976235f01ad5c04b4fc90d1f8a26fe109b406a67b0c9970225f01a95c04a4faf891e9723701a5ae03169e0458f7b16101a56e6e15386852c049437604ec0592b03e1bf7a06d00e1ac0386901a19d6506500e18c0386103e17c0385b01a15c0385301213c0384b03e11c0384300e0ed3f03700e0ac6902708807c0381301317c04c5b01315c04c5302ad7c0ab5701ad3c06b4702a97c0aa5701a93c06a470368dc0a95b02a54c0694b01a50c0b93b0164ac0a85f00e16c0a85700e14c0684f00e12c0684700e10c0383b03e0dc0382b03609c0b81f00e04c04d6f0135b804d6d0131bc06c6e0131b77846c01317c06c5e01317406b6f01ad9c06b5f022d7406b5701ad5404b4f012d2804b47012d1806a6f01a99c06a5f01a95c04a4f01292804a470129180da3701a5ac0696301a56c0695301252c0494a0125180494302e4ec0592b01a1bc0386b01a19c0386301a17c0385b01a15c0385301213c0384b012128048470121180384300e0ec0f83700e0ac0d82702e07c038130135bc04d6e0135b404c6b0131a804c6901319c06c6601318c04c6101315c06c5601315408b6f01ad9c08b5f01ed7408b5701ed5404b4f012d1c08a6f01a99c08a5f02297408a5702a95404a4f01291c0da3701a5ac0896302256c0a95902254c0895101252c0494302e4ec0592b0221bc0386b01a19c0386302217c0885d00e16c0385902215c0985500e14c0385101213c0384b01211c0384300e0ec0f83700e0ac0d82702e07c038130225b80495e0164e80593601e4b40981d00e0640981500e04404d6f0135ac04d6701f1bc07c6e01317c04c5e01edb807b66012d7804b56012d3808a6f02a99c04a5f01295c07a4f04693407a4701e91407a3502a5ac0896301256c0495301e52c0794901e50f7514101e4e40592b0221bc0386b02a19c0386301217c0385b01215c0385301e13c0984d00e12c0384901e11c0784500e10c0384100e0e40783500e0ac1082704207c0381301e9280896e0225880495e0125480593a0164d80792d042074038190420540381101317c04c5b01315c04c5301ed7c07b57022d4c04b4f012d1c04b4302297c0aa5701293c04a470468fc07a3702a56c0895301252c0494301e4ef731330164ac0885f00e16c0a85700e14c0484f00e12c0484700e10c1083f00e0ec0783700e0cc0382b07209c1381f00e04c04d6f0135ac04d670231bc08c6e01317c04c5e022dbc0ab67012d7c04b57036d3c07b4d036d1c07b450229b80aa6601297804a5601293a962360165ac0596301256c0495301652c0594901650c059410164ec059290221bc0386b02a19c0386301217c0385b01215c0385303613c0984d00e12c0384903611c0984500e10c0384100e0ed3a03700e0a46802501607c038130231b806c6a01b19808c6201317804c5a01315804c520369380da3e0765241d941dc0134038494dc114038410231b806c6a01b19808c6201317804c5a01315804c5200ed3803b4ddb89353724504e5241394100e1a80a866012178038520361380384d0360f80383900e0c80383100e0a93602601317c04c5b01315c04c53022d7c0ab57022d4c04b4f012d1c04b4302297c0aa5701293c04a470368ff6f23702a56c0895301252c049430764ec0d93375c4ac0885f00e16c0a85700e14c0484f00e12c0484700e10c0d83f00e0ef6d03700e0cc0382b4d409c1381f00e04c04d6f0135ac04d670231bc0ac6701317c04c57016dbc05b67012d7c04b57016d1c0aa6a02298804a5a012949d624a0168e808963022588049530125480b94b01e5280b94701e5180593b0164e8059370164d80492d0221bc0386b02a19c0386301217c0385b01215c0385300e12c1384700e0ec0583704e0b40382102e07c0981d00e06c0381902e05c0981500e04c0381102e9141da3a02e8d80896e01a5a8069660225880495e012568049560125480b9450764e81d93604e0740381904e0540381101317c04c5b01315c04c53022d7c0ab57012d3c04b4702297c0aa5701293c04a47a548dc0895f02a56c0895301253c0494b01250f6a13b02e4dc1d92b02e49c0885f00e16c0a85700e14c0484f00e12c0484700e10c0383b4d00dc0382b19c09c1381f00e06c0b81700e04c04d6f0135ac04d6700f58c08c6f0231b803c6b00f1a803c6700f19803c6300f18804c5f01317803c5b00f16803c5700f15803c5300f14808b6f02ad9c04b5f012d5c09b4f01ed3409b4701ed1408a6f02a99c04a5f01295c09a4f03a93409a470269140ca3702a5ac0896301256c0495302652c0994902650c0f9410324ec0592b00e1bc0886e00e1ac0386a00e19c0986600e18c0386200e17c0485e00e16c0385a00e15c0485600e14c0385200e13c0484e00e1340383b00e0e8038370260d80382b00e0a8038270260980381f0260780381300e04804c5f01316c04c5701314c08b5f00ed6c09b57022d4c04b4f00ed2c04b47012d0c08a5f02a95c04a4f01291c0ca3f0268dc0895f02a55c0494f01251c0e93f0264dc1792702a16c0885301212c048430260ec0f8337540ac0581b0135bc04d6d0135ac04d6a01359f7756601359404c6fdd91b804c6d01317c04c5e01317408b6f02ad9c04b5f012d5c04b4f012d3404b4a012d1c04b46dd0d17723440229bc0aa6701297c04a5701293c04a4d01292804a4701291b71245db09129423702a5ae7d16902258e6d16101256c0495301252c0494adac5276914801251804943012505d413b0164ac0886f00e1ac0a86700e18c0485f00e16c0485700e14c0484f0121340384b0121280384900e1200484701211b68045d9c1100384300e1040383b4cc0dc0382b19809c1381f00e04c04c6d01b17804c5201ad580da6d0369940b96902e5840986d00e1a40986500e18406d7e0135f404d750135c804d6d01359404d6101b1d804c7502319804c65d9519004c5e01317406b7601ad9808a7d01a9d408a6d03699404a4d036914069790225c40b9690225840b9490125040887d01a1d40886d00e1a40f86500e1840484d00e1240c84500e10406d6e01b58804c5e01ad980da4d0369140b94902e5040984d00e1240984500e10404e7e0139f406d7e0235f76357c01b1f808c7d01b1b804c6901b18804c6102318008c5d01316404c5101ad9806b560369f406a750229b406a650229740da5501a5e40b97102e564089510321f40387901a1d4038710221740385903e154038510235f804d7201f5b804d6d01f5b004d6501358804d6101358006c7601f19804c65cf119004c5e01317407b7601ed9808a7d02a9d407a6d03699404a4d0369140b96901e5840b9490125040786d00e1a40f86500e1840484d00e1240c84500e10404e7d0135f804d7d0135f007c7e01f1f408c6e02318807c5e01f17407c5c01316407c5201314407c5001ed9807b5602ad500da7d0369d408a6d03699407a5d0369540b97902e5c40b95901e5440c87d00e1e40c87500e1c40785d00e1641085500e146bc274 18 262143 7 127 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbce556afa84633c0c9a47c56fa2016f8307057b22c14b8c85c037571b804d9065d1f2c44904bc80043f81180f8c0005e042e8116420ac0c275e128209008048802000002 0x4d6f0135b803d6b00f5a803d6700f59803d6300f58803c6f0131ac0ac6701318c03c5f00f17403c5b00f16409c5701b15403c5300f14408b6f02ad9c09b5f01ed7409b5701ed5404b4f02ad1c08a6f02a99c09a5f03a97409a5702695404a4f02a91c0ca3702a5ac0896302656c0995902654f9f15102a52c049430324ec0592b00e1bc0886e00e1ac0386700e18c0386200e17c0885e00e1740384f00e12c0384a00e11c0984600e10c0383b00e0e8038370260d80382b00e0a8038270260980381f0260780381300e04804d6f0135b804d6d0131af9c46a0131a40ac67e4919804c630131840ac57e4915b99455022dbc0ab67022d7f3b35d02ad5fa2355012d3f293470229bc0aa6702297ec625d02a95fa125501293ec0247a708dc0a96b02258c0a95be80564089537e85461c14b01250ddd13b0164ac0886f00e1ac0a86700e18c0885f5a81740385b00e1640a857e781540385300e1440484f00e12c0f84700e10c0383b5340dc0382b1ac09c2301f00e04c04d6f0135b804d6d01319c06c6601319404c5702315804c55de115006b6f01ad9c08b5f022d5c04b4f012d1c06a6f01a99c08a5f02295c04a4f01291c0da3701a5ac0696302256c0895301252c0494302e4ec0592b01a1bc0386b01a19c0386302217c0385b02215c0385301213c0384b01211c0384300e0ec0f83700e0ac0d82702e07c038130131b407b6d01ed9406a6601a95804a460165a4059610261b4038690261940386101358406a6a01296805a3a0125680794a01e5180593a0164d80692d00e0840981d00e0640981500e04404d6f0135b804d6d0131bc06c6e0131b404c5f01b17804c5b01316404c5301314804c5101adbc07b6d01ad9c06b6501ad7c06b57012d3c04b4701a9bf9b26d01a99c06a6501a97c06a5701293c04a47a6c8dc0696b01a5a406963e685840695b01a54c0494b01250ddc13b0164ac0686f0261b40386b00e1a40686701a1940386300e1840685f00e16c0685700e14c0484f00e12c0484700e10c0383b03e0dc0382b03e09c0f81f00e04e55262012968069660125780593a0164d80792d02607403819026054038110135bc04d6701358c06c6701b19804c5f01317806b66012d7804b4e0469bc06a6701297c04a5701e93c11a4d01e91c07a4501a5ae7416301256c0495301e52c0794901e50f981410164ac0f86f00e1ac0686700e18c0485f00e16c0485700e14c0784f0261340384b00e1240784701e1140384300e1040783500e0ac1082704207c038130135bc04d6701358c06c6701b19804c5f0131780db6f01ad9c04b5f012d5c14b4f01ed3414b4701ed1406a6601297804a4e0165ac0596301256c0495301652c0594901650c059410164ec0d86f00e1ac0686700e18c0485f00e16c0485700e14c1484f0261340384b00e124148470261140384300e1040383b5240dc0581f00e04c04d6f01359c04d6302f1bc06c6701317c04c57016dbc05b67012d7c04b57016d1c06a6a01294805a3a01a5ac0696a01254c0495204e52c0794a04e51c079460164ec0593a0164dc059360124b40b86f00e1ac0686700e18c0485f00e16c0485700e14c0384b04e11c0383b0160dc1381f0260740381b00e064138170260540381300e04404d6f00f5ac04d6701358c03c6f00f1b803c6b00f1a806c6701b19803c6300f18804c5f01317803c5b00f16803c5700f15803c5300f1480cb6f01ad9c04b5f012d5c09b4f01ed3409b4701ed140ea6f01a99c04a5f01295c09a4f03a93409a470269140ca3701a5ac0f96301256c0495302652c0994902650c0f9410324ec0592b00e1bc0386b00e1a80386701a1980386300e17c0485e00e16c0385700e14c0385200e13c0484e00e1340383b00e0e8038370260d80382b00e09c0381f00e04c04d6fe715b804d6d01359c04d6501358c04d6201319f9946601319404c5f01317804c5dd90dbc06b67012d7c04b57012d3c04b4d012d1f97345c0c9bc06a6701297c04a5701293c04a4d01291f96245a688dc0696b9f85a6721639c05840495b01254c0494be5452404943012505db13b0164ac0f86f00e1ac0686700e18c0485f00e16c0485700e14c0484f0121340384b00e12404847e501140384300e1040383b5200dc0382b1a809c1381f00e04c04d6f0135b804d6d0131bc04c5f01317804c5d01adbc06b6701ad7c06b57022d3c08b4701a9bc06a6701a97c06a5702293c08a470368dc0696b01a58c0695b01a54c0894b02250c0b93b0164ac0686f00e1ac0686700e18c0685f00e16c0685700e14c0884f00e12c0884700e10c0383b03e0dc0382b03609c0b81f00e04f8927ce009c00696402e55004d7e0135f404d6d01b1f80ac7d0231b406c5e01316406c5201314406b7601add006b6601ad580ab46e309f406a75a649b79126501a5e783171e405a5d916103e1f40387901a1d40387103e1b40386903e1940386101a5980b9560164e80593601e4b40981d00e0640981500e04404d6f0135b407c6f01f1b40ac5f01316c04c5301ad9806b5601ed1807a6f01e9b407a6704699411a5f01a95c04a4f04691c0796be385a40796301e5840695b9bc54e1b14b01250c0592b01e1bc0786d00e1ac0386901e19c0986500e18c0386103e17c0385b01a15c0385301213c0384b03e11c0384300e0ac1082704207c0381301edd38926401edb004d7e0135f404d6d01b1f80ac7d0231b406c5e01316406c520131478c37d01add69936de2cd9406a7601a9d006a6601a9580aa460165e4059710165a40596103e1f40387901a1d40387103e1b40386903e1940386101edd38926401edb003e7c03e990038780261d003e7c0261b0038600135bc04d6d0371bc08c6d02b17c04c5b01314f8836f01edb78736701ed940db5f01ad5c04b4fc98d1c06a6601a95abf2460165ac0596901658c0596101656c0595301652c049430164ef8606f0261b40386b00e1a7850670261940386300e1840d85f00e16c0685700e14c0484f00e12c0f84700e10c0383b5080dc0581f00e04f8027801e51007b7c0139f804e7d0139f006d7e02b5f406d6e0135a406d620135878347d01b1d405b7d016dd406a7a01a9e006a6a02a96805a3a0125a80895a76452b821460164e80593601a4b40f87d00e1e40687500e1c40382103e0740381903e0540381101e9538013c 17 131071 7 127 11 2047 22 4194303
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x28cd74bd16f14c4014 0x2a9a804a520168e80896e02a5580593a0164d80792d00e0840981d00e0640981500e04404d6f0135b804c6b02b19c04c6301f15c06c5501edb807b5e01ed1808a6f02a99c07a5f04697407a5701e95404a4f02a91c0a96b02258c0795b01e56407953e8c5440a94b01250c0592b0221bc0386b02a19c0386301e17c0985d00e16c0385901e15c0785500e14c0385101213c0384b02a11c0384300e0ac0f82703e07c038130135bc04d6e0131ac0ac6701318c0ac5701b15408b6f02ad9c0ab5f01ed740ab5701ed5404b4f02ad1c08a6e0229780aa460165ac0596301656c0595901654c0595101652c049430164ec0886f00e1ac0a86700e18c0a85f0261740385b00e1640a8570261540385300e1440484f00e12c0a84700e10c0383b03e0dc0581f00e04c04d6b0135a40ad6701358c04d610231bc0ac6701317c0ac57016dbc05b67012d7c05b57016d1c08a6202a968049630125880a95b01a5680a94b01e5280a94701e5180593b0164e8059370164d80892d0221bc0386b02a19c0386301217c0385b02a15c0385300e12c0f84700e0ec0583702a07c0981d00e06c0381902a05c0981500e04c0381102a9a804a520168e80896e00e5a80396600e5880395e00e5680a95600e5480794a01e5180593a0164d80992d00e1280984600e0b40381d 14 16383 6 63 11 2047 22 4194303
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_29 (Nat.sub p 928)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xe8ca8f3cd579e4abcf159e7ca8f3c154018bfca56ee6936f34587948cdcc141e51a2f2891794293ca0450062def517b904cbc8169de9b7f1c5a77a6dbc5b7de2db2ef49bf894c9c2b6fe15b3f0a1bf850cfbd26de0a3ef0451b7a2c7c013cdf0a5ef851f7c03fbe017de8b0ef41b4018afbc46cd9eb36cf1bb75283b3b45dcc99eced136748bb804ddb51bedc9376d06fb3a44d9ca4ed44ef67291b3845d9c2200314f658c9aa46bd8ebe6a919f548b7aa457d6137eb09b7584cfac16bd60b1eb0587580dfac067d522aea8957542b3aa055005afe8d1b7466bda326dd18b1e9056f4d0d9a4157d2c2f69055b4803fa4017d18b0e8c1b4016af9f46ed0936e845873e8cd9f245cf8a4e7c1140169f9e455c1ab767452706ad79ba45cdca4e0d5ab324d999161cc8b06641b306acd97149cb82365c11306ac796044c1ab16555c7068df92d61c96b064a9f7252e383467c19b36411bf214f990467c192ee359eb1d0a98d672c6ebc6345fb062a78456fc5d3861159f082df89a7cc4c9e6105af082cf8816cc2d3a6165130b27986164c2c0a61058f0803f84017c18a8e0c1740168f82464b7635dbb19edd8b76ec57bedb7dfc1f2fb6cf7d86fbec33dbb156dd6db6eb67bde2bdbad96f18fb7a57cbc62cde51b2f18ab6eb57bb636ddb16eed8af6eb55baa335d5192dd69f7256ab92b45c9196e56ab7225cb75a3dc11b6e18b970455b742bdbd176dd0aa00a5fb5236db5156d46db6a35db51aada8d1ed44bd6a06d0052bd991bacc8cd68464b31b7d98d56cc68b6604500527d949bac98c94f56fb1e2ad3d5ba9ead54f567a7ab35841129eac54f46fafd3e53d19eb8acb5e26eae2b25749f2b88cb5c264a79b7d6b5f6b5af94f367a79aed635fab1aed4f357a79a6d555faaa8fd55476aae375549b29e68f5346fa9d3e54d19e9e68b5125da8923d448d69e4cd4f05da7ebf53c15c0148f4056fa6ebb5015ae988fd4c472a02b3d2a952952b140563a4e2ad011ba808d540466a39ab51c0d2808c545d6fa2eb3d0116a888df44467a022b5035be81ad740d67a092a50456281ac74004d0051bced5a676ac33de719ecb74ed15e762ad3c45a9d8a34ec054012b739c559ccaa43d5ae712ab0f5699be3ec3d59e1eac30f4679a8aacd45521e8bf2ce7999caacb39e259ce331e7898f384b298a602db30165965304b25ba592db2c96c96c9a4b258a590db0f45795d304a9196554c12a455878afc9d1b64e8bb2826093a2ac9c1b61e2af1eb5f929364941b23d6af2445e8f5a6c8c5823d68f20569902b0c80d3a402a52005d8f5a2c7a17e3d0af0f1568ecb24599e62cad51b36c8d8b646c1b22cacd1a2608b2334631a2316c91616e8ba2c45cd522c2cd1605d878a3c515ae28acf1445a878a343c4b6214d510a5a88cac44259a212ad0f01787cad43c054012a6f856f86e3ebe159e13acb09a6885c9e4265a61525b0996884c32be11be112c90717183caac1c5c1f08cf05d7e82d313e115df04d5040547c0b740a55a05278f816b7c0b53e059a014a4ff9647fcab3e058dfb8aefe3457ecab3e0589f36f4f9a7a7dcb23e69c9f327afa2627cc9e3e052df028cf8015004a5bdc591df8deef96e7adaebbe599df28cf4255785afbccd55e14bef204d7851bbc4d29e104eef93477c0a80250dc3adeee57670eb5bb25f9d92e4e1d67755aa3aa961d50a8e1d6374a2aba4151c32dce813470cb5386599cd2ace196272ab7b9559dc32b4e3c6f71e33b86559c4adee256770c0a8024edc04dae01616d62ab6ad55bd2a2dab476d52ab6a91db52b2da94b6dab2b6c559b52760085f62a36b14db5b1af8c535f6bca4b595c1ad2f8d6151629a3b149b58a4bed357d69abe34d1f18a48ec5163681303405b1a1268d01606622bb3056d982aecdb4566c2f33055998296cc147628b0b2d1f58a2a6c8d7c6463eb24555912e0c514b632beb1b5c18d8f8c61566289db14178010aeb646e61936b0c5856c8ccc216160a323045a56c6deb63455fa332fd1916c4deb62455d62aaea595788bcbc3455d4b22ea555752a8b61635c9342e45a1718deb61495b6bb2dd1916d2fcb613b00427a9f5b96948aa7d6a598b0acc5814facca7d6258cb4a9edbd4f6baa7b4753d37a9e9754f48eab96555caaab4179572a8ac05455c0b29e58d54476aa23754c9a29e545512fca793b53c3300211c6dadea4c5952d1aa93161494aa36d6b50238a8a8d545272a047050e3c2809f5412b8a01711b6b3a691653d2609e2354d22c268955366949c1404d9a326c119344a89a1581b6b1a651546d8dc981391b635a5a8d52d27236c6a4a2362509b1282c2941601b63324ad992527236c6348dab0db1891ccfc8e672472b9238df91c6e48e1391b62da1d5b9196aa8756245ebe21cdbd156c8873634391fa1c8dd0e46a8713b4389ca1c4cc6d8b4861511b62b214d706d8a636b5641e38201595008d48235640234202da1016c88045a1b5378da99cfd8b036a5f3ee341eb9f8f98b07ae723d6351ec8d0f58b436a5738ab79e2d60f14a87156b3b9b81dc9f0e2ace753583a92a1d4560e2ac674236389ad1cd154e24dc71d6e38eb11c49586d49a7015e1b4b59bc510c9ad46da6036cb6193598d92d864c66356301ab150d56a864966324af192574cf8ac67b5a33dab192570cd6b864955324a2994110c902c3696331cae18c5c86d2b65f15e2f8ae17e934c12805fa452fc1317c4d06d2a657d7a2beb915f5a8af4e457a6a2de3c15e5f8b32c85995c2cc9a15e5c8af2d4584582bcb30da50c89ade54a702a4be1544d0a92e044d672912b148914a52885202622531144988894b450270224b793a9f09d2784496b26d3011259c992d84a27425cb2128590942884a13c224b19244f0892b64812d224ad11c960892ae4546622a2f114178892ac369411de3690c0a4776943ba46205ab104910810ac3b8611dc298fb5f07d0e03b84b1e0a90f0528780943c0461dc188da1986ead4372461c82a0e41306e0c6381291bc120dc1446d0ac00837096b784b5ac25ace33a5419cac04b58c658aa12b6e095b504ad98614ac12b62095ad04ad5858ade2c56b162b38b2d50592b02c563095a50695bc558b01a56b14e3806959c4f8b027a5413cac06958c4badc2625412eb1069168358be1ac5b0d62b88891044290221440d62986a57c352b61a9570f4ae07a5503d2681a9530d4a786a52c38ad01c5600d4a386c4d0352861a140095a3064928250cc184660942f04d5bc26ad61647009ab3851160282a81405809ab184d1a82508c0082700ab780559c21aca0146f00a3380515c022dc0116a008b3034558022c40115a05eb402cdbc022ac0856f04cbe02159c118dc08156008a50045180d08c0106602e3300417803ade0447000eb38071a8036ac0186600c2b0041180103e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 932 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 932 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 932 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 932 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 932 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_29
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.and, [5, 3]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005593216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 4005593216)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 4005593216) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_88049

theorem PEqualNP.Outside.L_meta_88049 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005593216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005593216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88049.table2_from_lowerBin (4007717024 * 2 ^ 32 + 4005593216) 12 PEqualNP.Outside.L_meta_88049.root_lb PEqualNP.Outside.L_meta_88049.wg 17 rfl PEqualNP.Outside.L_meta_88049.wfits PEqualNP.Outside.L_meta_88049.weval
