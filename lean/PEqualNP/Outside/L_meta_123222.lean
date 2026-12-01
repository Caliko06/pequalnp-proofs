import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123222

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

def m_0 : Nat := 0x22002200220022
def s_0 : List Nat := [0x2000200020002, 0x2200000022, 0x220022]
def g_0 : Nat := 0x200020022
def ep_0 : Nat := 0x2002000000002000000200000000000000000000000020002000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22002200220022 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22002200220022 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa000a000a000a
def s_1 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_1 : Nat := 0x20002000a
def ep_1 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa00aa00aa00aa
def s_2 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_2 : Nat := 0x2000200aa
def ep_2 : Nat := 0x200a800000002000000a80000000000000000000000020002000000000002000200000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa00aa00aa00aa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0x55aa55aa55aa55aa
def s_3 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_3 : Nat := 0x15001502150215aa
def ep_3 : Nat := 0x200a800000002000000a80000000000000000040004020402040010001002100210000000000000000000
theorem epk_3 : ep_3 = edgePack 0x55aa55aa55aa55aa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_1
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_3_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2036402c805881b1016202c00d800b0016002b815681ad01462a8c05180a30144067824f009c0538026c0cd809a0334026804c81832c5b580560001 0x240b003847001924c00b0a600544f001c05801b14e00d0a100604f802e26401412e00989100340b801604401201e00380e803808002026000f03c000416003405001624800081400480a001c49000824803325e01892900c093805c48402d23e01591900a457804e2a402514e0118a100844f803e26401e12600e892804449001807c00a03200401700180b400a02c00301500040a134117c98e8b64bd45725c22992b4d7c9446b649835724b9a99230d3c90269647734723b1a191d097c8d04bc46525b23112b918094c8a64a445124f221927110092c87a48e43b24321512110a08fc83247c41623b20991b90408cc7fa4643fb15f1f18af0f8056c7ba2ae3db1531df0a90ef053c74429c39f14b1ce0a38e6850c6f228437713f1ac09f0d544ec6a426e34f13319709901ec4bc09825a04a12b0010950cb049c61024c2e412511e89208dc17c4440bc21b05b00142d084415c0050ac2010530ed829075413c37c09c1b704b000c2506b411c00308c19d0430b882105a80fc1e407c0e903b00041d037c0dc00106c0cf03303e01901ec0bc0d005c04c02d02500f80d007800403b56834faad1a5d534d1e9c66874b624fa44125d17491e8b848742f23fa0091dcf588de79646739414f9c48a5cdbc51e6502872da13f96209dca3c4de42a2671af12f89a89744a04ae23e24f0b61238150913e8813df10096f4e047753021b8100fdbbe076d8a037653819b0080bd64c05cb1702b586013a9c008d30a04482801f35400d936405c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_3_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83f07e0fc1d93b0741e05b09ae302600b85512a050288d101c3380608c0142280408800c218011020002 0x1d93c01481d030010b02010010b0201c0849004149297a42528e93a32428a8fa2232864fa1132104ba012d6c495a9227e178145a05159f0527a1380c4a03119e042720f8043a010d9c0326e099b02506079a81d54570d94c64491314c304f17924444f0a12c010516124200f0041454570d94c5049014144c530c13c484900c14444f0a12c1e0f0042c404900414 11 2047 5 31 10 1023 18 262143
def cc_3_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b20621c4178af05c1b8158eb0503a0140280484885100cb1611c8304600a11401883006004408000800 0xbc570d94cb8492d14c304f2c124ac4f0a12c01052a124a00f00424a24f0052ca00c06814164900424ce97b2a52c893b1242c28fafa32ba57ad952b253ab942aa4fa9932a449a592522492783e9c0ca682606094042480078301d820b0323c3a8d25934800f01444030d1d83c01091d13c010520824 11 2047 5 31 10 1023 18 262143
def cc_3_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e309e4ee047003609b00d806c03601b00c846403105880c016003001704b805812a087383021800a084042000c10210100002 0x21605924008299c97b312965a4ec9485908fb19196295ec32a58453b00a15f13ebc2649c4b428955d126b824b56492a82f5405da30b8051680a2b50855028a93a14a70274c04d9309803128062347045018891410a1c1f4083d8005cfe0b5f80f3e81d06270a44d078920401c7447801491d0980052c6d078010800a2200c346d078010901092004240085808071e91f3ca32782bc055680aab3b9527629c0352806a33a9427327c014e8029b391320325cd44b5c42f380526f09cdc109b01f3583208054800a5a413350216902c6e05578ae0d94c662480509168a60c13c6324803091589e0a12c51078010b1809200424 13 8191 6 63 10 1023 19 524287
def cc_3_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa049241209048209008040200e469341a0c952a8140a042201005d2512082401c8702202 0xa01727c4c01912783c9b492685c991500644974ba5922950ba5022901120c2c900524924911723c548c132083c8d1700a548c1322c3c894c0032c880c0022c0d0521444830d21414830521924841520844008d002180b4900224 9 511 3 7 9 511 18 262143
def cc_3_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9aa091a408c63088620846108420180200801e2745d0740fe3c0f02d0b02c0b02c0741480500000 0xbf2795e4b2942e014549509803112f4925205c028a92813006224403cbb059720b2dd1c5a24cb1299604f038165b14eb5285664fac8995792eae245521368822cd83d9206a1a0ba1816d681eac03b524900a2a4d04c910894e4ba98915282ea4045200d2141651124a00b9321323c224203c 10 1023 4 15 10 1023 19 524287
def cc_3_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x841081dbbb0706e01b8b61666cc190b115c6b09511ec384700d11823005888310014c2084006208410011002 0x2189e6f12cd90b9ae153542669844dd0580515006226d83cd92490a0b35c924203c02869aa4920c166992482078030d01092004240424801053711a4094cda2889c4f028966c06cd60c9a8173482a6883cd005801072d8a601454cd24805092cc9e00c44ca24803092fc9e5792ca70b8051525c2600c44c72494c1700a2a4b04c01889120f2d8a601454c424805052cc9e00c44c1248030500a2200c34 11 2047 4 15 10 1023 19 524287
def cc_3_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0f503a81d40ea07503907c80e407107881793579ab014849834c0230d1808033629518a024c124091048023c11e00e0450800a 0x701c7d04c7c83c0702c7b02c88a4a87a4686a3a85a360592e4312d8404e828428103e7f8327c02e7f0297e8227e0217d8207c01e7b8197a8127a011b435ab2b56b1b4ab0346af25e0165a01656aea52ada4e00e4a00e46ad2427523e40a3dac15eaa152a914ea7142a393ea6939a6132a5931a4130a392e0052d0052ca312900525a212239121a085e9d8529c04e990429083e988399783297031918309082e0042d0042c90029004258e8221c0212781d0601a8c01689815798147882c0581c6d8347702c7601c021247703c00424021247603c00414059245005c014544604c00c44782347794c005447683c7582c7501c0a12c301244483c0a12c101244403c0702c0a13c71130709200683c7424c73a40732307294c7214071930701244384c004386d030 13 8191 6 63 10 1023 20 1048575
def cc_3_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1b4b0b0b0b09490909090747069685a58515042404032303022202012101002 0x70208f9300783c0042c8f0148e1308d9208d0308c8288b9308b1208a8308a028891348804083830871448603080820852388493883a448302c8224c8192880a348002c 8 255 3 7 10 1023 20 1048575
def cc_3_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b4694a429098e609465094241811e27458551140501314c13048520445104407a1c03404801 0x9e8209f9309f03c0142c9e0149d2388103c9c8209b8149a0209b1309a83c00c2c998147702c4401c070149393c981300052c0042c8f0140053c2812c8a924004349601494814070149694e959429513e941329392e931220042d004259281d920154413c910300042c7c01c8a1240042407014 10 1023 4 15 10 1023 20 1048575
def cc_3_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5790e4345d0340c4f10c4301b12c0a4e90a42819122275594641903e8b424881110401001304001 0xafb4800f444f2480054400444ae35c0175445a380053400434aca488404c96820ab020ab93c0152c95830aa814a9a388103c95020a8020a893c00d2c94030a78144492c760180052c9103c980300042ca28140063c00534080288d0240052d00525a104e9f8429c83e9b0329102e8f822a501aa48164493c938300042c7c01c8c82400414070202893c0052c93030a2814a1a488404ca1020a0014 10 1023 4 15 10 1023 20 1048575
def cc_3_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408c48c08c08448408408407e37e07e07e078345a4214014004003e13451cc1a11431401400e30c1063060060003000 0xc092ec0122bf82ebf022be05c01454bd84c4583cbc054bb83c00424ba054b983c00414ce23ecda32cd13ecc932cc05ecb85dc905c0145a01456c885501454c5852c504ec404dc283ec103dbe83c0043a00436bd0350043445032bc82ebb02dba81eb901d0801c2802c7b02cb71300a12cb692043030b601cb82407423c2fa30b79407293c0f930b59247784840840004342782c0601c89014b4a444f23488814b3950b30508781487014b225445a3486814b1140b084085814 12 4095 5 31 10 1023 20 1048575
def cc_3_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xecb1ab529495214841e3781e0781e0691465014050140500e6380e02ccb02c056140500140000000 0x212400414d5a34c415cd4954d386cd2064d104cd0044cf83ccf02c00c1ccb05c01454c083c00434ca85c01454c383c00424ca05c01454bf83c00434c985c01454c303c0041401454c203cbe034cb12eca922ca02ec9822c805cc484cc183c01434bc02cba01cc805cc784cc703c00434c682cc601cc485400444bd834c093cc39300052cbf83cc30300042cc205cc185400434bb82cb981c 10 1023 4 15 10 1023 20 1048575
def cc_3_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfd98320e21bc568a92466883086104017c2f81f03e0706929201a534050ca0121240480618c014228021802 0x1d445ae9a2b748d78056b402b56e81a96e0d3b1069bce24de59228028f79247200a35ad118f205278e2820193de309c8064d4ea263c512ee209170c127840820183de081c8060d478063c002edf8116f40b3540880412400412010490010299005c0142a22c0f001069bc234dd8ae00655374079b902cdc00e0604f0c62481813c1209206053360281af130db12e6d494368481b315cd90a86c45035c2498a05c00c246a4103500b9a6054d181e6840d358059a5054d50260060d350249a6124c482669411346249a1124bd8260061100824800824 11 2047 5 31 11 2047 21 2097151
def cc_3_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8341b5a680d01a03405c66a8c0961282500909201c4380700a214010c200210400801002000200000000 0x1de0447740f0008148008f9ff2327f84f9fd1327f0179fb05d7e8139f904d7d01300184a006119f20450061118b0427bc0f9ec03d79c0f00083a0020d9e40350020d09d03278c0b9e002d77c079dc01d7605001813c75c4c1da2506d893062240764541b314c08c501d61246ec161880500061118f344744d018f348745151cf354230d11cd140730101ca25c00a9508c24c00251000844 11 2047 5 31 11 2047 22 4194303
def cc_3_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa4d2611b8c40e010080401c8e05b2c1608640200ba582c160b03c1c0e038180c0600600 0x3ec2600644f4878008d3ea2600644f807800850012a7cc44f306801913dc1e79434fc25df748bec177d422f98b98f133da1e00634f1059de073d69e7c53000659e90f3e0180022cf7099ed110011a7842cee839eb4bbd4917a42ef4045e6173ca26006444f079e2113c21e00224 9 511 3 7 9 511 19 524287
def cc_3_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x865049ea3766c2d45a8341662cc1983306069a93021542078cf01d13a0740d19a0322640b194224422822004 0x21240021200849000828c784c0062213c0f0008691023487cb60055921e0790e82c8700e036530662480d94c0a092036572142a10994086936432982184a10b96c858b042a54212248fe06c00a2c41a1420c0990504481c1e40a0d2100590705c824220050d20c249051247cc2e41215207249029247982e0051500424800424010920010520f468fd96c834b2416172080a90304c810224060f2020580141c7e026003111eb078004347dc26003111f107800424 11 2047 4 15 10 1023 21 2097151
def cc_3_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0539bdc80e407203901b06b0a560aa05482a404e127013809424a0220d1008414202101080840400a00100080004f0200082001 0x91053a391429084f9d71328fc4b96d1225b00b8de02204805804015b84d3ede34bb6cd1ed6343b3c93eca24bb1091ec3243af08feb723bac48deb0233ab053ea414ea8c52ea1147a8050e94142a404fe8713ea184ee84137a0c4ce711329ac4be5912e9604ae5612795448e4c1228e013e2004b84811e0f0437580fdbc03b6b80ddab0335ac0bcf302e3c00ace002737008cab02292c07e4601e8f80763a15006c532391408f09821a25c1949423b16085c570271508e04921f0687ec18002854641151d1340640d70a04548ccd12311508c0140a025c8b893001a4400255000854871179fb45d8d8d7635355006d3634349006d15d03418c89762f2550029362d2490029155d2418b05662b15100a5362a14900a514771418a44ba2812289c1662605100a1362504900a1143e0418900ba230228840b20e054 13 8191 6 63 11 2047 22 4194303
def cc_3_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05e03a1740e81542624c0904f95f03c1780f01d0ba0740e04d79a0340604c016114c280408800c218030003 0x25f2980a93c974a602a4f26a29d3494d9a0a64ce516652853213e9849ecc04f25e26b2e13204c9749c4b4f805c5782296c0b4b4054132587f03c02c0c1ee050142792b83c9391e1f80f2490587a01c02c084a88e2514992402c94ca74a450a5027d279320509749c4b4fd05cb702d3ec161c2094ae0452681e5b40e9c4054ae0252412c920104944ba492452382e3d0110080780703b22a3890d26482532402787b02c 11 2047 5 31 10 1023 21 2097151
def cc_3_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4178ae0d82b01586b05419c738260cc08c69c1302604c098130187300508810c21802084008010010801000 0x13f03c404160388e27a2593c0149e91a4f08d27b6893c92c9dc0a4ead12732980a93c40016504d2a8168d3fa3d9f51acf853a762840c13e9d09ece44ba4f244ec03d6bc1a9fe0b8b2044eb81d6c00ace09726f4a93724c9b52249c4c26c0492501c98c9e4be4d0fa03c58812058a64c44f0162993313c98ca64c4510f903c58012 11 2047 5 31 10 1023 21 2097151
def cc_3_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83d0381700d85b0350e81d0188e18420803001c2380700d09812c2542a815010d1c2380510810c210420002 0x4f64c29d6880b144a6c2620e0b2996880ca4c058a652c4f1060594fb4da79a2d389369a48a0d94ea60a6d2e4fa762654a92e948914741361308a8282e2d4114720761402b3a930a4dae524d5274281488344100f168048194993aa3c065260388f10305947a4ea3926d1a9328c48b45a4205d1f4e88f68a2532e121a24135100950203c5981205c96030532850993a24c0709a4f64c2806880a934 11 2047 5 31 10 1023 21 2097151
def cc_3_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0340b5ed0b06c0b02759c26194641901e6709c06c5b05d1705c1524c92148120174411002204401 0xb09ae582d527f28160138afc9a57c0e2bd0688702caed2e574952b92515c1244341e56cd310c0593f020ad4a65685027d2615984cac8202160b25c25927920a649855ed22ae6894c150ab422214078b70240e24ca651e2120b01a69d4c34daad1d5548e6a947154236a2d18d4e4e66526353036a941aa10078b60240d12c06cae544172984b80c944 10 1023 4 15 10 1023 21 2097151
def cc_3_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xadd62b13591482330a72b81b2d868b41a09f4c2452090369a0c259289404c12080241001 0xa08502e0138b7c4d2da340b74572dc150a78502811309ec4c2d80349e0082d83449dc082da454a2c4f276130b640e2d7034a744c016340b54d22d4344a70542d3148b48512d1048b401111202cb38932cd244b304a2cb1244440f2c92484400b29b030b20572c7150a68502c605cb141410f02c9944b252120a004c015230 9 511 3 7 11 2047 22 4194303
def cc_3_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08437c47c07827617227207206e26c16826806806235c35c05635034e14c14c04c04c04060bb0a0081023020001 0x17fa5cbf9265fa092f02783012445c1e22c0b2fa2a00d94c17096036570662a17a9400609e0b04b01829831940bc0980284b2e70382a12c02c0c2280501427830130bb41e22a0f2e6058058100100c008492e825c8b122b9c175cc0880703409016c152f60894b0149d80242bf11f5f68caf92bd7c15abdcab5ec54af429d7994abc8a35e250aef27d7713abb09b5d64c85225c3512d44c1f1700caea05d7482db941606c0781d03a0cb40a7ca85c6522e22880e230 12 4095 5 31 10 1023 21 2097151
def cc_3_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8207e27c17827807807427216e26e06e06836236205c356354152152052052046611b1001000c2082080080042002000 0x18f15006ca60644b01b2b814150c64a00304f02f2580c14c090a06284c0142598581c0b096016061190280a13c080986220f11a0798502c02c08008060042498612e46c916160bb0a0440381a0480b65297b284a592a4ec91216408fb1f4658e95ec70ad63655b1a2a58c14ec5ca562c51b152858993ec489d6204db0f2640e92e0d496a300f8ba0658702ec3416e120b06903c2901dc1da460c112fa2b833124c0dae6040d2f529831924 12 4095 5 31 10 1023 21 2097151
def cc_3_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204e0e7013419a04a0e50124192049024032009004801f14f4129492087863c01e00d085842c016009083841c00e00700206004 0x101244941e0010933c0589203cce81617a043384719aa4ccdca766c50b3427d99932050970264891e05c5e822cc80f6620743a079a725ed312969693b49485a423ed1d1968a57b432a5a094ecfca11ca4fb3e27b9e92d07c9567649b3924b9812488c2f005168028acfe8526fc270031280188ccc8424bc1f2de0f5230780043a0021b1c60d4bc0643582e14c16e5e0781f03a0041a0020b1c8054008285e0120480a00e040522580e928cb41e656d232a0898f25c0a09264ed73260698ca4c090926469732249990824c511e0404911c0788d81c 13 8191 6 63 10 1023 21 2097151
def cc_3_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe206d13585a03ce0e50a2430c1801b629a82c835a2ad015847cc3819b04c06543280910c706284140070c3801420a0020c100002 0x1b015cd7ca65e04f35e0280a13c0021e0ac4f01425800414002100284b000859baa5edd1296e493b71485ab23ecf91eee057b6a2a5b494ed8ca16c44fb61265ae92ec8096cb24b35c24bad9228902f005168028acff052700270031280188ccd0424841f0010e80086c5f032d68136b20946c03c2a81d010920404908807800414bb91a1da4f357269ab12c4c42600111000838750184800a001040142580053c0021e5da0535449873a40394a65d84935309802124d441667c9305347975a343449e6a04d12e098004441081607007000830004143a80868c573372989682c4b01669a4912b07801424d08a66684f12a0589482cd28922500f0018480a12c49c1e001050132489803c00212001053462b99b94c00a2a68849002829a114ccd09e0031134024800c14 13 8191 6 63 10 1023 21 2097151
def cc_3_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa2a81a80a8094a59e5424674413e33c13a13433213012c22c02a12a02621e41c11821801611601220a4062003000000 0x6fe530152789a02ce04a77005081827c0b932df8976fa4893305c60822df00f6f6077984bdcb252e552772890b9247dc8232e38af714549b329dc494de189f67e4cb8525a1192ae0c937044977a248ec84d00625003119b108a9903e300190dc0b85705a1181d0060d003059b202a00c14002900010b2fc4782fa30cf8a00aa4b2ef249bc03410c0e02cd036f2a1bb14400a224ca4b015461b4140dcc9a0030d25c25932940058a26dc4b36e4980b14cdb09e6de9736d279b592c00a0a4b84c015269b392cd9d1e6ca53015279b424cd989e6c84b0018280a1202fc180284b12207800414 12 4095 5 31 10 1023 21 2097151
def cc_3_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc721b56c186e0174dd0705a25cd524510134cd02c8b02c0b020c80200710d021080110400100000 0x609e0035339e4b8daa506ccae5e44939d0b802124e252e0ae8f2f1468cf93ce6c9a384170018a81e01c0060c003051b80200e134e65a471e57381299cb9240609e0030501724800c240060a02a4d388259c9a4ce1c9e6fc4b0018289b82ce449226c0f001829c795ce04a671a4f38c249c5814e209e70e4f37e2589a83c00616048493840580e238 10 1023 4 15 10 1023 21 2097151
def cc_3_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x99e9618a68818428408028007c27a17817807617036e16a26a06a06436025a35815805805615034e14c11b918114200a 0x3da4bdeca52f5d277aa90bd347de8a3285caf7a0577ce29dc5142f2c9f6864cbca25a1392af209378e497bf2491d85d00a2d00515a150aa9d83e30c190e00b85b05a1381d00a0d00505a1602a014140069860293062481c4950164965e8493bd0880cb40ed0a87765128b279dc834edc922740f28b4800c94406526768d73b3299d913c061180304f001829d725cbd52675a0901829800c4c168a60304f0018292e130e9d26750533a62789c82c006180304f3ba6bddc352e81a7712d37b6473b8a31ed4af76254bb029dd7942eb09f64a4f687279d5935ea8997524bba524400c4a006237480dba306a9c02e308110de0785903a0212409092003052f3468dd13ce849a7404b1c30b800c540060e370061c102800c10 12 4095 5 31 10 1023 21 2097151
def cc_3_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0775d86bba4a6394623882117c9b4685735c17054950505043c4f0384e0344d0340b2284a02800a 0x155cf7d36432982172d97b924f7836008493d04d82da3cbd91a4064f3dc2691306c00a3207c070028300141487008036530028280d12400a1200505019289ec35cf3ca678c4f3d62480b144f34967a8973cc279e192c00a0a2800b3d22489f83c00a0a79e533c6279e694cf309e7864b13e0780142c0a0927920b0194980b14cf109e27a0b01b29c0d142f189f78a4cbc325de11224f01718808bc103de001d 10 1023 4 15 10 1023 21 2097151
def cc_3_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80cba6503106860c10a080fc27c0bc09e00f00721b709a06cc1640b201882b835a0ad01680b01521a8053823991a08b08094001 0x7413c81e4bd03494a0612740a2421d047d0248f5f30af3d115274a29ce40509b089f3471320be25b0204aa030934041257fe2488a01780142d0028563fe0a471013800c250018463360845300f8b801e94803c0010740020d87301a8c60327fc05c17c0b4004150008261ce04a0020906301104401e05603a00a5018292e0652507a02c01744b17c8923fc054038460fb8501fd09a3f812428607806cd000d8a60028145f46b8fd08e1f981a01b15c0050b81785700d8a60028145164800704d00e11c3ee3487da2b8fb0531328a03e82387d22b8f9c530a1016002840036298f85179e822ebf9349770682fdc925ba120bf615e7ea2a4fc8539948a6aa414c7e228afc0509f789f3eb1327d425cf984880142d0028567ca08cf90114a08170c50220e203c17407402092028124005028be08d10f09e3e21347c225889c1b00143200281c4380308940500140801b14c 13 8191 6 63 11 2047 23 8388607
def cc_3_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22670b2078c1c214085e86f016453105706a455202708d9860330016089864c022111007063801618b005022801400a0050000a 0x21095c8405318a13c83e0500a12c0010b01113c0284b0004140010800a12c0010b21325e84a94a11a4e84490a0c23e8128f5f515e7a6549d494e724509b113e6904ca0f12e5f84b52c92c83a4960e1224521780145a0051590005238a13800c4a003118ce04228e0f80043a0010d86403283609a0d02508a0781681d0c04904483c001090021248308f1891341d64a20b92429a130004440010b07502828c090004200284f00053c0010f1888141d09320a94c1c8501881248281300212482407204b4c0564e1879341a04a208924296130004440f20f03902c0010a0004241d4081f495c7ce5300145481c49001424750531d313c00311205924003090301242940f0004142920f20382c18e0420282c7ce53a0194274c4fa011320284b80992228a0b86382280207a0001d 13 8191 6 63 10 1023 22 4194303
def cc_3_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01a65a418eb8a28a08a08a08438407c47a17a07a078178076176076062a27e2221471210c30a1081023001000000000 0xc4c36c9721f95c3645418b12487c1700212486ad701713862a4d0cf128878490e385c0031503a82c0030a000c24370081f695c7d85321ca3c8704921b8246cc4f1b212c2a20f000c2c0c64921882c2a00b1f614e85e5080c13e02e4c9b212e85c488a782e19408a1681e8580761d25e86c948db24e86a9361a23e8148c9f595e7aa549d794e728509b193e6924c83112d8664aa19126860496159243b413400c4a003118da04529c0f8648320c40b400c2a003098da8250030902301e05c0740052c00108204a406404f00f93005a4a1899248520d03d02c02cd01ea15084e510014444ca4b00aa30726502121340030d12e12c 12 4095 5 31 10 1023 22 4194303
def cc_3_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc2d44d21d20d20d01d00ce1ce0ce0baa7fe7c17066e16a26a06626606226206205c35825235014e11d918216102a001 0x766531d913c6da4f1b592c2ae0f00142c0cc4922d02c2ac0b00d94e034509d913e8b04c9b592e8ae488aa82e19a08a2b01e8aa0750d25e8be9762f24e86c90a2ea3e81a8c9fa95e7b2549d894e72c509b513e6984c83292d8b84aa2d9268b24962a1244781740145a0051590c0552a80f8660320ca0b40142a0050990c8250050902401e06207400c3086a9419294c0465001812863049229044032d01ec1508a05114593c89c0d2261242a60f22525c632932248240304f000c3c04c5300c13c00305000c300304f227b5e89ad4a2134e86ad3625a398448c5f795e7ae549d814e72a50a2413e6024f54393c88e4d6231326d24b9a592200312800c4688a0da220352a40b86582208e0781801d0c649000c240084922123c62e4d0dc928882490e405c00315000c2c3700a0e30240030800c14c 12 4095 5 31 10 1023 22 4194303
def cc_3_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xe44e21e20da4d43d40ca5b0d9e99c19068e18a28a08628608608037c27637417214193c23a126a24122118516100b000 0x23f8921cd04c2c40780020915a8a647c1243980985840f00040a00094c001098acc0515909247905c0050a80061100041a48025c8fc4a11f45723d8a82b11248f40b80021600042a478050396098006110b001e0008348444790288c1b889e33f1305602485680f000c1c00183411406000a1022f93032915c04e2a00cc4a18e892475054038460e645023989a4711242b2078c78d723791c46e03403629800a130150ae01b14c00502800a1000d8a646745e8be8bb1c8d26269a0c7024984a482fd8579ed0a946d14e60a29aa90532360a2c6b14276a27ce604c9b809734e1220050b400a15a350234690452b005c3380882480f03301d0cc24800a0900209246723c6382688744a23309222c06c0050c800a0b10e01422a02400504006c5700142e21a26c8c82d88585818d89246306c00824917cdb01889c31a134404251184491158360028640ee05800a0a00141221c020 12 4095 5 31 11 2047 23 8388607
def cc_3_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb23642aa523a4135606b796c2ccd983035e2bc161ab152498cce9812a654099121240408788e11c007400800 0x1640ae49d1244600b85980f00040a00095c0010b8b18051628920028549340980061100041a4a126c93e4c12785b24e0b02c41249360d80021a00043249906045e0b800a150b281e00083484a4790348c1ba09e3431305862485740f00141c00283413a060b08491608921cf04c00308925049000c2200082457e26924449000c2200081457e268af849046026000934001068af40524b236495464926491248912480a448f14457824873817000c2a00084c91c091234110004202bb1245742485900f00041a489124003048ae04924309200181457024822c0f2459b648a36491047121c8d24289c48413456e24858c1300042200183c9060712080d000c182b514c 11 2047 4 15 11 2047 23 8388607
def cc_3_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb893ba59ca1923151dd3a16e6dc1a1b31660c0d78ad2546774e09933205c8b09602844c4909200ba10420004 0x50a80061125f81e0008349788a13189b2621304c316c9822c0b6c492600360018680030c92f81811a82e0028543a60980061116d0921d104c974088b644916c00a4ba45486e260e2c0c16b80a4bc56489a4990d8901dc0a638a1405ac2487401325d8244b9044316080b544916a09223304c0050892d44900142a0008245a42892c84900142a0008145a4288b444905002e000944001088b400525ba2c4b64549684b12cc952588ac4b015459e2488c81b00143200085c95e0b12b8150004282ce12459a2485a40f00041a4aa124005048b2c492538920028145962482780f2561ae4ab3549524712a08d25309c4a51345942485a01300042200283c94807128c0d0014182c815c9402488c4170b381e000824 11 2047 4 15 11 2047 23 8388607
def cc_3_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x90012002302450278245538a80140227024e009411201230246006058c0016042a04540098212022204440030b05020a000c10101020000080000000 0x9bc2600024826e81800b0200010584500727592f4ea2529d049d39c90a7211f4e32329c227d3804ca6f89704012d9b807d36c0c81b81700502d00105812c0780e80e81101cd4a8bfa8916f4fa2be90453d0a6bfa00d6f3b1abe75353cd469f994d2f2d9a3e5a343cae4bf92c97b2392d802a5ac8c4ae00a95b21929e36252c6649f89893b11125801a4ac4248e00691b0f121e0b242c0c47f7b48faf511d800a3abd246e0028daf3119ddc232bb02bf75856ee80abdce153b9429f72052ee10a3dc0143b7827f65c4fac989dd8d137b162675dc4ca76897cda12e06825b5cc17eb882dd69057ace0a758c13eb0825d59047aae08754c0fe9481f52403ba3606f4640ce8081950002f9dc05c1a00b68000fcee01e9da03736806596009b080125c80228f40426c0920018245c428935449000c0a2e21443200b935c9626b12a4d41589a62a8b844911b0360028640030b93481626882a00185099e24800a0916f89a4cc124005028b7c4d0c78264ce24899a48932c522650a22de1243a80b8006150014264c904899008800a1016e8ae4c5124003048b7457261092001814 15 32767 7 127 11 2047 23 8388607
def cc_3_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a39819619038e18c18a18247a47a07436e36e06e06646223f23643412e32c12a12432212011e11640e40e0083023001 0x9fed20014440360700d12c0320727e35c0030d00c01c02e4b00b01c02a0727ca5c9f0930004240280727aa3c9e44f00992c0010627a9306220900041c9e24f00052c01606279130001482788300160800042c2320727f25e9fa94a7da4e9f490a7ba3e9ec8ca7a13e9e64ca6f92e0104b67803e9de0c81b82e09a0b40042c03c0782901d0220700413c9be4b00e92003c0700e01c9d8d20014440360700d01c03207274b5c0030d00c01c02e0700b01c02a0727325c9ca930004240280727113c9bc0f00042c026072711305da0900041c9ba4f00052c01606009014 12 4095 5 31 10 1023 22 4194303
def cc_3_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b43b219ea9a28c78a18438218017a37817617416866046005a35a05625605035004c24a14624034003c20b9024001 0x28f1300014a00202800804290a4c00192000644a4090000638a3e8c28e94ca385028484c5d8040005240010a28414c0d64f2701285d64828d03c9b60a05c02016e0428c348003d105b01016a0805a010a2ad70017541660405902016204058010a2497001654a2293000e44a184c057810a1c8f000520a140f057020a1c4c0005280160a28623c016042851300014a08c8280014b0058180014900042c0160726e83c0010b00581c22a0f28182ca2e9780165a00595a8b252a2893800e4a00391a89a42a208f80063a0018da87a32a1a4fa859329c04b82112da120fa8403da0e0ba8302da0a07a8201917404a810111560402023c0964b26f8280a40800e01c 12 4095 5 31 10 1023 22 4194303
def cc_3_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004d0e681340941c90648120190048023831c08e047022851018804401d14e806e19684986481220900458a2811208414104002 0xa7c4c0005280160a29e130a604b29d81c8240b29c238a6a9329914ca624f00712ca6e53a9b142a684fa99932a604ba9792201a0b805822a5c07a9681d2324f000430a5608292a3ea108f6a815e00556801556a9e54aa614e00352800d46a9650aa193e0014eaa51390014daa4932a904c6a3130a864b80052aa844a40052800149aa09229de4869f83ea7a0ca9d02aa720a696028a5409a778219c20782181d001480004200a804005810228040058105dc4829403ca4e0b293024a4a0700b01002a04291a5c0059529124c0039100a01000148030020a3c8f28503c 13 8191 6 63 10 1023 22 4194303
def cc_3_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa053c6784c39630a6103f3768e49b92bc542a812aa414628c0f29d13825d4b09511ec384688760c214420804 0x348031820ab8932ae1400014e002038008042afa5c00396000e54abc94000e48aba902ad95cab4541790100dc4f178920ab00f0005349c40a1780200010420292c008040005300080c000648aac90290a3c0018e0006340e48c2aa938aa84d2840400d80b2708185de0429c018aa4d2000f44aa292000544a6e0629b128a6a062a735c005d52a6a380014d29a018a664a28502ca804f29f130a5e4a0004280010427112c01c0929e12aa564980042a00109aa3819a7c04699018a62062a295c005552a214c0035128513ca600a08c8100da0f00712401a492a00300010a000418 11 2047 4 15 10 1023 22 4194303
def cc_3_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c42c21bc3b82b80b428397e27a276262a6015c25a15435024e14e04834613493402e32a22622220ea0c1082061003 0x14b0058180010927883c0010b00581c0010b00581c2340f2bc82cb129780165a00595ac4252b0c93800e4a00391ac2a42b048f80063a0018dac0a32afe4fabf13dafa4babe12da7a0fa858329e60b83c82daf607abd019af00485c011156040005545f40822d12c0080400055000814001668aec982b7a5c005960016540ee942ba958ae85503882c5f20402e0105f0482b903c038042b8348003d100d81000548033020ad8972b615000152002048008042b7a6c0059a001664adc98001658ada942b596cad45817b8100e04f17b120ad00f0005445ea0821892c0080400054000810000e58acc942afa4c00392000e440ea902b2948ac85103782c5e80402c0105e6482b103c032042b035c005d500c010 12 4095 5 31 10 1023 22 4194303
def cc_3_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xda16c07601b00c456202f86fa1761ba05c82d056413009800b43580a229004647300950ca024c12018f047023410e30310180003 0x2d014cb3e4f00702cb4a53ad2142b444fad0932b3c4bace92201a0b805822b3807acd81d2284b2cc830001082caa3eafc8f6dc95e00556801556b7054ada94e00352800d46b6850ad613e0014ead99390014dad9132b624c6d7930b584b80052aa4c4a40052800149ad59229b64869f83ea1a0cad402ab4e0a6cd028b3009a6d8219e80783d01d0014801602000104005810016042cb13cb2a4b189020b28062a101400108010010b008f2c803c0014e2c81200080e002010a4293000648001912c92400018e2c8a30afe532c784cb1c101880100014b000414afc9302223cb184f27982c61e0827781c1740405b810b14d2000f4416c0405a810168042c3b5c005d505981016404058810160042c225c005952c1a4c0039128603015e042c013ca7c0f00042015c042c01300014a08a028 13 8191 6 63 10 1023 22 4194303
def cc_3_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4b72af2a1a8255906318c1e5745c15d561544f6384d11d861180600cc2108011040100040000000 0x19e02c0080400052000808000648b7e90290a3c0018e0006340708c2bf14008a4b2df038b7a0d27a01c626042d3018b76d2000f44b7492000544b4a062d2028b46062dbb5c005d52db2380014d2d1018b420a2c012c0014a2a003ca1c0c2ce8280010427a82c01c0900052a00149ad502ab3209ad801ea1c04ad0018b3e062d715c005552d694c003512c013cb3c0a01d83cb544c2cf12cb52071a882cb4c8e2d1a4c 10 1023 4 15 10 1023 22 4194303
def cc_3_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xf62771284f3829814a0a014fc17a13b09d02e806e1b605692b40541a8093049023451904b8454228094008864010e48700206004 0x2a393c9bc0f00042cb3a072d823c9e40f29782c001072d923eb7e8f6d7a3cb228d6c0a32bc85780155a00555af1952bc253800d4a00351af0142a424faef93d0014b81c12abbc4a6c912600148ac0921001482a483eaac0f6a303ca3e0d6878329ec0ba7182963e0897d821498082ee81e0e407400419a4005687812001044004100015518f0207920b002010001500020400059a2eda60ade970016580059501f2500924b2ed058bb21518e810064082eb93c63808001420050042e985c001562e994000816002010ade9b001668005992eaa60005962ea250ba41b2e88606360402423cb9e4f18d0200015118c8207080b0020100014c002030003962e6a50abe93000e480039101e24008e4b2e6048b961118c01005e082e493c62e08000c20048042e284c001522e293000812002010abe97000e58003952e3a50003922e3240b88172e185062c0402323cb824f18a8200014d0005209ea0b18a020 13 8191 6 63 10 1023 22 4194303
def cc_3_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f61ea6d89d61d60ce4cc1c44c21c01b84b61b41b21aa4a816bf6815e54aa3e63e038320c1e1145121101065041002 0x1318104c4042ff25cbfa95000e44be8492f80244c2042d692eb0648aa202ea2208a7c01e9ca065910125fc045300104be042fd25cbf29529124c4bc0412e810bee97001654a449312e01002c0800a820bea572fa14c0014f00a0300010f00b01002a042f895cbe05300052c0280800052cc0a97b0225dc069700165a00595b0125500595300252bfe93afe24dbf693000e4a00391afc245003912fb242bd68faefa3db584fac1132be649af9125a860fa88032bde09af70259ee07a720196400497e0114b2042f4134b008f000520a140f009820001042f634c001d12d9a4cbd64f2ca92ca4c492a504c4b008292818a8405290a4c0018e2f3a30a3a532c784c4ac0428f23cbd04f2c803cbbed32f3b44b6293271a3c0014f26d928b2a482a404c9ec0f12a8209de072928104a8042f2b48003d1000548001121298104a408128810bc4d70017540014e0004384a0041278200014d127020 12 4095 5 31 10 1023 22 4194303
def cc_3_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43700b705b41d41ea035019c3ca1630b103802c006002d0d641ac1d506888ba3561aa05386981346190498c2890c20504088001 0xc1c6b987cd527391e00193c9f4078a0c082b80a2282020c2a280a040814001061b454a442889fc0830c92661804c4fa0415c0d213e00861413c4f60409e80430a1a2279010c2a8a984c4f00049a6121244ec0418440513a81060f4540012889d00813980860d25c0054a94889313900861d45ac388ad868d370b9a2dcd24db8c48b6d08fac291961615e0052b400a55b080a955f14ec1c29b8304f80049d000936bc02640064b81e0955c7126003245598136ae822d4b03ea260653e80ba73814b240226000429c40803a80e801819abc02a006046730964f902c4e00209bc042728964f802c4dc0209b4043051b6609364c106b981cd52f61245df2400014695504d2720965bd0349ee0589ac04135008002a54bfc4997e8912fa8925f10244d20216b84bac209154502ea240453e407a7300cb230125fe0229a00429192e5fd24cbf248899c0413300852325cc0249800691132808264010 13 8191 6 63 11 2047 23 8388607
def cc_3_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023c08c0e2c1880e18285060445e8d6c3580d38a4d052444024f433a0cd453404c433004bc12c0cac1106c4000e0834109100c60300003 0x18f89731e82e29a0205320418ed150004aa298020ac06b8a5c0414b00852325cc704980069114a80864245dc828ab8fcd771e1aaddb25dba84ab6e08fac411956f15ec742bb8e453800ca5001946c202858dc4f80049d000936bc626400a4b81f0955d51260052455d8176b682ad4f03ea2c0653f40ba75014b28022608042a500803b80e802819adc02a00a046748964fc02c52602189492307920292010c6a8d98d11931212c60e250003489590512740965cb0449f6058a4004147808002b54c582698a40d1470085b712eb0e2455380ba8a8114fc01e9d2032c9c04981808a8d010ac06b983cd314600856035cae0698a2c042db09e000920a9a07800208145008019030c584b80029300c02000184c0320418a49700051e0180300032798c8d7b189aee3035c0056b400ad5b179aa802b54c5c6a588cd3b071a6800a3dc5a4720028d6fb118e2b136c5426b6d44bac3091628036c4e06b5300ba8a0114fb01e9d0032c9404980808a87010c4a8a98805100b81062435c0036a988c4f14301055f25c00349187c902ad8ae5c405c508021570933100a65c504c 14 16383 6 63 11 2047 23 8388607
def cc_3_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0f43f21dcbd25cc3c63b2aaa4a819699038658417e37c17a17437213db3c03823612e42262201c31060c2082061003 0x948c302619781215900866325c0014b000295331128001a48c2e4819805732f8a865d05ccb80a0ac4042fb11e001a380034697808c1580084ec12c9fe058abc0432512463b24055c0219651632c22a649268c744c000a952ba0aa4eb12cbb20a93f80b156008001b44ca2289938111558082aa010b7625d62848aa90175180229fe03d3b0065958093070115520215c0d731d9a62a8010b74278002482a881e00082054e020070100005ae6512380360a000a1700e018000b4cc9c47006c100014a664845ec748ba006d372b1a5655349ca869194cd1800da2801b44c5c68200293729124800a45c0048394051b278a2db912eb1224593411b26022d5002ea2e0453f807a7580cb2901260a022a900432522a645154034041924db0015b264813c5460415bc9b00152c644250ad62d97481b15080856c25cc8a2b974c1731d1b66443649d447800a4f27e81e2a0020ac02a8a7c0830a8a029e02053a041901152918aa29c020 12 4095 5 31 11 2047 23 8388607
def cc_3_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0934e684a392324231c51756d55a0b135c6b0958ab05069c5382432fa584a894126231c5887408610009801 0x58a99fcd6000daa2c8010001240b1c08000408000958c7c2819f016162808000958c7a2819e41616280867e26c0014d00029933e930002a58c784a19ec5b33d0b067806ccee0c0b100430011e002a3800546978c8c1618082c201000349186c90160808000920580040002042911a02bf01057c0200065200049866f03057c0200065200049866c030ce88d99cd19000d2c61a2500014999c892338922000a40ce02919b85133682466b044578020aec0415d0082b90205700219a4db3341b2001a3ccce4719988d000d182b701056c0219911700162a001b4456a0200024815a0100008100012918644c3308242b2010 11 2047 4 15 11 2047 23 8388607
def cc_3_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcff0f87e0f83c2f03a2e8382e0362d8342aaa9198e3384a01801d3705c064ccd2c4a12448105c01 0x34e9246152405b4021a751534d89e69a03cd30258b6404309098696030d28058b6404308898692030d3cac98b89334e124699244c20481a5c5234a8a2693048d22088b580416a808002a48c80480b50040004902d302000102148d141690082d10100052b0002503450202d10100052b00025034382068f458d1c8a800a9a31f930000a5cd1a4b1a309500052868b158d122a9a201634302a2cf01059c020b34041660102cb010d086b9a0cd500151e682238d0246800a8c1650082c9010 10 1023 4 15 11 2047 23 8388607
def cc_3_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xd905a41f440e880d003a0033c0e780ce039a07300e600cc0198033006581c90592031c1569a9432e6848a890811f04301c5c08a820e0e160c280800a 0x1141240008146af14c6c01444db13401f12c6bf0346be02c00081c0028440018346b713c6b713033c01435102400083400082c6ad01c6ad0240008146bc25e6bb2526ba24e6b92425ab23e6b82326b613e32f1326b512e6b412d4db12501f1226b305e00285a0028566b20526b104e00184a0018466b004203903e6af03d5920266ae02512001e6ac01d56f25e002a5a002a5664825255f24e001a4a001a4662324252123e000a3a000a365eb23257f13e59513203612e00512d50903e52503206902e04d02d06901e03601901e01204b01101101021a25e4672521b624e4422420e823e41823221715e3e11521b314e3a01420e513e35613206a12d03512a01e12604b1250111241fc05e00285a00285621c05218a04e00184a0018461b804208703e00083a0008360ea03204d02e06a02d00501e03501d82345f81e45b81945781245380935f80235b7fb3577fa3537f134f7ea34b7e33477e23437e025f7da25e7d925b7d72577d62537cf2527cd24f7c624e7c524b7c32477c22437b82427b623f7ae23e7ac23b7aa2377a923379d23279c15f79a15b79815779615379514f79314b79114778f14378e13f77b13e77913b77713777513376a13276912f76112e75512d4ed1274da12504a12300212275305f74605e74105b00285a73e05700285673905372b05272904f71b04e71604b00184a71304700184670e0436fe0426fb03f6cd03e6c703b00083a6c20370008366bd0336ab0324ed0276aa0264da02504a01f6a901e00201d2e30205604502e2010002a68642260001a5c6a72586a6254001a502e10102e00205703402df010001a5861d250002a4c6a42486a3244002a402de010002c54001b542dd0102dc02069e4506a126c001a68001a646a0260002a58641250001a4861c2402db010 15 32767 7 127 11 2047 24 16777215
def cc_3_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05d02d856c0b605b028954409c1ce02509280940470e3811c08819aa8b865c02a115009843851c00d046803010648300102002 0x36f14cdba4f37114edc250b7013edbe4cb6e12edb64880042d0010976d01ddb20541d13cdae0f000420daa4f05792c01e0f00042cda64f36903c6180b36813c5d04b367830df49780165a00595b7ca52df093800e4a00391b7ba420708fb57a3ddec57b7a152de653b78942de04fb7793ddd84f375935dce4cb7412ea424b400529be44977392200148400520dac0fb73039dc80cb71831db00c36b02e0010b40042c0fc0a400425da808875021da207b6701d9b805410812d820d365824d920736583c0010b36493c0010536614c00151365034d900b01c01c0760f01d13cd8c93022240d8a8f02194cd885036193007213000438d800c36083c0010b01001c 13 8191 6 63 10 1023 22 4194303
def cc_3_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x8147e17c166b6226205e25e05a25a05625225204e24643e43e03e03262e22a22621a6143102100084004000000000000 0xe1a8fb86232e164fb85132e124b811922e101780145a00515b8305207a13b8284de040f80043a0010db58032b8e09b8082538207b7f81d0440726e924dfa9327223c0888c37e1400864f005130d98123578400010d26e02404207000548001110005380010d001548dc40837a93cdc20c000d38dc00837913cdbe0c00052cdae0f3728300010b0006340014c36981c0440400052d0014976b82edaa08b7701adda0581d93cd920c36f0201620436e8201600437515cdd25326f13c0014b36e03015e0801d93cdb60c00042cd960901d01cdca4f36d9300014800042c0014f36792c9ba49000434 12 4095 5 31 10 1023 22 4194303
def cc_3_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x90190090059c5425215204e24454404403863803613223012461e31e01e01a2181180180123101100100084042040002 0x38fa38e50d780175a005d5b93b52078d3b82b4d0018f7932390018d77ba31e4a53792145abe4f400d39c544d400d31e464bb91122e42127900410030f4ba8390030d4dc031e3c0bb8e822e3807812812e241138c01c0010b38c14c0010538d15c0035538c834e2e0b01e01ce2a97023250e289301e85c00312388840e241300042c04807000414e0a573889540464b388034e1e0b000c1ce080f0004340010938193c001051c2014e0e0f000434c2409000444e084f000520e060c00042c0010b38001ce0009000414 12 4095 5 31 10 1023 22 4194303
def cc_3_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xecdd83a0f02dc389ae1dc0b8160ab0d41a81502a04c4905202211d434231c600a11021081082004008000800 0x3a026c0909839fa5c07e1b001458e781439e85c0010b01401c0010539996ce785901392ce760d39d02c0050739883c0010d000424e604f00041479205000454e624f000520e600c00042c0010b39681ce5a09000414e708fb9ba32e6c4fb9a932e684b81392207e17b9985de6413800c4a00311b83042e5e0f80043a0010db59032baa09b9702544a07b9601d04c0739525c9d093023240e34163828500031101281c3180e38f83c001d1013010e3010000444 11 2047 5 31 10 1023 22 4194303
def cc_3_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009e19839619609228e28c18a16916615875805615225015005005004e14e04c14c04c015c1020e10e00a2005000000 0x862049d684f36801e2e802c80a049d684f17380a6cf13c5cc2480480500380e76025eebe4a5d7893bae92175c23eeb6465d644fbac0994df12606c24bb380fb5a019757026eac04ab940903500f00601d054039d509b27592e048250e8a0d1ccc1800142a02901ce94078003150150087430500010a9d289201f22f73345d00369bd48d2400da2f2734100149bd4492400522ef9241ea02bbd3c556b78a6802949c9e28a00a507a709774d122e980b3d2c144014269df04900508a870107a4817748022e8e03c0a404b9e82a74301c001059d0c5700040a74516c0052c9d100d3a101603e01c 12 4095 5 31 11 2047 23 8388607
def cc_3_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0a3028a09b9c6e019496501844600550c52094414f093814b0d242490120146090c31f907031a08602180054314044c112040510100001 0xf00133bf83c0010f3bf01c0010f1768140848fbb723df1a57bc5952f1453bc4142f0e4fbc3132f064bbc1129f0248bb2121e921780145a00515b9b052e3c13800c4a00311b85842dac0f80043a0010db5b032efa09bbe025a1205a70815dcc53000544ef40f3650340840b01c01c0010603f0140010436324cef09002194c6f01305c824edc933ac23c9c08d37194c001511ab12ceec0f35f834001070750180010501c0100055137112cdc24f000d34dc04b36f93cdca4f0005240010536d93c0010505d814db44f281924db24f00052c17a063ba25eee694bb924eee290bb823eede8cba415e00556801556e6a54b8e94e00352800d46e1450b7213edf84f76c13c0014e800536d864d597932a4a49a701250860fbb703deda0bbb602ded6094050220010740501a178067620160010540041465e0466f93400c4c196824da60f185814ecc8f185024ecc4c36903c6180b20901400e07009014ed08fbb3a32eca4fbb213206a4b80312de8e17b9a052e3813b84842da20fb5a8320d209a6f825ec605bb10156120522d024 14 16383 6 63 10 1023 22 4194303
def cc_3_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xca293c8a48a07a87a07437406295a45a04a84a04434403292472212202011e11e01c1182161141121085042002000000 0x42c058073d425ef4e94bd324ef4a90822a3ef488f7c313eede4cbd192eeb64b7d1125f4248ba685e00516801456e6e14b9104e00312800c46e1810b7383e0010e800436d700cbcf826f3c0960c01e05607675a5cebe941ef05442e073a616c005593cd83ce880d01f01c005060ef814005043a026cf32981fe06ce965b0015647c24b3cb83ce760d00141c4380600141407c0427424ceba901ce8443660739095c003553ca03ce320d01e01c003060ba8140030438aa5cf24941de85ce4057000d547404b3c803ce200d000c1c37006000c140780427223ceb68c3b7140eb24b2709246a60d07281c005113c613c0030d3c493cdae0f000414d6e0c3c0014efe053c295cf085327113cefc0900041423209000414eb44f29d814 12 4095 5 31 10 1023 22 4194303
def cc_3_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1ef03685ac2d606a06c255c19664b02503280920c60e2050c13f21f00d886c02448b1c50228012089004801c20a1020c100002 0xf808f3df924d30093c493cde40f000c2c0c60701781cf8297bdf25208e93bdea4df788fbd2a32f104fbb8932eba4b7dd92500312800c46de20fb5c832f7409bdc8258840781701d6420b3d2240d7c4e3db934ed04b016920dde13000444a420f0004380010d01c030afe090014240030937713cb3c4b000414dda0f20f82c5fa0b3daa5ef6894bd9a4ef649082223ef488f7c393eee04ca7212df624abd8126f5e497a705e00516801456e7014b9184e00312800c46e1a10b7803edfa0f77603c0010e800436d8a0d6d5832b580ba7202d0010a800426d8c09400424b560887401e05a0742223cd884a3d6924b1809022a4cf5653364140be4130004480011101c040dd60f000434f48d33b393c0564c3b212c014482ca834b2c090014440030d3b313c80e0500042c0c0073d01240200f000414001083d0010 13 8191 6 63 10 1023 22 4194303
def cc_3_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1ec0ea1e81b79b22b20a099a39a09a09629229209016d26a156a5605415215205014e11d9182180069003000000000 0xa0b23702630604c0908bdf55177ef9a4fcb341fbc493ed0906758a6fdd14afb828df6c517c6897774122ea80ba00a1680142b73f0559d609a00a12801423740045005089bd80bb5e01121a01e06603a1208f2e781204926cfb02d9d08583278360028680050c80f8183a782e002854faa6d80c44c2eb81278c13cdea07800a0b03300e03201c0924bdf54977ea1277be242fa647de9c8cbc589f773132ebe25bf484940142d002856de807daec0cbe88137d00258ce03c0c40759301e7bd250e1e291f385101809072505c0030a957c13000c24001844078081a6c0d000c1644903c604079f30d7be59a904634ef7a69bf288e7d9118ce813df92275f204dbe389af8a12eee4245ca813400c25001846e2808b3a00f400c1d001836e2a06a0060d3798176ba02236c03c0c00742311e5c102408e4b9f105738b8a862a05c0030b00061501e02872404c003089ef4d70170985c9024 12 4095 5 31 11 2047 23 8388607
def cc_3_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x88308a103a868cd01a0340662c85903206049a9302604c0945282503b0704e01c0362648c811816c28405000 0x81400095000085c80126c8002607ff16c7fe1607fd06c0008680008647fc0607b423c7a72306f903c0028380028346b203000083c0008140009380008347f946c7f84647f72487f62447f51487f414400084c7f30487f204400084000182c7f036c7ef3647ee2387ed23400183c7ec0387eb03400183000084400081400094000084c7e925c7e82507e715c7e61507e505c0008580008547e40507b223c7a52306f703c0018380018346b003032a04c7d526073a1587e115403312075006c00286456f05c00285800285403e050 11 2047 4 15 11 2047 24 16777215
def cc_3_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9ad1b42d0b426798251942328861162580601805c56158160508aa280a028091240900600100000 0x82224882124400284c82004881f04400284000185481845081d26c81c26081b06c00186800186481a06018c0148161303b903c38b01c69b13c8185647cb24c7be24081714881514472704c81404881304470604000084c00081400094800084481145881045480f25880e25480d15880c15400085c80b05880a05400085000282c80835c80735480623880523400283c804038803034002830000854 10 1023 4 15 11 2047 24 16777215
def cc_3_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x88030c0a180430086010c02180418383010406040c080800300020003f027c04f20ddc13b807504b270228840007020e001c00086010000040000000 0x83613083823c00092483813000092c06d03c83623c0028440018346cf03c33a02400082c02001c82b12405003c00082400082c05401c00092082b01083e23e83d23283c15e00295a00295683b15283a14e00194a00194683914283713e00093a00093683513235612e05312d83405e83305283204e83104206c03e83003d6b502a82f02982e02682d02182c01682a01598045f97b45b97645796f45396635f95f35b95835795735394e34f94734b94034793f34393e25f93c25b93a25793825393724f93524b93324793124393023f92523e92323b92123791f23391a23291915f91115e90e15b00295a90d1570029569091538ff1528fe14f8f514e8f214b00194a8f11470019468ed1438e11428df13f8cc13e8c813b00093a8c61370009368c21338b813207b12f6a912e04c12d8b405f8a605e8a505b8a005789f05389105288d04f87e04e87d04b87804787704386604286203f84803e84503b84003783f03382903276902b76102a7550295000274ee02607b02304c0215000174ee0166aa01500184c82725882625400185c82505882405400185000283c 15 32767 7 127 11 2047 24 16777215
def cc_3_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20d70aa074439e14e06701380961cb0258120390044121830c08604302180f46780bc00c486003001410a004822401008392007 0x61242683c0008490a44f00029200041484f278a604b00020a1af03c84e0586420f215c1e0004340008490a80f00021a000424000a5109a0f21481800041c0560380014a80029342782a84e04d09a07a1300903683c8614bd0c094a17d2742f24206b47d0608f61749f42e1324f725b0b64aa1689342c9258580bc00516800a2b42b05285509c0031280062342984285107d0a00f612c1e00043a00086d0940d5504192a182e4f705a0010a800213424825000848a820883940f02a81d84707908c0d14681203581c8424780014921089803683c8444990869017b8a6000548000a880e45021049e00053406c099060531d609c029930525248d680e013818294024 13 8191 6 63 10 1023 23 8388607
def cc_3_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x8798228207e27e07c16a96436216016005c25c05c05c05c05635605605605224e24c14c02922422211a402c020001000 0x88c6bd116d481b9a7436b4d88a4730bc8c53ec9ec4493a88826d10e4d62189744292288409a003128006234418454fb07a0030e80061b4410350018691000ba1fc110d981e05903aab00901b80e43d24c000a490f45021f12e43da506272b8003560006aa03a9508792980035101bc2e43695c057260ac40921b01e43a23c8742610d60f21c01e4378246940290d84f21ac1e000c2c0240380b00721d91f43aa32001a9400351a1cc9f4391323a025c0ae4b61c42f43705206f09d0da1361a81f4188327090550d209a1a00b433815000a48232090bf49e000634000840eb406015808432a388644690c6530002a229093c000a700014d01c8984180407590500aa0814240a001424 12 4095 5 31 10 1023 23 8388607
def cc_3_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc390720602c0180300600c0170ac1561ac0cc980ae15445a8b0141242480808e1182208308600c018011001 0x8970791388f22709844b03c89727912c0f000a1601401c05c03913c8fa2751900155a002aad1364fa268991f092e05b25a0e217a2642ec4c04e86e08512a0fa0cc1939a02a89404d12605a2480a800524302298001d101680844824888f48911c570006aa2af94c001a900035101d4a0436850059040d340d0006161d684c3260980030d00069a44092c05a0380034e220410000c34 11 2047 5 31 10 1023 23 8388607
def cc_3_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20c01bc2bc0b8285a8218017c268a6806616606416216015c25a15a05a05a05625412391e21e01a21a0181069003 0x9340009248ba0148ba02c00081c8c123e3fe2328c015e00295a0029568bf1528be14e00194a0019468bd14207313e8bc13d14612e8bb12d8a705e89a05287f04e87204254103e83503276402a75b0294ef02605f0218b901652001500092430615c000c5405e0108b72588b62548b516c00296456f15c00295800295407715089906005d02000282c3f305c32a05c0028440029448a912c05e01c0029488a902000284407045e89945d8b334988b3418b22498602414fe14d8b114a8b01468af1458ae12e8ad1228ac05d00285a0028568ab0554fe04d00284a0028468aa0450028448a802e8a702221701e05d01d56802407001c8a225c0009248a21508a426c8a326064c16c0029680029640771608a115c00295407106c89916c05b130572024 12 4095 5 31 11 2047 24 16777215
def cc_3_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xe417203805c00dc16a13309980cc05c2ac87544a61510a8814409e14918fd47033801a08a8a5011648b005022020238004000000 0xa880011200029a0004380742591940500029642903c8380600010800031e0005347660509e2090002968005258a909d13810a2041f43a0328ce05d07008a35c0d46b01607427909a0f00021042613c0af2580a20f0002164680200b102119e0802c00846814c8cf2791a4572344a627913c000a5919c0c02bc1046f25e002cb400595a3752946e24e001c9400391a36d2103923e8bc47b1a84fa3689cc6c9328d82631aa4c23509700052d000a581004a400292c699220ea24315017a26c2944004e8730850a20fa18c1ec2583c84106b06e0ca3341729082d000852bdc0960dc11000421000840eca069d700ca7801606102318a4d2108964650148ca27800106232d260006448432780e44b23240a03a23c07a49908e90231d1803994c000a711884c21242603584084a07918a4f0180960004188bc49918891017d1e43293c000a589de09230c0a41b030 13 8191 6 63 10 1023 23 8388607
def cc_3_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xca7ca0c81c61c60c41c40c21c208bc8628417a56e66e06c16825c65c058258058052350150048444244040219416100b 0x8f42b11ce540006a203212c8840b89f61301b8200c69388f82780015123e11c47eb5e002eb4005d5a3f1a903ab4e8e769a0018f63ed1c8006358db4631f45263e4a0800d3d1792720034d46e098c7b92e8f624511c1361e422aaf83d001872c4e0d400618c2a82e83a044ebc06419008c7814487a2580010623d12e000e5487b2780ea4b23cc0a03b15c001a911de5022082e0370508830991e053018c960004188e74b91de9501891e44813c001a591dc0523991e0005248e92780014d18440a0005448e62600014b21501e000420000a491c605238c1600041c8ec47d1d68ca3a8af00155a002aad1d05481d8a747394d8e527c0014e80029b45e9321c625d1c84b614c1f41c83275d0520c40863880b2af0154f10491c09001e91e0272308cb2911785000029a03092c8500989ee0f01ac18278014 12 4095 5 31 10 1023 23 8388607
def cc_3_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x860210283060035c91547550150154014c153014815200d9c3408cc12e14a0628009c125087c61f007421c047001c0060416085801408014 0x8d723c5790240b90248d623c0009280c702891225e002a5a002a569072528f624e001a4a001a468eb2428d923e8e023d8d523c000a3a000a368c72353fe23207a13e91e13d00092d04e12a0c61298471260009250009243fe1218ad05e89d05288504e87504285c03e83d0324f302659502591d01a91c01991b01604e01191016890616000295406712c8ac06c4fe05c07005091413c00095491424807745e90645d001b4d918349001b458fc341000a4d917249000a458dd24191615991515100294d1e314900294521c14191312e9121228b505d8a105556f04d00284964c04500284185802e83c02276001906701190c1548a212c00081891026c002a648a313c07712c90f01407816c00295890b1508aa06c0700608ab05c90c15c06612c00081890626c90b26406523c8b713c00292c90a01490423c00092400095490413000092c85703c00082000092490101490102c00081c90823e90723207815e90615d90514e00194a0019468e814290313e00093a0009368bf13222a12e90212d85603e83b03275f02906502190001656e015 14 16383 6 63 11 2047 24 16777215
def cc_3_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xf44f40e48e40de3de0cc9c44c40b48b40ae3ae09c98e78a28628418218208207e27457026c235c3402292201a418100c 0x118caa10d12c4fe0b8e68142459360016640772580054a078c9200152093d03121e0511d4b645506c93b0c122a9b000b32233a3c002a584384a000a9203b9209390312140510f8a20db12c4fb098e121023e92e000e540752580034a05e492000d209360311e6051148ae44105c9340a11f29700072a22123c001a583704a00069203a9209320311dc0524792020a1340e82589ee0f1ad4183b40284f40480010f24a40e00053c3110292560524a80a49584c92a07925a5724b0a627a93c929048001050450920004246d3078b520501e51f48f23d9132bc00556800aab4841528f729c003528006a34761428d427c0014e80029b46093292f24d25c4962b82f44f05288609d0ec10a1741f41f03292805d24e0a64981135a0214f402cafe056369260006440792780e44b000294040124000a412480623240a03d24c4292990921324882005d81491e6991b09300032220c23c000a581d44a0002920391207670709e60d24800c461814 12 4095 5 31 10 1023 23 8388607
def cc_3_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3a1e0b80dc770be296a4290a0680a0262982516e9b06c1b06c1b068528481113c8f0384e01a006 0x92400095c00085000085495e26c95d26095c16c00096800096495b16095a06c9590608dd13c0029380029348bf13086003c83303000092400093400083800083c95646c95546495424895324400094c95214895114400094095004894f04400182c94d36c94c36400193c94b13894a13400193094903894803400092400094c00084000084494625c94525094415c00095800095494315094205c9410508db13c0019380019348bd13085e03c831030 10 1023 4 15 11 2047 24 16777215
def cc_3_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0340cc6d6b42d0b06c095e509064088a11805795c17058560581425013126890240902409020408 0x283c00294c97f14897e14400294097d04897c04400185497545097a16c00196800196497916097806c97706018d12444e13c97303043712c69a03c9755649742489722448fc14c9711489701448e814088b04c86e04000092400094400084800084c96e45896d45496c25896b25400095c96a15896915400095096805896705400282c96535c96435400293c963138962134002930961038960034 10 1023 4 15 11 2047 24 16777215
def cc_3_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07817c01e00f007413905c80e40710760bb00d02660b301980ca0e503281901ba3dd02d0760261407a43801c00e0060400c000 0x4d012499f0b933c150006224c683c99c25d336488254174cd02d9960893180b26580a4cc1249970b932a150250264c583c9930b8005150250260c303c98f0893180d263c0a4c60149912493201726382a4c684c98b0880010d04941605e9241250780010902f4920004149ca4bd39094a71d274e2a429c447d3868ca704af4df9529bd29d3765082f89f4dd13d98825b30e4aa6e0934db1259ad24935817a6a82ecd305c0028b400515a6902a8014549a20a534213a67426ccc84c00189400311a65022800c4499208425e0fa6281e89183c98905d3100b4cbc0f4c381d001e9e005d2c007a3d32b43000c9e00592c00323801643000c7e0038ec0031b800e33a5f29e00552c00aa3d2c943a5227e0034ec0069bd24133a4725f4844b800295800527a4024747848a8d82780144b00288f45c10e89c1f800c3b00186f4360ce85017d0802e9f605b3d207e7640dce5817986026003130006ae4c21589832a80035426082c4c0854 13 8191 6 63 10 1023 23 8388607
def cc_3_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42e3b82c29d6709866090a408c6308c221882208814e501403d4f03c0f02d092114400100000000 0x4df14c9b12780031126f092000c149a70b800515266826000c4403a0693720b04901e4db82c9b54713649326d0a74d99429b127d3604c82bc970571229ab09b34a1166801eccc03511e05d3220b66bc0f4d701d9ab24800515267c264cb8449900793524ba6a09105282e9a705b32c0d263c164d29240a40b933c132654224c703c0a40b9346130006220f803c 10 1023 4 15 10 1023 23 8388607
def cc_3_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xe21e20e01dc2da1a5ba219c39a19819239018a38628608038007c27634593c43a13432c42a12431670a60a0043040002 0x1cc01e38183c000868db20902f4084f425e9e74a53cc93a795214f223e9e3464d6c4fa7889ecf092e9e025b39849661c914ef85e0028b400515a778294ee84e00189400311a7702137203e9db07adb00f2768134e60250bc03d30e0766d4084ec348001e893680426cc104d90109d56b8005d526c4084d802050e2600014a02f41428623c0bd020a144c0002944e802800085817a071b641e00042c0bd0393ae97800b2d0016569d64a53a893800725000e469d3484a208f80031d00063650f4653a44fa744994e612e32f25b39e0fa7381ece682e98905b39a07a7300ccdc0129b602335a042708ae4da14c0028a825a0b04b0164e492412b0780050926f8a64d893c0018882540b04a4164e31241280780030902fc9e05792c9a90b800515267026000c4412707815c4926a02e00145499b0980031104c01e4e115c9b429800515270092001414 12 4095 5 31 10 1023 23 8388607
def cc_3_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42da02d01641b205806c015c1613af05684b405a02d01680b015802b05580a425200d7058428110107043021020608204004000 0x140097000b2a4ffa4c001c880da0914280a001434001868003d3c00ba5800f47a0d68741893c00b25801647a0b4874148fc0071d800e37a0946741053c00aa5801547a052874084fc0069d800d37a012673fc4be7f495cfe1279fb2473f413c00a258014479f90873f00fc0061d800c379f706600109c002130004259ea03f3c406e7380bcdd0138362610708f0002920014440018680da0f0002124faa3e9f44653e657800aad0015569f22a53e2538006a5000d469f028506e4f80029d0005368352641784ba62096cf785e9ee0a53da13a7b0214f583e9ea07b3c20aa78014ce682698804339a05a7680a8014446e2058dc20f00061a37002c6df078dca0f1adc9e36d83c088069372051b681e4db824 13 8191 6 63 10 1023 23 8388607
def cc_3_80 : Nat → List (Nat × Nat) := unpackCursorV4 0x95125409309e997611b0a68118865f0d74235a0cc23204c8009a424009001830600141050010104001000400082020008002000020000000 0xa1f03d00183500082d0008250018209bc010001a3e001a32a2114d00194a00194600194500193e9f713d9ec12e9bb122a2605e00285a002856a2205200184ea2104d00183ea2003da1e03ca1d02e9dc02aa1c02699202200181e00181d08823483613006d0240bf01083612d12712500284a00284600183a0018360008260008250bf01a84d01650c23c03a1346b702850a01450c12d6db1250008260008256b701a53e01608813c9d002400081403a23000083c000b5e002b5a000b56002b52000b4e001b4a000b46001b42002a5e002a5a002a56002a52001a4e001a4a001a46001a4200093ea1a13da1913c000939000935000932a18131a1713051012da16129a1512583512100285e00285a00285600285200184e00184a0018460018429eb01e6b601a9cf0160be01200082600082553012c001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092ea1312d00284f00284b00284700284300183f00183b00183700183300082f00082e00082b00082700082300082254301fa1201ba11017541013001c54a0f038a0e034002824001824a07018a06014a03018a02014 14 16383 6 63 11 2047 24 16777215
def cc_3_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7047699d027401c827105c0150813824e013024c0120448011822d64ac22b00ac02908a0127041e007001c007001c0040c0820008000 0x83623c83813c50c23c50e13c53e03c0ae010001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092ea3f12d00284f00284b00284700284300183f00183b00183700183300082f00082ea1702da3e01f9e301ba3d0179c3013001c54001b540a44549c20100a415c00285c002c5ea3545d002b59a3b351001b4da3a349001b45a2b341002a59002a51000a4d002a49000a45002a41a3915d0029559d714da38149a371459f214100292e00292200285a002859002856a3505100284600284500282e9fa02d9ef01e9c1012000854a3203ca3205c000834a3204d00284500082d0008250028209c0010002a3e002a32a3515d00295a00295600295500293e9f913d9ee12e9bf12200285ea3505da3404e00184a001846a2204200283ea3303da3103ca3002e9de02aa2f0269a202200281e00281d002c54002b440943449be01009414c00184c001c5ea2d452a2c35e002b5a002b56a2b352001b4ea2134d001a49001a41000a3d001a39000a35001a31a2a14d0019459d413da29139a281359f013100192e00192200184a001849001846a2104100183600183500182e9f802d9ed01e9bd012a2503ca2402ca23024000844a1f03ca1f04c000834 14 16383 6 63 11 2047 24 16777215
def cc_3_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xe507940e5038c2e00f19ac603180c603180c213041a572940a502940a502844a0068009e0a6c381697645c056c1541d4432b98a810690006 0x2aa50393ca5c0780054828181e4e4820a5e4ba00596800b2b001655002c7c0058c800aaf52f15da5d29c003528006a3526942002a7c0014e80029b001532002a5c0054b400a1f50283d9e70533900867c80ed2d819a5a02b3440469582e0014540940994aa0f00069e52c35e002eb4005d5a95da9000f4ea4c69a0018f40071c800635001c62003528006a4800d46a4c2820034d80069a800d2e001a4545413400622cea03da540734a60d677018800c2ea0405b3cc06671c08d2813c000a6949e0629380a000544a032794960f00069050103c9c604149893400725000e46001c8a0038f80071952895e002ab400555a934a9000d4ea4c29a0034f80029d000536001a640034b800696800c3ea0107b3ca0a671410cf801da4a0334920566480880165e002cb400595800b29000e4e001c940039180072100063ea4147a00557800aad001556002aa4003538006a5000d46001a840014e80029c800536000a654824c68fc98000526000a4a0010fa8681ea8802d0bc05306e094cbc10cfa81d9e40333a4056710088588180b0030a188f2918ae001554a452980035114389e0578288364790704f21341e000f4f001e96003d1c007a180064f000c9600191c0032180063f000c760018dc0031980154f002a9600551c00aa1800d3f001a760034dc0069980052f000a5d47e4b400a2780144b00288e00510c0061f800c3b00186e0030cc0021780042ea1905b48807e7100dd218179e40260014d000b2f00165a002cac00594800727000e4a001c8c0039080031f520a3da3f4780018e80031b000635002abc00556800aab001552001a9c003528006a3000d42000a7d4824f40029700052d00087d4300f67d016cf18299d104b3860860d40e99781950f02a1780440029300052550c05b0700960d80ea87015 14 16383 6 63 10 1023 23 8388607
def cc_3_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xe303c4077826e81d909ae0b580dc1eb8016c0ad40da01b1074a3132ca6004c009801281250046088c01180228142064284840108021003a10700801c 0x336020335010a7d35c002b540008383340103330205801300009286ad0280008100008200bd010020010a7f25e002a5a002a56a7e252a7c24e001a4a001a46a7b24252123e000a3a000a365eb232a7a13ea791326ae12e03812d9cf03e9da03282e02e04d02d000829037025a7802200082100082082e01e6bf01933b01235001133001000b124a7602c9a713c99a13c03a13c00092c0008149ba24c82d23c50223407f13ca75134a7406c002864a7305c00185412e04ca7202c03801c001c5f002c5b001c57b03453000b5f002b5b000b57002b53000b4f001b4b000b47001b43afd25f002a5b002a57af8253af224f001a4b001a47aed243aeb23fae823e000a3b000a37ae6233ae2232ae115fadd15e00295b00295a002957002956adc153ad6152ad514fad014e00194b00194a001947001946acf143ac6142a9913fa1413ea9213d9f613c00093b00093a000937000936ac313583f12f82912e77512b76a12a51912750112634f12332e122ac105faba05e00285b00285a002857002856ab8053ab2052ab004faa804e00184b00184a001847001846aa6043a9c042a9903fa9703ea9203da9102fa8502ea8202b6ab02aa81027a77026a7102307c02200081f00081e00081da6e03ca6d030a0f13c00185c00284ca6b03ca6812ca6913ca67130a0e02c001c5d002c5a001c56001c55001c54001b5e001b5d001b4e002b4d000a5d000a55000a4d000a45000a3d001a39000a35001a31a5713da6f139a6c135a4d13100192e001922a3b05d002855a2d04d001845a2b03da6a039a66035a2203100182ea0d02d0a405ca6304c001844a6203c00294c002c5ea5e45d001b4da64349001b45a57341000a4d002a49000a45002a4100295a002959002956a5e15100294600294500292e002922a3905d0028559d704da61049a600459de04100282ea0802d9e80199ca011 15 32767 7 127 11 2047 24 16777215
def cc_3_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7029428f5a3818d061c686058a4620188062018804f4d14a440504341010014000fc13e04f803d04f403d007211b045c40f2014a0404004 0x3080d0008000e3e001c64003528006a3000d3e001a650624b8cfc9155285e0028b400515aa8429000c4eaa009a0030faa7c1ed4f02e6b005553a09822811000c1e00183a0010d00021a54da4ca9a480001520002a20005340008380010d000b2f00165a002cac00594800727000e4a001c8c0039080031f54c23d000a7c0014c9484968a31295f224a0e448400a2f00145a0028ac00514800627000c4a00188c0031080021d00043900086c0010caa6018d0983000084c0010941b00f02181a50902c1ca04aa58af00155a002aad52a54aa50a7000d4a001a8d5265080029b00053583025cedc4a94209319f12200086c0010d40021a00041e00083b3d4531db09c19e93006b2580014a149492000520a840700fe0c164812000418074478001490002140004180008300051100061a54823ea8f46551c57800aad001556a8d2a5518538006a5000d46a8b2840e64f80029d0005360722641d44b81fc96d4505ea890a551013aa1c214f583e989064eda0a9dd814a828260d104209a076a180d000419000830a0a0580dc0a800411a760481104f0002923568240008293c49320bd1e282234a84278d5c4d1b8c2654182c0ea03939c5301ac9e0005385252680014c1dac9419c920080078d5c0a29d41019c010a80690003d100022419b810 14 16383 6 63 10 1023 23 8388607
def cc_3_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x900a3c18e06341689598260197c15f017815e0170246591023a28e023800dc13508d013304c810d942c20518140050014005000830104001 0xa04543460100a015c00285c000854002c5eab745d002b59ac0351001b4dabf349001b45aad341002a59002a51000a4d002a49000a45002a41abe15d002955a7f14dabd149abc145a8d14100292e00292200285a002859002856abb05100284d00284a00084900084800284600284500084100282e00282283401e34501200093c0008349f924cab716c002964ab904c00282c00281c000854000834002820344010002a3e002a3200295a00295600293e00293283312e34312200285eab705dab604e00184a001846aa104200283eab503dab402e6b202aab302609d02200281e00281d000944a1f13c001958ab115000194c0009480019440009409f813c001858aa0050001844002c54002b4400083808c34434201008c14c00184c000844001c5eaaf452aae35e002b5a002b56aad352001b4eaa034d001a49001a41000a3d001a39000a35001a31aac14d001945a7c13daab139aaa135a8b13100192e00192200184a001849001846aa904100183d00183a00083900083800183600183500083100182e00182283201e34101200093c0008349f724caa015c001954aa704c00182c00181caa403caa302caa2024000844000834 14 16383 6 63 11 2047 24 16777215
def cc_3_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2066988f2e3818e023808e023026a89984660198066019414d6108b42010804200f843d04f403d00ec21988601180038a0c0808a0008000 0x285c002c5eadb45d001b4dae0349001b45ad3341000a4d002a49000a45002a4151714dadf149ade14583b14100292e00292200285a00285600284600284500282ea9602da8a01e0c5012adb26ca9524cab914c00094400292cabb06c00286400081c0028180008140028100009540028200c4010002a3e002a3200295eadb15dada14e00194a001946acb14200293ead913da3113c00093a000936002935002932ad812e73512aad71261fd122ac205d00285a00285600285500283ea9503da8902e0c302200081d00281a002819002816000815000814002811aca150001944a9413c00184400184cad435e002b5a002b56ad3352001b4eaca34d000a3d001a39000a35001a3151413dad2139ad113583913100192e00192200184a00184600183600183500182ea9402da8801e0c2012aca25ca9324caa714c00094400192caa905c00185400081c001818000814001810a2513cacd12cacc1240008140009440018200c1010001a3e001a32ace15e00295a002956acb15200194eaca14d00193eac913da1e13c00093a000936001935001932ac812e70a12aac7126199122ab104d00184a00184600184500183ea9303da8702e0c002200081d00181a00181900181600081500081400181100093c000a3e000a3200093ea9813da1313c00083eac503dac403c00081e00081d000954a3213c002968ac216000295c0009580029540009509fa13c002868ab7060002854001c54001b54 14 16383 6 63 11 2047 24 16777215
def cc_3_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xd10b08fc00af82bd06e44ac36a82a906a40a60e902953e4c2910a4018c11fcd7e05b12690da0144910823048b042a08a0204900040000000 0x55300022028b95cb022b1602551cd4a850413c77425069c482af836001464a7f0b95fe162bf82a3590506bc05019c0829709e000414002a4019a08281c9e001520a0607869a0800020850294c7732706984c20ec9657e128afb2483fa481aec1c066030a8d0595f40a2be41204e820a552780010500069e57a85c0028a81181300069e0004305142995ee522bd8a2385140a04278ee44a0d2c9055605c0018a94f8132bd0245798446b0080d740a032c1052593c0008280034803281050193c001a414040f0d2810000410a01298ee24e0d249841c92caf12515e04906649035c8380c90615160b2bbc1457702408a0400014b2b952050d14c5102795064e2bb09a19793083e258ee04a1434921a41205210781d40e01cc1a01c030a90058b560a29e812064020127278b3c0b00020a41b23c000c7d5ca8f400aaf00155a002aac005548006a7000d4a001a8c0035080029f54d93da192780014e80029b000535a4425d5d44aaba4934f21220028bc00516800a2b00145200189c00312800623000c4200087d5360f56b01706402a8d404cb560880020f00041d000a4018e082b95a650c14c83d278ede4e142c9a1a39308352594e44a2b9c9205e120a8f078d700e29e41a0630300720580700a17ac1207502050c27906c4b01d01a2c00246db2780010514311e063810000c7d5ca8f400aaf00155a002aac005548006a7000d4a001a8c0035080029f54d13da172780014e80029b000535a3e25d5c84aab8c934e19220028bc00516800a2b00145200189c00312800623000c4200087d5340f4ff81735c02a58104c18c0880020f00041dadb2c0005552a589e001454 14 16383 6 63 10 1023 23 8388607
def cc_3_88 : Nat → List (Nat × Nat) := unpackCursorV4 0x82563ca91e402f1816dd6326916a528d503d921ea04f40277063b80184b09e484e8127008e0b020a00f02078003a041b040c030600030001408030e01010060403000003 0x1b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092e00092b00092700092300092200284f00284b00284700284300183f00183b00183700183300082f00082e00082b00082700082300082284701fb2201b527017b1f013002a5e002a5a002a56002a52001a4e001a4a001a46001a42000a3e000a3a000a36000a3200295e00295a00295600295200194e00194a00194600194200093e00093a00093600093200092e00092d00083e00083204d02d03802903702512002184601d6ca0195260153570116cb03c114124001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092e00092b00092700092300092200284f00284b00284700284300183f00183b00183700183300082f00082e00082b00082700082300082284601fb1c01b526017b1b013000a3e000a3200295e00295a00295600295200194e00194a00194600194200093ea9813da1313c00093a00093600093506b12e04212a52512635612200285e00285a00285600285200184e00184a00184600184200083ea9803d08002e03802a5920260ea02200081e00081d001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092e00092b00092700092300092200284f00284b00284700284300183f00183b00183700183300082f00082ea1302d98901f32f01b9da0170bc013001c5f001c5b001c57001c53000b5f000b5b000b57000b53000b4f000b4b000b47000b43002a5f002a5b002a57002a53001a4f001a4b001a47001a43000a3f000a3e000a3b000a37000a33000a3200295f00295b00295700295300194f00194b00194700194300093f00093eb2413d00093700093500093300093284512f77912b52412735512300085f00285e00085b00085a00085700285600085300085200084f00184e00084b00084a00084700184600084300084200083700083600083500082fb2302e00082db1e02c00082b00082a000827b1d026000825b1a02400082300082200081fb1901e00081db1801c002a5e002a5a002a56002a52001a4e001a4a001a46001a42000a3e000a3a000a36000a3200295e00295a00295600295200194e00194a00194600194200093e00093a00093600093200092600092500083e00083252102d0030295ee02500502184401d6c601951d015354011016018015018b1515c002954b1414c00194451e13c014028001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092e00092b00092700092300092200284f00284b00284700284300183f00183b00183700183300082f00082e00082b000827000823000822b1301f35401bb120176c6013002a5e002a5a002a56002a52001a4e001a4a001a46001a42000a3e000a3a000a36000a3200295e00295a00295600295200194e00194a00194600194200093e00093a00093600093200092e00092d00083e00083284302d77802951c0250e702107201d00501952001500301184213c060010001b4f001b4b001b47001b43000a4f000a4b000a47000a43000a3f000a3b000a37000a3300294f00294b00294700294300193f00193b00193700193300092f00092e00092b00092700092300092200284f00284b00284700284300183f00183b00183700183300082f00082e00082b000827000823000822b0f01f77801bb0e0170e7013001c5f001c5b001c57001c53000b5f000b5e000b5b002b5a000b57000b56000b53002b52000b4f000b4e000b4b001b4a000b47000b46000b43001b42000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f000a3e000a3d00295f00295b00295700295300194f00194b00194700194300093f00093eb1613db1113c00093b000939000937000935000933000932b10131b0d13000092f00092e00092b00092700092300092200285f00285b00285700285300184f00184b00184700184300083f00083ea9703da1003c00082f00082e00082b000829000823000822ac302184001f77701b51b017352013a6b13c000814a6812cb0a13cb09130a0f13c00185c00284cb0613cb05130000830a0e02c001d64ad314cb0b148b08144acb140a0d13cac006c002864aaf05c001854aad04cb07048b04044aa1040a6213c00081400294c0a005cb0004c001844 17 131071 7 127 11 2047 24 16777215
def cc_3_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xb106b05aa0a39c8e023418d023018a0a24189021c2870218186021418502101820a0418005f04790d79b35a4d012a281a406001800600006 0x14c41629813cb3f0b967c1300021e29582c5302780010f2d2daf00175a002ead694d4ad25a7000f4a001e8d690d080031eb5b239000c6adac8c6cf09f50913da1525d3f84b6d1c2f5a2852b4409d68410acf41f2a183db4105d68008acf40f59e019b3302566204400a12000c2483647909a0f21481e59a03c84e0596640f215c1e42a03c00084909e0714c80e29881cb2b4b96549300021229801c84f078a600b00020a59d25eb394a567093acdd2141aa3e9fb47b66c4facd49959492db2825566649acc492d9805e0028b400515acbc2959704e00189400311acb42142883eb2c07b0960f150c1759482da1203d650074007a780174b001e8f7ecd0c0032780164b000c8e00590c0031f800e3b000c6e0038cefb8a780154b002a8f7cc50ef689f800d3b001a6f7a04ce85097d8c12e9f625b79613c00a25801447bc00877720fc0061d800c37baa0677520bee981700042b00084f74808ee78115c101fb4c03767605ec9c09800438000a6c0014d6c941b000435ac40680010b400212d4c01e00083b42607000b2f00165a002cac00594800727000e4a001c8c0039080031f00063a000c6c0018c800aaf00155a002aac005548006a7000d4a001a8c0035080029f00053a000a6c0014c80029700052d00087c0010ca11c16bbd02952704a1da0841340e83f01903702a1d404402c9259085c0028a96401300062207703c 14 16383 6 63 10 1023 23 8388607
def cc_3_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d02585242920470a3811428a04502280d506a03501888c406202d106423001410a004041c10e006042821400808208082001 0x5af14cb5d2881f20782c0095ad14c5312796b05314c49e5b294eb6429b6c6532d88a2db0142b5f27d6b84f6d6c9e5ac935b57264a5e4bad589687c02e0af0456aa05ad500ada884c0018883d20f00021a5a705c0028a82fe0f00021a5c025eb7f4a56fa93adf12150b23e9fd47b6f657add4a95ba14eb6e2856da4fadb0995b492eb6625b6a64b2cf092d94122b520bc00516800a2b5a8052b4f09c003128006235a684212107c0010e80021b05f032a1104d6780955040f59401d74a2780014d1c7c9e000534002c9168c0b00071c5a182c6d74600010f1add1c29902c 13 8191 6 63 10 1023 23 8388607
def cc_3_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0d2e8339954a24320893d1d2da6c345a0c252248f6783c170b058219006422090400400 0x298a30b732816fc4d00061a5ab92cb60280a64112de4165bca4c5322996ee4f2de92e5bc03cb76058005052d5c98298834b720596e48f2dc0a629893cb734996e20f2dbc16000c1453024017e0c04889e29802c0008296d6572da8a629e13cb340296d0972d9d26599024b5e2796b44d03e80f0588125322996ba4f14c8a65b093c 9 511 3 7 10 1023 23 8388607
def cc_3_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xf13770780f9c9c42e106e0b6c1b40d90690f249900c80218b0817a2bd01e80f407a0361da82d015c32d056029470b00404086001 0x7a7800f4b001e8e003d0c0032780064b000c8e00190c0031f80063b000c6e0018cc00aa780154b002a8e00550c0069f800d3b001a6e0034cc0029780052ea1725a00513c00a258014470028860030fc0061d800c370018660010bc002175d182db8303f74006ee7c0bd9a813b65030005552e58a65c9144b8d2796564b2d901459f81451225d4004b6e20175c2822b6b0356d0066d8c0c59f816b2b022a8a572e54a65c8944b8c2796c40a2d840c2a295cb992980035115449e5b0028b5f0316bc062d740c5cb15cb952a8003512e2c9e59512cb5c05167c051444974ff92db8705d70808ada80d5b3819b5b03167c05aca808dad018b922b9722551510a65c513cb590516b0062e3cae001554544298a9a4f2d5c145c6a5cb8c4a9716932e29225ab13852b2480010903e80a07c8140f824971017000a2a5c384c001888a800f02c40c05801850c47970a57000aaa5c214c001a88a7c4f02bc1428823e9fe47b73a57ae70aedcd95c002ab400555ae68aa801554b982a572e53ae50a6dc994c001a9400351ae40a2800d44b8e284a924fae249eaa313c54125d6524b6e181f5c1832b690556cc0a6d4c1459e826b2904367a05a8440aa99340b7a2a170251000a225b012c 13 8191 6 63 10 1023 23 8388607
def cc_3_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xed03ac2eb03a42e9033dacc0f300cc03300cc03204c707142c406e8ab906e40b31ac429181a6867098c439a8e01149028a0a00280031c003 0x5df238000c697784f00060a5dfb5e002eb4005d5aef5a9000f4ebb269a0018f40071c800635001c636924f6eec9cddd135b8e2620034ba81096800c4a00189200311aec820800c3600186a0030b8006115ba01ab4402d6e64a1510225d803cbb60780010d2ed4165da0240008880010900060e5b9028bb047a0038d680c950bf9260018740030dadc4155a182600183c00304adc00c5d715c002aa8a88532eb49e5b78280018314068e00031a5dc24d001c8a0038fa8051edd914d001a94003518006a2800d3e001a656dc4aad08935db85e0028b400515aecc29000c4ebb209a0030faec41edd783c0008740010d80061a8004340018657580bad34155d5826b2d0440030780060e80175a000eac003d28003a300063ea1a47a00557800aad001556002aa4003538006a5000d46001a840014fae949eaa092e6b625424249950c9100145e0028b400515800a29000c4e0018940031180062100043a0008720010d8002195d2831ba306170c0badb4155a0826b360440010580020ab5b93c6d707817e8f049c9e09103c0f8020003d3c007a5800f47001e8600193c0032580164a000c8e0019180032180063f000c760038e80031b800636000c6600553c00aa5801547002a860034fc0069d800d37001a660014bc0029750c92d00289e00512c00a2380144300187e0030ec0061b800c3300085e0010bae8c16d9b01fba803774e05ee1809800424000c7d4308f400aaf00155a002aac005548006a7000d4a001a8c0035080029f5d293dba32780014e80029b000535b8325d6d84aad009359a9220028bc00516800a2b00145200189c00312800623000c4200087d74a0f550c1705f02a6d604ca820880020f00041d6b725424449800a250014460018740030d82fc1536b82600082c0010542fc9e05792cba20b8005152e8426000c44122078d6e8f1b6c9e36b83c 14 16383 6 63 10 1023 23 8388607
def cc_3_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0027049c026437981e407901e017609d027401c047001bc1566558056015025400e9a370cd813600d023304a4a2804a0022188020080000 0xbe0238000a34bdf038bde03454434000193cb7e018001c5ebe2452be135e002b5a002b56bdd352001b4ebd634d001a49001a41000a3d001a39000a35001a3100194a001949001946bd614100193600193500192ea0a12d001849bb8041b4903dbdc039bdb035b4d03100182e001822b7d019b38011bd813c000944bd413cbd414c000924bd423d001a3500092a000926001920bd624d001a4a001a46001a45001a3ea0923dbd915e00295a002956bd715200194ebd614d00193ebd513dbd313c00192e00192d00183e001832b7c029b37021b8e01dbd2019bd1015b2d011bce13c002814002c5ebc945d001b4dbcf349001b45bbd341000a4d002a49000a45002a41b4b14dbcd149bcc145b9814100292ea0812d00285a002859002856bc905100284600284500282e002822b7b01ab47016b7a128545054bc603c00085400082400281cb79028bc624d002a45a0712a1e912600284a002846b7802ab4602600281e002812b7701854515cbc414c001944bc313cb76028002818a07238000a34bca25d002a55002a3ea0523dbc915d00295a00295600295500293e002932b7512ab4512600285ebc905dbc804e00184a001846bb304200283ebc703dbc503c00083a000836002835000834002832bc202eb5002abc1026b2f02200281e00281d 14 16383 6 63 11 2047 24 16777215
def cc_3_95 : Nat → List (Nat × Nat) := unpackCursorV4 0x810a0407a1de027801e007801d82519540150013c14b112c04b0120328809822600902240080420007c10664141050010100100000000000 0xbf414cbe413cbf325cbe324c00195c00294cbff13cbfe018bfd014a0f238000a34bf913cbf8130001c5d002c5a001c56001c55001c54001b5e001b5d001b4e002b4d000a5d000a55000a4d000a45000a3dc0123a001a39c00238001a36000a35000a34001a31bf215d002955be214d001945bdd13dbfc139bfb135bd713100192ea0d12dbbd03dbfa039bf7035bb303100182e001822001b44bf4018001c54001b54bf5238bf313854545000294cb81018002c5ebed45d002b59bf2351001b4dbf1349001b45bdd341002a59002a51000a4d002a49000a45002a4100295a002959002956bed15100294600294500292ea0c12d002859bca051b4b04dbf0049bef045b5004100282e002822b80019b3a011000954bea13cbea15c000924bea24d002a4500092a000926002920bed25d002a5a002a56002a55002a3ea0b23d00295ebed15dbec14e00194a001946bd714200293ebeb13dbe913c00292e00292d00283e002832b7f029b39021b9801dbe8019be7015b2f011002b44be4018002c54002b44be5238be3138 14 16383 6 63 11 2047 24 16777215
def cc_3_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xe203c4038807100e00590631816281ba177402dc1db80b5056a02d00d98191451a122c145808b0116021c2430186010c02101361813b21e100078000 0x854002928c1b028002a5a002a56002a3ea9523d00293e002932c1f12989a12100285ec1e05dc1d04e00184a001846c0804200283e00083a000836002832002826002825c1c01e73601ac1a0161fe012000a34000820000b44c18348000b44c1725c001a54000a4c001a48000a44001a40c07050001844a94030bd8238000a34000934000b44bd424800194053413cc1535e002b5a002b56c14352001b4ec0734d000a3dc1323a001a39bd3238001a36000a35001a31c1214d00194a00194600194500093d00193a00193900193600093500093400193100192ea9412d54c03dc11039c1003585303100182e001822c0f01987f011c0715ca9314000183400181cc05024001814be003c000834c0a01cc09014000844001928c05028001a4a001a46001a3ea9323d00193e001932c0c129872121c0b05e00285a002856c0805200184ec0704d00183e00083a000836001832001826001825c0601e70b01ac0401619a012001c5f002c5b001c57c9d453000b5f002b5b000b57002b53000b4f001b4b000b47001b43c9c25fc9525e002a5b002a5a002a57002a56c94253c8e252c8d24fc8324e001a4b001a4a001a47001a46c82243c7b242a9923fb1923ea9223dc7615f00295b002957c6d153c6814f00194b001947c5f143c5d13fc5a13e00093b000937c58133c54132c5012f5ed12dc4c12bc3c129c3b127c2f125c2b1238b8121c2805fc2105e00285b00285a002857002856c20053c19052c1604fc0e04e00184b00184a001847001846c0d043c0304200083b00083ab24039000837000836a99033a14032a920319f603000082700082600082586201f84801e78e01b77b01a553017529016377013358012001c54001b5c002b4c000934001b4d002b4a001b46001b45001b44bf524d002a45be523d001a3500194d00094500293d000935a0f12abe0126 15 32767 7 127 11 2047 24 16777215
def cc_3_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1128017a99c0a6f05bc06e05b806d05b406c05b00690da0168011e147011814210e883808dc12c2cb002c00a822a00a4128041a20210002 0xc3f15c00295408b13c000814119124c4b25ec49252c4824ec46242c4523ec44232c4315e00295a002956c41152c4014e00194a001946c3e14208713e00093a0009360ea13207212e8bb12dc2205ec1f052c0f04ec0c042a1203ea1603286502d78202a53902655502552c02400081d78201a005019c3d01600081500081400301114624c5f312cc2d12000084c0430480008440e50409fc03085a01c52a014000844000834002a48001a3803b23000093c00083c00083cc3a35e002b5a002b56c39352c3834e001b4a001b46c37342000a3d038239000a35039231c3615ec35152c3414ec331425f313e52113dc3212ec31122c3003e00083d00083c00503900083535c032003031a1102ea1502285901e86401d55401535c012c2e13c8ba12850a0300008280008108bb238c2d23486314c52113c9fb04078102835b020c2c014000a34000820000c54c2a358000b54c2926c002a64000a5c002a58000a54002a50c1e060002854a96030000c54bea25800295053714c002c5ec1e45d001b4dc27349001b45c14341000a4dc2624a002a49be9248002a46000a45002a41c2515d00295a00295600295500094d00294a00294900294600094500094400294100292ea9612d55004dc24049c2304585604100282e002822c220198a7011c1e16ca9514000283400281cc1b024002814 14 16383 6 63 11 2047 24 16777215
def cc_3_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60a912a20a80278a1dc1654984460057433990d052f14b0320307c11e0468410283c10f003420c043000a08202041010004000040000000 0x59e2580010501c91e01c238087468a428c315ca02d613cc452718644d23049850d0405430598bc0a31441235b02085d038f0e0614fc0a1b101059e24017e0c213498000528002eb4001d58007a5000746002cbc00596800b2b001652001c9c00392800723000e42000c7d5368f40029f62b93d8c125ab564a451c92ad61210028bc00516800a2b00145200189c00312800623000c420008740010e40021b000432a9b0634320c000213000425b8603d8b806b16c0b5d40120008398ae9316091e622238c314687fc8c14849e0751380392680e44c28602042e02c786050a7a090d84102a081cc590318580502f808044a3403b268d6e0802fc0835b83053e2600014a031c1400165e002cb400595800b29000e4e001c940039180072100063ea9a47a0014fb15c9eac112d0c6252dce494ff89080145e0028b400515800a29000c4e0018940031180062100043a0008720010d80021954d031a1706000109800212d9a81ec560358aa05ae80096279285f52494000c1e140c1b0010c4e250be84927fc183c201835f0200da4c00029400041cc534d80059931492e000e545564980e48f31349c2f99349fe0818a2091e0c0c1ae81001602002a04313d2e62724cc2e2480280431351e45da305f22693fa10216c1629d0240008380860600020a0728105370980054931280a29a03c001a4988e0514c0160004140894780014900021245d014c422980035102789e000414 14 16383 6 63 10 1023 23 8388607
def cc_3_99 : Nat → List (Nat × Nat) := unpackCursorV4 0x870c382182e166f0b705b80d635e6ad8d682aa5540a7953829a14921c44dc26c1360198c99a4632208e947022e51608a84448011 0xc680030b32052f00165a002cad9009480072763fa4d001c7d8fc8f40069f000d325f625b8fa4a71f092c5e9210018940031180061f000c3200184c0030961780f1b8812002a48001172f392000054c0028998749731e92c63ca546004a18964a30d8922a805cc780b18ee151cd82850403078d0306e004148caa63a13c36f0406dc0431d1ae04f234a07040f18060db4081b60105234b98e49300072200152836b0200010f281c18625128bc30600010a000a0863ab6c002ec98928e30d51a63994c000a898e24f31049c6381348bf26140a101e2c141b50208560398de0631b80a0ff010001a48001132ef11800053c0018798709331b124635a445f64818904a30d0922a604cc6a0918d2111c2c2050203078a0306d2041488a263313c3680406ce043199a6045a34a03040f12060d98081b2810c644b800595148926000d283640200010f280c18623928bad0600010a000608633b5c001ea988c8e30cd1a63294c000a898c64f30f89c6311348bd261402101e20141b18208530398c20631800a0cd010 13 8191 5 31 10 1023 23 8388607
def cc_3_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a5908c2a3008b062038802200850d8255a19641590160158015c14158dca3700d81330ccc03300cc02f10bc02c0c1e501180400100001 0xbff230c9a15cc8b14c00093cca003cc9f030001d64ca6348000b44c9926c002a64c8a25c001a54c8624cca3248ca2244c80240c1404cca1048c9e044c08040a0d030002a68c93260002a54c2506c00286400085c002858000854002850a0c030c9b020001c54001b54c9a034523450002840376010002c5ec9345d002b59c99351001b4dc98349001b45c86341002a59002a51000a4d002a49000a45002a41002959c75151c3a14dc97149c96145c4114100292e002922c2905d00285a00285600285500084d00284a00284900284600084500084400284100282e00282286101e375012c9336c002b64c2a24c002a3ca0b040002824000a54000a3400282c002a5ec9325dc9224e001a4a001a46c80242002a3ec9123d00293e00293260012dc90129c8f1258bf12100285a00285600283e00283200282600282586001e374012001a58c7f250001a44c1205c00185400084c001848000844001840a0a030c8c020002c54002b44c8b034aa4238c88138c87134000834522340001830373010001c5ec8a452c8935e002b5a002b56c86352001b4ec7f34d001a49001a41000a3d001a39000a35001a31001949c67141c3813dc85139c84135c3e13100192e001922c1704d00184a00184600184500083d00183a00183900183600083500083400183100182e00182285f01e372012c7f35c001b54c1824c001a3ca09040001824000a44 14 16383 6 63 11 2047 24 16777215
def cc_3_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3033c166824d009a01300a541ca019401280240247028d02d689ac034036800d00198133006404c60568485cf080610002000204030204040800002 0x37f010cbe25c002a5452224c00182837e010cb623c00092037d020001810612150cba050000938700038001810001820cb6130000928cb50280018100018200c1010024010cc025e002a5a002a56cbf25255f24e001a4a001a46623242cbd23e000a3a000a36cbc232cbb15acb9156cb814ecb7142cb413ecb313270112e03c12dc0403eac703286902e04d02d001829037025cb202200182100182086901e71001938301239b01137a010cad054cab03ccb002c17802ccad02417702ccab02400081417613ccaf134cae06ccac0641c205ccaa04c001844ca902c03c01c001c5fd8845b001c57d85453001b5fd7f35b001b57d7e353001b4f001b4b001b47001b43d7825fd7525bd6f257d6c253d6a24f001a4b001a47d68243d6123fd5423e001a3b001a37d51233d46232d4415fd4315bd3f157d3e153ced14fce614d00194b00194a001947001946d39145c0d13fc0313e00193b001937acf133ac613287712f86612e78f12b55712739a123379122d3805fd2705ed2205b00285ad21057002856d17053cee052ced04fce904ece604dce403fcd503e00183b00083a001837000836cd4033a9c032cd302fcc502ecc202b6fe02acc1027cb1026ca802317102200181f00181e00181d001c54aa4234a0f020001a5c002a4cca5128ca412400083ca0f030c9b14cc8c13c 15 32767 7 127 11 2047 24 16777215
def cc_3_102 : Nat → List (Nat × Nat) := unpackCursorV4 0x8005ec57a05e807905e406f29b426c051673f18e463804e003704dc03604d413308c813200c803008c002f044dc12044020b14146020c002 0x1c4010cde4981168d331c9843601c3870219b606336c9e66e13d001a6b98e4b460492800c3a00186c0030b80061166d01acd902c1164f00020a00043cce36b4003d58007a7000f42ce04bc00596800b2b66fa52001c9c00192800323000e42001c7d53e8f40069f66e93dcd82780034d40069965e92dcd72539ac49731890800c4a00188c0030f80061c800c32aa706343c0c00061700042d0008580030a400212800c220018430d4078e180954f94c001a880034b2aa42e000c2c00083870a4c01b896000d20cc40702ec0c171c120c6924cd10a000149331c98664a3c000a4831a5233249800052ccc74799a496b3412b667a4ecce48599a8fb3311966595e002ab400555b328a903b14e001a940035181d4a166413e000a740014db318990dc12e17625b80c0fab20193c802919f04209a0740060c81b815001823960091c0012000414cc4278e024d1c802e66182c1b80380dc4f0006981c1120179078e020a32bc102b8348001890702041848921c0020 14 16383 6 63 10 1023 23 8388607
def cc_3_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00d84d23d20d20d20d20c66c60c60c60ba6ba0ba0ba0b437dc7447407407213fa3c13a120d1c20c80a10a00a0005000 0xcff25d9fc48b0281756682238b0410de070e300867d85ccfa0999f20f33e01a0c682ccf00399ec4bb3d49160482eacc0450de07b3d00967883ccf00480010534551f689a32c0827d5964ca1b8971c5122d120bda221774402768784dd0c07da120f74141e00043a00086da080d40021a550832d0305da000b73f41638302acfc04d9ee0973cc120c5822cf203d9de074006ac000d54001a880030700022267635e002eb4005d5b3ada9000f4ecea69a0018f40071c800635001c62abe4f47189cb151350752620034b800691000c4a00189200311b3a820800c3600186a0030b80061103781e1b30240011100022267423ece7464003518006a2e0393eaca2650da4b8e2491000c4600188a0011100060f000c1d00086800307339526564940001a780034c00062454f840000868003072a911a000744aa44919c4523384a2000444 12 4095 5 31 10 1023 23 8388607
def cc_3_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4750ccb30cc312c06799c2348c1f47c1c3701936419049d20480c6300c0300660cc300c03000c00 0x91342c5cd1d1533ec5cd1a15000214d115b347d64d1e1734704c00191346c3cd190d34602c0028734383c0008d33d82cd160934343c0008d33f82cd1409000254d0b0f33ec240009134283ccfa0934393cd0d4c33d92ccfe482f803ca250c00022cd0b1734284c0008d34082ccf90933c41cd084bb41d22be00bb41822870078e3412aa40f34042ccf80934083cd010d184824 10 1023 4 15 9 511 22 4194303
def cc_3_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2451028814409e14235f86fc07a13d01e80f01760ba05c04e006e0b605a82d406a03501a0252026091087842c40c2830c180003 0xd1e15c001954d2806c00286400181c002818001814d2301000192e001922001a4e001a42001a3e001a32d3d15ad3c15600194ecea14d00184ed3b04dd3a04c00181e00181dd26068d11060002854001c54000b54d3424c000a54001a4419045438f010d2f05019015c00285c000854d2345ed1145dd37359d36351001b4dd35349001b45ceb341d33259d32251000a4dd31249000a45cdf241d3015dd2e155cc014dd2d149d2c145cca141d2b12ed2a122d29059d2805100284d001849002845001841c0b02eace02287101e38e012d20054002854000844002854000814aa403c00083418d02c612024d2616c002964d2505cd2402cd2301cd1206c002858d1f050d2005cd1d03cd1a024 13 8191 6 63 11 2047 24 16777215
def cc_3_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xf627a07c83e40ee1711b881b44d616a065412418a23835b04d41641b009800c005e0ac0d600a041cd0e006821090800400200004 0x1abe9333681e6ad02c0018299b20f356c0c6ad94c59f279ab857000aaa2d694ccb6279ab40a00060c6ac05c0028a83020f00021a663a3c000c68e080f358126800e45001c7daa08f73a0a6800d4a001a8c0035140069f000d32d5e255aba49b4ac2f00145a0028ada2a1480062767404d00187d9ca0f73601e00043a00086c0030d40021a000c32d5905daae0ab558136aa82200183c003074002166a5a3c000a40722080006086a834c8752787204c21c896060120ccc078e180e32cc1a0cd830cc6059aa60a354812045020cc7059a960921d09e6a512413607800305331d1e66493c137059a964f0006106a5010d480b8005150258260c383c001c7daa08f739ca6800d4a001a8c0035140069f000d32d4f25da9c48b4a82f00145a0028ada261480062767384d00187c0010e80021b000c32d4d05da980ab524136a382200183c0030775142a69ea54d252b80035534a436001464001839a460600060a001410d424d9a829834f0a26a006c 13 8191 6 63 10 1023 23 8388607
def cc_3_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xc66c22c01c00be1be0a8ba61a609a69a09058e18e086472a7207016656605495214093a33623603602e42c10b1043002 0xd3206c002864cdf03c002838002834aa103039912057004400181419005cd7d458001c54d7c158d7b154398120d3006c002864cc005cd7a058d7905470605018d02ccd203ccbb03400282cd77028d76024002820d2f05c002854cd102ccba02400181400285c002854d7103c000834612024d7416cd73160d7206c002868002864d70060d2e05c002854cd002ccb9024397020396130cca02cd6e028d6d02418b020cc3148d6b14439512055f04c1b804807604403c040ccf02ccb8024001920394130ca9128d69124cce03ccb703407502c03c0286230241b8020393120522044cde03ccb5024001814d6405c00285408b03c00082400092cd6735c001b54d50240d66138d6513487612c392120cdd04c000844cbd03cd63038d620346b0030ccd02c70d028cb402419c020d5f1285ad044cdc03c59f034cdb02c 12 4095 5 31 11 2047 24 16777215
def cc_3_108 : Nat → List (Nat × Nat) := unpackCursorV4 0x97012e024c248829101220244047828f011a0a34045828b011209ec73d807b00f601ec03b8426a24c007448e801c0226243c207800f001610280800a 0xd9f25cd9e250d3d140d9d05c69b13c437130d9834869b340d9614c437140d9425c69b250d9215c437150001c6c002c68001c64d9b460002c58d9a450001b6cd99360d9716cd95160d9314cd91140d8d050d3c030d8f25cd8e250d8d164d8c05c001c5f001c5e001c5b002c5a001c57001c56001c53ddc452001b5f001b5b001b57001b53001b4f001b4e001b4d001a5f001a5b001a57001a53001a4f000a4d001a4b001a49001a47000a45001a43001a41001a3f001a3b001a37001a33dda15fdd815bdd4157dcf15300194f00194edc814ddbd14c00194b001949001947001945001943001942db3141da614000193f00193b00193700193300192f00192e00192b001927001923001922da005fd9c05bd90057d8b05300184f00184ece904d00183f00183e00183b001839001833001832d3903100182f00182e00182b00182700182300182287801f79101b55901739c013001954d24148d89144d3706c00286400284cd23048d35044002840d87130001d64d18148d86144d3606c002864ceb04c002848002844d23040d3405c002854002844000834000854aa403cd8302cd82024001a44d8435c001b54d3306c002864ce304c00084400283cd81038d80034002830 15 32767 7 127 11 2047 24 16777215
def cc_3_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xa601eac7a01e417901dc27701c857105c406d111e647011c047011c0450914045011404500fc63e04f410fb83420c043000c002820028000 0x1b4f001b4b001b47001b43dc724fdc424bdc3247dc2243001a3f001a3b001a37001a3300194f00194b00194700194300193f00193b00193700193300192f00192b001929001927001923001921da304fd9f04bd93047d8f04300183f00183b001837001833dbf02f39e02bdbe02771502300181f00181e00181b001817001813001812001924dba05cdaf050dad24c001a44001924dab028db8024001948001944db513c000934611014dbc25edbb25adb9256db7252001a4e001a4a001a46001a42001a3e001a3a001a36001a32db615e00295a002956db415200194e00194a00194600194200193e00093a00093600193200192e00192d00184e00184200183e00183287b02d79202955a0251b502107501d00501955e015003011db005cdaf050dad14c001944dac13c001934dab018daa01487a14c063010001b4f001b4b001b47001b43001a4f001a4b001a47001a43001a3f001a3b001a37001a33db214fdb114bdae147da914300193f00193b00193700193300192f00192e00192b001927001923001922da104fd9e04bd91047d8e04300183f00183e00183b00183700183300183200182f00182e00182b001827001823001822da801f79201bda70171b5013001c54000b54da2140da2348001b44002c68da5460001c5c002c58001c54ceb450da4358001b54da314cda1140 14 16383 6 63 11 2047 24 16777215
def cc_3_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00760ad39641a63520660d2829014609f10f41780bb05c84bca5c0ae01682b405612b003c81c00e007002841400a00404200004 0x69a03c002830001c5d001c55001b5e001b5d001b4e001b4a001b46001b42001a5d001a55000a3d001a39000a35001a31dcd13ddde139ddd135db413100192e001922da505dd9a055ceb03d002839d9b03500283100182e001822001930001c5cddb458001c54dcd450dcc14cdbc14000193cdcb25cdbb250dd915c001958001954002950001930002830002b58dba030dc614cdaf140001c6c002c68001c64dd7460dca14cdb9140dd606cdd506000193cdad140dab140db8140611040dc925cdb7250dd315c001958001954db4150dd214c001944dd1018dd0014001944001a44001a5cdc6050dce35e002b5a002b56dcd352001b4e001b4a001b46001b42000a3d001a39000a35001a31dcc15edcb15adca156dc915200194e00194a00194600194200193600193500192e00192a00192600192255f03d00303962703500503100182e00182287c01d71501955b01539e011dc6028dc5024019028dc125cdc025455c24c018038 13 8191 6 63 11 2047 24 16777215
def cc_3_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xed01d807ac0f286e403c8039006f06dd03ba035446a80d501a2134406880c8139002fc4df80bd057a02ec14f9c9f013c0608e40818100ce6934d004d 0x281400285cdfe16cdfd160dfc06c00186800286400186018c014dfa128df9124de502c001828df8024001820d40054de916c002964df505c00185400181c002818cf2014001810df326cdf2260df0150d4506cdf0264de816c002964def05c00185400181cd23018002814001810001a3e001a32001946001945ded046001845d3a044cea01e00181d00285c38b050000854001844001c5e001c5d001b5d001b55001b4d001b49001b45001b41001a5d001a55000a4d001a49000a45001a41de314ddeb149dea145de514100192e001922de9059de805100284dcf2049002845d2304100182e00182218c018001a4a001a46001a3e001a32de615e00295a002956de515200194e00194a00194600194200193e00093a00093600193200192e00192d00184e00184200183e0018327940291ba02104d01d1750190370151b8011001b44de325e002a5a002a56de2252001a4e001a4a001a46001a42001a3e000a3a000a36001a3200194a00194600193e00193200192e00192d00183e00183204d02d03c0290370251c10217190193a1011001a3e001a32cea14d00194a00194600194500193e00193206e12e3a0122d1205e00285a002856d2305200184ecea04d00183e00083a00083600183217902e03c02a5c70261b802200181e00181d001c5f001c5b001c57001c53001b5f001b5b001b57001b53001b4f001b4b001b47001b43e0125fdff25bdfb257df7253001a4f001a4b001a47001a43001a3f001a3e001a3b001a37001a33001a32df615fdf415bdf1157dee15300194f00194edec14d00194700194500194300194200193f00193e00193b00193700193300193287d12f79312b56112739f12300185fde705e00185b00185a00185700285600185300185200184700184600184500183f00183e00183b00083a00183700083600183300183200182fde402e00182b00182a001827de102600182300182200181fde001e00181d 15 32767 7 127 11 2047 24 16777215
def cc_3_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1054006741ce809d013212600cb8197012a0a5404a8094032011d0e39817202d421a40b3826602cc0198032025a14b2042a785000a0008181000004 0x96344e14010e13010e1d35c002b54e12010e1b15c00295409614ce1a13c00184c8e613c00183488102ce1324ce1414ce1213c00184413902ce2035e002b5a002b56e1f352001b4ece734d000a3d001a39000a35001a31e1e14d001945e1c13de19139e18135e1713100192ee1612d00184a001849001846ce704100183600183500182e001822e1501ee11012000b44000c54e0f458001c54e0e36c002b64001b5c002b58001b54ceb350d8c044002c54000b44e08150e0835c002b54001c6ce0b460001b6c002b68001b64ceb360e0a35c002b54e0916ce07160d9d044001c5fea445b001c57ea2453ea135fe9b35ee9535b002b5ae94357002b56e8f353e83352ced34fde034ece634d001a5fe7d25b001a57e7b253001a4f001a4b001a47001a43001a3f000a3de7a23be75239001a37000a35e74233c7b231e6f15fe6b15be66157e61153e5f14f00194b001947e5d143e5913f62613de5613be4e139e4d137e44135e401338e1131e3812fe2a12e00192b001927e21123e10122e0d05fe0c05be06057e0505300184b00184adec049001847001846ced043ce6041001837001836001835c1602fc0e02e00182b001827ad5023ad002288d01f87e01e79501b5630173bc0133a2012e03458001c54de305c001858e0205400185000282c001828e00024001820 15 32767 7 127 11 2047 24 16777215
def cc_3_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21b01b00aa3a81a618cd8c08c08828808808428408217857807427217013da3823613223012842802231e200f000000 0x61200054ce33480001530006262d113c001a71c7e9338f92471ea445f6480b6a5338f0a471d9448ec281c2c4c38e81471c8248860387520438d91c000634e332780030538b80c71815c002aa8b5a5316d89e716828e2e298b3e4f38b498000d38e376bc005d6800bab71ab52001e9d9d0d340031e800e39000c6a0038c78d09ef19139e3126bc5e4c40069770b12d0018940031240062367404100186c0030d400617000c22e2c035c5605b8691e000524001898118d10ea0081d3810e266b8005d500029c1d3010e242b8005550230a6000540001898b0c9338a5247142448eb481c2c8f389cae000d54e25299c46523888a245e94088505874a0821fc0e061010 12 4095 5 31 10 1023 23 8388607
def cc_3_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207027687b40d80e423183803b435a02c83640ae15702b0350270e3219882c405c1ad05680b015802c005c22c0140870c08c001 0xe52248e4624455f14c1b814803d1440751403af020e5e018e41014e5813862c1343ae010000a38e5c36ce5b36456635c07534ce5714862b144e5a0343ac010019010e5835ce43134018010e5724c8e424062a14488902c00181c1b30100029240009248e301418f14ce1a13000092ce5525ee54252e5324ee52242e3c23ee29232e5115e00295a002956e5015218a14e00194a0019461b8142e4f13e00093a000936e2313207512e8e412dc1103ead203289002d56502500181d0050190018150030111c635c62b13ce4213000185c1b305088801c001844e3313c00092000182c002b48000a4ce4c45e002c5a002c56e4b452001b4d03c349001b4503d341000a4de3e249000a45e4a241e4915ee4815262b14e55f14de4713ee46132e3b12ee28122e4504e00184d00184c0050490018453ab042003041c1002ead102288701e88f01d5640153ab012e4314c8e31380008380018108e4248e4224488e15c55f14c3aa020e41014000934 13 8191 6 63 11 2047 24 16777215
def cc_3_115 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f023783a46c43e00b0017c1ba13b89a8cd016803401982a8954029054808c6440a2010828403631908b84503280092c480009 0x1b44e8246c002c64e8025c001a54e7f24c002a48e7e244002a40000a54e7c46c002c64002a4ce78248002a44c80240001b4cc7e340000a44001844c1303c00182c001820000b440008480008180008203b7010001b4e001b42e7925e002a5a002a56e78252001a4e000a4a000a46001a42001a3ec7e23d00193e001932e3e12de77129e76125e2312100184a00184600183ec1803dbd303c00183500183200182e00182d00082900182500182200082100082088a01e3b6012c7e348001b44c1725c000a4c001844001824002934001a4ce4c35ce73358e7235462e350e55138e49134e71058e700543b5010002b54e6e46c002c64e6d14c002948e6c144002940002840001a54e6a36c002b68002b64e69360e6806ce670605601543b402018f3443b301056035c0029383b2010e6546c002c64e54248e48244e6415c001954e6314ce50148e621448e81403b102007534c03c34818a34455f340e53148e47144e60038e5a0343b0010 13 8191 6 63 11 2047 24 16777215
def cc_3_116 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e5031070a08014001f04f807a0b61d986cc0640b105706a454e12509106880420a004f827c03e01d08c881540808400086001 0x1a445604500028403bb010ceb45ee8e45dea0359e9f351001b4dd10349001b45d23341e82259e7c251000a4de9e249000a45e78241e6e159e65151e4c14de9d149e9c145e50141e3712ee20122e0e05de0a05500184d002849001845002841c1502ead402288c01e3ba012e93354e99138e9935c002b54000a38e9a46c002c64e0b35cceb34ce98138e97134e96034cec36c002b58e92350e9335ce8724ce8935c000a38e91020e8e46ce92464e0f35c002b4ce90034000b54e89034000b44e88034e3613cbd803c00082069a03ce87020e86020e8724ce8623ce8925ce8824c000a3ce85030cec35ee8e35dd3534ee8d34d000a3de8c239000a35c8023162e13de8b139e8a1358e8131e3512ee1f122e84036d9b035c1402ead302288b01e3b8012e8124ce8145c002c54002b44000b54 13 8191 6 63 11 2047 24 16777215
def cc_3_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0055e06a82d304a30744068805100a00540028004e049a053205dd13b807406e801d0039027200e009bc0b309179e2e003c407800612060c0c00003 0x6121243c50203c401052325cebd24c001a440028283c3010eb523c0009203c202000281000094872d048002810002820612140eb7040eb5130000928eb40280028100028200c401002801056f25e002a5a002a56648252ebf24e001a4a001a46ebe242ebc23e000a3a000a36ebb232eba15eeb9152eb814aeb6146eb313eeb213272e12e03e12dc1a03ead703289402e04d02d002829037025eb102200282100282089401e73b0193c80123dc0113bf010eac044eaa03ceaf02c1e202ceac0241e102ceaa0240008141e013ceae13422606cead05ceab054ea904c002844ea802c03e01cf4c45f002c5b002c57f49453002b5f002b5b002b57002b53002b4ff4334b002b47f42343f4025f002a5b002a57f3e253f3824ff3524bf2f247f2c243f2523ff1823e002a3b002a37f15233f0a232f0615ff0115d00295b00295a002957002956f07155e0514fdee14bd8b147d3e143c2013fc1913e00293b002937adc133ad613289f12f89112e79612b5671273db1233be122f0605ff0405ef0105df0004fef204eeef04b00184aeee047001846ee5043cee042ee303fed403e00283b00083a002837000836ed3033ab2032ed202fec402eec102b72b02aec0027eb0026ea70231db02200281f00281e00281dea046c002c64ceb34c002b48d10344002b40ea5038e96034001d64e9f46c002c64002b4cd23348002b44ceb340ea3038e90034e9a368e8e360002b54001c54000b54e89034 15 32767 7 127 11 2047 24 16777215
def cc_3_118 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07e07c8be01f007707b81b4ad616a061cef466e33701b02d416a03405982c42600b001800b825c02d048b84011c1091418c003 0x79a043b752e04f234ec626112e070f300876d018eda299db653400aa2f6312d1eb24a00512800a2300142e002845db206bb600b04f13c0008280010f000baf001752ee2694005d1800b2f00065a000cac00594bb7d27000e4a001c8ddbc90800b1f55aa3d002a7ddb84f7b5c9e001535002a65d784b7b5894f6a925ec524200516800a2b00143e0028720050caae418d1883000285c0010b40021600142900084a00508800a10c4a81e3cb02556a53000aa200152cabb0d80050b00020e1e5130070258005483b0c1c0f00305d504800149063492767040ec6261d908f0002920c6938ec82600014b3b191e768a5eed04a5d9e92bb352376623eecb4640f057800aad0015560772a5d94538006a5000d46ec9285d8e4f80029d000536ec52644384b878096e0e03ead8064f2e0a480c1082681d00283206e05400a08f5782472d048001053b0c9e39713474b0d9d840b08700e03813c002a6078e48078c1e397028eae040ac0d7000a1c1e3010 13 8191 6 63 10 1023 23 8388607
def cc_3_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xa815402983481a20cf0a7813819a0cc066013005902b05484905421a100f067803811c00e0068232090247041880a08500280005 0x1c54000b44efd25c000a44001a5418f3443cf010ef804018f14c00184ceff45eefe452cec35e001b5a001b56ceb352d2334ed0f34defc249efb241000a3defa239000a35ede231ef914def7145ebf13def6139ef5135ec9131ef412eef3122def049d1e04100183d002839001835002831c1d02eada02289801e3ce012eed044001844000814ef115c001954de806cef002cd2301cd1005c001848eec040eed04ceeb03cee8024d0a04ceeb044cfa04cee8044000814d0f15ceec154d2806ceea04c002844ee903cee7034ee602c00181c00083400281cee424cad914000293c002930002848ab504000083400281caa4234000b54aa4238ee1138ee0134000834 13 8191 6 63 11 2047 24 16777215
def cc_3_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90a8c6a3027c49d0a7017c81ec17711a8d68099c1640d882620188061057835e0168440690003e08c4d2d10b01126844110040cd000c000 0x5a014cf1f13c5ae15cf2014c001944eb513cf1e028002818f1c04c0018441eb03c000834ec623c000a3473103cf2425d002a55002a3ef1423df0315d00295a00295600295500293e002932f2212af2112600285ef0305def404e00184a001846d1504200283eee403ded703c00083a000836002835000834002832f1d02ef1b02af1a026f1902200281e00281d00082cf0f23c0009203d2020002810f1434c89d13c3d113089a12c0c3120ecb03c737038eb20341ff030ec502cf17028f1602409d020ec602cf0f02489c13cf0e12413f03c002814ec623cec813c14002cf0f13c002820f0e0100a605cf0c04c0018441f103c002a3ef1423df0215d00295a00295600295500293e002932f1312ef1212200285ef0205def304e00184a001846d1304200283e00083a000836002832f1102ef1002af0d026f0b02200281e00281d00292e002922002a5e002a52002a3e002a3200295ef0515ddf014ad8d14600285ef0905df0805c00281e00281d00296800296400295400281c000854002c5ef0545d001b4dd35349001b45ceb341000a4d002a49000a45002a4156f14d22a14964f14507714100292e00292200285a002859002856f0505100284600284500282e00282207101e217012000854000854f0323ef02232002956002955c1e13eadb13289912e3d012200285600285500085400281e00281def1058d0f050001844 14 16383 6 63 11 2047 24 16777215
def cc_3_121 : Nat → List (Nat × Nat) := unpackCursorV4 0xac9a82a61a60a41a408eb8c18c08068007657417406c458a5805614c54634224204203a43811711030c2044021001000 0x3d9130ea8128f3f124ed003ceb903407702c03e02864802421c0203d812056005400281418f04cf3d46c002c64f3c148f3b1443d7120ef905c001854ebf04cf3a048f3904470604018d02cecf03ceb803400182cf37028f36024001820ef814c001944ece12ceb712400181400184c001844f3103c000834612024f3415cf33150f3205c001858001854f30050ef704c001844ecd02ceb60243d60203d5130ec902cf2e028f2d02418b0203d4120523054edd03ceb4024002814f2804c00184409e03c00082400092cf2b36c002b64f14240f2a138f2913489e12c3d3120edc04c000844ebc03cf27038f260346b2030ecc02c738028eb3024200020f231285ae054edb03c5a0044eda02cf2325ced903cf1e02c002814ed803cf1f018 12 4095 5 31 11 2047 24 16777215
def cc_3_122 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90152029c14f889f013416640cc8095092a02500ca0093032602441438a36a26c00b4496802c0246247c20f801f003610680880a0a0c14000448001 0xf5e15cf5d150001c6c002c68001c64f63460f6216cf61160f5f04cf5c040f5515c002954001924f53018f5101400294c002954f5713c000934611014f55150f53150f51150611050f5a26cf59260f5816c002968002964f56160f5415c002954f52018f50014002c5f002c5e002c5d002b5f001b5d002b5b002b59002b57001b55002b53f85351002b4f002b4b002b47002b43002a5f000a5d002a5b002a59002a57000a55002a53002a51002a4f002a4b002a47002a43002a3f002a3b002a37002a3300295f00295ef8315df7915c00295b002959002957002955002953002952f77151f6d15000294f00294b002947002943f6813ff6413bf5b137f4f13300292f00292e00292b00292700292300292200285f00285ef0405d00284f00284e00284b002849002843002842f07041e0603fdf103bd90037d3f03300282f00282e00282b0028270028230028228a001f79801b5690173dd013002964ef0158f4d15400185cd23058cec054001850eff04c001844f4b130002d64ee6148f4a144efe05c001854ceb04c001848001844d23040001854efd04c001844000834000844aa403cf4702cf46024001a54f4836c002b64efc05c001854ee204c00084400183cf45038f44034001830efb05c001854ede03c001838001834aa1030ec2158f411543da12056f05c21c05807805403e050ed102ceba024002920 15 32767 7 127 11 2047 24 16777215
def cc_3_123 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8029c1a7028c4a301dec7605426500140050013824e0138048191c1460462e17045c0160458010184000f04381081818204080820200002 0x1c070ad8d73df51c7be23401b090005d3c00ba5801747002e8600593c00b25801647002c87f028ffe011dfbfa37f7e46600553c00aa5801547002a860054fc00a9d801539002a6e0054cc00a9880152f002a5600549c00a9180144f00289600511c00a21fbd83f3df077ef40ddd0019f0482fdf3057b2e09f5081180141f00283c00506c00a0b8014130028240054e000b2f00165a002cac00594bda5277b324af6148deb290800b1f00163a002c6c0058c800aaf00155a002aac00554bde0a7000d4a001a8deac50800a9f00053a000a6c0054c800a9700152d0028bc00514800a1f0014328a305af320a55a81290c82107703a00a0655b80a801811f74099eba103d54ae001554f722780054d3d4c0c7b88148a22b80cc04000ba780174b002e8e005d0c00b2780164b002c8e00590c00b1f80163b002c6e0058cc00aa780154b002a8e00550fdd89ffba93bf7326fee04cc00a9780152e002a5600549c00a9180152200289e00513800a2580144700288600510b81c1fef903bd9506fa820cc00a1780142e00285600509c00a11801422f6f03ef3206fdb80b90c813002a80003913db1b6001768002ec9ed6d83da8b67b4960002a48005533d9d367b3260f652d80035a000ab2000d60002a600030c000ba47af030f60099eba100007ae7b0050 14 16383 6 63 10 1023 23 8388607
def cc_3_124 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f008d048d008c818c01890688818880888085868580810981008002721c72007181639c63016300561a491a22cd22802182139c130101240100000200000000 0x182c002828f9e02400182000181400184cf9c15cf9b150f9a05c00185800185400285018c014f98128f97124f8e02c002828f96024002820002a3e002a32002956002955f94056002855f08054f0501e00281d00184c38b040002c5a002c56001b5e002b5a002b56001b52002b4e002b4d002a4d002a45000a3d002a39000a35002a31f8c13df92139f91135f8e13100292e002922df5049d2504100183dcf2039001835d2303100282e00282218c018002a5a002a56002a3e002a3200295e00295a002956002952f8f14e00194a001946f8e14200293e00093a00093600293200292e00292d00285e00285200283e00283279b02921e02104d01d1df01903701521c011002b54002a5e002a5a002a56002a52f8c24e001a4a001a46f8b242002a3e000a3a000a36002a3200295a00295600293e00293200292e00292d00283e00283204d02d03e0290370252250217440193e2011002a3e002a32f0515d00295a00295600295500293e00293207012e3e112200285ef0505dd1004e00184a001846d2304200283e00083a0008360028321e302e03e02a5d502621c02200281e00281d002c5f002c5b002c57002c53002b5f002b5b002b57002b53002b4f002b4b002b47002b43002a5f002a5b002a57002a53f9f24ff9d24bf99247f95243002a3f002a3e002a3b002a37002a33002a3200295f00295ef9315d002957002955002953002952e0c14fdf414bd9c147d4314300293f00293e00293b0029370029330029328a512f79a12b5711273e012300285700285600285500284ff9004e00284b00184a00284700184600284300284200283f00283e00283b00083a00283700083600283300283200282ff8d02e00282b00282a002827f8a02600282300282200281ff8901e00281d69a03c001830002c5a002c56001b5e002b5a002b56001b52002b4e002b4d002a4d002a45000a3d002a39000a35002a31f6b13df87139f86135f5613100292e002922e0b04dd99045ceb03d001839d9b03500183100282e002822002934002c5e002c5a002c56002c52001b4df84349001b45f6b341000a4d002a49000a45002a4100295e00295a002956002952002946002945f6a13ef6713af62136f5a13200292e00292a00292600292256f04d00304964c04500504100282e0028228a401d74001956b0153df011f5e038f82034 16 65535 7 127 11 2047 24 16777215
def cc_3_125 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd03780688d50029f033a0a700cc0498012a0e4c1420f8401040a040bf037e00fc01e823c817802f001d813b007600ea05c422a9c069e0c001800006 0x1f7e28000294800162f3c0d17400369afc7349000da2b8d4d0400149a002a49000522800a905f8c29afc41497e18a2bf0450400525cfa912d00142d000a1640050acf03051001423000a11400505c0028227df00d3ef4059f5a47800092400142e02811507d20203e80107dc1a40006d100012903e70100500ae3ed853000328800095000142e1624971f764b0fba2544839283ea48f1f722d80029647db8ae3ed4561f682a88bf1504568160f9808114e0380c501005322a3e9c041f4c020fb0348000da23e9404014c2b8fae14c000ca23eb44f00050b890413c00142222a40b1f4c470fa715c7d28a6000a150284058002c5e78122e8006d35f64692001b4570f9a08002934005492000a45001520bec45740052aafaf14d7d60a4beac515f5428200292e7d4896800a1680050b2002856781028800a11800508a00282e0014113ea0079f48024f0645f7c4a2f3c051760506be002b5b0015abc098d4e04469e001b4d80f9a5c064d2603068e001b458099a1ba0cd040054be002a5b00152b800a94c00549e000a4d809125c03892400548e000a45806921b23890400547f00723b00151bc0108ce0042be00295b0014abc00054dff829e64b14d7fc8a5bfd0525fe628efed1457f48a1a3fc505fc227efdd13b7ec09bbf404cdf9025efbc12e001495800a49df66246fa312200142d800a169f260b200285700142b3c1814de020a2002847001423000a115c1a07edf603b6d001bb5100cd85005ec2102e001415800a09d5c2046add02245a00fa298078f380365730171fd8098f8c049f428d8002c647c6026000a121f40088002840 15 32767 7 127 11 2047 25 33554431
def cc_3_126 : Nat → List (Nat × Nat) := unpackCursorV4 0x820ed9d0ba0722e419b312602c01712b3542a80fd9e13a2704e01933025c4568a0140280410800e209410002 0xfe0458001c54fdf15c001958fde154001950001830001b44001c5cfdc458001c54fdb450fda04cfd90405701443ee0200019241904543ed0105703480019483ec01019015cfd7458001c54fd6258fd5254fd416c002964fd315cfd2158fd11548e81503eb02000094400282400095cfc525000095c00285c5a514c002948fcf25cfce258fcd2546002505b915cfcc158fcb154908150fa9130fca028fc90248ae01c3ea010fc513c002814fc00185ae15cfc214c0019445ba13cfbf0285a014cfc013c 11 2047 4 15 11 2047 24 16777215
def cc_3_127 : Nat → List (Nat × Nat) := unpackCursorV4 0xec07507691b01d21e31b181842c205f0a1b8f467a03a0dc82e407201884c005c12818e186823011800c005822c01408124080001 0xb4857646c07745cfff348ffe344ffa158650154ffd0443f201001c010ffb348fec14401b010ffa25c90225064f1548b102c00281c217010000924901014fad13000092cff825eff7252fe524efd6242fcc23efbb2321fc15e00295a00295621c152ff614e00194a001946fd2142ff513e00093a000936fb513207712e90212dc2403eadf0328b702d57502500281d00501900281500301122a46c65014cfeb14000286c2170608b001cfc513c00092000282c000b5c002c5d03e459002c5503f451001b5dfe7359001b55ff2351000a5dfce259000a55ff125165015e56f15dff014efef142fe413efd5132fcb12efba122fee05e00285d00285c0050590028553f1052003051c2302eade0228af01e8b601d5740153f1012fec15c901148000848002810902258feb2548b516c56f15c3f0020fea014001944002834001a5c002a48fe835cfe7358fe635462e350fe5158fe4154fe3038fe20343ef010001b44 13 8191 6 63 11 2047 24 16777215
def cc_3_128 : Nat → List (Nat × Nat) := unpackCursorV4 0x92023c38e063808b0dae0680da006705981630d785571d54254054823088a862904a40260c94124047081b046c015185400c243000324003 0x38a8000b4474401a0006950ae06800018301fd008407917a03a8a4d1235e000dad0006d59a466a4ceb34e7469a6c03092600c482000a3d80e11c80028d600a462fe01497eb8a0bf9c4f603627301a1357e9098bf1c4b9f64244e0f04d6d2022800a0f4003072002835000c18b09c0b95c00448b301e1fc80934d51b000369901634080b9ae3a188e1d10690000a4880a8103a3516202c8a8e0e36c000dae40500d00056b8c9135000052a000a15184c07800282c0014100002d500010700008180004100fe00400056bc002b5200152f00029680014ac002a52808927000692800348d00524200151f32448f400527c0029327e7096c0404a601e24afb512100142d000a15800507cc2a03d5f481e000a0d400506400282e00141680020a400504a002822000410800208116403c3f70126489ac000ad518524d8000a5c00142a000a0920164b8001c548059ac0006d50001688001c5480622c00071520144d8002a6480492e00069620104a8001a5000052240191600038a8001a5c80292c00069519004a007745c01f22c07f1150ade8a0ff81587f80aa400c121ffa0883f60107fb92c3fbc950ade2b821c15801f8aa01dc5407ea0410010187f500a3fec520ca22883f4010 14 16383 6 63 11 2047 25 33554431
def cc_3_129 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d1634089121c287021c086060457f09fc07f01f817e01f807d05d877409d00710d26820a480018206000f243420d00301051c1400308003 0x208224904005c81f82a000611206407809712e81e896ae840b933604503904481881640e405207624903a05c81c02a025813206007903404481881a40d005206202903612481a82e40cc15206409903004400041a052807018e24800082406389205280f000102905925e82b929415893a0a84840c823e82991ebe90579e242a4e1114e6a70a12e804f938626502e12d816095414449a09e24b04a12482482f411c17608a0b800285a00142b410c1540050a8f0b05282102740f813607809800184a000c2340dc114003088d470420a601f40bc0f42900783fe02e817016c0b407a05803a001b4f0015a58006d1e156686000a4f001525800291c005486000a3f000d1d80028dc0034670a614f0014a5800a51e13c28709813f000c9d80064de11826708912f84289741cc4b5f4609e00284b001423bc2810dc2007e00183b000c1bb5180cd8a805eb9e02e000415800209d5c4046a3c02283700fc18806e0b402f02b013675a2e0007161a248a8001c5080f1ac0006d5205209102304400163240751600038a8001b5c6919ac0006d519d66a102703880a01a4084d20003688000b486d2a3633ad1720406b0001b548128a440905120460890173448108a44081171d1a8a0001b54 14 16383 6 63 11 2047 25 33554431
def cc_3_130 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c39c09639226195a35a05625035004c24254203e23e03c13c03c03c03c020e2002001651600e40a2005000000000000 0x2c013000052882f82846b03c00042c06381c00042c06381c7d7a5e00165a001656830a5270e24e000e4a000e468302422c123e00063a0006362c0a3282f13e82e93d82d92e81692d62a83e57183282e02e1ff02d82e01e82d8198288128278118250107d395c7d294c00145482c12400142470a14c70913c000c4482a924000c2482305c00145481e84c000c4403a0340a483c82902c82802c7d294e82714270913e82693205792e05712282404d82204582083d81d8350a282e81b02d82601e82581d82412400145482004c81d04481a83c05392e82312d5d102e4d402281c83481a02c82212405305c81f84c81c04481983c 12 4095 5 31 10 1023 24 16777215
def cc_3_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60f303903c80e20f103881b05d806c03583127860c3021810424cda50528090148022091008023e09f00f8078104e0104002000 0xd24001534000d3483ca5c00165483c24c000e4401d9242c0024000f4f00174b000f47841343840a4f00164b00164784024383fa3f000e3b000e3783f23383e94f00154b00154783e14383d93f000d3b000d3783d1330005270005260005257d484f00144b00144778a04370b03f000c3b000c376a803383b82f83b02b83a82783a02383901f83401b82e81782981304493400053446b014460a3e83923d83895e00155a0015567d515283814e000d4a000d4670b94246c93e83793d46a93c06312e81712d7d405e78985270a84e6a784259a83e51f03283382a83302982e02681702182e016831815001444000c3401d83c00042446b93c829014828024063810836a5e836252835a4e835242834a3e83423d62b13e57213283392e83312d82d92581612283285e00145a00145678805283204e000c4a000c466a604237383e00043a00043635c03283182682d82506301e81601d827020826820 13 8191 6 63 10 1023 24 16777215
def cc_3_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xa766942a502940a4068c183820c083020c083020037e09f027c01e047801d825d656835808c282e08b412d001290400100010c0400004000 0x85292e800a9680054ac002a5500151f41f08f40052bd0a515d8520a7000652800328d09314200149f428c4f614227800292e001496800a0f800506506c02982b810bea807614003309f015785808800b15000568809604c000c9e000717a13a8a509c35e0015ad000ad5a1366a4001b4e8491a68006924003482000a3d000d1c80028d400346200194a000ca4800651a124282001936000c9a80064ba0f625ae1e04d000c22b8700f61340730990356a601880060b800304506b01982b008c2584f212a0310940140004a242404f212029800093484809e80064d400125a000925000c90415408212449a001a4a000d23000691400347d07a23d84b8af000a5680052ad093152000ca7424853400327d09113d84789e00064b800325a00183e000c1941a80a60a8042e1701d84700cc234055a8e02305f12404481e00020900e846000092c0005af000ad680016ac002b520005a70006d2800168c001b4200152f000a9680054ac002a52000d27000692800348c001a420014af000a5680052ac002952000ca7000652800328c00194200041f315c0f574607800083900041a80020c95ca062a3f0302c1016c22c0a611404a6b802146080ec1a40660bc02a0c80110004930002494b3c258001b4f000da58006d1c003686000a4f000525800291c001486000a3f00051d80028dc00146600294f0014a5800a51c00528600193f000c9d80064dc00326600092f00049742204b400509e00284b001423800a10c00307e00183b000c1b80060cc00105e00082e000415800209c0010460008222d600fc21c06e10c02e5ab013000e2a42104e2106268002924 14 16383 6 63 11 2047 25 33554431
def cc_3_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xe103c00708f6100c0057e06f80d90c59b2b2015422a805500a805441a8805100a2013c117212c045800ac095010a4010082000302060004100800002 0x80604040202082f11f418c8c9f6e2bc00295a0014ab42f8549c4a29c00194a000ca342f4508a4227c00093a00049b17ac4c800125c00512a3d109480dc498001244b0e12100049030b00f95ce0648c302e3d101490440888080423ff02045c80f01c80740162490bb01c82311e40f48f20a66987a11382bc09a01f44a21742490b906c00143242e01700030a814b04c54781e01c80b00038be002c5b000e2bc45914c0016be002b5b0005ab800ad4c00169e001b4b0005a38006d0e22a4bf11125e00152d800a9680054ae002a56888129c42894a21249f10424e000d25800692800348e001a46881921c3e890a1a247f08923e86511ec1cc8f0001476000a3a00051b80028da1ee46b0f515f8778af000a56c0052b40029570014ab43b454e1ce2a50e514f86f0a7000652c003294001947000ca3437050e1a42850d113f86789f43284f400125e00092e000496becc17c0050b600285778a829b88413c0030960018476a8821b1600fd74807c00083b00041bab980cd48006491f02f48d0169ea40acf3a05258b0272bb812904008c7fa0430c901f45c00ec31c06e1800330bf01785e00ac2dc04c0f802308423c000cae000a53216a2790b202c84189642cc0f21620610ae13c85689800071740058b4001c56000e2a80071500036bc001b5d000da7000ad340014ba000a55000526800291400147a001a3900051a80068c61542ba00295584e8a6800651613627b0b413985809ac24c4c400325d08212d70f81ec2bc0e615806ad13031000c1700060880038a8001b5405302e000a5300058bd0a545d0015acc2a8d4400369b0a9349000da2c26cd040054b2002a51000526800a92400148a002a410014ad000a5640052ad0a51510014a3000a51400525d07d12d7d882e800a155f5e09b0a8049853822bc4010400505c00282283680cc1640440012a90a213c8510ae00024d214429a0029450004968002494005241058020 15 32767 7 127 11 2047 25 33554431
def cc_3_134 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3968429b1a6c09b026c09b02603970658196025027e59e0677054e453014c053014c0404ce083704b4a2c04b002b04ac02b00ac00a8400a 0xe2f439114a1c66bc002b5a0015ab4388d4800369d0d634d000d24800690400147a001a3900051a80068c4003294001949000ca3438450400327a00193a00049c80024e000326c00193500049880064b8003244e2704d000c22b8940f61c00730df0356a981880060b80030447a601920600880028f000126907a34c86b12e00069521ba29800193c000c9643684f21b20310d80140004a200024d000324040b020000d25000691800347c001a3286d8af000a5680052ad0d7152000ca7435853400327d0d513d000c9700064b400307c0018323d2814902808517a03b0d401986980a8228044001490000a4400051a00024b174a098a4104000049a000a9780054b4002a560015290006938003494001a46000d2100028fa1a047a00295e0014ad000a5580052a400194e000ca5000651800328400093a00049c80024d80012650d0131844098000249800124a00083e00041914840b42400525ee02501c01081e807408a03257f015074008c3389780054b4002a568669294330938003494001a4686592100028d800146a00093600049a80024d000125c00092d48f0169e900a4afc04a4090218391a623605318882780ea12c3d181c15ec0d21900508b902485d80a41a0d3123a27840813086409601f44800010780440382ca81a00020c0a40048002844000c1a431897a18a4a50c424e86192141a48fa05a464c5913e53909924804b923825a57a12506809143081780050b400285678b82943041380030940018466a982100e40f800107400083601c01900020b964405a00082c00281500dc098af404a00082207500f01f40760ba698000a3c02211c16548d000146007e12c48d81e10180c11720390ba010 14 16383 6 63 11 2047 25 33554431
def cc_3_135 : Nat → List (Nat × Nat) := unpackCursorV4 0x990664099025c27589d017401a8a680978a5c097005b056815904d253208b062b04ac02a04a802808496100818a040810003040810104001 0x148800192006500844089780054b4002a5687f929000693a1fc49a001a3e87e91ec23c8f0001474000a36000d1a80068ca1cc29a00194a000ca3000651400327d0cb13d00049680064a8003252001926000492800249000324200183e000c1923ac0b61f80530fb0250cd810c30c064192022000a3c00051f43408f611047800093e87c89ec3e04f000125c00092d00041f00020c80014a90a223c00153443d89800054b8000a5800152a00029420fa4780029688760b0000a5500038a8001b540004aa0280170005298002c5e87622e800ad661e86a2001b4d8799a48006d161c4682002a590015288002934005492000a45001520800a5680052b20029568790a8800a5340052940009490004a4000a51800528a000941001497000a489f720ba0028557db826c3c41261e008af17041001417000a088f5003240f01100051e00024d20f86990ec26c00153243b853000527800292c0004aa00024d000524040e02000152d000a95800547c002a320014af43b05761d629c00194a000ca3435c50800527d0ea13d001497000a4b400507c0028323d3814903408517e03b0e901987400a827404400148909023c000d2c4398940003498000a48000d2200029020f647800195886b0a800065100058a8002b4400049c000251011809800193c 14 16383 6 63 11 2047 25 33554431
def cc_3_136 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a44090063828b0e2c08b021c47939d447501d407405718512d401500140050013822c88a042800a0028009c10f6010b04001000400004 0x42d48f00012490b202c88e81e44700c210847800195c0014a600024c210625911903c88c018000759220e49911e24888d92243fc9021044790f416c0014b243905700032a90e214c88d0a4445c5121ae28110f26000152a43388f00052a800294c00162f443d17400369b114349000da2c41cd0400149a002a49000522800a9040052b40029560014a3000a51400525d0ce12d2c4826c44c12622408a737041001417000a08a18c0320ce0118879b64334d321dc498000a4400151e43c85b00052c800092c0014940002490005240000a5400149003340400054bd10f25d887127000692800348d0ff24200151f44348f6142478000a3a00051b000a8d40054650f615d0014ad000a5580052aa00293e86689e80024b4005254002929001493000249400124800292100141f000a0c920e05b10c02988581287fc08618a0320cc01187f1280006912198478001944000c9e4420d780056b4002b568839a90006d3a1fc69a000a3d000d1c80028d400346200194a000ca300064d800326a00192e86609696180f620c07310503538601880060b80030450c4019065808c3f8d721966990dd24c00052200068f21c22b800195400049600064a000124800192084b11e0002492202051100024 14 16383 6 63 11 2047 25 33554431
def cc_3_137 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5c0d2e0297014a82a500d26068f0946039c4dc90a647031e8a86523e0a5cc48e600730038c199a58bb245d40a92b0f9a06aa435009a604cd0c50ac1f520f80450580050 0x89f81600020d0ddc0385a001c2cf80e44e89722724980008242cf00e1bb80f0b3c0580008148a292f451094a28649d14224235c11f41d08f575027c9e413289c096c4dc4aa28024d13e12589e82f000a1680050acf1905289e027000612800308cd5504237801f44ec0f4dd80785ac02e89c016c21c07a26e03a001b4f0015a58006d1e346686000a4f001525800291c005486000a3f000d1d80028dc00346719b14f0014a5800a51e32628718713f000c9d80064de2fa26708912f89889741cc4b5f7809e00284b001423bc6010dc5407e00183b000c1bb5500cd8b405eba602e000415800209d5d0046a420228b580fc53406e28c02f13601300049c00028d800146b13413600049ac3e04d21a025c00092d844096000206800102c002a5e00152d000a9580054a4001a4e000d250006918003484000a3e86811ec2208f0001474000a3600051a800a5780052b40029560014a90006538003294001946000ca100024fa1a027a00092e00049680020f800106407902d022014965409483004207201d03f00c94800541d4022001b4f000da58006d1c003686000a4f000525800291c001486000a3f00051d80028dc00146600294f0014a5800a51c00528600193f000c9d80064dc00326600092f00049742204b400509e00284b001423800a10c00307e00183b000c1b80060cc00105e00082e000415800209c0010460008221ff00fc0b406e0c602e0c601300051f00028c80052bc00295a0014ab000a54800329c00194a000ca3000650800127c00093a00049b00024c924825c6c412a2ca09303ac4880050bc00285a00142b000a14800309c00184a000c23000610800107c00083a00041b00020c810005c00502a01b81303a808800103c00081d00589244bc1700050a912e04c000c2203b00f000369e001b4b000da38006d0c00149e000a4b000523800290c00147e000a3b00051b80028cc00529e00294b0014a3800a50c00327e00193b000c9b80064cc00125e00092e000495800249c001246000922001427800a12c00508e002843000c1f80060ec00306e00183300041780020b8001056000827000411800208950c03e6c401b2ca00bc4b404c00147c000a320014af000a5680052ac002952000ca7000652800328c00194200049f00024e800126c00093203909700144a806e24c14612200142f000a1680050ac002852000c27000612800308c00184200041f00020e800106c0008324648171eb40a8a8404c41702200040f0002075194078001b4f000da58006d1c003686000a4f000525800291c001486000a3f00051d80028dc00146600294f0014a5800a51c00528600193f000c9d80064dc00326600092f00049700024ac00124e000923000491000a13c00509600284700142180060fc003076001837000c1980020bc00105c00082b000413800208c00104512a01f3d680d950805d87a026001c5f000e2d800715c0038a6000b5f0005ad8002d5c0016a6000b4f0005a58002d1c001686002a5f00152d800a95c0054a6001a4f000d25800691c003486000a3f00051f44cc8f400146e000a3500051980028c80012be00295e0004ad80025680012ae0029560004a9800254800129e00194e0004a5800252800128e0019460004a1800250800126e00093600049a80024be26425c00092d898896000a17c0050b6002857001429800613c003096001847000c2180020fc00107c00083b00041b80020cc00106492302f3d6015964c09c82c04600081f00040e800206c00103513001989600c000205c00102d12b01589480a000204c001022002b5e0015ad000ad580056a4001b4e000da50006d18003684000a3d00051c80028d400146252113d00189c97c84d409a26200092e000491000a1780050b40028560014290006138003094001846000c2100020d800106a00082e000415000209800104484901e3d580d163c05882a02401602800a81444985700052a912514c000ca216404b0028070001b4f000da58006d1c003686002a4f001525800a91c005486001a3f000d1d80068dc00346600094f0004a5800251c00128600093f00049d80024dc00126600092f00049580024a400124e000923000490800a13c00509600284700142180060fc003076001837000c19c4900bc82a056c30027424811800207c00103c00081b00040b800204c001024000a3e000519000a5780052b40029560014a90006538003294001946000ca100024f800127400093600049924884b8d9025458e126072091000a1780050b40028560014290006138003094001846000c2100020f800107400083600041901340b8070054592026001811000207800103a6c903c000da78006d2c00368e001b43000527800292c00148e000a4300051f80028ec00146e000a330014a7800a52c00528e002943000c9f80064ec00326e00193300049780024b8001256000927000491800248800509e00284b001423800a10c00307e00183b000c1b80060cc00105e00082e000415800209c00104600082249100fc48406d4f002e0e4013000e2f800716c0038ae001c530005af8002d780016b6002b5a0005ab8002d580016a6002b520005a78002d38001696001b4a0005a38002d18001686001b4200052f800296c0014ae000a53000527800292c00148e000a4300051f80028f800147a00295f0014ad800a55c0052a600194f000ca5800651c00328600093f00049f433c4f610a27800092f00049700024ac00125200092300049143dc4840050be00285b00142b800a14c00309e00184b000c23800610c00107e00083e89381ec48c0f000107600083900041b80020d4001066000832891018c4800c000105e00082e000415800209c00104600082249080f9ea806cb1a02e413013 17 131071 7 127 11 2047 25 33554431
def cc_3_138 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40680b305902c806403201882c016002f05780bc05e027213809c02d85584a42500a70510a80208e04001820c00408200004000 0x8ac93c8aa93407d01e0588122d014c8ac13c8ac94c8ac14407c81e0580128aa94c2cf93c8af14e8ae94d8ae14c8ad9457df9428ad13e8ab93d8ab13c8aa1357169322ce92e8a992d07c02e0578228a90168a88158b4a5e8b42528b324e8b2a42845a3e83b23d7df15e79115271614e6af14262e13e5751328b112e8af92d8a812c8a392589b9228a785e00145a00145678d8528a704e000c4a000c466ab8420a383e00043a0004360640328430268a38252d581e89b81d48a13c00053447c13c0005342d001c2cf81c2cf12c8a505c8a484c2cc83c00042c2cf12c00042c7e325e00165a0016568a625271a24e000e4a000e468a5a42460a3e00063a00063646a23284513e83a93d8a392e84392d7de85e79085271584e6ae84262d83e5748328a402e2d602d8a401e8a38198a001289f011001424000c2437683c8a082c 13 8191 6 63 10 1023 24 16777215
def cc_3_139 : Nat → List (Nat × Nat) := unpackCursorV4 0x80059d966057c7562544550053c14e051c73e24f413d00e053800e003800e00311c46010043430c042c1080c1c107001c003100c00300003 0xd208c1a4d000e4a000e46000e45000e3e83f23d8c315e00155a0015568c2152000d4e8c194d000d3e8c113d8c013c000d2e000d2d000c3e000c328b28298a102171781d8bf8198bf0156aa8118af0180015548bb94c8b99448b813c89d12c8ae8288a50142c212e83c92d5c402e5230228b201a8b08198ae0188a501689d0112d715c8bb14c8b91448b793c8ad8288ad0188ac8188ac0188bb95c8bb154000d448b713c89c92c8ab8288a48142c192e83c12d5c382e5228228b181a8b00198ab0188a481689c8118aa8188b995c8b91542d694c8b693c8aa0288b825c8b7a548b724c8b6a440005248a98382cc8242c123e83ba3d8be15e8bd95d8bd15c00155a0015568bc9550015547e09528bc14e8ba94d8ba14c000d4a000d468b8945000d447179422d913e8b613d2d793c2d592e89c12d5c303e5220328b102a8af8298a80288a402689c0218a40168430152d03407919508b51440014447df92c2cfa306af9408b3934000c3471692c8b215c8b194c2d513c8a08148b0a5c8b024c89f824 14 16383 6 63 10 1023 24 16777215
def cc_3_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607b03c07620ac15602a05500a025002782d996a0b501a02c046003001800c005822c0148626012009004021820810400008000 0x16b914000529916a01800162f46691740056b319f351000da6c678d2400368b18a34100152c800a94400149a002a49000522800a9040052b40029590014ab466854400528c00294500149742044b40050b2f240517e3026c67412633808af1b041001417000a08a2d20331450110004aa465c4f232e2b80009248cb926800a91400125400092600149046689740054b4002a5600152a800a8fa10047a00295e8cd0aec6645380032940019468c20a1000a4fa33027b19613c001497000a4b400507c0028328b4014c510085f8203b1950198ca00abc6404400568919101800162a000ad123244711901388c691c00028d231807118b0342d69a000064f22ce030001c5e8c7a294638d780056b4002b568c51a90006d3a30669a001a49000d2080028f4003472000a35000d1880065280032920019468c18a080064d800326a00192e83f8968006125ac0082e3403d8c481cc6200d5aae06200182e000c11459806628602318513c0004a246044f23022980009248c091e80068d4001254000926 13 8191 6 63 11 2047 25 33554431
def cc_3_141 : Nat → List (Nat × Nat) := unpackCursorV4 0x81808082800180007f027f007f006c26670a6700670056a156805601520825d923841c0f1c001b021b0017871682168016801680158203250281028002010004 0x46f84900050485a213c8dd892000609237e4bd1bd2528de12746e890a10e47d08b2327e50af3ca8549c7429cd6614262f09f2a0c4c924e25a6be12a2df093169c494b342491b905e00142d000a159e4e0a51b804e000c250006119ac608408703e00041d00020d81d406404d02e49381680020a800104cb1b025000412000c08807003c6ac01d09011e41d450000127807a13800049a03a04c0bde0591b10203d800c1660051f9e4bc002a5a00152b46d4949c7e49c001a4a000d2346d09080e447c000a3a00051b01cc8ca10c27d08a13258909700024b400125804d1290004929074488006242fc905e79482938e4139aca084c5103e57601917bc0b8a4205a7b701a3d780c96f405883a0231b202c83a1201ab04e236226892612c20e0901bbc130a42078a7a024000e2f800b16c0038af20b4530005af800ad6c0016ae002b530005a78006d2c00168e001b4390512fc80c9780054b6002a5a00152b800a95a4044a71fc2528fd927c7c4938003496001a4a000d23800691a3e04871e924286891fc4c88fa19447b1e615f8f00af000a56c0052b40029570014ab477c54e3b42a51d714f8e80a7000652c003294001947000ca3473c50e38e28400093b00049d44cc4e400126e000936868899c2244ca194263073130000493800249800124afc805f00142d800a15de4a0a6e3804f000c25800611dac2086c5d03f5d481f00020ec00106eaeb03352381947100bcbda05b1c002b8db814c6d809e36604b1b0023355810a4c007d24a03a7b601b3d700c96f005cb2e02a42801320c80880071500036b8002b4c00049a0006d34005694001b46000da28006d1234449a002a458c911e80068d400329a00094500149e80024d610825518d1268d08a646444f23404b919024c000cae000a5323582791ab0188d500a42108e00014691a613c8d289800071740058b4001c56000e2a80071500036bc001b5d000da7000ad340014ba000a55000526800291400147b1ae23a000d1cc6b48e000346c000a3500051a00068c633e2ba0029558c78a6800651631427b1a91398d409ac6104c400325d08212d71a81ec69c0e634806ad15031000c1700060880036891a1018000e2a0006d523444711a0138 16 65535 7 127 11 2047 25 33554431
def cc_3_142 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a066809a026028061f827d05c8b7201bc36f01b426d01b014a891844601180460108441050403f089d8221474511304010f042c40128001 0x5540015288df02800165a00165600163e866a3d00155e8ef15d8ee94e000d4a000d468e594200153e00053a00053600153200152600152500143e0014328de82935d82148401d8ee0198ed8151000110006340005200007448ecb480007448ec25c000e5400064c000e48000644000e408e5150000d448661308c2a380006340005340007448c0a48000d308eb35e00175a0017568eab52000f4e8e534d00063d8ea23a000e398c0238000e36000635000e318e994d000d4a000d46000d4500053d000d3a000d39000d36000535000534000d31000d2e86612d2da83d8e90398e8835386831000c2e000c228de01935d0118e525c865a40000d34000d2c8c693c0005348e68188e6014000544000d288dd828000e4a000e46000e3e865a3d8e715e00155a0015568e5952000d4e8e514d000d3e00053a000536000d32000d26000d25000c3e000c328dd02935c82147601d8e48198e40150ce01183c9308e18282f882449681c21081083c1308e10282f802449601c2100108e326c0016648e2a5c000e542dfa4c01c23c83b9406191248e08382f783449401c20f01000b01000a8108e1a5c8e124c8d902400a01083b2408e093c3561303d89282d41242f703403d02c0004280004240740202d294c 14 16383 6 63 10 1023 24 16777215
def cc_3_143 : Nat → List (Nat × Nat) := unpackCursorV4 0xa702981905a18a8602141820e08082020807e11f807b0d5a5501940050013c14e053804d04dd63508d01292ca4029009c227009810488004 0xa4b00054bd20125d900127000692800348d1ee24200151f47fc8f40052b400295600149f000a4c800524c00292500141f000a0c8c0005b1fe0298fe8129ac8084f68032425011000d2c47b49400034891d315c000caa0002530003290000944000ca041fc4c23f4040002c540015a247e44d21b44700009348fb01c47d40d0a44680001930212008000717a3f08a51f735e0015ad000ad5a3e86a4001b4e8f69a68006924003482000a3d000d1c80028d40034631d814d000ca5000651800328a00093d000c9d00064e400326c00093500049a00064c400325c001922000c24b59c105c7e07b1f30398f901ab58c0c400305c0018223d980c908c0463da6b8001b548ec92600068f20fc28000192400052200028d00032591ef25e00152d000a95a3dc4a4001a4e8f692680068fa3d847a00194a000ca300064f8003264001926000c9280060f80030645f602d8f5814c7a8094d600427b201921100880028d0001240000c548f41ac0002d523ce4d8002a6400052e000a9600014a8002a508ef0b0000a55219c260000c548cb92c000a5000058bd1de45d000da6c794d2400368b1d5341000526c79092800549319624800152300029140054831e315d0014ad000a5580052aa00094d0014a5000a52400528c0009450004a2000a50400525d0ce12d2dc826c7881263c208a738041001417000a08a37e0326bc0118ef136433490000526800292c 14 16383 6 63 11 2047 25 33554431
def cc_3_144 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe457c02ec1dd80bb01720ae405b82ae12bf3d701ae005c00b0115c0ab015600a8093831f1034146800cc0980330006000b418425020c02040400001 0x8e411f43ec8c9fa62bc00295a0014ab4880548abe29c00194a000ca3188c5098c627c00093a00049b487c4c800325c00512a3dd89480dc498003244da7121000c903e5c169ea00ace4104e6b482131800f95e00648ee02e3dd81490f008886004242b02047100f01d40764340a921803c90e80e05d006243402817301890c00a05c84a243824921b06c90c832071c17242e09800184466701e01d40b00038bf28d45b000e2bca2914c0036bf28435b000dabca0cd4c00369e001b4b000da38006d0e5024bf28025b93e12bc9ec94e46e49f23224d000d25800692800348e001a4693b122c73c8fe38e47c001a3b000d1bc40c8ce1f446527515f9348af499056c0052b52631570014ab496454e4702a523714f9198a748c853646227f22913e000c9d80024e800326e000936914099c3484c800325e00192e000c96bf4017df2a0b6f4f057796029b97413c0030960018476b4021b17c0fd75407c00183b000c1babb40cd49006493102f3e10159ee00a4b8004e43b023215010c89c07d1c203b22501b91100cc88405e43c02b2160130b880880071521b4469084120000d2e000a93242605121202400049e42104c24122991fa13c8d611848205723f229800093c90701e48340c0003ac92143480005a2481c9b00054c91f825c000d2a47d09324224912102448f7120475453241e29120c1448e58a042084c00054d120126000152a478c5b00052c800095c0014ac00025500052a108113090481000071500036a9208134291a28000a50084e020002c5e900a2e800ad6640e6a2001b4d9031a48006d163e8682002a590015288002934005492000a45001520c79c5740052b40029560014aa80025340052940029490014a30002514001288002941001497000a4880050b2f2b0517e7826c81412640808af27041001417000a088f6a0324260119009b6000ad923d0498002a3c8400a0000a4900014a8000a34 15 32767 7 127 11 2047 25 33554431
def cc_3_145 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc03186c30f0c0c302f46a1727449d027409c0609a7535b486c05b006c019c567019426404f673718c853104ac62a04a020c701860408004 0x92105c92084c92003c91f83491f02c0c601c21b9203df82821c0208e612e8801225da82e91d8223df81991d0118e5a3e87fa3292c15e92b95d92b14e92a94d92a13e92893d92693c00053a00053692613500053486b93292592e92492d5d983e5268323df02921b02147401d92301a92281992181891e81691e01591c8140c5811000e58000e54000e44000d2c00054491b35e00175a00175691ab52000f4e91a34d00063d000e39000635000e31000d4a000d49000d4691a141000d36000d35000d2e000d222af83d0e083931383501e031000c2e000c220238190db011000e46000e458e523e87f232000d46000d45000544000d2e000d2d5d903e5260323de82921a82187ea40000e3c000e30000d4886a940000534000d2c5d884c86d23400074486d24800054491784891704404583c00042400052c91835a000f56000f4e000f42916a5e00165a001656916252000e4e00064a000646000e42000e3e86aa3d000d4a000d46000d3e000d39000d3286e931847930000d2e00052d00052c000d29000525000d22000d21000c3e63283d5d783c000c35000c3263182d9158299150255778213de01921a01186aa4c000e44000e3c87095c000d3c00052c47c95c72913c0dc12c91302847102490e81421993091312c0b9120023038000c302af0240c604852583000042c8e4a3e87e2327cc15a7a915672f14e65494263093e57893249912e0cf12291205e00145a00145679705201e84e000c4a000c4601e04291183e00043a000436577832000c2e00282a01b826000c220dc01e0b901d023238000e300ba92c21903047101c90e010217820308814000d205d683c217020000410 14 16383 6 63 10 1023 24 16777215
def cc_3_146 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8b11c4310bca69982338c20365d90641364c1304c0d628ca0280731c07010c40100040000000000 0x92995c92f95400052492115c92d95492ba6c930a6493015c92f14c000d4492e93c00152c92e01892d01400055492993c92101400054492913c9208148c693c84b13000052c5db03c5280305da82c52782092995c92914c00053492512c9240189200148c692e92812292782e9270223e001921c81186d13c92381891f81492513c00052491f01492413c9239343088148e692e88092292202e527822 10 1023 4 15 10 1023 24 16777215
def cc_3_147 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02b893c89e04f02781342806bd0de80ec27603b01d02e41700b801b82d816a09580a024822010c1038a103080010c002000 0x49e49124fe2d927e06c93e83049809700034a926c16c0014b200064b000525000192493289000060b800304527a25a93c92b000693a46849a00194e93c0a6c9dc53000325c00192d000c27000610800307c0018329340b4495c5800052a8001c540005aa49c49300014a8001a440004aa064017000529926545e92ba2ec9d0d664e66a2001b4d9391a48006d1646a68327025993792880029364dc492000a45916120c9b45664d82a200294d000ca4800a5140032831ce12e8810913f50175ea80aafd304d935824c9a8115e5c082bb702e5288111f040648740232621540014aa00025100052a800092486d09e00024d0318030611014934136000a9924ce2b926613c93289649605b00052b12611509310ae497c4f24b6028000944 13 8191 6 63 11 2047 25 33554431
def cc_3_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xc201800b0006000be057c02f805f00be01780af005e00b60d6a061d71b5136005a24b40160123123e107c00f801b08340440505060a0012040048000 0x253c690001b4494d82e0e2c14252c2b8f5d15077c02600061125280780018347670164a4c090e30098001b4f000da58006d1c003686001a4f000d25800691c003486001a3f000d1d80068dc00346729d14f94e0a5ca6851e53228600193f000c9f00064ec00326e001933000c9900064bc00325c00192b000c93800648c00324529804f94b825ca5411e52408600183f000c1d80060dc00306600182f000c1700060ac00304e001823000c1124d007e522036cb20170d9009800717c0038bc001c5b00162d000715c0038ac001c53960a290006d7c0036b6001b57000da98006d3c00369c001b4d000d2f800696c0034ae001a53000d278002934003496001a49000d238002914003486001a41000d1f80068ec00346e001a3395f0afcaf056e5682af2b1153000ca7800653a46629a00193f000c9f00064ec003272001933000c9949d84c400325e00192e000c95800649c0032460019227ec02fbe6416deb60aef2f053000c27800613a55e09b2a104c000c25800612400308e001845000c21800610a53e083290040000c1f80060ec00306e001833000c1780060b8003056001827000c11800608926603e7c301b2e100b90f404c0034a926624894712249d05b00052c800294c9328a449c851000528128c030000eb2497492251648927316c0014b248d45300052900029449328a049c45700052a800294400049a00025521b427928801894380a00069125126b8001b549380b6000a59246029800094400149e4a184e250a2680029309378b6000a59245827800293800149a435c4c25042a927a35493392e00069524da2d8002964000c9649944a0003248002920 15 32767 7 127 11 2047 25 33554431
def cc_3_149 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d2a74099125c297025c0970254295024c2853a140850204480057245c017005a096805a016805a01680580960057055c053109ec2604026 0xb1a25808c0001c5c00162c000715246a8a12bf358000daa4aa413253a08127a24095e8ae4aa01725380a069a03c1c58184ae0d60d346a12b604c1c582000071b00058d0001c6495da30000b1625748a0001b6c95c9b04acc5424f22612b706c95a8304a981325340812b32649590ae4a941725320a000184495822f000b1680058acfdb452000da68006d2400368a001b41000526800692400148a001a412af8a6800c524c5428a04d141000c970006489fb40bcf9c05a7af82b3cd014800308c001845000c1f00060e800306c001832000c1700060a800304c00182244100f1f10068b8802c43f0127b00144ab409254e6b869a35000c81c4a909725464a85c523c00c0244ab8d3e5586972ab3479551a1800693c003496001a47000d2180068fc003476001a37000d19800653c003296001947000ca180064fc003276001939000c9b80064cc00326200192f000c95800649c0032472a904f954025ca9811e54a0872a203f21f81db9140dd10406600182f000c15800609c00304600181f000c0f000606c00302e001813000c09000612000349c001a42000d1f00068c9fb22bcf9b15a7ae0ab3ccc54800329c00194a000ca3000650800327c00193a000c9b00064c926825c71712a2e189306c848a5400bc00285a00142b3cc014800309c00184a000c23000610800307c00083a00041b00060c809a05c03c02a2e3813000c08800303c00181d 14 16383 6 63 11 2047 25 33554431
def cc_3_150 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9a1a980a901a6067ecf7e017e007a087a007a00780478007800738973806f096f006e026e006d025f1c521a5200441c4400371a10cd10800f82019c00820001 0x7f41af000ad680056ad2e035203a9a70006d2800368c07634200051eb1b08e400146b2df2316df09f00064f400327804d139000c9a911c4c80062631d112e8828913f88179e760a4e5a04e6b582118a00f8abe07ac6902e57b0111f38068f8e0325cb016223808cb740f0dfe2912dc1442230901c94170abe098cb8024000e2fcc9916c0038af3244539919afcc74d7a62e6b6002b5a98b1ab800ad5a6226a730535291b9a7cb24d3a46469a001a5f97f92d800695e5fa4a6001a4f000d25800691c003486001a3f00051ecbf08ee5ee472001a3700051acbd88ce3d24632f315f9790adcbb055e5d62a600194b000ca54b3c52400328e00194691b8a1c8c850400326e001936000c9ac75c4be3a025c00192b000c93c42448e208244fe105f7cf82dbda015de700a6e5f04f000c25800611dad40872e803f31301ecb940ee5c40732e103796f01acb6c0ccdfc062c6802f5dc81700060ac00304eaf202352901124dc07cf9a0367c60192e500b914404c88602327f154967136000a9925b02b8001954000c96000a4a24962480019209699284a085b25ac0d92d50609699b24b349b00054c92d215c000caa00064b24ca250002924000c90000691800348b2d0146000ca2c9dc51246825c00192d000c1f00060c80012a80019440014a610dc5000038bc001c5d000dae8006d5400369a001b49000da28006d040034ba001a55000526800692400148a001a419670accb3454400529b24b1490014a2c99450400325c0019227ef826cb3012659608af37041000c17000608a46849a001a4a000d23000691400347c001a3292c0af000a5680052ad265152000ca748d053400327c00093a00049b00064c800325c00192d000c1f00060c808c05244202103a80e85d4064abc02a1b8011000d27000690800347c001a32000ca5000651800327c00193249b09706e448a5900bc00285a00142b3cdc14800309c00184a000c23000610800307c00083a00041b00060c82f205c00502a01b81306e008800303c00181d000d1f00068c9fbe2bc00295a0014ab4b1854800329c00194a000ca3000650800327c00093a00049b00064c80ea25c00512a01b8930718488003094001846000c1f00060c91e605c441022000c0f00060740038be001c5b000e2b800714c0036be001b5b000dab8006d4c00369e001b4b000da38006d0e5b24bf2d725b96a12bcb4494c00349e001a4e967926800691c00348a001a43000d2100068fc00347c001a3b000d1b80068cc00346400195f9650af000656c0032b40019570014ab000654c0032a4001947000ca3000651400327e00193e000c9d80024e800326e000936000c9980064c800325f2c912e000c96bf7417df3a0b6f6405779a829800613c003096001847000c2180060fc00307c00183b000c1b80060cc00306493502f3e2815972009c88004600181f000c0e800606e58e03200181796280a800604c00302269b13c00149800071740038aa001b5e000dae8006d38003694001b46000da100069740034aa000a3d000d1c80028d40034632c015d95d0aac8d44f40052732bb13500149880064b8003244fdb03d96181ccb080d5e6006200182e000c1100071500016a929e040 16 65535 7 127 11 2047 25 33554431
def cc_3_151 : Nat → List (Nat × Nat) := unpackCursorV4 0x91062c6841e08282020417f09762571958155053484c05282490524049011c23d28f01390ce403120c012d0c9c6270094209700c60300003 0x14a92fe46c001632000a9325f4490002a448f71200006d323d8680000a44000ca247504f00032580019200005a200025200010580009202260080006d380036852fb25e00152d000a95a5f44a4001a4e0005250002918003484001a3e8f611e800652800328c00193e8ec89ec6004f000326a001932000c9700064b4001252001925000c91000248400124000183e000c1931b00b65f20532f802557a0109f280648960231ec348000da24760970001498001944000c920002d100018a92f5458000e2a4bd0db00056c8001b5c0015ac0006d5246a6a12b214400162a0002d125dc0a12ee35c0015aa00071b25e28c0001b6c0015b40006d9246a6c12f035c0015aa4bbc1b25da0c12bd14497381c18a40d08940212ea36c9749b21734d70078698e4713497302418a01108900200190109739ae4b740d00300212e614c37f8a01f244a0c4e0880018280db01029540c00010591d223e8831193f8c579e782a4e6014e6618a131a84f95ee26470f12a2e60934b901780050b400285679d02906281380030940018460dc0214b8c0f800107400083657a01901340b800305400182600181100f0078dfe03a1c134c000ca606d8500c500792dc0303e400c00064b1778078000820 14 16383 6 63 11 2047 25 33554431
def cc_3_152 : Nat → List (Nat × Nat) := unpackCursorV4 0xd61cb82485201900460a300fc7781bc01d82e816e1b215804b82561aa05482a4052027091888c04408e506823401418904402008 0xac08a000294022800848d517a6208bb3223599909a88006d364ac692001b459329a0cc109665fc4a2000a4d99012480029165f44832f415d9780aa80065340052920019450014a0c7584ba210244fa105979e828bfa013663e09331e04579d020aefc0b94b00447cc019227808cc54d52634070000a3898d1ae000ad526388d8002c649789ae48d4d3263626931903898c01a48d8db00056b131435098a9ae4c2c93261a6b8000a389898104c411b26288c92f535c0015a64c484d00016a930d1340005a24c304d230a2780009205df01e4c2c08261404130b24c98511e4c34972618498000a3c9848181a6c4f246c6bd31035d9391a74c3cd3400147b30e23900051ac7b88c661026d2bb1358ea897441c488c5c07b30703998301a9c180c577a05ca570223e580c913404660649930345c00162a000ad100016a8001b44982236000b1926044b8001a54980926000a922600488002a40 13 8191 6 63 11 2047 25 33554431
def cc_3_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe05fa07593e806cb0b94071036181c1054a727c34e829908ee89dc03a037400e801c8139007004ce246278c00101020001c482030400020c0008000 0x4f01e0002090001258002b5e0015a94d0cd2800568c002a5e00052d00029580054a534024e000d25000691a67e484002a3e87511e800a5680052ac00293e00149c800a4ca1dc2630a113000149700024b4001258002929000492800a48800524200283e63981eaf140f000506a002832638816ccf80a667a04aafa0213e980c91740461d4498002a4400151e43c85b000527800092c48a8b63fdc4f04382593390284800124cc00508b826133912c0ee09001200e000506056e0240c601c29700c00010591dc23e8861194004579d502a4dfa14a6e88a331bc4f95f826493912e10109100fc1780050b400285601f0294cdc1380030940018466b70214cd80f800107400083657d019000a0b800a05403702600141108700783b803a048238001518077c4b08b606090001c9978081160080c220280029205e181e115c0800010211db23e88591915bc5780052b40029563240a9398c5380032940019469998a131c44f8001274000936999099000a4b800a2547d212901b893000a489edc2420029207f502f3cfc149bf2094dd004663701f2bec0c921405c7d202923081111640848a804090001e03b80eccb411265607933001c0ef00c4cb40503ba03132b0140ee0944cbc4904560d932e05c99602a4ca8130005088ed003c03b8164db517c0058b6002c579b5229800ad7c0056b6002b570015a9800ad3e6c8696002b479b19a1cd7c97e6b84ba002a5b00152d000a95c0054ad360255975927cb4492e56248f27b2438ef91fc7688f8005476002a37888119c4288ca6be2bf35d15e9ae0aecd6c53e6a429d34f14b000ca54d3851c00328d34514391c0a14d104fe67827c00293b00049d000a4dc00126d33b133873899000a4bc00525c00292d80002f800a16c0050aef3e053730827b7dc12db9e08ed6c04363681faf000f800507600283757c019a9640c927005e7d602b3e7814973809c8c004645302199d00fa3fc07667003733501999a00bccc40566520261db011991236000b19246a698002b4892b1a2000ad0264e27131b134000eb24c851b00058c8002b4c9329a4000ad1246a68132513898909a4c70da26206c0002b54000e2a0002d5261a268001a44 15 32767 7 127 11 2047 25 33554431
def cc_3_154 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60e16aa1b443a204f0a7813819a0cc0658328155029053848853e19f00e067003411904c806402e10e243101410a0050000a000 0x4aa000b17a6bc8ba001b4d9391a48006d1646a682000a4d001524800291400548200295a0014ac800a55a6bc2a20029460014a2800a4b800524456f04d112824993011407c08200282e0014110124064434022002a5600152ac7788fa21e4640029560014aa800255000525c00292d5e481f29780c8faa05245f0219a88ac4954540003288001c540005a24d60970001488001a540c782600064f26b48bd35945291b1af0006d680036ad2353529329a74954d366ae49335624100051ecd548e400146b33f2319690a4c98050400327a002939000c9a800a4c63ba25d10e122732026b748115cc607b3540399a981ab5b80c579005ca5d0223ea00c917804669a2880019440004924d449700034a92cd16c9a809e49944b24ac2b80019489a60a04d345326962793470149290a64d2c51000124924114c9a38a249549726984a926c16c9a50a6000a51269227800192c9a400c4d1805221a480002a3c001518000a5221d42800009340014962f1c1321b4468000b5486d11c00024d2684071341034 13 8191 6 63 11 2047 25 33554431
def cc_3_155 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f018f008d04772c768163a66380638063806282628062805f865f01482e1fd11f801b091b001a811609140414001400120411810c8a098609800882020d0004 0x70120ba669937e2389be91a006c16000569e002b4b0015a3800ad0e70449f38124b9c0123cdfc90c00547e002a3b00151b800a8cc00529e00294b0014a4800a51c00528600294100149f800a4ec00526e002933001497800a4ac00524e0029239be027919012dfdc08e8aa04300141f800a0ec00506e002833977817cb580ae56e04f27e02300140f800a078005036002817001409800a048005070002a5e001529000a8f800546400295e0014ad000a5580052a4e6714e6fe8a53754519ae628400293e00149d000a4d800526493b12e3a1095174449842c24400285e00142d000a1580050a537a04e000c250006119ae008400283e00041d00020d800506404d02e01f015175409800604400281e00140ecdd8531b5e280d2f05c00142a4dd00f0005068cd102c9b98121d0c17000569e002b4b0015a3800ad0c00549e002a4b001523800a90c00547e002a3b00151b800a8cc00529e00294e0014a5800a51c00528600294297689fcb544ee56a26f27d133001497800a4b8005256002927001491800a48800509e00284b001423800a10e6f007f37703b9ba81bcdc80cc00505e00282e001415800a09c00504600282249d80fcdc406dd6202e21601300162f800b1780058ba002b5f000dae800ad6c0056b2002b57000daa800ad4e70c6a2002b4f0015a5800ad1c005686002a5f00052e800a96c0054b2002a5700052a800a94c0054a2002a4f001525800a91c005486002a3f00151d800a8dc00546600295f0014af4d7457400529e00294e0014a5800a5240052860029429b00a0cbb04fe5a82772b413793e099800a4bc00525c00292b001493800a48c00524400285f00142f4e101766f60b800285b00142c800a15c0050aa0028530014294de41466e00a000284f001425800a11c005086e6603f6fd81db7500ddade06600282f001417000a0ac00504e00282300141124e807cfae0365d0017231009800a9926a04b136e254000cae499456246c2a80019509ad0a600065126d8060002d649a49244dac9126b22b800195491a8a60006520003289265140000caa4d605300032880009340004a243684f26d0031367014000d2a4da4db00056c935715c000caa4d0c53000128800193c9b309c4d944d000326135615c000caa4cfc4f000327000193486b898000a0b8005044002a5e9af12ecb4c92a56648c00295e9b10aecd8457000525c00292d00142f000a14800507c002832001534000a9900054a800292c 16 65535 7 127 11 2047 25 33554431
def cc_3_156 : Nat → List (Nat × Nat) := unpackCursorV4 0xd380d282c49cc186c180c003afa1af80af01ac0684cf8480800980007f02711c641a6400561c5600491a22cd22802182139c1301012401000002000000000000 0x29880c00010591e223e889919400c579d842a4e7114e6be0a131e04f960426473a12a2ed09307f01780050b400285610e0294e781380030940018466bd0214e740f800107400083657f81901340b800505400282600181100f8078e5803a22545c0014ae0868540c9a0993960403ee00c000a4b179c07800082003ba2f000b1680058ac078452000da6b9ccd2400368b39a341000526b1e892400148b3992417bd0a7000a53400529804d1490014a291b05080062831e112e8890913ff4179e820a464d04e2b7826b9c00f9af6064c7702e5808111f84068fb60325d9016236008ce5c130e582b13961542358901d401b0ade0b8eba0249afa2fce3917a6b88bb3c935f0015ad800ad5e78e6a73c334f000da6cf00d2e7746933b9347000da2ced0d0e60a682002a5f00152d800a95c0054a6002a4f000526cecc92e75e492002a47000522ceb890e3f8482002a3f9d411d800a8de74a46600295b0014ad4e485640052ae0029569af8a9cd7054400528e0029460014a2cbcc4fe5b22772be137940899c7984be3c025c00292b001493c45448e22224500205f00142d800a15de800a73a204f325826ce7c12e73809339b0479cc022ce5410ce56082e6f03f70081db7680ddaf0066c7602f5e5817000a0ac00504eafd02352f81124f807cfc00367da0192ec00b91d004c8d0022002a5600152ace4c5580052ab3611549af097000a4b400507c002832000c9e10dc4c00058b4002c56000daf000ad680056ac001b520015a7000ad3400549a002a4500051e800a8e400146a002a3196c0a4c99c50400327b24b139000c9ac9944c400525c00292273681ece440e672006ad77031001417000a08a6bc4ba002a5a00152b000a95400547c002a320014af4d785764ac29c00194a000ca3499450800527c00093a00049b000a4c800525c00292d00141f000a0c809005246702103b80e877c064adc02a21c01100152f000a94800547c002a320014ad000a55800527c00293249e89708744880050bc00285a00142b000a14a71a09c00184a000c2335dc10800507c00083a00041b000a0c83c605c00502a01b813087008800503c00281d00151f000a8c80052bc00295a0014ab000a549cda29c00194a000ca34e2c50800527c00093a00049b000a4c80ee25c00512a01b89308a84880050b400285600141f000a0c921e05c46602200140f000a0740058be002c5b00162b800b14c0056be002b5b0015ab800ad4c00569e002b4b0015a3800ad0c0054be002a5e9c912e800a95c0054aa002a530015294bc893e5ae4972bc247940121800a8fc00547c002a3b00151b800a8cc0054640029570014ab000a55400529f38f14e0014a5800652800528e0019460014a1800a50800527e00293e00149d80024e800526e000936001499800a4c800525f38e12e001496800a17c0050b6002857001429b9ac13dbfe096dd80476ba821800a0fc00507c00283b00141b800a0cc00506493c02f3ec815975809c8ca04600281f00140e800a06e7180320028179c500a800a04c00502269b13c000c98000b1680058ac001b5e0015ad000ad580036a4002b4e0015a6800a93400548a000a3d00151c80028d40054632f114d95c8a2c8d44f40032732bb135000c98800a4b8005244e6903d9c401cce1c0d5ae006200282e001411000a0d00058ba002c5900162a800b1440036bb385359000daab9a4d440014ba002a5900052a800a944ade2ba0031593278aa813454400525c00292200142b000a15400509c00284a001423000a109cd007cdfe03a6eb01b35d00c800505c00282a001413000a08915403c7d801a2e900b1190049b74071383034 16 65535 7 127 11 2047 25 33554431
def cc_3_157 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0e3818e022c36b81a0368019c166058c35e155c755095015208c222a18a41290098325049011c206c11b00546120c4800a20241060c006 0x38a8000b4498609a0006950ae06800019302398084efd17a77c8a525835e000dad0006d5a4ca6a523534e9879a6ceb492674e482000a3d9de91c80028d674c4632f514d95f8a2800a4f4003272002935000c98c7944ba228244e030496be820b9cc0f67780733bb0356bd018af3c0b94c80447df019239008c9c91b00036993b73409dc1ae4c288e2618690000a489db0104c3d16276e8a92f436c000dae4ed44d00056b91ff35000052a000a5523c827800292c0014900002d5000127000082c00049011c40400056bc002b5200152f00029680014ac002a529d9127000692800348d3a624200151f47fc8f40052b400295600149f47a04f632c278002935001499000a4b800525a000929001492800a48800124200092000141f000a0c98f405b3b10299d8012abfc084fbc0324700118ff9ac000ad523ce4d8000a5c0014aa000a4927584b8001c549d61ac0006d50001688001c549d6a2c00071527564d8002a649d512e00069627524a8001a500005224e9d1600038a8001a5c9d312c00069523dc4a13a104832702211bc040bb68d803e45c9d21a44e8cd11fe02893a005832682a11b40400380213a13489cb822006c0427402b872c1503ee894193015000505021a020 14 16383 6 63 11 2047 25 33554431
def cc_3_158 : Nat → List (Nat × Nat) := unpackCursorV4 0x8da48d808d808d018d008d00898773ac4857470247004700470046024600460046004502379b104f10000c080c00078907010602060002870280018200030000 0x28f800146400295e0014ad000a5580052a400194e000ca5000651800328400093e00049d00024d800126494112e3f309519704988f624400285e00142d000a1580050a400184e000c25000611800308400083e00041d00020d80010653e002e3f20154f7c0988f004400081e00040ecf680427b42493d905c00142a073013000308816103c00041a0006d3c003696001b47000da1800293c001496000a4700052180028fc001476000a37000519800a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e0008230004114f7407e7b80373db0179ec009800317c0018bc000c5b00162d000315c0018ac000c530016290006d7c0036bc001b5b000dab8006d4c0056a4000b4f0005a70006d340014be000a5b00052b800294c00149e000a4e00052680028fc00147c000a3b00051c80028cc003464000a310014af800a56c0052ae0029530004a7800253a7fc29b3f614c0004a5800252400128e0009450004a1800250a7e62833ec140000c9f80064ec00326e00193300049780024b800125600092700049180024880050be00285b00142b800a14c00109e00084e9f4826cf8413000109600084900042380021140010860008429ef020cf5c10000307e00183b000c1b80060cc00105e00082e000415800209c0010460008224a000f9f8c06ccb602e477013000e2a00028d27a60593d20209e78964f384800038ba002c5a000e2b00071540038a8000b5d0005aa8002d3400168a001a5e000d2e800693800549a001a3e9ea91e80064f80032651ee12d9ea094cf444961ae24200183e000c1932000b67a00533cd025550810800717c0038b6002c5a000e2b80071580038a6000b5f000dad8002d5c0036a6000b4f0005a68006d2c003694000b47000da30002d140034be001a5e000d2d800a9680034ae001a56000d29cf3094800149e000a4e00052680068fc00347c001a3d9d28af800a56c0052af363153000ca7800652c00328e001943000c9f80064f8001276000937000c9980064c800325f1e912d000c9580064a400324e001925000c91c3484860080be00285b00142bbd0814c00309e00184b000c23800610c00307e00183e00041d80020dc003066001832000c17b1ec0b4003056001829000c138006094003046a9c02149f80f9f8806ccb402e47601391aa2e00071624b08a8001c509df9ac0006d527942913c61440016324ef91600038a8001b5c9329ac0006d5246a6a13c81389da89a0002d22784690001b4496023648d51727826b0001b549e30a24f141227880893b83449e10244f0517261e8a0001b54 16 65535 7 127 11 2047 25 33554431
def cc_3_159 : Nat → List (Nat × Nat) := unpackCursorV4 0xed93b01e7179c0e607941e503940b9b2e01b60a4a49202480910644091022875eb17025b04de43604c453100c012f04bc02f000ec0204002 0x2c5e00162d000b1580058a4001b4d000da48006d14003682000a4d000524800291400148200295e0014ad000a5580052a40009460004a280064f8003274001936000c9900024b8001254000926000491198c1368000933ff0453f202080020b800104494601d3f480c99800549000233fb0389fe9ae000ad50c32470001a349fd0244fecd327f4298002b4f0015a5800ad1c005686001a4f000d25800691c003486001a3f000d1d80068dc00346600094f0004a5800251c00128600093f00049d80024e400126e00093300049880024bc001256000927000491800a13c005096002847001421cff00fe7f20773f80379fb81980060bc003056001827000c11800207c00103c00081b00040b800204c00102400082c00049011fc0800054bc002a5a00152b000a94800349c001a4a000d23000690800147c000a3a00051b00028c80052bc00295a0014ab000a54800329c00194a000ca3000650800127c00093a00049b00024c800125c00092d00041f00020c928a05a7e802932f81291f808528603b3f50199fa00a91e00467de0213ef1249f702e000a15039a0980018440b101e00020d000369e001b4b000da38006d0c00149e000a4b000523800290c00147e000a3b00051b80028cc00529e00294b0014a3800a50c00327e00193b000c9b80064cc00125e00092e000495800249c001246000922001427800a12c00508e002843000c1f80060ec00306e00183300041780020b8001056000827000411800208a7e403f3f101b9f800bcfb404ccbc048000814000426000b1780058b4002c560016290006d34003692001b45000da08002934001492000a45000520998c5367d62933ea1454a18a080024b800124400285e00142d000a1580050a400084600042280060f8003074001836000c1900020b80010540008260004112508078fce03465d01623e8094f980e27d06b8002b5430c11c00068d27ca0913e634c9f28a6000ad3c005696002b470015a1800693c003496001a47000d2180068fc003476001a37000d19800253c0012960009470004a180024fc00127600093900049b80024cc00126200092f000495800249c00124600284f001425800a11c0050873e703f9f201dcf8c0de7c406600182f000c15800609c00304600081f00040f000206c00102e000813000409000206000104047c010 14 16383 6 63 11 2047 25 33554431
def cc_3_160 : Nat → List (Nat × Nat) := unpackCursorV4 0x980095069402940094009400930293009300930090067830622c620062006102541a540053815380469a468046804582389a3880380138002b1a01d300820001 0x9ac0a60002512840278000934a0f80c5078052016690000b44a0d0ae5064541dfa098000844a0b81e00020d282c0594150240005a78006d2c005694001b47000da30006d0c00149e001a4b000523800690c00147e000a3d000d1d80028dc00146a001a33a128a7d09052e84228f41d143000c9f80064ec00326e001933000c9780064b8001256000927000c91800648a83809f41b04ba0c023d05010c00307e00183b000c1b80060cc00305e00182e000415800209c0030460018224a680f9fc006ccd202e48b013000da78006d2c00168e001b43000527800692c00148e001a4300051f80068ec00146e001a330014a7800a52c00528e002943000c9f80064ec00326e001933000c9780064b8001256000927000c91800648800509e00284b001423800a10c00307e00183b000c1b80060cc00305e00182e000415800209c0030460018224a600f9fbc06ccd002e48a013000c901224080003494001a46000d1f00068ca8222bc00295a0014ab4d9854800329c00094a0004a3000650800327c00093a00049b00064c800325c00192d000c1f00060c8fdc0524880214a580ed04006681e02a483011000c924ea89780054b4002a56a069290006938001494000a46000d2100068f8001474000a36000d19000652800328c00193e000c9900064b800325a00183e000c1950300b4fd8052666025a058109fb406490e02200182024300800068f800346400194a000ca300064f800326494912e24289150241780050b40028567a28290006138001094000846000c2100060f8001074000836000c1950200b8fd8055407026241811000607800303a00182480492f000a9680054ad405252000d27000292800148c001a42000d1f00028e800146c001a32000c9f00064ca80825a94b129333092d00c484003094001846000c1f00060c800305c00182d4a400f12100480038be001c5b00162d000715c0038ac001c530005af8006d6c0016ae001b530005a78006d3800169a000b470005a28006d0c003684001a5fa1312f00069768264b8001a5b000d2d000695c0054ac001a55a0912a000694c0034a4000a47000523000291400347e001a3e000d1ecea057c0052b60029579b20a9800653c003296001947000ca180064fc00327c00093b00049b80064cc00326400192f000c9680064ae81c252001927a05092800648c00324300705f00142d800a15de860a600184f000c25800611c00308600183f000c1f00020ec00106e001833000c1900060bc00305a00182ba03014800609e80404a001823000c10a51c07cfd4036665017240809998449000104800094c 16 65535 7 127 11 2047 25 33554431
def cc_3_161 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f008f008d8377ac77017602642464006400638162036200618161014b2c1ddb1d011d001d001b831b011b001b001983022f0102010001000100000200000000 0x287c24943d04c000c220006d3c003696001b47000da1800293c001496000a4700052180028fc001476000a37000519800a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e000823000411510407e88003743f017a1e00980020d0cd80480008140015af000ad680056ac002b52000da70006d2800368c001b4200051e80028e400146a000a31a1d09ea5484e4ce226b43913100049700024880050bc00285a00142b000a14800309c00184a000c23000610800107c00083d00041700020a800104c0008224a780f1fd0068cd602c48f012a198100006d2286a681432020a1991850c84d000369e001b4b000da38006d0c00549e002a4b001523800a90c00347e001a3b000d1b80068cc00129e00094b0004a3800250c00127e00093b00049b80024cc00125e00092b000494800249c001246000921001427800a12c00508e002843000c1f80060ec00306e001833a1b817d0d80ae86804f43102300040f800207800103600081700040980020480038be001c5e000e2d800715c0038a6002c520005af800ad780016bb45b35c0005ad8002d680016ae002b560005aad168d500016a6000b520005a78006d3800169a000a5f00052d800295c0014a6000a4b000d25000292400148e000a46000521800290400146e000a3600051a800a57c0052b60029570014a9800653c003296001947000ca180024fc00127a00093b00049d515c4e68a027000093700049b51344d688a26800093300049880024bc00125c00092b000493800248c00124400285f00142d800a15c0050a600184f000c25800611c00308600083f00041e80020ec001075442039a1d81c00020dc00106d438035a1801a00020cc00106200082f00041700020ac00104e000823000411253807cfe203666a01724600980065700038a142d04ca1602000061700038a142914ca140a000071780038ba001b5d0015ad0006d640056b0001b56000daa8006d500036a2000b4d0015a50006d2400368c000b450005a20006d040014ba001a5900052a800694400149a001a49000522800690400147a000a359d58ae800a5640052ab3691519d50a6d0b852685628b366141000c97000648a0140ba00285900142abd2014601209b42a049a13822bd1410400305c0018229d61a40002d128460b9422050 16 65535 7 127 11 2047 25 33554431
def cc_3_162 : Nat → List (Nat × Nat) := unpackCursorV4 0xed2cc1d79a4f842c6c306b816a8258a458805880580158005800568340ac40013f022d242d002d002c812b032b002a812a01142c1381128200a4008000800001 0x369e001b4b000da38006d0c00149e000a4b000523800290c00147e000a3b00051b80028cc00529e00294b0014a3800a50c00327e00193b000c9b80064cc00125e00092e000495800249c001246000922001427800a12c00508e002843000c1f80060ec00306e00183300041780020b8001056000827000411800208a8c803f46301ba3100bd17c04c0018be000c5e00162e8002d7c0036ba000b5b0005ac8002d5c0016aa000b53000da88006d3c003696001b49000da38006d0c003682000a5f00052f000297400149e000a4e0005258002924001486002a4200052080028fc001476000a37000519800257c0012bd48515da3e8ae000256c0012b20009570004aa800254c0012a547a151a398a8000a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400085f00042f51c01768d00b800085b00042c800215c0010aa00085300042951941468bc0a000284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e000823000411256007cff603667601724c009800717c0038ba002c5b000e2b80071540058a6000b5f0005ae800ad6c0056b4000b570015ab0002d5400169e001b4b0005a38006d0c0014be000a5e00052e800a93c00549c001a4b000d25000691c00348c002a439e6121000a8fc00547c002a3d0014af800a56c0052ae00295397e8a7800652c00328f28314300149f800a4f8001276000937001499800a4c800525f1fc12d001495800a4a400524e002925001491c39c4840050be00285b00142b800a14dcf609e00184b000c23b5f810c00507e00283e00041d80020dc005066002832001417b2380b4005056002829001413800a094005046ab20214ab80f9fe806ccea02e497013000da78006d2c00368e001b43000527800292c00148e000a4300051f80028ec00146e000a330014a7800a52c00528e002943000c9f80064ec00326e00193300049780024b8001256000927000491800248800509e00284b001423800a10c00307e00183b000c1b80060cc00105e00082e000415800209c0010460008224ab00f9fe406cce802e496013000da78006d38003696001b47000da1800ad0800149e000a4b000523800290c00147e000a3b00051c80028dc001466000a310014a7800a52c00528e002943000c9f80064ec00326e00193300049780024b8001256000927000491800248800509e00284b001423800a10c00307e00183b000c1b80060cc00105e00082e000415800209c0010460008224aa80f9fe006cce602e4950130004160002480928040002a5e00152d000a9580054a4001a4e000d250006918003484000a3e00051d00028d800146400295e0014ad000a5580052a400194e000ca5000651800328400093e00049d00024d800126400092e00049680020f800106495402d3fb81499c009492604295201da2c80cd16005491c023453010a298925148130003088001b4f000da58006d1c003686000a4f000525800291c001486000a3f00051d80028dc00146600294f0014a5800a51c00528600193f000c9d80064dc00326600092f00049700024ac00124e000923000491000a13c00509600284700142180060fc003076001837000c1980020bc00105c00082b000413800208c00104545601fa2a80dd15005e8a202600093433789200020900056bc002b5a0015ab000ad4800369c001b4a000da30006d0800147a000a3900051a80028c40052bc00295a0014ab000a54800329c00194a000ca3000650800127c00093d00049700024a800124c000922a2781e9fcc0e4ce206b44e03100041700020892a603a7f601933700a9248046890060001b48a251a0511c082890461447134000da78006d2c00368e001b43001527800a92c00548e002a43000d1f80068ec00346e001a330004a7800252c00128e00094300049f80024ec00126e00093300049780024ac001252000927000491800248400509e00284b001423800a10c00307e00183b000c1b80060ce89805f44b02ba24813d11808c00103e00081e00040d800205c00102600081200040c0002080922020000a3e000519000a5780052b40029560014a90006538003294001946000ca100024f800127400093600049925404b8fea25466d126248091000a1780050b40028560014290006138003094001846000c2100020f800107400083600041951100b8fe6055443026247011000207800103b43e010 16 65535 7 127 11 2047 25 33554431
def cc_3_163 : Nat → List (Nat × Nat) := unpackCursorV4 0x8880e5b1c80b8825f48be017c02f415e80bd016c3a2ac44048704c7218812e8a5d00b8096c12d805b005f60b81160408901000200038207000e00007 0x2b4f0015a5800ad1c005686001a4f000d25800691c003486001a3f000d1d80068dc00346600094f0004a5800252400128e0009430004a080024fc00127600093700049980024bc001256000927000491d20c13e90009747f047a3f021800a0fc00507600283700141980060bc003056001827000c11800207c00103c00081b00040b800204c00102400082c00049012800800054bc002a5a00152b000a94800349c001a4a000d23000690800147c000a3a00051b00028c80052bc00295a0014ab000a54800329c00194a000ca3000650800127c00093a00049b00024c800125c00092d00041f00020c92ba05a80002933d012927c0852b603b47c019a3d80a92640468ec02147612411882e000a1528ea0980018440b381e00020d000369e001b4b000da38006d0c00149e000a4b000523800290c00147e000a3b00051b80028cc00529e00294b0014a3800a50c00327e00193b000c9b80064cc00125e00092e000495800249c001246000922001427800a12c00508e002843000c1f80060ec00306e00183300041780020b8001056000827000411800208a8f203f47801ba3b80bd1d004ccf204800081400042e000b1740058b2002c550016288006d740036b2001b55000da880029740014b2000a5500052899f85768e42b34711554ad8a880024b800124400085600042a800a13800509400284600142100060f8003074001836000c1900020b80010540008260004112568078ffe03467801624f00951b4120c7a690002b44a3792400069128d80b146d248a360ae000ad3c005696002b470015a1800693c003496001a47000d2180068fc003476001a37000d19800253c0012960009490004a3800250c00128200093f00049d80024dc00126600092f000495800249c00124746e04fa35825d1a811e8d208600283f00141d800a0dc00506600182f000c15800609c00304600081f00040f000206c00102e000813000409000206000104049d01000051f00028c80052bc00295a0014ab000a54800329c00194a000ca3000650800127c00093a00049b00024c92b225c7fe12a33b89312704880050bc00285a00142b000a14800309c00184a000c23000610800107c00083a00041b00020ca8ce05c7fc02aa33013126408800103c00081da3080851844904600b8002854a3002600061102cc078000834 15 32767 6 63 11 2047 25 33554431
def cc_3_164 : Nat → List (Nat × Nat) := unpackCursorV4 0xa900a900a900a6068e30782c7800780077026a1a6a00698169805c9a5c805c805b824e9a4e804e014e00411a17d3168216010424038101050100008100010000 0x1a680b8000854a4f01e00020d293a05949c024000da78006d34001696002b470015a2800ad0c00149e000a4d001525800291c00148a002a4300051f800a8ec00146e002a330014a7800a52c00528e002943a5609fd2ac4ee95026f4a4133001497800a4b8001256000927001491800a48800509e00284b001423800a10e94607f4a203ba4f81bd26c0cc00505e00282e000415800209c0050460028224b280fa02006cd0802e4ac013000da78006d2c00168e001b43000527800692c00148e001a4300051f80068ec00146e001a330014a7800a52c00528e002943000c9f80064ec00326e001933000c9780064b8001256000927000c91800648800509e00284b001423800a10c00307e00183b000c1b80060cc00305e00182e000415800209c0030460018224b200fa01c06cd0602e4ab01300149012a80800054b4002a5600151f000a8c80052bc00095a0004ab000a54a93029c00194a000ca34a1850800527c00093a00049b000a4c800525c00292d00141f000a0c900c0524a90214b180ed25c06692c02a4a4011001492000a9780014b4000a560015294c04938003494001a46a4a121000a8f8001474000a36001519000a5680052ac00293e001499000a4b800525a00283e001419524c0b5008052681025a49010a014064950022002820253808000a8f800546400295a0014ab000a4f800526496112e253091000a1780010b400085600142952401380030940018466c0821000a0f8001074000836001419523c0b900805548e026252011000a07800503a00282400152f00029680014ac002a5273f927000692800348d48c24200151f00028e800146c002a3200149f000a4ca91625a963129340892d2284840050b400285600141f000a0c800505c00282d4b000f12940480038be001c5d00162d800715c0038aa002c530005af800ad780016ba000b570005aa800ad4c0056a4000b4f000da58002d1c003686000a5700052b000295400549f4ad24e001526d268930003496001a4a000d23800691800548b499244001521800a90800547e002a3e00151e800a57c0052b60029570014a9cbfc53c0032960019479420a1800a4fc00527c00093b00049b800a4cc00526400292f001496800a4ae92a252002927a48892800a48c00524200285f00142d800a15c0050a6e7d04f000c25800611dafe08600283f00141f00020ec00106e002833001419000a0bc00505a00282ba46814800a09e91204a002823001410a57c07d00403668001725100999f049000104800095c00162e800b1640058aa002c51000dae8006d640036aa001b5100052e80029640014aa000a510004ab000255400529c00294a0014a3000a50800327c00193a000c9b00064c800125c00092a0004930002488cfc0bb487059a4302a9ff014400105c0008224af00ea004064cf602a4a1011a4102418f8d20005689484248000d22520416290449148115c 16 65535 7 127 11 2047 25 33554431
def cc_3_165 : Nat → List (Nat × Nat) := unpackCursorV4 0xd201a403440e703ce019a07300d02c45b6880510022004106800500020003d061cbc30106000c00180028105000a0014001030102020004000800002 0x2974060002c58a5e22852e40c29746814b91440015a7800ad2c00568e002b43000d27800692c00348e001a43000d1f80068ec00346e001a330004a7800252c00128e00094300049f80024ec00127200093700049980024c400125e00092b000493800248c00509e00284b001423800a10e97c07f4bd03ba5d81bd2e00cc00305e00182b000c13800608c00103e00081e00040d800205c00102600081200062f800b1780018ba001b5f000dad8006d640036ae001b53000da88002d3c00169a000b4b0005a50006d269c4690000b470005a30006d169c2688000b430005a0800296c0054b4000a5900052b80029580014a6000a51000523800291800148a000a3f00051d80028dc00146600295f0014ad800a55c0052a600094f0004a6800252c0012954de149a6b8a4000251c00128d4d4145a660a2000250c00128200193f000c9d80064dc00326600092f00049700024ac00124e000923000491000a17c0050b6002857001429800213c00109a00084b000425532412698409000084700042352fc11696e08800084300042080060fc003076001837000c1980020bc00105c00082b000413800208c00104496601f40480d9a1405c95a02600294c0015a052d00f296606000284c0015a052c04f295e260001c5e000e2e80071700058b4001c56000e2a80071500058a4001b5e000dae8002d680016ac001b550005aa0006d4800369c002b4d00052e800295400149a001a49000522800690400147a001a3900051a80068c660429a001949000ca2ca2450660227b4b5139a5909aca184c400325c001922740026800612400308ad8404173f81ed2c40e695c06ad81031000c17000608a6066b8000b54a5502652a41024e22b8000954a5389e00024d294c0314a50147409ae0002d529422994a0140 15 32767 7 127 11 2047 25 33554431
def cc_3_166 : Nat → List (Nat × Nat) := unpackCursorV4 0x83c907020e0418183010602061b5ec6b02d4096122c005800af05581ab005582aa04fd61f413d845790ae015c02b025600ac014c313d826044810024 0xa9780054b4002a560015290006938003494001a46000d2100028f8001474000a36000519000a5780052b40029560014a90006538003294001946000ca100024f800127400093600049900024b800125a00083e00041925b00b501e05268b02525a010a5a80769c00334df015257808d3680429b42494d905c00142a0006d3c003696001b47000da1800293c001496000a4700052180028fc001476000a37000519800a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e000823000411537407e9b80374db017a6c0098002510d1424800082400162f000b1680058ac002c52000da68006d2400368a001b41000526800292400148a000a410014af000a5680052ac0029520004a7000253400327c00193a000c9b00064c800125c00092a000493000248a9ac09a80b049346022d35410400105c0008224b580ea038064d1202a4b3011a67820000b1629a28a14ce030a679a0533851000569e002b4b0015a3800ad0c00349e001a4b000d23800690c00347e001a3b000d1b80068cc00129e00094b0004a3800250c00127e00093b00049c80024dc00126600093100049780024ac00124e000923001427800a12c00508e002843a6981fd3480ee9a006f4cd033000c1780060ac00304e00182300040f8002078001036000817000409800204800103000082025900800028f800146400295e0014ad000a5580052a400194e000ca5000651800328400093e00049d00024d800126496812e4068951a2049896224400285e00142d000a1580050a400184e000c25000611800308400083e00041d00020d80010654cb02e405815532809895e04400081e00040ed31404298a2494c405c00142a0006d3c003696001b47000da1800293c001496000a4700052180028fc001476000a37000519800a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e000823000411532007e98e0374c6017a618098002110d0e04800081400162f000b1680058ac002c52000da68006d2400368a001b41000526800292400148a000a41a608a6a5a8524d1828b4c014100049700024880050bc00285a00142b000a14800109c00084d000c1f00060e800306c00183200041700020a800104c0008224b380f2030068d0c02c4b0012 15 32767 6 63 11 2047 25 33554431
def cc_3_167 : Nat → List (Nat × Nat) := unpackCursorV4 0x890087048602848384017f0a6f206f006c066a83698268036800658565016481648064016302618361806101608160015f025d83588a2fd219ac01b001010002 0x29fc2531a512165000f2c28048d36278e8503c40b0141a48090c22028a68020a7d09742b448a02a09cf4b04274881f361c0c993e05cb0902240b00d48e80580036bc002b5a0015ab0006d4800569c001b4a000da3000ad0800147aca323900051ad4048c6a0027d4ff13da7e89e25c44e4d3226b4fc132a7d898d3e44c234825d0ac12280a02f3d28149d2009cd8604274201f33ac0f593c05cb0802240a80d1a4405a9ea2894f705ca7801e00060d29d40594e8024a7a09853bc0b29ce0294ee02c13c00a53d0d129da058277014a7aa2a53cc4c29e40794ec02ca7300a53bc0d29dc0414ee234a779a253b40829e08a8cf1038a7601a53a91529ce068278020a739a209dc0829d08a8cf0038a7301a53d95919de2914f114469b0363bf81719d60994eb03c000c1a53a40b29ca048001c5f000e2e800b16c0058b4001c5700162b0007156a968a8001b5f000daf0006d7400569e002b4e0015a6800697c0034ba002a5b000d2b80069540054a6001a4f001526800692c00348e002a45000d2180068fc00147b54a23baa091c80068dc00146b5402339e6118cf1c57c0052b60029579b50a9cc9053c0032960019479450a1d4f44fe60a27b53a13ba9b09cd4c04dea4c26b51213391c098c82c4be34625c00192b000c93c45848e15624502605f00142d800a15de920a6ea204f000c25800611db0a08750f03f74181ed4300eea10073502037a7c01ad3900cd9dc062c9d02f5fb01700060ac00304eb0302353281125bc07d02403669001725c0098006d3c003696001b47000da1800293c001496000a4700052180028fc001476000a37000519800a53c0052960029470014a180064fc003276001937000c9980024bc00125c00092b000493800248c00124400284f001425800a11c00508600183f000c1d80060dc00306600082f00041700020ac00104e00082300041125b807d02203668f01725b8098006d3c00369c001b4b000da38006d0c003684000a4f000525800291c001486000a3f00051d80028e400146e000a33000518800653c003296001947000ca1800a4fc00527600293700149980024bc00125c00092b000493800248c00124400184f000c25800611c00308600283f00141d800a0dc00506600082f00041700020ac00104e00082300041125b407d02003668e01725b00980020b00012404b5020 16 65535 7 127 11 2047 25 33554431
def cc_3_168 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ac1ac0aa1a62a03a009e19c19a19629037ca7c07a16e66e06c16446025e15e027c2032001e11c11630a6024001000 0xa8e89a5470082a3846951d344a8d810547915249427151a134a8c22a54544d04f004151534413b810545915247c271514134a922b24924922a3e48927316c9ac8ae48d4532a32278001934a8b80c544c052a226b951056474f9b64074d71a4669950d04874202253c80d2a1cac950d14c6778a0366c1114d606000082c0c600c469c8fa15e46502715e7730a93a8c539a30284ca113e585899205c4a8d2624c00185e00142d000a1580030a400284e000c25000611800508550b03e00041d00020d960e06550a02e40a0155424098976044d2301e67780ed418532a082814f5030a8322a53d00c2a088a8e8503ca79818541d5919e469950514ca818a03a100f29e20611a512c8568902ffc0f000104043723c 12 4095 5 31 11 2047 25 33554431
def cc_3_169 : Nat → List (Nat × Nat) := unpackCursorV4 0x8405f867e01f417911dc27605d805a715c3570158155054834c1920447051c047010c44108f833d04cca13804c00d182830a00202050c005 0x153f35ca9f2b24c84db277c6b926534ca9d8a44c20512a4426953c564a9d92649249025762890b513000049606340b27904bd349252992927497490a41e47d11e232000caf000a5680052ac0019520014a7000652800328c002942a9c89f00024e800126d11a13293289749244b57f407ca6f0324ba0169a5c0952e203b538019a9b80a92ec046a4626153404ca9902054d1152a4226153245498489e54804c2a6aac924b34c98409e547c4c2a660995310408d609e00024817f0058a6d0201c591e54b04a57f024320e01e88e8094c244f0d3407897312c34b09218480921640413b614e9b60a14c4c4fa51826520d12e88e09154a00b94da04497301d67a00a8006d780056b4002b56000da9000ad38003694001b460015a100028f6422472000a35a97918ced457a6d62a531214e9458a14c204fa46a27b20c12e88d89154b80faa5a07b52b03c40a01c9a640d6a54065529031a938182fdc0b94d804497201d34a80ad48c912a4a2b951e13c000c9a5460062a2c02951d12ca908185454052a38258278014a909a2546c4b04ee029523454a9109e54684b2a40061514014 14 16383 6 63 11 2047 25 33554431
def cc_3_170 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1cdb81db80cd9ca551a500a481969c96809582879c87808701791c790078026a1c41523d0825af1e8e1e801e801d031d001d001d001b831b80042f00080000 0x151f000a8c80052b40029567528a7349050800527c0029324be897132c4880050bc00185a000c2b000a149a2009c00184a000c23348c10800507c00083a00041b000a0caac005c82002aaaf813132408800503c00281d00141a000ad780036b4001b560015a933acd38003694001b4669a9a100028f4005472000a35001518d5744f52fe2726a3135aae098800a4b800524400285a00142b3a58139b1208400283e00141e800a0b800504497c01e265009000717c0058bc001c5d000e2b80071540058a6002c52000dab8006d580036aa002b4fab39a7000ad340034be001a5d00152d800695c0034aa002a53000d27800692c005492001a47000d21800a90400347e000a3d00151d800a8e400346e000a35001519800a8c40052be00295b0014ab800a54e64c29e00194b000ca3ca3450c00527e00293d00149dd5904e400526f561135001499800a4c400525e00292e000c95800649c00524600292200142f800a16c0050ae002853752027800612c00308ed8804300141f800a0f400507755e03900141bd56c0d4005066002831001417800a0b8003056001827001411800a0892f603e81e01b35100b931c04c0032b8002c5d00162c800b1540058a2001b5d000dac8006d540036a2000a5d000d2c80029540034a2001956000caa800a52800528c00193a000c9b00064b80032446a105daac82cd5601550340a200182e000c11207406498c022001920262810000a9680054ac001a4a000d2300068f800346400295e0014ad000a5580052a400194e000ca5000651800328400193e00049d00024d800326400192e000c9680060f800306481c029262010a5e4076aac03355501525f00880061700058ba002c5900162a800b1440036ba001b59000daa8006d440014ba001a5900052a8006944d422bb553159aa90aaa5e454400325c001922000c2b0006154005094002846000c1d00060d800305c0018224bc00f130c0480030404c2010000d1f00068c80052b4002956000ca5000651800327c0019324bb89713044880050bc00285a00142b000a14800309c00184a000c23000610800307c00083a00041b00060caaa005c81a02aaa781312f808800303c00181d000e2f80071780058ba001b5f000daf0006d7400369e001b4e000da58006d24003686002b42000da0d52cd000034be000a5d000d2d80069640034ae000a55000d29800694400349e001a4b000d24800691c003486001a41000d1f80068ec003472001a37000d1980068c40032bf55715d000cad80065640032ae001955000ca9d55054400529e00294b0014a3800a50c00327e00193b000c9b80064cc00325e00192e000c95800649c003246001922000c2fd5441740030b6001859000c2b80061540030a754e051001427800a12c00508e002843000c1f80060ec00306e001833000c1780060b8003056001827000c1180060892ec03e81901b34f80b92f404c00368c001b45000526800291400325c001922000c17000608800369e001b4eaa61a6800693c00149a001a4b000d238002914003486001a3f000d1d80068e400346e001a33000d18800653c003296001947000ca1d4f84fea78277535137a9209980064bc00325c00192b000c93800648c00324400184f000c25800611c00308751003fa8701dd41c0de9ec06600182f000c1700060ac00304e001823000c1125d407d03003669e01725e00980075900038d8002c5c000db6000ad700036993d5340000d3600029900054b8000a5400052246b84f18020790da13caa480c552005154807954502caa201200071740058b4001c56000e2a80071500036bc000b5d0005aa800ad4800369c000b4d0005a28006d080034bc001a5d000d2e00029680014ac000a55000d29000693800549a002a4c000525000291800148a001a42000d1f4f548f400327d21413d8d689e00064d400326521112daa3894d51849623424200183e65301eb0000f000306a001832651816d50c0a6a8404ab07021000eb200071b00058b93d5348000da200069b00054b8000a4c 16 65535 7 127 11 2047 25 33554431
def cc_3_171 : Nat → List (Nat × Nat) := unpackCursorV4 0x90808f82819c81018100731c73007202641c63816380559c2d511e9d1e801d820f9c0f010f00011c01000002 0x192026c0104f2897a6a04a4001a4a000d2300068f800346525815e0014ad000a55a4ca2a400194e000ca5000651800328400193e00049d00024d800326400192e000c9680060f800306482702926b810a610076ae8033573015269008800651246a8bc002c5a00162b48d914800369a001b49000da28006d0400149a001a49000522800690678c2bd36e152000ca70006534003274001936000c97000648aae209a825049353022d5c010400305c00182241300c93580440030404d5010000d1f00068ca0522bcef0152000ca5000651800327c0019324c10971350489a240bc00285a00142b348c14800309c00184a000c23000610800307c00083a00041b00060caadc05c82502aab6813134808800303c00181d000c2233ad1780058b4002c566762290006d34003692001b45000da08002934003492000a45000d20d5ac5353082926a6145ab50a080064b800324502305e7a6829000613800309a00183a000c1b00060b800304498101e269809000717eace8bc001c5d000dad800ad680036b2001b57000dab0006d4c0036a2001b47000da30006d140034be001a5b000d2c800695c0034a6001a51000d278002934003496001a49000d238002914003486001a41000d1f80068f4003476001a37000d1a80068ce7922be00295b0014abcdb454c00329e00194d000ca5d5c852400328f56f145000ca1800650400327e00193b000c9b80064cc00325e00192e000c95800649c00324600192281402f800a16c0050aef4c053000c27800613400309756c049000c23d5a4114003086001841000c1f80060ec00306e001833000c1780060b8003056001827000c11800608930003e82301b35280b934004c0038ba002c5a000e2b00071540038a8001b5e000dae8006d3800569a001a5d000d2a800693400348a000a3d000d1c80028d400346323513d92589ccaec4d64ca26200192e000c9133ac0f59e4072d9b03569181880060b8003044002920267810000a9680054ad32724e933121000a8f800546400295e000cad00065580052a525614e000ca5000651a4ca28400293e00049d00024d800526400292e001496800a0f8005064822029267010a5fc076acc033565015264808800a4d00056bc001b5a000dab000ad4a46a69c001b4a000da349c8d0800147a002a3900051a800a8c40052b400295698d8a74a3850800527c00293d001497000a48aac607a82003935181ad5880c400505c00282241080c93340440050404cc010 16 65535 7 127 11 2047 25 33554431
def cur_3 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_3_171 (Nat.sub p 5472)) (cc_3_170 (Nat.sub p 5440)) (Nat.blt p 5472)) (cc_3_169 (Nat.sub p 5408)) (Nat.blt p 5440)) (cc_3_168 (Nat.sub p 5376)) (Nat.blt p 5408)) (cc_3_167 (Nat.sub p 5344)) (Nat.blt p 5376)) (cc_3_166 (Nat.sub p 5312)) (Nat.blt p 5344)) (cc_3_165 (Nat.sub p 5280)) (Nat.blt p 5312)) (cc_3_164 (Nat.sub p 5248)) (Nat.blt p 5280)) (cc_3_163 (Nat.sub p 5216)) (Nat.blt p 5248)) (cc_3_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_3_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_3_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_3_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_3_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_3_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_3_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_3_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_3_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_3_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_3_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_3_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_3_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_3_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_3_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_3_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_3_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_3_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_3_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_3_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_3_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_3_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_3_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_3_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_3_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_3_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_3_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_3_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_3_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_3_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_3_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_3_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_3_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_3_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_3_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_3_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_3_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_3_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_3_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_3_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_3_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_3_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_3_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_3_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_3_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_3_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_3_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_3_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_3_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_3_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_3_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_3_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_3_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_3_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_3_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_3_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_3_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_3_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_3_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_3_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_3_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_3_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_3_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_3_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_3_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_3_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_3_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_3_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_3_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_3_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_3_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_3_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_3_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_3_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_3_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_3_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_3_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_3_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_3_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_3_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_3_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_3_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_3_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_3_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_3_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_3_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_3_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_3_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_3_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_3_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_3_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_3_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_3_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_3_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_3_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_3_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_3_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_3_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_3_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_3_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_3_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_3_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_3_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_3_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_3_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_3_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_3_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_3_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_3_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_3_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_3_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_3_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_3_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_3_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_3_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_3_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_3_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_3_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_3_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_3_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_3_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_3_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_3_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_3_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_3_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_3_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_3_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_3_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_3_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_3_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_3_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_3_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_3_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_3_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_3_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_3_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_3_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_3_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_3_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_3_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_3_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_3_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_3_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_3_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_3_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_3_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_3_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_3_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_3_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_3_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_3_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_3_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_3_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_3_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_3_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_3_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_3_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_3_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_3_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_3_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_3_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_3_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_3_0 p) (Nat.blt p 32)
def f_3 : Nat → Nat × Nat := unpackForestF 0xab9819ab9815ab4949ab804dab8041ab4945ab682eab6826ab4849ab514dab5141ab4845000b4faadb4eab2819ab2815aad939ab103dab1031aad935aaf82eaaf826aad839aae13daae131aad835000b4baac059aac055aa715daaa819aaa815aa7151aa9159aa9155aa705daa782eaa7826aa7051000b47aa634da72454a7223baa4018aa4014aa1129aa1125aa202caa2024aa1029aa1025a72239a72233a9fb5ca9f564a7213fa9dd64a9da4ca7213ba9b93ea9b819a9b815a72139a98d64a9a454a9884ca99454a98840a72137a93a31a9383ea9383da96129a9383ca93832a93831a9402ea93830a72135a9295ca89d64a90454a9013ca90b44a90030a89a44a8d454a8db44a8e234a8d820a8d134a8993ca8c454a89818a8a454a8ab44a8a134a89814a72133a88b5ca88564a7203fa86d64a8694ca7203ba8483ea8482ea84826a72039a81d64a83454a8194ca82454a81940a72037a7ca31a7c93ea7c93da7f129a7c93ca7c932a7c931a7d12ea7c930a72035a7b85ca72d64a79454a7a344a79130a7903ca72944a76454a76b44a77234a76820a76034a7283ca75454a7282ca73454a73b44a73034a72824a72033000b43a5bb48a5bb44a6f819a6f815a5b949a6c01fa6c01ba6c017a6c924a6c85ca6c013a5b948a6a84da6a841a5b945a6683fa6683ba68c50a66837a67b40a67144a66833a5b944a6502ea65026a5b849a6181fa6181ba61817a62124a6205ca61813a5b848a6014da60141a5b845a5c03fa5c03ba5e450a5c037a5d340a5c944a5c033a5b844000a4fa57139a5983ca59830a57135a57039a5793ca57930a57035a44a4ea4d93fa4d93ba5484ca54840a4d937a5293ca52818a52814a4d933a4d83fa4d83ba5014ca50140a4d837a4e03ca4e02ca4e024a4d833a44a4ca44a44a4b14ea4b019a4b015a44929a49242a4902da49021a44925a4704ea4702ea47026a44829a45242a4512da45121a44825000a4ba43059a43055a2f15da42248a3f04fa41248a4095ca3f04ba3f047a3f043a2f15ca3d819a3d815a2f151a3a01fa3a01ba3a017a3a924a3a84ca3a013a2f150a38959a38955a2f05da37a48a3484fa36a48a3615ca3484ba34847a34843a2f05ca3302ea33026a2f051a2f81fa2f81ba2f817a30124a3004ca2f813a2f050000a47000a43a1835ca18354a2c019a2c015a18139a2881fa2881ba28817a29124a2904ca28813a18138a2703da27031a18135a2302fa2302ba25340a23027a24230a23934a23023a18134a2182ea21826a18039a1e01fa1e01ba1e017a1e924a1e84ca1e013a18038a1c93da1c931a18035a1882fa1882ba1ab40a18827a19a30a19134a18823a18034000a3fa13949a1604ca16040a13945a13849a1414ca14140a13845a0125ea0a14fa0a14ba1105ca11050a0a147a0f13ca0f018a0f014a0a143a0a04fa0a04ba0c95ca0c950a0a047a0a83ca0a82ca0a824a0a043a0125ca01254a0795ea07819a07815a01129a05a52a0582da05821a01125a0385ea0382ea03826a01029a01a52a0192da01921a01025000a3b9ff8499ff8459eb94d9feb5c9fb83f9fdb4c9fd14c9fb83b9fb8379fb8339eb94c9fa0199fa0159eb9419f681f9f681b9f68179f71249f705c9f68139eb9409f51499f51459eb84d9f435c9f103f9f334c9f294c9f103b9f10379f10339eb84c9ef82e9ef8269eb8419ec01f9ec01b9ec0179ec9249ec85c9ec0139eb840000a379e6a3d9e69299e902c9e90209e69259e68299e712c9e71209e68259e6252000a339e51489cab5f9e41389cab539e21449e20489e20449cab4f9e10489e0c5c9cab4b9ddc5e9ddc529dda399dd8399dd8359cab499cab479dc35c9dac549db0209da9349cab439caa4b9d824e9d80299d80259caa499caa439d4c589d63589d4a6c9d4a5c9d4a549caa3b9d34589d32589caa339d1b489d1b449ca84f9d0b489d015c9ca84b9ce84e9ce83e9ca8499ca8479ccb419cca419ca8459cb84c9cb1549ca84300094f9c99569c525d9c80399c80359c514e9c512e9c684e9c50199c59429c501500094b9c38399c38359b83519c2b599b805d9c18349be24f9be24b9be2479be2439bea389bea349be04f9b805c9bd04e9b80519b883f9b883b9bb14c9b88379b983c9b98249b88339b881b9b80500009479b7254994c5f9b60309b5a44994c539b2b6c9b38189b38149b29389b2934994b4b994b439b095d9b095c994a5599495f9af15199495e99495d99494f9a9c5e9a9c529ac25c9a9a499a9a419a9a399a98399a983599494e9a825c9a813c99494b9949479a694c9a32549a59449a314c9a313c9a30189a39449a301499494399493f99eb4a9a08389a083499ea4e99ea4299e82999e82599493e99493399481f99c92c99481b99b04e99b03e99481999481799914299913299481599801c99512499505c99681499505499581499504c99481300094399393896dc5b99293896dc5396db5f98f35998f35198f24998f04998f04596db5e98c46c98c13498d35c98c03898c03496db5b96db5798ab5c98946498982098913496db5398335d98334d983239984a5c984a4c98524c98523c98483098313698303998303596db5298046c981c5c98025c98024c98024496da5b97f46c96da5396da3b97c25e97c25297c02997c02596da3996da3397a45897a36c96d95f96d95b976c60976b5c97686c97735c97686096d95796d953974b6c974b6496d83f973b5c97314c96d83b97185e97183e96d83996d83796fb5296fa3196d83596e83c96e14496d83300093f962a5f96c15c962a5b96a86c96a860962a5796936496915c962a53968146962a4d96595996595196584996584596295e96292e96405e96281996315296281500093b96103996103594845295fc6095fb5894815f95e95c94815b95ac6095ac5095ab6095c35895a86c95b04c95a86094815795926495915c94815395845e94804d95134f95682495134b95134795134395104f95104b953b5c951047951043951a5c951a5495103f94804c95005e94804194f34894894f94894b94d85c94894794894394884f94884b94b15c94884794983c94982494884394881b94804000093794724490b45b946030945a4490b453942b5c94381894381494293894293490b35b90b35394115490b25f90b25b93e96c93e86c93e86090b25790b25393ba5a93ba5693b94d93b94c90b24590b15f935359935351935349938a4c93525993525193524993515993515193504993504590b15e932a6c93295c93293c93292c90b15b90b15793115c92d26492d15c92f95492d14c92d13c92d01892d95492d01490b15391c95e91c95d91c94e91c94d91c93e92915c92914c91c93d92712292702e92702291c93c91c93591c92e92513c91c92d92393c92393491c81a91c81992202e91c81891f05c91f04c91f03c91f03491f02c91c81691c81591d02291d01191c81490b15290b14f91a35e91a35291a14190b14e90b14d90b13f91535a91704891704491525e91525291502991502590b13e90b13390b01f91312c90b01b91185e91183e90b01990b01790f95290f93290b01590e81c90b92490b86c90d01490b86490c01490b84c90b01300093390634890902890902490624890624490614890683c9068309061448d84538d825f9048209041349023519023499020499020458d825e8d82538fea5d8fea4e8fea3d8fe8298fe8258d82528d824f8fd0208fc9348f94528f935e8fa8388fa8348f93528f90398f90358d824e8d82438f525e8f52528f524d8f523d8f50298f50258d82428f3b588f3a6c8d815f8f0b498f0a4a8f095d8f08498f08458d815e8d81538ed95d8ed94e8ed8198ed8158d81528ec3488ec25c8d814f8e8b5e8e8b528e8a3a8e894d8e88398e88358d814e8d81438e415e8e60188e60148e41528e414d8e40198e40158d81428e2a6c8e2a5c8d802f8e125c8e124c8e093c8d802b8dc25e8df1248dc2528dc24e8dd9248dc2428dc05e8dc04e8d80298d80278da2528da2428d80258d902c8d89348d802300092f8d223a8d22388d513c8d50188d50148d21398d21358d20398d293c8d29308d203589b3438d02388d08188d01388ce3518ce3498ce0498ce04589b14f8ca15d8ca14e8ca13d8cba4d8ca13c8ca0198ca01589b1438c82388c88188c81388c44528c435e8c5a388c58388c58348c43528c40398c403589b13f8bf15e8c293c8bf1528bf14d8bf13d8c0a3d8bf13c8bf0198bf01589b1338b615e8b615d8b615c8b61558b614e8bb15c8bb1548b614d8b614c8b915c8b91548b61458b6a5c8b6a548b6a4c8b6a448b613d89b01f8b51448a725e8a72528b39348a724e8a72428b195c8b194c8a712e8b025c8b024c8a712d8a894e8a894d8a894c8a89458a893e8ac14c8ac1448a893d8a893c8aa94c8a89358a892d8a88168a88158a712c8a705e8a704e89b01b8a3a528a3a428a485c8a484c8a381e8a381989b01789ba5e89ba5289ba4e89ba428a082c89b92689f82c89b92589b85e89b84e89b83d89ca5c89ca4c89b82d89b81d89b01300092e89a136894a3d89492e89492c89481989705c89704c89681389481889481589501f89481400092b89003d89295c89294c89202f89003c89003189081b89003000092788ba4888e03c88e03088ba4488b94888c03c88c03088b94485bc5385ba5f88934988904988904585ba5e85ba53885a5d885a4e885a3d88582988582585ba5285ba4f882b5e882b5288283988283585ba4e85ba4387da5e88002888002487da5287da4d87da3d87d82987d82585ba4287c13d87c13c85ba3587b26085b95f87835187834987815187804987804585b95e87714c85b95387415d87414e87413d87401987401585b95287325085b94f86fc5286fb5e86fb5286f94186f83986f83585b94e86e94c85b94386995e86c13c86c01886c01486995286994d86993d86981986981585b94285b93f86813185b93e865a5e865a52865a4e865a4285b93d85b81f86412c85b81b860a5e860a52860a4e860a4286085e86084e85b81985b81785e95285e94285b81585d81c85c12485c06c85c05c85b81300092385a93c85613985883c85902c85883085613585603985693c856930856035815b43853b51853b4985384985384581594f84f95d84f94e84f93d85114d84f93c84f81984f81581594384cc5284cb5e84cb5284c83984c83581593f84695e84a13c84a01884a01484695284694d84693d84813d84693c84681984681581593384502984502581592f84312d84301b84301781592e84193884193483a34383a24f83a24383a23f83a23383a14f83a14383a13f83a13383c25c83c24c83a02f83a02b83a02783a02381592d837a3d83795e83794e83793d81581f831a5e831a52831a4e831a42831a3e831a3d83192e83192d83185e83184e83182681581b82da5282da4282f82882d93e82d93d82d81e82d81981581781625e82c12481625281624e82a92481624281623d82902c81612682802c81612582594282593282581e82581d81612481605e82412481605d82312d81605c82212481605581604e81f92481f85c81f85481604d81e92d81604c81c12481c05c81c81481c05481604581812481805c81a01481805481804c81881481804481603d81602d81601e81601d8158130009228148487d1b5f8138387d1b538119488119448118447d1b4f81094881045c7d1b4b80d45e80d45280d23980d13980d1357d1b497d1b4780bb5c80a45480a82080a0347d1b437d1a4b807a4e8079298079257d1a497d1a43804458805b5880426c80425c8042547d1a3b802c58802a587d1a338018487d195f8008187d19537feb487feb447fe8447d194f7fdb487fd25c7d194b7faa5e7faa527fa94e7fa93e7d19497d19477f73517f72517f714e7f71427f705e7d19457f615c7f52547f50147d19437f135c7f13587f13547f11587f11547f10387f10347d193f7ef4587ef15c7ef1547d193b7ecc587ecc507ec84c7ec8407d19377e8c587e8a587e8a547e896c7e895c7e89587e89547d19337e4a5c7e4a587e4a547e49587e49547e48287e48247d192f7deb497de94d7e293c7de9497de9457e114c7de9417e013c7df9407de81a7de8167d192e7da2587da2547da16c7dc3487da15c7db14c7da1587da1547d19237d23497d215d7d83487d214d7d694c7d693c7d21497d21457d21417d212d7d201e7d295c7d32387d294c7d20127d192200084f7d046c7d00447c4a4f7cf0247c4a4b7cd15c7cd1507cd05c7c4a477cb1287cb1247cb0247c4a437ca0567c495d7c89397c89357c484e7c714e7c71427c482e7c5a4e7c5a427c48267c481e00084b7c31397c31357a7b517c23497a795d7c10347bd23f7bd23b7bd2377bd2337be2387be2347bd03f7bd0377a795c7bc14e7a79517b713f7b713b7ba04c7b71377b893c7b88147b71337b701f7b70177a79507b4b6c7b4b607b496c7b49607a793f7b2a6c7b2a607b296c7a793b7ae4607ae16c7ae1607b00507ae04c7ae95c7ae9507ae0407a79377a826c7a82607a816c7ab93c7a81607aa9507a815c7a99507a80187a89507a80147a79330008477a6954753c5f7a59307a5144753c537a236c7a302c7a30247a20387a2034753b4b753b437a0954753a5f79f924753a5379cc6c79c94879c94479c84879c844753a4f79b02879b024753a4b79815c79815079805c79883c798050753a47796828796824753a4379336c79313879313479404c793038793034753a3f78ca5d791a5c78c92a78c92678f14c78f93c78f02878c82e78e04c78c82a78c82678c822753a3e78b02878b024753a33785a3d78592e78592278582e78582a78713c78701078582678604c785822753a3278405d78405c75395575385f78285175385e78123e78123275385d75384f779c5e779c5277ea5c779a49779a41779a3977994d77c04077994577993977993577992e77992275384e77815c77802c75384b75384777684c77315477584477304c77303c77404477303477302c75384377224c75383f76ab4a77013877013476aa4e76aa4276ea5c76a93d76c14d76d14c76c01a76c01676a93c76a92976a92575383e75383375382f762a5e762a52762a4a767040762a46762a3e762a3276294e76294276413076293e76323c76293275382e76113c76102c75382b753827758a4e758a4275ea4c758a3e758a3275895e75895275894a75b84075894675a13075a02875893e75893275882275382675782c75413475405c75602475405475502475404c75402c753823000843752838702c5b751838702c53702b5f74e35974e35174e24974e14974e145702b5e74b46c74cb5c74b13874b13474b034702b5b702b57749b5c748464748820748034702b5374235d74234d742239742139742135742a5c742a4c74324c74323c742830742036702b5273f46c740c5c73f25c73f24c73f244702a5b73e46c702a53702a3b73b25e73b25273b12973b125702a39702a3373835873835473805873805470295f73646c73614c73614470295b733b6c733b6073386c73386070295773146c73115c73114c73114470295373003870294f72f01870294372d36c72d36472d03470293f72c35c72ba4c70293b727a5e727a52727a4e727a4272795e72795272793e702939702937722c5e722c52722a4172295e72295272293e72293272284e70293572194c720a4472081470293371ca4c71ca4871ca4471c94871c94471c82871c82470292f715b5e71b238715b5271593d71993c71593971593571815c71593171714c71693071581a71581670292e71124871124471115c71335c71114c71215c711148711144702923708b5e708b5270894d70eb5c70893d70d15c70d13c70893970893570893170892d70881e70914c709a4c70913c70881270292270745870736c70285f70285b703c60703b5c70396c70435c70396070285770285300083f7014587010546f025f7000246f025b6fe16c6fe1606fe06c6f02576fc1286fc1246fc0246f02536f015f6fa85c6f015b6f926c6f92606f01576f7a646f785c6f01536f68466f014d6f41496f41456f40596f40516f005e6f295e6f29526f002e6f125e6f12526f00266f001e00083b6ee9396ee9356c5c526edc586c595f6ec95c6c595b6eac606ea86c6ea8606c59576e815c6e814c6e80186e80146c59536e4b5e6e4b526e495e6e495a6e49566e49526c594d6df24f6e28286e28246df24b6df2476df2436e025c6e02546df02f6df0276c594c6da25e6da25a6dd05c6da2566dc0246da2526da15e6da93c6da1526c59416d394f6d394b6d785c6d78506d39476d514c6d513c6d50186d50146d39436d381f6d38176c59406d0c606d0b586d094c6d13486d09406c585f6cea5c6cea506ce85c6c585b6c8c606c8c506c8b606cc3486c896c6cb14c6c89606ca25c6c894c6c915c6c89406c58576c625c6c62506c61646c605c6c58530008376c494465445b6c39306c31446544536c035c6c102c6c10246c00386c003465435b6543536bcc586bc9586bc9546bc8586bc85465425f6bb0286bb02465425b6b816c6b81606b806c6b883c6b80606542576b68286b68246542536b594465424f6b49246542436b135c6b11386b11346b205c6b10386b103465423f6aaa4d6afa4c6aa92a6aa9266ad15c6ad94c6ad0286aa82e6ac05c6aa82a6aa8266aa82265423e6a90286a90246542336a3a3d6a392e6a39226a382e6a382a6a513c6a50106a38266a405c6a38226542326a285465415f65415b6a026c6a02606a006c65415765415369d15a69d15669d04d69d04c65414565405f69435969435169434969a24c69425969425169424969415d69785069415569414969414569412e69412269405969405165405e69196c69185c69182c69181c65405b65405769005c68c16468c05c68e85468c04c68c03c68d05468c03468c02c65405368b024677a3e68a024677a3267785e67785d67784e67784d68693c68693067783e68505c68504c67783d68312e68312268302267783c67783567782e68083c68083467782d67f12e67f12267782c67782667c05c67c04c67c03c67c03467782567a12e67a12267a01267782467781e67803c67802467781d65405265404f67535e67535267504165404e673a3e673a3265404d672a4c65403f66b35a67094867094466b25e66b25266f24c66b13d66c93d66d93c66c81a66c81666b13c66b12966b12565403e65403365402f66325a66885066325666324e66324266323e66323266315e66315266493066313e663a3c66313265402e66193c66182c65402b65402765925e65925265f25c65923e65923265915a65d05065915665914e65914265a93065a82865913e65913265902265402665802c65493465486c65682465486465582465484c65482c65402300083364f34865212865212464f24864f24464f04864f83c64f83064f044601c53601a5f64d82064d03464b35164b34964b14964b145601a5e601a53647a5d647a4e647a3d647929647925601a52601a4f64602064583464245264235e643938643934642352642139642135601a4e601a4363e25e63e25263e24d63e23d63e12963e125601a4263ba5863ba5463b85863b85460195f63736c63a35c63714c63924c63713c637134637018637014601953634a48634a4463484863484460194f63035c63334c63014c63225c63013c63013463001863001460194362f02860193f62d81a62d81660193e62c81860193362a93d62a81a62a816601932628a6c628a5c62882460192f62725c62724c626a3c60192b61ea5e62501461ea5261ea4e62381461ea4261ea3e61ea3261e95e62114c61e95261e94e61f95c61e94261e81660192960192761835e61835261834e61834261815e61815261814e61814261812e61812261803e60192561713c616234616014601923614b58614a6c60185f61134961124a61115d61104961104561101960185e60185360d12960d05d60d04e60d01e60d82860d01660185260bb4860ba5c60184f607b5e607b52607a3a60794d60783960783560781960184e60184360212960205e60481c60481460205260204d60201e60282860201660184200082f5fba3a5fba385fe93c5fe8185fe8145fb9395fb9355fb8395fc13c5fc1305fb835593b435f9a385fa0185f99385f7b515f7b495f78495f784559394f5f395d5f394e5f393d5f524d5f393c5f38195f38155939435f1a385f20185f19385edc525edb5e5ef2385ef0385ef0345edb525ed8395ed83559393f5e895e5ec13c5e89525e894d5e893d5ea23d5e893c5e88195e88155939335e63495e713c5e61495e614559384f5e0a5d5e085d5e084e5e083d5e324d5e083c5e194c5e193c5e082e5e08265938435dd35e5df2385dd3525de13c5dd1395dd13559383f5d5a4d5d585e5da03c5da02c5da0245d58525d584d5d583d5d823d5d583c5d695c5d693c5d582e5d582659383359382f5d381b5d381759382e5d283d5938235cf82d5d085c5d084c5cf81b5cf8175938225c195e5c195d5c195c5c19555cc94c5c19525c194e5ca95c5ca9545c194d5c194c5c895c5c89545c19455c795c5c19425c525c5c52545c524c5c52445c193d5c385c5c384c5c183e5c215c5c214c5c183259381f5c09445a6a5e5a6a525bf1345a6a4e5a6a425a695e5bb25c5bca4c5bb03c5bb93c5bb02c5a69525a694e5b7a4c5b923c5b783c5b814c5b782c5a69425a693e5a69325b515c5b514c5a692e5b3a5c5b3a4c5a692d5aa14e5aa14d5aa14c5aa1455b093c5aa1425aa13e5ae94c5ae9445aa13d5aa13c5ad14c5aa1355ac14c5aa1325aa12d5aa0165aa0155a692c5a685e5a884c5a68525a684e5a705c5a684259381b59e35e59e35259e34e59e34259e05e5a302c59e05259e04e5a182c59e04259e02e59e02259f05c59f04c59e01e59e01959381759425e59425259424e59424259413e59413259a03c59412659903c59412559405e59405259404e59404259403d59525c59524c59402d59401d59381300082e59283658c13d58c02e58f81b59005c59004c58f81358c02c58c02658d81b58d81358c02458c01e58c01c00082b58693d58a15c58a14c58901f58901758693c58693158701f58701758693000082758214858493c58493058214458204858293c582930582044538c5357f15857f15458004c57f05857f054538a5f57c92857c92457c82857c824538a5357994857994457a85c579848579844538a4f577128577124577028577024538a43576134538a3f57492a574926538a3e573924538a33571a3d57192a571926538a3253895f56f34956f14956f14553895e53895356b95d56b94e56b93d56b92e56b92653895253894f568b5e568b5256893956893553894e53894356395e56612c56612456395256394d56393d56392e56392653894256203d56203c53893556116053885f55db5155db4955d95d55d94955d94555d85153885e55c84c53885355985d55984e55983d55982e55982653885255895053884f554c52554b5e554b5255494d55493955493555484153884e55384c53884354e85e55103c55102c55102454e85254e84d54e83d54e82e54e82653884254d24c54d24053883f54c03153883e54995e54995254994e54994253883d53882f54323e54323254315e54315254314e54314254305e54305254304e54304254301a53882e54193c54182c53882b53882754034853c25e53c25253eb5c53c24e53c24253c13e53c13253c02253882653b02c53913453906c53905c53902c53882300082353313953683c53683053313553583c53303953393c53412c5339305330354c334353034953104c53103c5300495300454c314f52d15d52d14e52e03c52d01952d0154c3143529b5e529b5252a85c52a83c5298395298354c313f52495e52713c52701852701452495252494d52583c5248195248154c31334c312f52295c52294c52181f5218174c312e52093d4c312351e92d51e81f51e8174c312251bb5151bb4951b95d51b94951b9454c304f51785d51784e51783d51904d51783c51782e5178264c304351445251435e51435251414d5141395141354c303f50e05e51183c51182c51182450e05250e04d50e03d50f83d50e03c50e02e50e0264c303350a93d50a93c50a93150a93050a92950a9254c302f50892d50881b5088174c302e5070385070344fbb434fba4f4fba434fba3f4fba334fb94f5030185030144fb9434fb93f5010185010144fb9334ffa5c4ffa4c4fb92f4fb92b4fb9274fb9234fb84f4fb8434fb83f4fb8334c302d4f523e4f52324f515e4f51524f514e4f51424f505e4f50524f504e4f50424f503e4f503d4c301f4ed25e4ed2524ed24e4ed2424ed23e4ed2324ed13d4ed12e4ed12d4ed05e4ed0524ed04e4ed0424ed03d4ed0264c301b4ec3484e625e4e62524eab5c4e624e4e62424e613e4e61324e80284e603e4e603d4e601e4e60194c30174c3a5e4e49244c3a524c3a4e4e31244c3a424c3a3e4c3a324e115c4c395e4e01244c39524df14c4c394e4de1244c39424c393d4dc82c4c39264db82c4c39254daa384d714e4d71424d924c4d713e4d71324d701e4d701d4c39244c385e4d59244c385d4d392e4d39224d382d4c385c4d29244c38554d184c4c38524c384e4cf1244cf05c4cf0544c384d4cd12e4cd1224cd02d4c384c4ca9244ca85c4cb0144ca8544c38454c985c4c38424c59244c585c4c78144c58544c584c4c60144c58444c383d4c382e4c382d4c381d4c30130008224c09584c09544c08584c0854414c5f4be1484be1444be0484be044414c5b4bb96c4bb9604bb86c4bb860414c574b85644b82484b98304b82444b81484b8144414c534b3c584b3c544b3a584b3a544b39584b39544b38584b3854414b5f4b035c4b03544b01384b01344b00384b0034414b5b4aca6c4aca604ac96c4ac9604ac86c4ac860414b57414b534a7c6c4a7c644a7a484a7a444a79484a79444a78484a7844414b4f4a436c4a43644a41384a41344a40384a4034414b4b4a0a5c4a0a504a095c4a09504a085c4a0850414b47414b43414a5f49e818414a5b49d860414a5749c818414a53414a4f49b018414a4b49a050414a47499018414a43414a3f49312649312549495c49494c49504c49503c49482449302e493029493022414a3e492018414a3b491040414a37490018414a3348d93d48d81a48d81948d816414a3241495f48934948924948915948915148a24848912e48912241495e487a6c48781441495b41495748615c48526448501441495348023e48023248015d48014e48213048013e48012d48082c48001641495241494f47b35e47b35247b23947b14947b14147c23847b12e47b12241494e479a5c47981441494b41494747814c47725447701441494347123e47123247115e47493c47115247114d47313047113e47112d47182c47101641494247024041493f466a5e466a52466a4e466a4246693946693246693146b01a46b01646693046692e46692246715c46714c46794c46793c46703046682e41493e464a4c46513c46481441493b463a3041493746293c461a4446181441493345ca3e45c95e45c95245c94e45c94245c93d45c92d45d02c45c81641493245aa5845aa5445a96c41485f453b49453a4945394a45394645394545392e45392245385d45385545384545482045382e45382241485e41485b450a6c450a6045115045095c41485741485344923e44923244e13044913e44913244905d44904e44b13c44b03c44903e44902644901644901541485244724844724444715c41484f43fb5e43fb5243fa3943f93a43f93643f93543f92e43f92243f84d43f84543f83544082043f82e43f82241484e41484b43ca5c43ca5043d14043c94c414847414843433a3e433a3243a13043393e43393243385e43783c43782443385243384d43593c43583c43383e433826433816433815414842431a38431a3443194c41483f424a5e424a52424a4e424a4242493e42493242492a42492642492542485e42b83c42485242484e42a03c42484242903042483e42483d42602a42602642601e42601242483c42483542482541483e42303c42303441483b420a4c420a4042113042093c41483741483341523e41523241515e41515241514e41514241c13041513e41b23c41513241505e41505241504e41504241503d41502941502641502141501641581041501541483200081f412258412254412058412054354c5f40fa4840fa4440f84840f844354c5b40d26c40d26040d06c40d060354c57409d6440994840b130409944409848409844354c53405458405454405258405254405158405154405058405054354b5f401b5c401b54401a38401a34401838401834354b5b3fe26c3fe2603fe16c3fe1603fe06c3fe060354b57354b533f946c3f94643f92483f92443f91483f91443f90483f9044354b4f3f5b6c3f5b643f5a383f5a343f58383f5834354b4b3f225c3f22503f215c3f21503f205c3f2050354b47354b433f0954354a5f3edb493eda493ed94a3ed9463ed945354a5e354a5b3ec16c354a57354a533e825d3e824e3e823e3e81253e80263e8025354a523e7144354a4f3e3b5e3e3b523e3a393e393a3e39363e3935354a4e354a4b3e215c354a47354a433dca5e3dfa3c3df9243dca523dca4d3dca3e3dc9253dc8263dc825354a423db934354a3f3d7a5e3d7a523d7a4e3d7a423d792a3d79263d7925354a3e3d6924354a3b3d594c354a37354a333cf25e3cf2523cf24e3cf2423cf23d3cf12e3cf1253cf1223d00103cf0263cf025354a3235495f3cd83c35495b3cca603549573cb83c35495335494f3ca03c35494b3c92503549473c803c35494335493f3be15e3c613c3be1523be14e3c493c3be1423be13e3be1323c215c3c214c3be12e3be1293be1223bf84c3bf83c3bf01c3be0263be02535493e3bd03c35493b3bc2403549373bb03c3549333b5a5e3b5a523b5a4e3b5a423b5a3e3b5a323b583d3b582e3b582d3b582535493235492f3b123e3b12323b31303b113e3b11323b10163b101535492e3ab25e3ab2523ab24e3ab2423ab23e3ab2323ad13c3ab13e3ab1323ab0263ab02535492d3aa26c35485f3a3b493a3a493a395d3a39553a392e3a39223a38593a38513a52483a382e3a38223a381e35485e3a116c3a10343a195c3a102c35485b39fa6c39fa5c35485739e85c39d16439d03439d02c35485339623e39623239613e39613239612e39605d39604e39813c39803039603e39602539682439601d35485239525c35484f38e35e38e35238e23938e14d38e14538e12e38e12238e04938e04138fa3838e02e38e02238e01e35484e38b95c38b83438c14c38b82c35484b38a25c38a24c35484738904c38795438783438782c35484337fa3e37fa3237f93e37f93237f92e37f85e38383c37f85237f84d38193c38183037f83e37f82538002437f81d35484237e24c37e14035483f36725e36725236724e36724236715e37a93c36715236714e37913c36714236713e36713d37681a37681636713c36713537495c37494c36712e36712236703937293c36703236703136c94e36c94236c93e36c93236e94c36e93c36c92e36c92236c81d36c81536703036b83c36702e36a93c36702236913c36903c36701e36793c36783036701d35483e36414c36583c36403436493c36402c35483b361a4c361a3c36194036193035483736083c35f14435f03435f02c35483335625e35625235624e35624235623235b93035613e35612e35612d35605e35605235604e35604235603d35602535682435601d35483235482635481e00081b35325835325426d45f351a48351a4426d45b35026c35026026d457348d6434ec54348a4834d13c34d03c348a4434c12c34894834b03034894434a02c34884834903034884426d45334345834345434325834325434315834504034315434305834384034305426d35f340b5c340b54340a38340a3426d35b33fb5833ba6c33ba6033e05833b96c33b96033c85833b86c33b86026d35726d353335c6c335c64335a48335a4433594833783033594433584833603033584426d34f33336c33336433323833323426d34b33245c32e25c32e25033084832e15c32e15032f04832e05c32e05026d34726d34332c45832c45426d25f32634a326349326348326346326249328a3832614632614532723832604632604526d25e32545432436c32413c26d25b26d25732295c32236426d25331bc5d31bc5532045431bb5d31ea5c31e85c31bb5531dc5431b95d31b94e31c24c31b93e26d25231a46c31a46426d24f313b5e313b5d313b5c313b55313b52313a3931625c313936313935314a5c31383631383526d24e312c54311b5c31193c26d24b26d24731014c30fb5426d24330645a30645630dc5430634d30c24c30c04c30634530615e308c5430a34430893c308924308814306152307c5430614d306a5c30613e26d242303b6c303b64303b5c303b5426d23f2f725e2f725d2f725c2f7255300a4c2f72522f724e2fea5c2fea542f724d2f724c2fca5c2fca542f72452fba5c2f72422fa15c2fa14c2f71262f71252f815c2f814c2f70262f702526d23e2f5b4c2f593c26d23b26d2372f413c2f3b4426d2332f2b482ee95e2ee9522f135c2ee94e2ee9422ee93d2ee9292ee81e26d2322eca602ec8582ec85426d15f2eb93c26d15b2e8a602e8a502e99402e886c2e886026d1572e793c26d1532e5a502e58482e584426d14f2e493c26d14b2e1a502e1a402e29302e185c2e185026d1472e093c26d1432dea402de8382de83426d13f2dd3482dd2482cc15e2cc1522db35c2db2382cc14e2cc1422cc1392cc1322cc1312d801e2cc1302d695c2d694c2cc12e2cc1222d49302d481c2cc02a2cc0292d32382cd94e2cd9422d1a4c2cd93e2cd9322cf94c2cf93c2cd92e2cd9222cd81e2cd81d2cc0282cc8302cc02626d13e2ca13c2ca12c2ca01826d13b2c72402c72302c81202c704c2c704026d1372c613c26d1332c53482bc25e2bc2522c3b5c2bc24e2bc2422c1a5c2c1a4c2bc23e2bc2322c01302bc13e2bc13d2bc12e2bc12d2bc01e2bc0192bc82c2bc01226d1322ba2602ba1582ba15426d05f2b903c26d05b2b83482b526c2b52602b52502b61502b516c2b516026d0572b403c26d0532b22502b21482b214426d04f2b103c26d04b2b035c2ad25c2ad2502ad2402ae1402ad15c2ad15026d0472ac03c26d0432aa2402aa1382aa13426d03f2a8b482a8a4829515e2951522a6b5c2a6a3829514e2951422951392951322951312a38192951302a215c2a214c29512e2951292951222a003029503e29f13029503229d93029d81c29502a29502929c23829694e29694229aa4c29693e29693229894c29893c29692e29692229681e29681d29502829582029502626d03e29283c29282c29282429281c26d03b29125c29124c28e24c28e24028e23028f13028e14c28e14026d03728d03c26d03328c34828125e28125228ab5c28124e281242288a5c288a4c28123e28123228713028113e28623c28113228513028103e28103d28102e28102d28101e28101928182c28101126d03226d01f27fb48277a5e277a5227e35c277a4e277a4227c25c27c24c277a3e277a3227a93027793e27793227893027883027783e27783226d01e26d01b27634826da5e26da52274b5c26da4e26da42272a5c272a4c26da3e26da3227113026d93e26d93226d92e26e93026e83026d83e26d83226d01900081726c124268a58268a5426a92426895826895426885826885400145f26792426424826424426612426414826414426404826404400145b25f26c26292425f26025f16c26112425f16025f06c25f83c25f06000145725cd6425c84825d45425c84400145325745825745425a92425725825725425912425715825715425705825705400135f251b5c251b54255124251a38251a3425392425193825193425183825183400135b24ca6c25012424ca6024c96c24e92424c96024c86c24d04c24c860001357001353246c6c246c6424a124246a48246a4424892424694824694424684824684400134f24136c24136424492424123824123424312424113824113424103824103400134b23c25c23f92423c25023c15c23e12423c15023c05c23c85c23c05000134700134323a85400125f239934234b49238924234a4923723823703423494e23494523494223484623484500125e23323c23312400125b23196c23186c00125723092400125322a25d22a24e22a23e22a12a22a12622d02c22a12522a93222a92222a81e22a81d22a12400125222904400124f22814422235e227034222352226124222239224a5c22482422213e22213522213222203622203500124e220a3c22092400124b21f15c21f05c00124721e124001243215a5e21ba3c21b92421b824215a52215a4d215a3e21592a21592621882c21592521614221612221601e21601d21592400124221483400123f21394420d25e20d25221213420d24e20d24220f95c20f94c20f81420d12e20d12520d12220d02620d02500123e20ba3c20b92400123b20a14c20a04c00123720901c2089240012331ff25e2071241ff2521ff24e2059241ff2421ff23d1ff12a20382c1ff12620282c1ff12520014220013220001e20001d1ff1241ff02e0012321fe05400115f1fd1341f23491fc1241f22491f215e1f21521f9a381f98341f214e1f21451f21421f213e1f63481f615c1f614c1f21321f212e1f395c1f42381f394c1f21221f20461f204500115e1f09341f092c00115b1ef26c1ef06c0011571ee1340011531dfa5e1dfa521ec35c1dfa4e1eb1241dfa421ea25c1dfa3e1e91241dfa321df95d1e794c1df94e1e694c1e613c1df93e1df92d1e482c1df9261df9251e013e1e01321e213c1e012e1e01221e001e1e001d1df9240011521de84400114f1dd9441d1b5e1dc8341d1b521db9241d1a391d195e1d935c1d914c1d913c1d19521d194e1d19421d6a5c1d68241d193e1d19351d19321d192e1d314c1d3a4c1d313c1d19221d18361d183500114e1d01341d012c00114b1cea5c1ce85c0011471cd9340011431ccb481bd25e1cb9241bd2521bd24e1bd2421c9a4c1bd23e1c89241bd2321c795c1bd15e1c593c1c59241c58141bd1521bd14d1c413c1c393c1bd13e1bd12d1c202c1bd1261bd1251bd94e1bd9421bf94c1bd92e1bd9221bd81e1bd81d1bd1240011421bc03400113f1bb1441aca5e1aca521b99341aca4e1aca421ac95e1b5a5c1b724c1b593c1b613c1b592c1ac9521ac94e1b224c1b3a3c1b213c1b294c1b212c1ac9421ac93e1ac9321af15c1af14c1af0141ac92e1ac9251ac9221ac8261ac82500113e1ab1341ab12c00113b1a9a4c1a984c0011371a882c1a8134001133197a5e1a6924197a52197a4e1a5124197a42197a3e197a321a315c19795e1a21241979521a114c19794e1a012419794219793d19792d19e02c19792619d02c19792519c23819894e19894219aa4c19893e19893219881e19881d19792419781e00113219683c001127195348195044184a5e184a5219335c193034184a4e184a42190a5c190a4c190824184a3e184a3218f15018495e18495a18495618495218c94018494e18494a18494618494218a13018493e18493a18883c18493618493218482e18482d18512e18502e18502218482c001126183348183044172a5e172a5218135c181034172a4e172a4217ea5c17ea4c17e824172a3e172a3217d15017295e17295a17295617295217a94017294e17294a17294617294217813017293e17293a17683c17293617293217282e17282d17312e17302e17302217282c00112517114817114411f34f16f93816f93411f34b16e15c16e15011f34716bc5416b83816c34416b83411f34316834816834416814816814416804816804411f24f165a4c165a4416592816592411f24b164a4816295c16295016285c16285011f24711f24315eb5c15eb5415e93815e93415e83815e83411f23f15c25c15c25415c12815c12411f23b15b34c15914c15914015904c15904011f23711f233156b48156b4415684411f14f152a3a152a39152a38152a3615293915283615283511f14e11f14b15105c11f14711f14314ab4d14ab4514eb4414aa4d14d84c14aa4514cb4414a94d14a93e14b13c14a92e11f142148b5c148b5414883411f13f14424e14424d14424c14424514424214412914402614402511f13e11f13b14284c11f13711f13313934a13934614034413923d13f03c13923513914e13bb4413d23413b92c13c23413b81413914213ab4413913d13994c13912e11f13213625c13625413624c13624413602411f12f12d14e12d14d12d14c12d14513313c12d14212d13e13114c13114412d13d12d13c12f94c12d13512e94c12d13212d01612d01511f12e11f12b12b83c11f12711f12312a23812694e126942128a4c12693e12693212692d12681e11f12211f01f12392e12392212402012382e11f01e122a3811f94e121a4c11f93e12014c12013c11f92e11f01d00112411c26011c16011c95011c94011c12400105f111b5d111b55111b49119b44111a5d118150118050111a5511724c111a4911195911195111194911192e11192211185911185111184911182e11182200105e11082c10e23410e16c10e03c10e02c10e01c00105b10926c10926010925010916c10916010915010995010994010912400105710802c10123410705c10116410612410105c10492410485410105410392410104c10292410104410103c10102c0010530ee23e0ee2320ee13e0ee1320ee05e0ee05d0ee04e0ee04d0fa92e0fa9220fa82e0fa8220ee04c0f985c0ee0450f81300f80300ee03e0f684c0f68440ee03d0f412e0f41220f402e0f40220ee03c0f285c0f284c0ee0350ee02e0f08440f083c0ee02d0ee01e0ee8440ee83c0ee01d0010520eb2500eb1500eb9400eb9300eb12400104f0dfc5a0dfc560dfb5e0e8c540dfb520e7b540dfa4d0e61400e60400dfa450e525c0dfa390df9490df9410df9390df92e0df9220df8490df8410df8390df82e0df82200104e0de82c0dc2340dc15c0dc03c0dc02c0dc01c00104b0d725c0d72500d72400d715c0d71500d71400d79400d79300d71240010470d602c0cf2340d504c0cf1540d41240cf06c0d29240d28440cf0640d19240cf04c0d09240cf0440cf03c0cf02c0010430b923e0b92320b913e0b91320b905e0b905d0c992e0c99220c982e0c98220b905c0b90550c605c0c604c0c603c0c602c0c601c0b90520b904e0c48540b904d0c31300c30300b903e0c185c0c18540b903d0bf12e0bf1220bf02e0bf0220b903c0bd85c0bd84c0b90350b902e0bb8540bb83c0b902d0b901e0b98540b983c0b901d0010420b5a400b59400b61300b61200b601c0b592400103f0b4a44079b5a0b31500b3050079b560b2254079b4a0b09400b0840079b460afb48079a5e079a520ae35c079a4e079a420aca4807995e0aa93c0ab0200aa8140799520a9a3807994e0a793c0a80200a78140799420799390799320799310a481a0a481607993007992e0799290a28140799220a12480a102007985e0a001409e13009e03c09e82009e01407985209ca3809c82007984e09b81409993009983c09a02009981407984207983909813007983207983109214e09601409214209213e09481409213209212e09212209201d09201507983009103007982e07982908f13008f01407982208c93008c92008c83008c82807981608a13008a12008a03008a02807981508913407a24a08804007a24608714407a23a08603007a236084a3808493807a04e08324408302c07a042081a4c08192807a03e08023408002c07a03207a02907a02207a02107a02007c84c07c83c07a01e07a01907b02c07a01207a01107981400103e07882c07523407514c07703c07503c07603c07502c07501c00103b07024c07024007023007014c07014007013007093007092007012400103706e92c06e82c06823406d83c06814406c92406806c06b92406806406a92406805c06992406805406803c06802c00103303ea5e06692403ea5203ea4e06512403ea4203ea3e06392403ea3203e95e06212403e95203e94e06092403e94205f93c03e93e05e92403e93205d82c03e92605c82c03e92505ba3805614e05614205a24c05613e05613205814c05813c05612e05612205601e05601d03e92403e85e05492403e85d05212e05212205202e05202203e85c05112403e85504f05c04f04c04f03c03e85203e84e04c92404c85c04c85403e84d04a12e04a12204a02e04a02203e84c04792404785c04801404785403e84504585c04584c04583c03e84204413004403003e83e04112404281404105404181404104403e83d03e82e03e82d03e81e03e81d00103200102f034a3e034a3203495e03495203494e03494203a13003493e03493203485e03485203484e03484203683c03483e03483203482103481600102e026a5e033124026a52026a4e031924026a42026a3e030124026a3202f15c02695e02e12402695202d14c02694e02c12402694202b13c02693e02a12402693202692602813c02803002683e02683202682600102d02593400101f01aa5e01aa5201aa4e01aa4201aa3e01aa3201a93e01a93202082401a92d01a85e01a85201a84e01a84201d13c01d03001a83e01a83201a82601a82501a81d00101e001a5e019124001a52001a4e017924001a42001a3e016124001a3201515c00195e01412400195201314c00194e01212400194201113c00193e01012400193200192600192500e23800914e00914200ca4c00913e00913200a94c00a93c00912e00912200901e00192400693000683c00702000681400183e00592400183200481400182e00392400182d00181600212400181500101d00081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 5493 bds_3 (dagTraceF m_3 s_3 8 f_3) (cur_3 0) s_3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_0 : treeBlockF 0 32 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_1 : treeBlockF 32 64 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_2 : treeBlockF 64 96 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_3 : treeBlockF 96 128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_4 : treeBlockF 128 160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_5 : treeBlockF 160 192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_6 : treeBlockF 192 224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_7 : treeBlockF 224 256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_8 : treeBlockF 256 288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_9 : treeBlockF 288 320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_10 : treeBlockF 320 352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_11 : treeBlockF 352 384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_12 : treeBlockF 384 416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_13 : treeBlockF 416 448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_14 : treeBlockF 448 480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_15 : treeBlockF 480 512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_16 : treeBlockF 512 544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_17 : treeBlockF 544 576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_18 : treeBlockF 576 608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_19 : treeBlockF 608 640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_20 : treeBlockF 640 672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_21 : treeBlockF 672 704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_22 : treeBlockF 704 736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_23 : treeBlockF 736 768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_24 : treeBlockF 768 800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_25 : treeBlockF 800 832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_26 : treeBlockF 832 864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_27 : treeBlockF 864 896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_28 : treeBlockF 896 928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_29 : treeBlockF 928 960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_30 : treeBlockF 960 992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_163 : treeBlockF 5216 5248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_164 : treeBlockF 5248 5280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_165 : treeBlockF 5280 5312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_166 : treeBlockF 5312 5344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_167 : treeBlockF 5344 5376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_168 : treeBlockF 5376 5408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_169 : treeBlockF 5408 5440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_170 : treeBlockF 5440 5472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_171 : treeBlockF 5472 5493 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
theorem nj_3_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_3_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_3_1 h1 h2)
theorem nj_3_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_1 (fun _ h1 h2 => treeBlockF_at nb_3_2 h1 h2)
theorem nj_3_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_2 (fun _ h1 h2 => treeBlockF_at nb_3_3 h1 h2)
theorem nj_3_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_3 (fun _ h1 h2 => treeBlockF_at nb_3_4 h1 h2)
theorem nj_3_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_4 (fun _ h1 h2 => treeBlockF_at nb_3_5 h1 h2)
theorem nj_3_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_5 (fun _ h1 h2 => treeBlockF_at nb_3_6 h1 h2)
theorem nj_3_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_6 (fun _ h1 h2 => treeBlockF_at nb_3_7 h1 h2)
theorem nj_3_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_7 (fun _ h1 h2 => treeBlockF_at nb_3_8 h1 h2)
theorem nj_3_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_8 (fun _ h1 h2 => treeBlockF_at nb_3_9 h1 h2)
theorem nj_3_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_9 (fun _ h1 h2 => treeBlockF_at nb_3_10 h1 h2)
theorem nj_3_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_10 (fun _ h1 h2 => treeBlockF_at nb_3_11 h1 h2)
theorem nj_3_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_11 (fun _ h1 h2 => treeBlockF_at nb_3_12 h1 h2)
theorem nj_3_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_12 (fun _ h1 h2 => treeBlockF_at nb_3_13 h1 h2)
theorem nj_3_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_13 (fun _ h1 h2 => treeBlockF_at nb_3_14 h1 h2)
theorem nj_3_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_14 (fun _ h1 h2 => treeBlockF_at nb_3_15 h1 h2)
theorem nj_3_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_15 (fun _ h1 h2 => treeBlockF_at nb_3_16 h1 h2)
theorem nj_3_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_16 (fun _ h1 h2 => treeBlockF_at nb_3_17 h1 h2)
theorem nj_3_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_17 (fun _ h1 h2 => treeBlockF_at nb_3_18 h1 h2)
theorem nj_3_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_18 (fun _ h1 h2 => treeBlockF_at nb_3_19 h1 h2)
theorem nj_3_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_19 (fun _ h1 h2 => treeBlockF_at nb_3_20 h1 h2)
theorem nj_3_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_20 (fun _ h1 h2 => treeBlockF_at nb_3_21 h1 h2)
theorem nj_3_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_21 (fun _ h1 h2 => treeBlockF_at nb_3_22 h1 h2)
theorem nj_3_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_22 (fun _ h1 h2 => treeBlockF_at nb_3_23 h1 h2)
theorem nj_3_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_23 (fun _ h1 h2 => treeBlockF_at nb_3_24 h1 h2)
theorem nj_3_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_24 (fun _ h1 h2 => treeBlockF_at nb_3_25 h1 h2)
theorem nj_3_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_25 (fun _ h1 h2 => treeBlockF_at nb_3_26 h1 h2)
theorem nj_3_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_26 (fun _ h1 h2 => treeBlockF_at nb_3_27 h1 h2)
theorem nj_3_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_27 (fun _ h1 h2 => treeBlockF_at nb_3_28 h1 h2)
theorem nj_3_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_28 (fun _ h1 h2 => treeBlockF_at nb_3_29 h1 h2)
theorem nj_3_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_29 (fun _ h1 h2 => treeBlockF_at nb_3_30 h1 h2)
theorem nj_3_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_30 (fun _ h1 h2 => treeBlockF_at nb_3_31 h1 h2)
theorem nj_3_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_31 (fun _ h1 h2 => treeBlockF_at nb_3_32 h1 h2)
theorem nj_3_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_32 (fun _ h1 h2 => treeBlockF_at nb_3_33 h1 h2)
theorem nj_3_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_33 (fun _ h1 h2 => treeBlockF_at nb_3_34 h1 h2)
theorem nj_3_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_34 (fun _ h1 h2 => treeBlockF_at nb_3_35 h1 h2)
theorem nj_3_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_35 (fun _ h1 h2 => treeBlockF_at nb_3_36 h1 h2)
theorem nj_3_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_36 (fun _ h1 h2 => treeBlockF_at nb_3_37 h1 h2)
theorem nj_3_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_37 (fun _ h1 h2 => treeBlockF_at nb_3_38 h1 h2)
theorem nj_3_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_38 (fun _ h1 h2 => treeBlockF_at nb_3_39 h1 h2)
theorem nj_3_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_39 (fun _ h1 h2 => treeBlockF_at nb_3_40 h1 h2)
theorem nj_3_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_40 (fun _ h1 h2 => treeBlockF_at nb_3_41 h1 h2)
theorem nj_3_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_41 (fun _ h1 h2 => treeBlockF_at nb_3_42 h1 h2)
theorem nj_3_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_42 (fun _ h1 h2 => treeBlockF_at nb_3_43 h1 h2)
theorem nj_3_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_43 (fun _ h1 h2 => treeBlockF_at nb_3_44 h1 h2)
theorem nj_3_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_44 (fun _ h1 h2 => treeBlockF_at nb_3_45 h1 h2)
theorem nj_3_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_45 (fun _ h1 h2 => treeBlockF_at nb_3_46 h1 h2)
theorem nj_3_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_46 (fun _ h1 h2 => treeBlockF_at nb_3_47 h1 h2)
theorem nj_3_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_47 (fun _ h1 h2 => treeBlockF_at nb_3_48 h1 h2)
theorem nj_3_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_48 (fun _ h1 h2 => treeBlockF_at nb_3_49 h1 h2)
theorem nj_3_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_49 (fun _ h1 h2 => treeBlockF_at nb_3_50 h1 h2)
theorem nj_3_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_50 (fun _ h1 h2 => treeBlockF_at nb_3_51 h1 h2)
theorem nj_3_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_51 (fun _ h1 h2 => treeBlockF_at nb_3_52 h1 h2)
theorem nj_3_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_52 (fun _ h1 h2 => treeBlockF_at nb_3_53 h1 h2)
theorem nj_3_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_53 (fun _ h1 h2 => treeBlockF_at nb_3_54 h1 h2)
theorem nj_3_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_54 (fun _ h1 h2 => treeBlockF_at nb_3_55 h1 h2)
theorem nj_3_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_55 (fun _ h1 h2 => treeBlockF_at nb_3_56 h1 h2)
theorem nj_3_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_56 (fun _ h1 h2 => treeBlockF_at nb_3_57 h1 h2)
theorem nj_3_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_57 (fun _ h1 h2 => treeBlockF_at nb_3_58 h1 h2)
theorem nj_3_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_58 (fun _ h1 h2 => treeBlockF_at nb_3_59 h1 h2)
theorem nj_3_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_59 (fun _ h1 h2 => treeBlockF_at nb_3_60 h1 h2)
theorem nj_3_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_60 (fun _ h1 h2 => treeBlockF_at nb_3_61 h1 h2)
theorem nj_3_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_61 (fun _ h1 h2 => treeBlockF_at nb_3_62 h1 h2)
theorem nj_3_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_62 (fun _ h1 h2 => treeBlockF_at nb_3_63 h1 h2)
theorem nj_3_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_63 (fun _ h1 h2 => treeBlockF_at nb_3_64 h1 h2)
theorem nj_3_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_64 (fun _ h1 h2 => treeBlockF_at nb_3_65 h1 h2)
theorem nj_3_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_65 (fun _ h1 h2 => treeBlockF_at nb_3_66 h1 h2)
theorem nj_3_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_66 (fun _ h1 h2 => treeBlockF_at nb_3_67 h1 h2)
theorem nj_3_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_67 (fun _ h1 h2 => treeBlockF_at nb_3_68 h1 h2)
theorem nj_3_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_68 (fun _ h1 h2 => treeBlockF_at nb_3_69 h1 h2)
theorem nj_3_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_69 (fun _ h1 h2 => treeBlockF_at nb_3_70 h1 h2)
theorem nj_3_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_70 (fun _ h1 h2 => treeBlockF_at nb_3_71 h1 h2)
theorem nj_3_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_71 (fun _ h1 h2 => treeBlockF_at nb_3_72 h1 h2)
theorem nj_3_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_72 (fun _ h1 h2 => treeBlockF_at nb_3_73 h1 h2)
theorem nj_3_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_73 (fun _ h1 h2 => treeBlockF_at nb_3_74 h1 h2)
theorem nj_3_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_74 (fun _ h1 h2 => treeBlockF_at nb_3_75 h1 h2)
theorem nj_3_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_75 (fun _ h1 h2 => treeBlockF_at nb_3_76 h1 h2)
theorem nj_3_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_76 (fun _ h1 h2 => treeBlockF_at nb_3_77 h1 h2)
theorem nj_3_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_77 (fun _ h1 h2 => treeBlockF_at nb_3_78 h1 h2)
theorem nj_3_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_78 (fun _ h1 h2 => treeBlockF_at nb_3_79 h1 h2)
theorem nj_3_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_79 (fun _ h1 h2 => treeBlockF_at nb_3_80 h1 h2)
theorem nj_3_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_80 (fun _ h1 h2 => treeBlockF_at nb_3_81 h1 h2)
theorem nj_3_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_81 (fun _ h1 h2 => treeBlockF_at nb_3_82 h1 h2)
theorem nj_3_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_82 (fun _ h1 h2 => treeBlockF_at nb_3_83 h1 h2)
theorem nj_3_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_83 (fun _ h1 h2 => treeBlockF_at nb_3_84 h1 h2)
theorem nj_3_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_84 (fun _ h1 h2 => treeBlockF_at nb_3_85 h1 h2)
theorem nj_3_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_85 (fun _ h1 h2 => treeBlockF_at nb_3_86 h1 h2)
theorem nj_3_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_86 (fun _ h1 h2 => treeBlockF_at nb_3_87 h1 h2)
theorem nj_3_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_87 (fun _ h1 h2 => treeBlockF_at nb_3_88 h1 h2)
theorem nj_3_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_88 (fun _ h1 h2 => treeBlockF_at nb_3_89 h1 h2)
theorem nj_3_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_89 (fun _ h1 h2 => treeBlockF_at nb_3_90 h1 h2)
theorem nj_3_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_90 (fun _ h1 h2 => treeBlockF_at nb_3_91 h1 h2)
theorem nj_3_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_91 (fun _ h1 h2 => treeBlockF_at nb_3_92 h1 h2)
theorem nj_3_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_92 (fun _ h1 h2 => treeBlockF_at nb_3_93 h1 h2)
theorem nj_3_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_93 (fun _ h1 h2 => treeBlockF_at nb_3_94 h1 h2)
theorem nj_3_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_94 (fun _ h1 h2 => treeBlockF_at nb_3_95 h1 h2)
theorem nj_3_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_95 (fun _ h1 h2 => treeBlockF_at nb_3_96 h1 h2)
theorem nj_3_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_96 (fun _ h1 h2 => treeBlockF_at nb_3_97 h1 h2)
theorem nj_3_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_97 (fun _ h1 h2 => treeBlockF_at nb_3_98 h1 h2)
theorem nj_3_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_98 (fun _ h1 h2 => treeBlockF_at nb_3_99 h1 h2)
theorem nj_3_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_99 (fun _ h1 h2 => treeBlockF_at nb_3_100 h1 h2)
theorem nj_3_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_100 (fun _ h1 h2 => treeBlockF_at nb_3_101 h1 h2)
theorem nj_3_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_101 (fun _ h1 h2 => treeBlockF_at nb_3_102 h1 h2)
theorem nj_3_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_102 (fun _ h1 h2 => treeBlockF_at nb_3_103 h1 h2)
theorem nj_3_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_103 (fun _ h1 h2 => treeBlockF_at nb_3_104 h1 h2)
theorem nj_3_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_104 (fun _ h1 h2 => treeBlockF_at nb_3_105 h1 h2)
theorem nj_3_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_105 (fun _ h1 h2 => treeBlockF_at nb_3_106 h1 h2)
theorem nj_3_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_106 (fun _ h1 h2 => treeBlockF_at nb_3_107 h1 h2)
theorem nj_3_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_107 (fun _ h1 h2 => treeBlockF_at nb_3_108 h1 h2)
theorem nj_3_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_108 (fun _ h1 h2 => treeBlockF_at nb_3_109 h1 h2)
theorem nj_3_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_109 (fun _ h1 h2 => treeBlockF_at nb_3_110 h1 h2)
theorem nj_3_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_110 (fun _ h1 h2 => treeBlockF_at nb_3_111 h1 h2)
theorem nj_3_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_111 (fun _ h1 h2 => treeBlockF_at nb_3_112 h1 h2)
theorem nj_3_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_112 (fun _ h1 h2 => treeBlockF_at nb_3_113 h1 h2)
theorem nj_3_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_113 (fun _ h1 h2 => treeBlockF_at nb_3_114 h1 h2)
theorem nj_3_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_114 (fun _ h1 h2 => treeBlockF_at nb_3_115 h1 h2)
theorem nj_3_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_115 (fun _ h1 h2 => treeBlockF_at nb_3_116 h1 h2)
theorem nj_3_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_116 (fun _ h1 h2 => treeBlockF_at nb_3_117 h1 h2)
theorem nj_3_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_117 (fun _ h1 h2 => treeBlockF_at nb_3_118 h1 h2)
theorem nj_3_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_118 (fun _ h1 h2 => treeBlockF_at nb_3_119 h1 h2)
theorem nj_3_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_119 (fun _ h1 h2 => treeBlockF_at nb_3_120 h1 h2)
theorem nj_3_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_120 (fun _ h1 h2 => treeBlockF_at nb_3_121 h1 h2)
theorem nj_3_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_121 (fun _ h1 h2 => treeBlockF_at nb_3_122 h1 h2)
theorem nj_3_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_122 (fun _ h1 h2 => treeBlockF_at nb_3_123 h1 h2)
theorem nj_3_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_123 (fun _ h1 h2 => treeBlockF_at nb_3_124 h1 h2)
theorem nj_3_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_124 (fun _ h1 h2 => treeBlockF_at nb_3_125 h1 h2)
theorem nj_3_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_125 (fun _ h1 h2 => treeBlockF_at nb_3_126 h1 h2)
theorem nj_3_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_126 (fun _ h1 h2 => treeBlockF_at nb_3_127 h1 h2)
theorem nj_3_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_127 (fun _ h1 h2 => treeBlockF_at nb_3_128 h1 h2)
theorem nj_3_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_128 (fun _ h1 h2 => treeBlockF_at nb_3_129 h1 h2)
theorem nj_3_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_129 (fun _ h1 h2 => treeBlockF_at nb_3_130 h1 h2)
theorem nj_3_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_130 (fun _ h1 h2 => treeBlockF_at nb_3_131 h1 h2)
theorem nj_3_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_131 (fun _ h1 h2 => treeBlockF_at nb_3_132 h1 h2)
theorem nj_3_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_132 (fun _ h1 h2 => treeBlockF_at nb_3_133 h1 h2)
theorem nj_3_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_133 (fun _ h1 h2 => treeBlockF_at nb_3_134 h1 h2)
theorem nj_3_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_134 (fun _ h1 h2 => treeBlockF_at nb_3_135 h1 h2)
theorem nj_3_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_135 (fun _ h1 h2 => treeBlockF_at nb_3_136 h1 h2)
theorem nj_3_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_136 (fun _ h1 h2 => treeBlockF_at nb_3_137 h1 h2)
theorem nj_3_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_137 (fun _ h1 h2 => treeBlockF_at nb_3_138 h1 h2)
theorem nj_3_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_138 (fun _ h1 h2 => treeBlockF_at nb_3_139 h1 h2)
theorem nj_3_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_139 (fun _ h1 h2 => treeBlockF_at nb_3_140 h1 h2)
theorem nj_3_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_140 (fun _ h1 h2 => treeBlockF_at nb_3_141 h1 h2)
theorem nj_3_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_141 (fun _ h1 h2 => treeBlockF_at nb_3_142 h1 h2)
theorem nj_3_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_142 (fun _ h1 h2 => treeBlockF_at nb_3_143 h1 h2)
theorem nj_3_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_143 (fun _ h1 h2 => treeBlockF_at nb_3_144 h1 h2)
theorem nj_3_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_144 (fun _ h1 h2 => treeBlockF_at nb_3_145 h1 h2)
theorem nj_3_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_145 (fun _ h1 h2 => treeBlockF_at nb_3_146 h1 h2)
theorem nj_3_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_146 (fun _ h1 h2 => treeBlockF_at nb_3_147 h1 h2)
theorem nj_3_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_147 (fun _ h1 h2 => treeBlockF_at nb_3_148 h1 h2)
theorem nj_3_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_148 (fun _ h1 h2 => treeBlockF_at nb_3_149 h1 h2)
theorem nj_3_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_149 (fun _ h1 h2 => treeBlockF_at nb_3_150 h1 h2)
theorem nj_3_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_150 (fun _ h1 h2 => treeBlockF_at nb_3_151 h1 h2)
theorem nj_3_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_151 (fun _ h1 h2 => treeBlockF_at nb_3_152 h1 h2)
theorem nj_3_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_152 (fun _ h1 h2 => treeBlockF_at nb_3_153 h1 h2)
theorem nj_3_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_153 (fun _ h1 h2 => treeBlockF_at nb_3_154 h1 h2)
theorem nj_3_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_154 (fun _ h1 h2 => treeBlockF_at nb_3_155 h1 h2)
theorem nj_3_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_155 (fun _ h1 h2 => treeBlockF_at nb_3_156 h1 h2)
theorem nj_3_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_156 (fun _ h1 h2 => treeBlockF_at nb_3_157 h1 h2)
theorem nj_3_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_157 (fun _ h1 h2 => treeBlockF_at nb_3_158 h1 h2)
theorem nj_3_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_158 (fun _ h1 h2 => treeBlockF_at nb_3_159 h1 h2)
theorem nj_3_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_159 (fun _ h1 h2 => treeBlockF_at nb_3_160 h1 h2)
theorem nj_3_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_160 (fun _ h1 h2 => treeBlockF_at nb_3_161 h1 h2)
theorem nj_3_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_161 (fun _ h1 h2 => treeBlockF_at nb_3_162 h1 h2)
theorem nj_3_163 : ∀ i, 0 ≤ i → i < 5248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_162 (fun _ h1 h2 => treeBlockF_at nb_3_163 h1 h2)
theorem nj_3_164 : ∀ i, 0 ≤ i → i < 5280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_163 (fun _ h1 h2 => treeBlockF_at nb_3_164 h1 h2)
theorem nj_3_165 : ∀ i, 0 ≤ i → i < 5312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_164 (fun _ h1 h2 => treeBlockF_at nb_3_165 h1 h2)
theorem nj_3_166 : ∀ i, 0 ≤ i → i < 5344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_165 (fun _ h1 h2 => treeBlockF_at nb_3_166 h1 h2)
theorem nj_3_167 : ∀ i, 0 ≤ i → i < 5376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_166 (fun _ h1 h2 => treeBlockF_at nb_3_167 h1 h2)
theorem nj_3_168 : ∀ i, 0 ≤ i → i < 5408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_167 (fun _ h1 h2 => treeBlockF_at nb_3_168 h1 h2)
theorem nj_3_169 : ∀ i, 0 ≤ i → i < 5440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_168 (fun _ h1 h2 => treeBlockF_at nb_3_169 h1 h2)
theorem nj_3_170 : ∀ i, 0 ≤ i → i < 5472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_169 (fun _ h1 h2 => treeBlockF_at nb_3_170 h1 h2)
theorem nj_3_171 : ∀ i, 0 ≤ i → i < 5493 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_170 (fun _ h1 h2 => treeBlockF_at nb_3_171 h1 h2)
theorem nc_3 : ∀ i, 0 ≤ i → i < 5493 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 5493 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := nj_3_171
theorem lb_3 : LowerBin m_3 s_3 g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def g_4 : Nat := 0x15151517151715ff
def ep_4 : Nat := 0x200e800000002000000e800000002000200ea040404060406040010101012101210001515151415141500
theorem epk_4 : ep_4 = edgePack fullMask g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 9, g_3)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_4 : ∀ b ∈ bds_4, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 fullMask g_4 ep_4 0 bds_4 (dagTraceF fullMask rootStock 7 f_4) (cur_4 0) rootStock 7 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_4 ep_4 bds_4 0 (dagTraceF fullMask rootStock 7 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin fullMask rootStock g_4 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def wg : List Gate := [⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [13, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 14⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 14⟩ (List.ofFn x) = Nat.testBit (3941264104 * 2 ^ 32 + 3941132800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264104 * 2 ^ 32 + 3941132800)) (9 - 1) := by
  rw [show canon fullMask (3941264104 * 2 ^ 32 + 3941132800) = g_4 by decide]
  exact lb_4

end PEqualNP.Outside.L_meta_123222

theorem PEqualNP.Outside.L_meta_123222 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264104 * 2 ^ 32 + 3941132800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264104 * 2 ^ 32 + 3941132800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123222.table2_from_lowerBin (3941264104 * 2 ^ 32 + 3941132800) 9 PEqualNP.Outside.L_meta_123222.root_lb PEqualNP.Outside.L_meta_123222.wg 14 rfl PEqualNP.Outside.L_meta_123222.wfits PEqualNP.Outside.L_meta_123222.weval
