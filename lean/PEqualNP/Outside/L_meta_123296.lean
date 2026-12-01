import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123296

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

def m_0 : Nat := 0x222200002222
def s_0 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_0 : Nat := 0x200000222
def ep_0 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x222200002222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xf0000000f0
def s_2 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_2 : Nat := 0x1000000070
def ep_2 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_2 : ep_2 = edgePack 0xf0000000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x2222222222222222
def s_3 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_3 : Nat := 0x2000200220222
def ep_3 : Nat := 0x20022000000000000002000002000200220020000200020000020000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x2222222222222222 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xcc00cc00cc00cc00
def s_4 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_4 : Nat := 0x40000004c00
def ep_4 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_4 : ep_4 = edgePack 0xcc00cc00cc00cc00 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_4 : ∀ b ∈ bds_4, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_5 : Nat := 0x10001000300070
def ep_5 : Nat := 0x20006000000000000000400000000000000000000000000000000000100010003000200010001000000040
theorem epk_5 : ep_5 = edgePack 0xf000f000f000f0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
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
def g_6 : Nat := 0xa00000a2a
def ep_6 : Nat := 0xa2000000000000000000000000a000000200000000a00000a0800000000000000200000000000000000
theorem epk_6 : ep_6 = edgePack 0xaaaa0000aaaa g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x333300003333
def s_7 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_7 : Nat := 0x111300001333
def ep_7 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_7 : ep_7 = edgePack 0x333300003333 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcccc0000cccc
def s_8 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_8 : Nat := 0x40c00004c4c
def ep_8 : Nat := 0x4840000000000000000000000008000000000000040c0000080800000000000000000000040000004040
theorem epk_8 : ep_8 = edgePack 0xcccc0000cccc g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf0f00000f0f0
def s_9 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_9 : Nat := 0x101000005070
def ep_9 : Nat := 0x406000000000000000000000000000000020000000000000000000001010000000200000101000005040
theorem epk_9 : ep_9 = edgePack 0xf0f00000f0f0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff000000ff
def s_10 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_10 : Nat := 0x1f0000007f
def ep_10 : Nat := 0x60000000000000000000000000000000000000000e0000000800000010000000200000001000000040
theorem epk_10 : ep_10 = edgePack 0xff000000ff g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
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
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaaaaaaaaaaaaaa
def s_12 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_12 : Nat := 0xa000a002a0a2a
def ep_12 : Nat := 0x200a200000000000000a00000a000a002a0020000a000a00080a0800000000002000200000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaaaaaaaaaaaaaa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccccccccccccccc
def s_13 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_13 : Nat := 0xc040c000c4c4c
def ep_13 : Nat := 0x48400000040000004c40000c0008000c0000000c040c000c080800000000000000000000040000004040
theorem epk_13 : ep_13 = edgePack 0xcccccccccccccccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_8, s_8, 5, g_8)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_8
theorem sub_13 : ∀ b ∈ bds_13, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f027813c09e0491a481240900c60a00d0008003f05e06f00760ba05d00e807013801c00e007003219900c80620af080dc001 0x7497014a0195ce0a86c17340a17020c01c580d0147c0a3d0ca486504303c181278200657222a0e04078a0385501078b0344a2c21140e4980a400ca6185006280405c102a7cd3fc6979347a9a18293c14960a470521828fe847c0a3b051b828cc1464194f0ca586524328e19430ca0864fc327619370c99824bc125609270491cc13e409700476821b00fd407650370819820bc1056082704118607c303c181b0c0b8604c3024001f 13 8191 6 63 11 2047 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xc910244 4 15 2 3 10 1023 17 131071
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_13_1 (Nat.sub p 32)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x1024405a782d2da4b8d150682e34140168eb0385c102c0d016860a3e04278212d12a008473ca01c5501086083f2c1a020ec68b0345019260c500106e105c0ca0041501066001f 6 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 33 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 33 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f0f0f0f0f0
def s_14 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_14 : Nat := 0x1010101010305070
def ep_14 : Nat := 0x20406000000000000040400000000000200020000000000000000010101010103000201010101010005040
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f0f0f0f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00ff00ff00
def s_15 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_15 : Nat := 0x1100150011005f00
def ep_15 : Nat := 0x4a000000040000004e0000000000000000000000040000000a0011001000110000001100150011005000
theorem epk_15 : ep_15 = edgePack 0xff00ff00ff00ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_11, s_11, 5, g_11)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_11
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1931e488e35c03a803571b2a0d05c64282c0417050a82402262411106b807503d2e1c9401ab869502890160f090681820069e0a4c020401920089a01d3e069c074b03a381d0c0e84fa4f7525b091d4486063f031d818dc0c660d4f06a58351c1a86053f029d814dc0a660d2f0695834a41a4e0d230690a613d109660472021810fc0876043702198e0bc6056202704118307c183c0c1b060b8304c1824001f 13 8191 6 63 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd29d21c1ec12 3 7 3 7 10 1023 12 4095
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_15_1 (Nat.sub p 32)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccaa191732280647a8516042a120643089f2110225b75c6cb8d941aa804474878a48121a0443085e10aca9804271a4024d0211801f 5 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 33 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 33 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffff0000ffff
def s_16 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_16 : Nat := 0x151f00005f7f
def ep_16 : Nat := 0x4a6000000000000000000000000a000000200000040e00000a0800001010000000200000151000005040
theorem epk_16 : ep_16 = edgePack 0xffff0000ffff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_9, s_9, 5, g_9), (m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_9
  · exact lb_7
  · exact lb_8
  · exact lb_10
  · exact lb_11
  · exact lb_0
  · exact lb_2
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e5af3a58d6b1806204a8714e0a9425106a20140127c13ec47d00f809f003e007a08bce17022c08550caa014c229025200a40140227822d880360001 0xb4f0ad2c2b4702d0c0a4f0692c1a4a0691c6a460290c1a3f0a8f81a3d0253c594b1a52849471a51809430a4fc293e0a4ec29370a4cc2932064bc192b0649c19230213c684b1a11c08430a0fc283b0a0dc2833060bc182b0609c18231607c481b1205c581302d3c0b4b02d1c0b430293c0a4b0291c0a430e8fc8a3d068ec2a371a8d41a330251c094612514393f0a4ec29370e4cc192f164ac59270648c084f0212c08470210c383f0a0ec28370e0cc182f440ac70270608c581f1606c58171604c0b4f12d380b4d0a93c4a4e0e92c2a470e90c4a42028fc0a3b028dc0a331253c194b1251c1943024fc093d024ec09371e4d409330e4bc792d064ac29271a49419231213c484b1211c4843020fc083b020dc08330e0bc282b0a09c38230607c781b1e05c1813124f059306cd346b45029680a5602578095d4c55409520a5282946404e851360215930550e138284a0a1183842060f8e03a680d81832160b8482a12098582202078081d0ad702b4c0ed001c501a8d0402454d703b5002171345e031746b5e0ad742b5c0ed642b5560d483b510ed41725d06964a255069440a4d58915423d1a8d4495d16564495516544094a02518085e02174084e4c124084202104283a0a0d8f02a0c09808140ad703b5006d341b45449687a5640568f156064f8193d084d41932124a8492602178e05a3415808520e138284a0a1183842060d82035160b8482a12098582206078181d124b059200ad703b5012570595002940794410110813c164c0493c029404144020f00b5e2cd68a35602d483b4e0ad282b460ed081a5a249581a4d06914223e068f4715a1e558793e124f4493c164e44935184c85931164c0505a0c158183e060f4182e080a4182206084481a120580b4f0ed2c2b4702d0c0a4f0692e02470290c3a3f7c8f41a3b0a8dde235068cc094f1652dd14a1251dc1460250c393f0a4ec29370e4cc192f164ac49270648c084f6412d20470210c383f0a0ec28370e0cc182f300ac10270608c581f1206c48171604c001f 15 32767 6 63 11 2047 18 262143
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204b194c4029 0x18540e1302844020d0582c120901c5e031742b5d0ed642b550ed440a5e029740a4e069240a42029041a3d068e82a36068d46a3412574595912554595102534094a0251849451e512205d38164a05584144084d58114182d240940b4f0ed2c3b4702d0c0a4f0692c1a470290c1a370a8d81a350253c594b2252849471e51809430e4fc393b0e4dc3933064bc192b0649c19230213db04b5011c08430e0fc383b0e0dc3833060bc182b0609c18231607c481b1205c5813 13 8191 6 63 11 2047 18 262143
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_16_1 (Nat.sub p 32)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0x845d84510647063d0635054a05466b4d6836044b4f524e5d4e45575c4e3d4c490447365a355a3556345a3456042b0b5a0b560a56213c095a0932085a1144085608290427001f 6 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 35 bds_16 (dagTraceF m_16 s_16 7 f_16) (cur_16 0) s_16 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 35 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 35 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 35 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 35 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 35 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := nj_16_1
theorem lb_16 : LowerBin m_16 s_16 g_16 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffffffff
def s_17 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_17 : Nat := 0x113f5f7f
def ep_17 : Nat := 0x4e4000000000002e002000000000000c0a0800000000113000200000000011005040
theorem epk_17 : ep_17 = edgePack 0xffffffff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40dc2dc0dc0d42d40d40d40d40d40d40d40d40d40d40bc6bc0bc0b42b40b40ac2ac0ac0a42a40068001 0x788e0e91a1b02c3404861160ba281105c200a83c13070220d02c180482857048aa0704c0c088108e019186434fc669788d1ed9a1d824faa4974891e8921ce23f96477208de3919c414f82296f851de8a1bc13f76276e84dd9899b212f62256c049d4891a804f4e0969811cf8219c03f32076580dca8199402f260564809c58118801f0a0360805c08098001f 12 4095 6 63 11 2047 19 524287
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9290909090909090909090666060606060606060603630303030303030303006 0x80d71fb5072571c1546e4f1b1346a061a0145e57171545a53161445606150144a1312044460f11034420b10024 8 255 3 7 10 1023 18 262143
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b08680807270706260605250505042404032303022202020121010020000 0xc28e30234be4e2f134ba0e2e034b4522c944ae932b244a81729850a00e278349a97262549453249408c9222a44860621014 8 255 3 7 10 1023 18 262143
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_17_3 (Nat.sub p 96)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xb4f02d2c0b47b88e2e234b84e2e134b80e2e03402d0ec948b25100a4fac932b2440292e985ca61400a470290e78389e0d00a3f989726254028ee494c925000a37028ce2a488a910094f8406210140252dfb5c7ed4009470250c093f024ec093768571a154684f1a13468061a014024cc092f024ac09275457151545453151445406150140248c084f0212c0847401310044400f10034400b100240210cea383a8d0083f340b0d024020ecbc582f1400837020cc082f020ac0827181706054181306044180b060240208c495c12550081f0c13030440206c1a38068c008170204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 101 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 101 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 101 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_3
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x6666666666666666
def s_18 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_18 : Nat := 0x6040600264666
def ep_18 : Nat := 0x20426000000400000046400006000200260020000604060004020000000000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x6666666666666666 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf217902fb5781ba0dc06e01700b21d902b85581aa0d502a81501a805402a01404a004f067813819c04e02701284920a9800d0001 0x7c970030480195e004ad002558032a43014e160a50ac518542842913e1409d09c4d84a2640192e01096806178030a42404a100230780f83a0640182a00c14806098040420181600c0a84009014048018140c22805c900032981525c00c9200605003070101400702e0021501a0780c034050940060c00c0b800854028260101100104800a5a0052b006938364841a23a00d1b006578032a41914a0b0a30504f8262640212d00c950064980324a0185e0042d002158030a41204e0882503c118160840903e0401d01c0d8060640182e010168060780303b8134f005a5802d1ef66877224f0052580291ed44875f23faa11dd248de404660194f004a580251c032860193f8c89d8064de202660192f8209580649dea246ec04f0042580211dc2086da03f6501da880dd160667502f3081593009c640461c01f00c0d80605c020260001f 13 8191 6 63 11 2047 21 2097151
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0740680d01796f0564a83502a0521470880d21a034068082900200400800e11c020c4008010020002000 0x3e240780b802151d8160182474038e0970052a0a12803248020d0040a4b34e94684d84f5989d481368c26a744b898914505e010b40215a08294004e7e094f4119c8213703e6c07ad40b80c150182606044d0079980eb135c016a8841100c1a2f15c012a8b84f1689a1012c030789857004aa0a12c468a0889000c262103c 11 2047 5 31 11 2047 19 524287
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81512a0540a81502a054094b28212420841082103e2782e847b0e0182300508a01022004008010001000000 0x301a45f344bc29006510062c59450b049806532b8a05525c014a940112881251240a0460024f0041e5d35e016b402d5ae1a95b34eb469558d1aa1a14d23e6847a064f5409c81935a62634812a78234e03e6e07b380ba6814c80228c042f80d2481e4703c880990c112101601824 11 2047 5 31 11 2047 19 524287
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09059009008a38a08a08a084349e4614604414214204013e13c13c0382380361360341340302300300300018000000 0x3fa5c00ca8fc4a00692288247c4b8f695006923b95c01aa8144f2292f44a5d884b801968032b43a5500ca90a94a112740a4a8048cfa909891f1b23d01a5af44a9e494bc1287624c034940692129216e074da0e5381b1b0314e04cc8094780f0a01258068e64d0e80a38240490488e0d1b0a400d443a070b0931982e004547469ce4d09c4a5379466e27cda4f5349a999326b0bc01168022b350526909cd01299c23328426406c9a0d58c1700c2a0184c10089880f1981d 12 4095 5 31 10 1023 19 524287
def cc_18_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd43a8331622c41883105a4b03602b0d60a83502a0540a815028121840068cb110320028c500a014001400000 0x27c264e94801a8801152340e4d14a9928d1a0ea601b4a85c950b801112342e004149229b1852a80a34f1459c0bd361765c2e0045a008ad2c154022a4a0529309d24136441f3283a9006c720ca3c1700c2a0184c1608a380f4601d00ca8f84a1dc920f81e1502470971ec9400d24384b90c4a0069241a5c00ca87c8f2089400d24 11 2047 5 31 10 1023 19 524287
def cc_18_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e2c7023811c08e042160050007823c01e00f006e2b701b80dc06e03215900c026003001800b045802a09482a010530200004000 0xc0458bf4503e24cb414caf140bb458ba4505824cb314cae14070038510247002ab70262201e1701201c58b54501024cb414cb3140b1458b0450af24cae2400194ca804ea604200b48aa248a9048a803000c58a614000a4c0084cc645e00c5ac445900c5800c56c3452c2451c1450a334e8e34dbe24ebd24dbc24c8124956245b9242b8241b6240b214e0194d0194c2c14901945ad142ac141ab140a705ea5052a404e9304da403ea3039a00329e0316f02a4f0262001e160129805ca104c 13 8191 6 63 11 2047 20 1048575
def cc_18_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42a40a40a407d47c07a17817617417407407026466406405a55a05a056223a2202202201851800e50e0045002000000 0xdf13801934e035e00b5a00b56de352cb34e9234d5b23ddd239dc2357d2310193ddb139019352a131d604ad5049a404692041a4036d1035d914800814a10349f044d302c0182400c58c54505824c3e2400194c10140d025c00a54cf128019243a0289505c00854d815ed7152d614ed514da31458c1427113a521362412e19122d405e0085a00856d2052d1046a3045ce03e6803acd0363f032cc02e0182a0182611022cb01e8c01dc545cc9248c8244c714801944c535cc025cbb2500195cb115000b5cbf25cba250b515cb01502301e18012 12 4095 5 31 11 2047 20 1048575
def cc_18_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20e20e20e20e20d85d42d40d40a58a029a39a09a09a09629608a64fe4c14a14a04624414404403e33c13c001e000000 0xfd15c004aa3f04b1f6030fa01400caa0024900347af823a00d1b0068d4032bd0315d810ae002568012ac01955004aa00654a0229cff14a7f0a33e45080327c0193d00c973e04b44a03af70197b00a80c0452a8a8ee1584a9ae2a811001068e945c00ca23b8d340168a0084974820b640e95206c00c5e7422ebd0d74016aac634d799a4bc8d15bc6825d24d78924bc09150a4820194d778a5006525da2900194600ca2806510032820085a0042c802159d00a20084600422b600e94e06c0181e00c09314110700a8e92580042a0020e18a8a0e624c729200e0970018b2eb451751ae802d54014b201a51740ae802568012ac009556b8a52945180325c019220042f3a0175ce09cd204a72023250109c607c6a03a7101b1040c80305c0182a00c130060880103c0081d 12 4095 5 31 11 2047 21 2097151
def cc_18_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc61c41c21c20c209389209019008e18c18c08c086353a5015005005004654604604604604604030da082042040040002 0xe347e12800f488fb498f34100e4e00e4d00e458a24287a3a00e3600d5e0055a0055600d5200d4600d458e93e8513a8e1367f93200d2e8a12d1601d8d8198d0150881100d3400f40005240055889150081208c3498bb410065a0065600e4d8a24a00e4600e4500d5e0055a0055600d5200d4e00d4d8b13e8413a8a9367c93200d2e8a12d00c290d8211501d8981988815058117e1248735c007547e13886838860340055883150051200065a0065687a4a00e4600e3e00e3d00e357c23200d5e0055a0055600d528594e8514a849468414200d3600d3500d2e7c12d00c290d0211401d8381982815040110055400d3c00d2d00d258015c00554 12 4095 5 31 10 1023 20 1048575
def cc_18_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c04602301180822c1020030007e0bf01f80e857403a01d00d456a03501a80d40602b001800c006003001800ac552127080cc001 0x9f25c9e92800d249e0289d82400644006349aa5c9a25400d2496028928249815c00d547e12c95818920149725c96a549612895924288249395c931541d12c92818920141f23039838399295b921a435ea3b529c34d9b34aa2b46a1b45a125ea0a5da025c0065a006569fa55006549d2529ca4e9c24d9ba3e9b23d8f1498b94100d2d9992a99129989289792600d2500d247c92139039250313e82d9502a94829940289182691025908241c82100d34 13 8191 6 63 10 1023 20 1048575
def cc_18_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9219019009008c28c08068008008005565405405404c44c04a14814804804802141c21821801611601411400a50a0005 0x28c46944244ad8940064927c4b800a547e0940064907405051024af1a7574d369a68b36342ae12f002968014ad5a252ac923534916b047d3623d8f8a4c605040325b5712900c92bfc4850205b56029aa8128fc086a629001944a90245441100149800a4ca822f003168018ad4f452a69a74dcd369c49d3924da711f5348e68a4654323100ca6c285240328b4c141a58269a0124ac08b4a0410052a0064900146801924a3126510930014a935128980924b80a24e0493e25c9a0940064925a05126024 12 4095 5 31 11 2047 21 2097151
def cc_18_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204102042d76681b401a00d0064231858c0c4144f21090808214009f08f807c020f10007843c01d08e807403a01d00e8060a018 0x18a6a18045d0062d003158018aa00b5ec01ae802d380169b6723dbf91cdf88d6744620193d00c9c8064d4032620085975828b780f6fa0737c0354a018cf9152f26b001944bca2e4f8d72f0071770340052e0e1140018bd7145dbd1ae802d56a069b76349ba9a2d9cd04014b400a590052b5c49440148c00a45b311f5208c8032ba0095500ca68065240328a0194100c96806494010b2ea0512e826dd0126e608a6a0410052a006490014800192400496806496e26ba00b5a005ab002d56ca69d473420052f5c4976e049d5a24ab79234e89080147c00a3d004ac8065440327a0193500c96db84a8032536d12800c93006494032480192142816db00a6d604a41021b48a40065100148800b58b11a81608f00327961130b41af002d68016ad67352ac1a74e0d36cc4bd65252af1255749269c48d38241a711b5648d40327b6413900c9ac204c4b607b63039b001a9940c4e80524b021 13 8191 5 31 11 2047 21 2097151
def cc_18_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x421841006003e17c00f800800 0x27c4b8019444a82e00317b008ba00b5a005ac802d5b006a200b46005a2de8974014ab5024dc3924e18916b44820095900ca88065370a29401949c20a40065180328a0194400ca0bd0174010aac604dc1824e08115a408200b54 11 2047 5 31 11 2047 21 2097151
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_18_12 (Nat.sub p 384)) (cc_18_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_18_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_18_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_18_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_18_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_18_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_18_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_18_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_18_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xc1249c1245c114ac1148c1049c104500b4fbe35dbe239be235be039be03500b43b9b5dbbc5cbb838bb834b9b49b9b45b9849b984500a4fb5a5db5a4eb5a46b592ab5928b5829b582500a43b4948b035eb0352b025eb0252b0139b0039b0b50b0930b003500a3faab4eaab4daaa5ead928aaa52aaa46aaa3eaa929aa829aa82500a3ba8948a8848a8844a545ea5452a523ea5239a5141a504da504100a3790b5e90b52a324c90b46a224c90b4590a5e90a5d90a5c90a559da5c9d9289d8289d82490a5290a4e90a4d90a3e90a3d9a25c9a2549092a90929909289815c9092695a5c95a5495928959249082a90829908289215c92154920189201490826908259082400a338d3498d3418d13e8d1368d0198d0150093b88b4988b418893e889368892d8881989150888150093382a4a8635c86038860348294e8294a82946829428281983150828150092b7b15d7b15c7b14e8015c7b14a7b1467d15c7d12c7d0187d0147b1427b12d7b0197b0150092376b5d76b4976b4576a4976a457694a7734d769480084f714517135d74a587105d7104e72a4c72a40710467103e71036008436db5e6f9386db526da396da356d9390083f6c9486595e659526594e6594d6585e6982c658526584667a5c679286583e658366582e6581e0083b63a4863a446394851c5e62b5c51c5951c5251c5151c505fc585fc5051a4e51a4d51a4c5d4585d45051a4251a415b82651a4059c505994c599405194e57458574505724c572405194251941519405424854048540305185e53140518525183e51839008375084c461464f84c461454e9484605e4605d4c14a4c1464c0364605c460554a85c460524604e4604d4603e460364602e4601e4685c4601d008333b25e3b25d3b25c3b255431283b2523b24e4125c411283b24a3b2463f25c3f1283b2423da5c3da543b12a3b1293b1283b95c3b1260082f3134e39934313423114a38240311463113e3113d361483105e310523104e3104a310463305c31042310363102e3101e0082b2f3482f3442f14826b5e26b5226b4e26b4a2bc502ba4c2b94026b462aa5c26b42269312684a2824028230268462682e268290082719b4e19b422483c199362383c199351985e2104c210442102c198521984e1984a1f240198461d05c1d02c1d01c198421c25c1983e1983d1982e1981e1981d0082318b5c0e94e1695c1693c169340e94a0e9460e9420e93e0e93a0e9361315c0e9320e84a10c5010a401083c0e8460fa5c0e83e0e8320081f012420123a0114a0bc500ba40011460aa5c0113e011320104e0104a08140010460605c0603c0603401042051280103e0103a010360205c0204c02044010320102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 392 bds_18 (dagTraceF m_18 s_18 7 f_18) (cur_18 0) s_18 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 128 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_4 : treeBlockF 128 160 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_5 : treeBlockF 160 192 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_6 : treeBlockF 192 224 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_7 : treeBlockF 224 256 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_8 : treeBlockF 256 288 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_9 : treeBlockF 288 320 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_10 : treeBlockF 320 352 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_11 : treeBlockF 352 384 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_12 : treeBlockF 384 392 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nj_18_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_3 (fun _ h1 h2 => treeBlockF_at nb_18_4 h1 h2)
theorem nj_18_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_4 (fun _ h1 h2 => treeBlockF_at nb_18_5 h1 h2)
theorem nj_18_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_5 (fun _ h1 h2 => treeBlockF_at nb_18_6 h1 h2)
theorem nj_18_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_6 (fun _ h1 h2 => treeBlockF_at nb_18_7 h1 h2)
theorem nj_18_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_7 (fun _ h1 h2 => treeBlockF_at nb_18_8 h1 h2)
theorem nj_18_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_8 (fun _ h1 h2 => treeBlockF_at nb_18_9 h1 h2)
theorem nj_18_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_9 (fun _ h1 h2 => treeBlockF_at nb_18_10 h1 h2)
theorem nj_18_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_10 (fun _ h1 h2 => treeBlockF_at nb_18_11 h1 h2)
theorem nj_18_12 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := block_join nj_18_11 (fun _ h1 h2 => treeBlockF_at nb_18_12 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 392 (dagTraceF m_18 s_18 7 f_18) cur_18) i = true := nj_18_12
theorem lb_18 : LowerBin m_18 s_18 g_18 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaaaa5555aaaa5555
def s_19 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_19 : Nat := 0xa1515002a5555
def ep_19 : Nat := 0x2040400000000000000000000a0000002a0000000a04040008000000001010002000000000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaa5555aaaa5555 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60500e09f0408204101f06f807c03e01f00f807423a01d00e807403809c00e007003705a84d406a03501a80d406a02f180dc001 0x429107c980f0243b49a72928dd231b24532488628f8651e9713e2c264564a4a0909302d2504a46074740a8d85c1a0a832070582e0a85414098261103c9e071340a2881696025280385c060a80a13010220183c020697ed3ef9a6dd34bb768f66d16bda1d524fa94975091e9d21d123fa04773e8de5519ca14f912971a51e18a1bf93f7c276f44ddcc99b912f6f25ada4ad9893ab12554246a613d4825a88474c086900fd1c1da083a3c06e380d860198b82f120562209c40118681f0c0361005c04098001f 13 8191 6 63 10 1023 19 524287
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0c9aca1a0999891909089885e585851494841404040323029212019180a0801 0x7cd1203547e931ea40620e1d24474911c1406a4a1a13e664c9792e5a489201d42055813c5e9116a445451148144e910f014489111130404810234 8 255 3 7 10 1023 18 262143
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ca709c25294250942415b96054550541414c5304c1213cce1380e02909124081200801c41600400 0x5f340b006170910f01258230ca69b8cd171124e1241c0473788c6e89d5b136b425d544b6181d1d036b205d5c08aa89e500409c0693811280aa4f04c9a088e80d25a2a4a35c926a9080d188a23a0347448918d3629a2c412d8624b080d9881abe230 10 1023 4 15 11 2047 19 524287
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441f6f16db61b0d86c361b0ae50a81326e34184c06030180c060178a0420b040040000 0xba8d3f13cfa4d2e124f6d52d9244a0d3c95cf0553b93cec4d3a818e8052d134480d38b4de0d16d126dc496203a460db7134d8d635b50d4d234b40b44b3403cce0c11034c8902e134420d2fb40 9 511 3 7 10 1023 18 262143
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x80a007c5f07c1d2741d070548501405012248120444f23c0f03c0f03c0f025881200711c07018406 0x9a124970242a0349a34429034973449e4549d25c9c2549b128991242804498028960249313c921348f0349005c8e0508c14c8b1448a13c891348801887014810342703481344854548435c83354260448203880034 10 1023 4 15 11 2047 20 1048575
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1a719c2708d230885e4781d1704df340d0340a3280a0280a0190601806018060180600902000800 0xb6346bd3457112d651254603a3b0363a034bd35439044bc038bb03438034b634cb925cb8250370343402433034b634eb234db524eb4242a12399e2318513d7b1357012d631254b03d4503a360364003532034b235cb1038b0034ae348ad344ac048ab044a635ca5354a4038a3034a14542b044 10 1023 4 15 11 2047 20 1048575
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x5b354 1 1 1 1 10 1023 19 524287
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_6 (Nat.sub p 192)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x169e02d36edaa5d838bb06802d2ee12e5c2500168f68d3ad1275a2420168b60d72c01c580340168756d22ada255848ab0880293c052580a470148746d728daa51838a3068028fe862a00a3b0146f2d152592e4b2549625134d1258924b028976892c09005198094f92279244d004a5c705c8f0691c14004a3c394c872890e4f21c9a43818870280250e022a4035c806a9000e205a2400340127efa4f1f49a0093b7b6a8024ddd0ae3a15474278e84d1d00c3a01401266024bdc1a6b83450125adc4d00495b3b58676a0ced219da03383c670600249d5da6b22405768aae9255d20aba395f680ae8c55c9d2e2445726cae4b95c172c2305704402495549e009230109e0212c0423a69544d0989c111342200843498a892d7125aa0083f0107684d3509a2a112d4224a840d8041d1eb543d4987cd10f520008371d49a7491075251c1401d48c3a914d4941993e332643a910751f1813c2f4883a4f8b5220e9321d25252510a40a0e921274883a0b47412922441d03a444c07922102341e2603c090740a80836190b832150640e008330105e261704c2a0984c13088020ac0413808230e2781c4d0040f8081b094b014510252800817020b80415008260104402078040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 192 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 192 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_5
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00ff00ff0
def s_20 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_20 : Nat := 0x110051001300f70
def ep_20 : Nat := 0x200a600000040000000e400000000000000000000000000000000001100010013000200110051001000040
theorem epk_20 : ep_20 = edgePack 0xff00ff00ff00ff0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf217902fb5781ba0dc06e01700b21d902b85581aa0d502a81501a805402a01404a004f067813819c04e02701284920a9800d0001 0xfa3800c341815e1615a15956151521494e1414a139461294200d3e0053a0053600d3200d2e0112d1205a100560f04e0e84200c3e00c3200c2a00c2900c260102100c1600c15080240502400c140c3500ba5000d5c0aa3800d3400c1400c48081500704c068440603c004340513800c400305c028540203c004340042400e5e0da520d24a00e460063a006360c95a0b1560a14e0994200d3e00d320112d00d2a00d2600d250905e0885a07856058520484e0404a038460184200c3e0043a0043600c3200c2e0102d00c1e00c1dc034fbbb4bb8347a73430064fa3a4b00647a0a430063f98a3b006379023300d4f8c94b00d478814300d3f8213b00d377a93300d2f0052b0052700d237804f7284b64047598434f83f4603b3d837330332582f0042b00427190230e01f00c1b00c17008130001f 13 8191 6 63 10 1023 20 1048575
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b07606a1d41a83506a0d41893105e247c880d21a034068082900200400800e11c020c4008010020002000 0x1f03c788e1c05c6e151b02c03091a238010d0075e94d4a4b4a01d180639038c6415a8c559993d014e80536014d40d2e0348a285e86169f8567a149d84e74129c8466a108043e660f40c2e030a80c2603088041e010758a4801911085403111794c5c511693c014d0812c03131313c014d0512c46d41125003171084c 11 2047 5 31 10 1023 18 262143
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1e8bd07a0f41e8392720e41b0f41680b8d702d0da0b416829217e28248480900184284500620c018030003 0x2f12803492da5cb4952c92803491e23cac4a00d24688f00d24a69280646a212a6846010a5a021a24a0055c9e53270509a0632b5a01d5b225ec096afa56ba94ae24eb092aba46aa908063e668f40d2da84a80d29a44a00d26034940d2403486805a98158043a010e40436660c40426010940c1e0304a0034780d0041401972395001122202c03092135c82d420250 11 2047 5 31 10 1023 18 262143
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9229018e16366206016005e15e05c15c05c05c05a15a05a05a05054844614604604604411581020a30a00a00a0005000 0x803507f34000a4c0084c8b45e8a45a86456844527c34e6834d00a4d5824900a45832410194d2814901945821418105a7e0567d04e6c04d7d03e7c0397703275031720447804c7604c723507003c008346f02c018246e01c3c23800a340a1380193400844008147a45e794526b14d6714a77146751451d12e131227405e7305a710566d0526c04e6b04d6a03e0083a00836350326902e0182a01826030226801e6701d3e234531383e2484f054008446324c622444023c6112801924 12 4095 5 31 11 2047 20 1048575
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03602b0d41a8148680ce198330250ca08c5182304228410809c1202404809012010a2000200000000000000 0x890449d1446e0149a35078034760446e0488935c9303c0083490128019249e45e9c4529b15a991569814e9714d7c145671429605e9505a9405692052910467c0458f03e0083a008363a0328e02e0182a01826080228d01e6701d8935c00a5c882500195c871508523800a347f05480034 11 2047 5 31 11 2047 20 1048575
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2aa2aa0aa0aa0a24a01a00a00a009c26d86c06c06c06256206206205855235204e24834804804234204204203c301e 0x5f92801a48010d2d40e5e12abb24d6a12ae8231f03cb50780105308aeda15ac62ad885570c2f6105dc109d2412b002336842be07d7a0f6e41e0043a0086d700d4021a1e832b705c030a8061305822b603d68075c9a658a3800c69604e0069a56a3800c69584e0069a4003400c694c4e2849a0f81e1502478932949400d24a64714a8d0069a0524ca125003492c9af57b5aae6ad56d4a35a735b4d00c7b548eaa51cd4238a746c018d4031a2aa3101a7b484ea8c9cd1138a026c034d4069a12931980952e125f423358417d06d220d4780f0a012 12 4095 5 31 10 1023 19 524287
def cc_20_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8824402200fc57e03f01d0ae807013801c00e00662b301980cc06602e15700b02560aa0424c10004102000820400008000000000 0x9a03adf0362301e180124035cdd25cdc2500195ccf150da35cd935000a5cd315cce1502201e170121035cd525cd42500195cd3150d135cd0350cf25cce2500195c4e02e4702200b5c0085cc945eb645de435ee335de235caf35986355e1352e0351de350db25e00a5d00a5c6025900a55d8252d7251d6250d215e0195d0195c2c15901955cd152cc151cb150ca05ec305dca04ec9049c6042c40419903a7e0364c02e460222001e16012c705cba02cc505c00854 13 8191 6 63 11 2047 20 1048575
def cc_20_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d80ce5ca2c62c22c20c209389209209209206b46816615a65a05a05055005005004c219a0e50e00e0045002000 0x7f89e0024d1fc258fd0187e00a006530012680193d00c9a8064d00124801a4d7c1250069180348b0315e808ad400559f62a40194e00ca68064f9f427af913c0049d0024d80326a0093400c990064b9f025a2501d7b80cbd805406022e645e6122ea2cd35e8692f3345559a0802935e449200a452e920806535e229201945150a0bbc169dc0b2ca05661028b28119da08ac70446282a224d70e46a000a5c20128006570202a0ec2380051a3ac4e0032686e0381f01e0020d1de2bcee15d648aaad054936294811462809f1204c84825c191227682b324155d409c9504a748231cc109d007c0083a0041b10c0c9ce05c0182a00c13044089cc03cb401d391ae374971b44a0d515c688a8224d71b84b8d92506a0ae3405413409080034 12 4095 5 31 11 2047 21 2097151
def cc_20_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe1bc1ba1ba0ba08b88a08818808618418408407e34ba4814804804803e53e03e03e03e03e038305a040040002000000 0xd223f84e0038b11f4598f228806978034ba01a558a12943c9280348c0195600caac7453a142951c146808a10064f8012740093600c990064ba2825a2c01d8d80cc68054220220194400e280024900127112130080904611662e8a201a5d8a12d006958034aa00a3a0051b006578032bb1614e840a5454519f62840193e0049d0024d8032640192e8a0968060a4360422a01d8980cc4405416022fe12487124002911fc2910d048860220024e20c2600a1208792d0069580349c01a4d00d22be09080147400a36858af42856a122ad0815200ca30065140327c0093a0049b0064c80325cf812d00c148680845003b070198280a8200460427800934 12 4095 5 31 11 2047 21 2097151
def cc_20_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xac3ac0ac0ac0a44a40a40a409c49a19a09a09815de5c05825805805425215205205205204854424213e23e03e003e001 0x13d35c9511a0064927a4b12a2489e0244ec11272250019249c0144dc090016b83c230a022f4fd14a7c6b400b56005a7002d340168b253429d12f4d896a6a4ad34252005230029140147d2523d00ca68065140327a0093500c968064a40324a019210041c9240c4b005b33029990128e8084014880194496894006490016a12a23c9489400649250051270240051a006490032480093d00c9acc117a5e8a400b4d929a5002d180168b2e25e9612d4ac95a4c4a400a4e005268028fa4a47a0194d00ca28024e4032620192d920950064a6462500192600c92806490032425502d91014c840946a04201944 12 4095 5 31 11 2047 21 2097151
def cc_20_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xea07017801c00e00700358bac0d606b03581ac0d6066172058827933b05d80e817403905c806de3601b00d026803208358102002 0xfe23caf094006492b205152024ae11c56c8d2b4271591344001a1b88f2aa25154124a9814548090e46809d0484e91cb7c8c6d48bb6845ab722b5b1156d66bd6a35db49a75a0d367e4932f2410051ed9c8eacc47365238b211b0028d401469262318f0acc5c5440327b6113ab009cd7c4e2ba26c0193500c9a3ec4c538092790415581ed600eaae07356038a881b5400d69e0686d0319511c0064907c07800b5e005ae802d56886a53e34a005a3002958014ab4d24e9b12553091a5848400a3ea211e8024e4032620192da58950064a6942500192600c92806490032426503d0041a9800b69205348025218108028d08046000b5da21ad002d58016aa00a5e0052ed1893a6849545246931210028fa8847a0192d00c948064940324200839250189740b686053420251e8108029100168801944 13 8191 6 63 11 2047 21 2097151
def cc_20_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a18a07e67e07e07e07e05365014e14e04e04e04e02742602412402212202012001e11451401400a50a00a0005000000 0x2da6a92a2380051a3f84e0032686e0384001a5fd17afc8bb75455b42295f4d5aea6ab7c34eb41a68028f6f647200a3596118c7c566302a20193dbd09c8064d602262af03dbc81cde00d4e606200b5c005ae5d517ad28bb7635eb59aedd8d3aea6936e342b61a08029766c4b200a55ba128806576142b201955b98a8dc81752a0b286055b8828dbcd72da6b800b54005a20028d2c62715e134ae01c5540d2544796212800c9256c0a2a804963238b111a0064d2b407153034 12 4095 5 31 11 2047 21 2097151
def cc_20_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x400784f01e03c0780c941c001 0xc38940064911269800a4cc1920006533042817c45eb522edfcd6afc6b376356b51a8dd8d1afa68a00a4dc31248029166848340239981188065370a29201945840a0a2c137080938104549020a780e4f40636f344 11 2047 5 31 11 2047 21 2097151
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_12 (Nat.sub p 384)) (cc_20_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_20_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_20_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_20_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_20_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_20_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_20_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0xc3928c0a49c0949c0849c1240c1140c084500b4fbc45ebc45dbc356bc34ebc239bc139bc039bc03500b4bb8b4eb8b49b8a51b8951b885db885100b47b7b5ca7c56b6b5ca7c55a7b5ea7b5da7b4ea7b4da7a3aa7a39a7a38a7a36b1238b1234a793aa7939a7938af128a7936aca38aca34ac938ac934a783aa7839a7838a9128a9124a9028a9024a7836a7835a783400b43a424ea4246a412aa4128a4029a402500a4ba124ea1246a123da1029a102500a439945e994529935a9da589d8489d8449925e9b9289b8289b8249925a9925699252990299902500a3b90c5e90c5290a5e9692890a5a90a5693a3c93928938289382490a5290a3d9092a90928908299082500a338d4598d4518d14e8d1468d0198d0150094b88c5988c518894e889468892d8881989130888150094382a5a8624886048860448295e8295a82956829528281983130828150093b7b15e8113c7b15a7b1567e13c7e12c7e0187e0147b1527b13d7b13c7b12d7b0197b0150093378b4978b4578a49789490084f7315e7315d7305675a38759387304e730467303e7302e7301e0084b64b5e64b5d64b5c64b5264b516f83664b506e25c6e25064a5e6cb5c6cb5064a5264a5164a5069a5c69a50699506495e6735c673506725c672506495264951649506484e64849008476385c5a1566285c5a1555a05e5a05d5a04e5a0465f9285a03e5a03d5d12a5d1265d0465a03c5a0355a02e5a01e5a83c5a01d008435035e58238581385035a503565623856138503525023a50239502385023652a3852a345013a501395013850928501360083f46c5e4e94446c524695a4d350469564694e4694d4685e4685a468564983c4685246846481284683e4682e4681e0083b3e45e3e45a43b5c43a50439503e45642a383e4523e2413e1413e05a3fb503fb403e0563e03e3e0390083733c5e33c523c04c339463b04c339453385e3385a39350338563703c3702c3701c338523384e3384d3383e3382e3381e3381d008332635a2625e30a4c30a44309282625a262562f128262522624e2ca5c2ca542c9282624a262462b128262422612a29a4a26128289282605a2694c2685026818260560082f19b5219b4a1995a23950199561985e2202c1985a2035c2035020250198561f03c198521e2381984e1984a198461b05c1b0541b02c198421a2381983d0082318a480e95e1694c169441693c0e95a0e9560e9520e94e0e94a0e9461313c0e9420e85a10b5010a501084c0e8560fa380e84e0e8420081f012520124a0115a0bb500ba50011560aa380114e011420105e0105a08150010560604c060440603c01052051380104e0104a010460205c020540203c010420102d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 392 bds_20 (dagTraceF m_20 s_20 7 f_20) (cur_20 0) s_20 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 128 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_4 : treeBlockF 128 160 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_5 : treeBlockF 160 192 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_6 : treeBlockF 192 224 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_7 : treeBlockF 224 256 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_8 : treeBlockF 256 288 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_9 : treeBlockF 288 320 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_10 : treeBlockF 320 352 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_11 : treeBlockF 352 384 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_12 : treeBlockF 384 392 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nj_20_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_3 (fun _ h1 h2 => treeBlockF_at nb_20_4 h1 h2)
theorem nj_20_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_4 (fun _ h1 h2 => treeBlockF_at nb_20_5 h1 h2)
theorem nj_20_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_5 (fun _ h1 h2 => treeBlockF_at nb_20_6 h1 h2)
theorem nj_20_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_6 (fun _ h1 h2 => treeBlockF_at nb_20_7 h1 h2)
theorem nj_20_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_7 (fun _ h1 h2 => treeBlockF_at nb_20_8 h1 h2)
theorem nj_20_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_8 (fun _ h1 h2 => treeBlockF_at nb_20_9 h1 h2)
theorem nj_20_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_9 (fun _ h1 h2 => treeBlockF_at nb_20_10 h1 h2)
theorem nj_20_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_10 (fun _ h1 h2 => treeBlockF_at nb_20_11 h1 h2)
theorem nj_20_12 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_11 (fun _ h1 h2 => treeBlockF_at nb_20_12 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 392 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := nj_20_12
theorem lb_20 : LowerBin m_20 s_20 g_20 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f00f0ff0f00f0f
def s_21 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_21 : Nat := 0x1010050f10300f0f
def ep_21 : Nat := 0x200a0000000000000000000000000a00200000000000000000000010100000103000001010050010000000
theorem epk_21 : ep_21 = edgePack 0xf0f00f0ff0f00f0f g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x880440220110080240020010008003f05f02f807c03d05d06e807403809c00e007003705a84d406a03501a80d406a02f180dc001 0x1e0b83a150701e0d834140402411048120a134130b8221503ca6071440a288168e025180385c060a80a13010220183c0206976d3ee9a5dcb47b26875e93eb925d624aa948f4291a7521ce23f974772c8de5519c714f8b2971251e08a1c093f7e27af84edd49bb293563266c44bd7c95ad92754246a013d3c25a484a4408e4811880218f83f1a076320dc60198b82f160562a09c40118681f0c0361005c04098001f 13 8191 6 63 10 1023 19 524287
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02629465090640902318c22188220846106d9b068591641815c5705c152541230fc300c03000c00 0x7e491f024764d1d93470901b12c664f1a93e684c9912e62489601d4e05579344c0916134504d149305048152404e4d1303486d390b4d8493a0a42808e5ea31784f5d13a724d9b935604d1703d5a0d5582d4a095183c440d1081c 10 1023 4 15 10 1023 18 262143
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8f1e2e0e0e0e0e0e0b6a9a8a88c8180797878714640393831141009010000 0x2e844bc0f2e030b4572c954b0532b944ac062a814760d29a54a49228a44941121954760d1d9349c92a6a46984f659359411a18458c912323090d723b508a9121848644d18934 8 255 3 7 10 1023 18 262143
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8da30886208822088220881b76c1926418154d50541415014048920481204443e0c0210802008002 0x8024a7f246691367d1354c04a2b0467d1447b4587a4507924c782406913c7704c760406e2406704029034712406b134270346e3406b134260346734074349733417224a702466f23e6d2326c14a6a1466913e6413d4b04a250466803e660326414c6114c60144 10 1023 4 15 11 2047 20 1048575
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8e3e0e0e0e0e0c4c0c0b9b8b1b0b0a97e787863594340404040404016090801 0x1408f27c144f0249b4b93495264144c024900685e0d240a24a2549349124910b82a488488f088d891234a6461446b24914911a89a16844882990e512189e429348403106051a4a216034 8 255 3 7 10 1023 19 524287
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360d8324c0b00c02f1bc2d2b42c192240902047c5e1619805c5344c12144510441103c80f00000 0x2fd245f244bd09178112952a200543f08948510f82251944a24a9708e2dd1a5b138b52687a152d01c59834ad48878152c42458044a86a8760d2b523542458027ae44d538251d0463808956d72a9a854248370886a0d0d01a52124a304950d3a81a6d3a4ea64854a8e68918ca13d8a26afe4b5c092a983d4d074720d9141a98034 10 1023 4 15 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_6 (Nat.sub p 192)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xbc49178912f0245e0440169e02d2c05a3d9a38b3469664e2cc9a59838b306802d0ec024580440149e0292eb52300a4aaa6b954d400523d134ea249d4490a891cd1924a3049448c405234f23c9e0513c090052180a3f984b93095260144c02401476028dc0519c7a548f4911e9123c24481448f0880253e30a646144012971491004a3c194c83289064f20c9a41818830280250c049fbfa4a7f48c024f5f4a20093b768b0ed141d9263b24076098ec100049bb334966682cc929c520332466647cdcd0199193314a6b268cc519989f3303e67680cc0c8049ab214c01266024bd80a63014401256b80f174222e0300124eaa57154aa2a94c55288aa061540a00923514a8a292145220084f010969492929232513d4a26a94118042522b5c456a08c8c11522008472569c4a938952112a393e2487c09095189293d3b2684a4e8949b1c2402526a6c4b0c49f1893233278624b8c491129342f2684a0f4941a961342505a4c900a09814120262684c0d094128084621078420d0840e008430107e361706c2a0d83c1b068020ec041b808330105e020ac041388934110b824090442a008230e2981c510040f8081b0947014510251800817020b80415008260104402078040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 192 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 192 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := nj_21_5
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff00000000ffff
def s_22 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_22 : Nat := 0x111f000000005f7f
def ep_22 : Nat := 0xe000000000020000e000000000a0811100000000000201110000000005040
theorem epk_22 : ep_22 = edgePack 0xffff00000000ffff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa804f167813c09c0ce027013809c04e025092809404a024832409204902481240920431a18108184042020050007e0a9580d0001 0x44130108440400f00f83403c0b00d82c0301700b85402c0f00a8340224c00785c01c1500684c0181100582c0140700182400c1300284400605017a3e05a8c80392d0044a8159260504941385e04c1681185603a1480e04e0341280c8460281080983e0240e8080360120c80402e00e0b40201e00407649b4f908d2e3db478a4d0e21a4f86292e0ea4781c90dfda3f7c28eddba3773c8cdc614f6fc52db51476b650da493f6624ed8f1376044cd7712f5b24ad619274bc48d2884f47e12d160473f410cf203f3840ecc38372d00cca982f26e0ac8982719008c5501f0fc06c1881700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00c82c80c80c41bc2bc0b81b41b01b00ac1a032202001c11c0142140101100100082080080080080002000000000000 0x7e4c1f120764b1e230744e1c130060b1a03c68481aa3066130182cf697bd25aea95ba252e293b824ad691b5242d28fb423acc8e72a38c68daf232b88c69a30a256a51568a53a1942804e9e936644b8212d720e9b8366c0b8402d6c079901956049401160091712422091602c548c1482c4ad712350 12 4095 6 63 10 1023 18 262143
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e67094a508ca308c221882208453e4c12144510440f23c0e1290a02449020453140411003100c00 0x848e1f234c45730954c0532f9447e491e03870051aa3cba4f2c134aa052c144aa112924a9a91a423e888cad94db4516c93dae4d6112dac495a82954085e01aa805a92309c4827240981026120a0d4279509a48258508e0a23920924e241208c0e22230760a21230824b1d038 10 1023 4 15 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x97240902028020080200801845856058122405004010040084200611806010440100020000000000 0xa923ea7232a513aa3136a212ea112d3212502122a005e9d05a9c056970529604e9504d9004c8f04a8e0468d0458c0448b0428a03e8703a860368103280026320257f01e0201d7d2487c2447935c783507725c762504f1247323872234491246f4586e4506d24c6c2406723c6713c5d23c6413c 10 1023 5 31 11 2047 20 1048575
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8d8d8b5b0a2a0a099987c6a68616059515050423938383838150200 0x4f84c9e0893613268224c83c980689e09014221982493029284ba48914881d3302a0a11124120304c06098140a2242644044642790a172102a4184c820887e091751c33a30 8 255 3 7 10 1023 19 524287
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd07a0340642c8190320640c8180af0de0b83686d05a0b41682d05053b4608b08e41822084006108200800000 0x180922fd220f148bd29978512dcae5b1541b280164a044965795cae2a95a532b0a21c014c74b58a95b112761a42c2475828daf8af5d95aba2ad7254ae0a75a94ab428d6650ac89f5893ab026d564c9fc970392da2055420a4d813038213602d00056502632024930794c4e2a0924904c4104876492991805014a426058052442614824 11 2047 5 31 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f00e82e80e80e80e80e80d45d40cc2cc0cc0cc0cc0b46b40b40a44a40a409c21621011000c10c0081041001000000 0x6e854018346d05c6c8546c04c6b8441f82433a30671386985c690546884c680440582c6501c671292b1216502a6682665024018148923988a316e13d6493a87936861358585e8505d8485c8185a81056808557e0547a8527a04e7884d7804c7504a7484673045728446f8426f03e6e03d6d82e6b02d6a82c4082a6a0266782566024048226581e6481d0f124633500d924059241813c 12 4095 6 63 10 1023 20 1048575
def cc_22_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f1d4d0d0d0d0d0d0a6a0a0a07d787878787878555050502d28282828282805 0xfe4820094bfd216e85afd095f62e3e84c7c888f80f1ee163d824798b8f2151da223602c68848ef171dc2a3b44476058eb091d02e39c5471098d70b1a0123905c718a8e2131c21638024 8 255 3 7 9 511 19 524287
def cc_22_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608227e27e07e07e07267017006c235c3022c22c02822612602032001651601601601601601600c50c0006000000 0x8aa3c3213c520281c0148d24a8ca468a829870215201a8c0160193c8aa300183c9a35e99b5a9735696b529534e94b4a9234691b429125a902568a23e65a3d8f93e8f13d8e93c58939319358e1328d9318b9308b03e6f03d8b02e8a02987822860215181a1b81680054670347f854338248803c668147f044872307e8548683c840547984c740446d02c69824840548384c830448282c820247d85c7904c738446e83c6c82c69024 12 4095 5 31 10 1023 20 1048575
def cc_22_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4198b30622c0378693238440880f11e03c0780f01e02c8504a014020440080100200400420800c218011001 0x13f4589f2281904f0222600a0182e91c3ec172100a8e204c7682202c0b07e04952239a8118d3c4fa9c27b14135648992944a87224d4d05ea602d52415a880a54304ea00254f411a780853b0368a01ace80b90e05539026090114e00799203b361489a8a24c8d72626a13015c978a84848d2582712b1349422c49d1424c299251408d098484942322401113c 11 2047 5 31 11 2047 21 2097151
def cc_22_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41482905209c5382704a2941282501f6344680b114124248090120240388700e01c03802284008010001000 0xae25cada54ac94cac140b3b5ab3356b1a5eb025aafa56af252aea4ead24aaba46ab2429c23e6e23d3492daa929aa12555921a783aa70398b0366e0318b0269d8251d1342e82453138a89248802486834a5b5ca5350a404ca384490834a302ca2824a102ca0824 11 2047 5 31 10 1023 20 1048575
def cc_22_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4548290520a0340280500a014028044688108610420840f89f03e0744e046b0a11402805004308010001000 0x601142fe0997b350bc8265e00f2ee0697602cba8125d0070060896f13cb709806c0b09204803014c2a2f60d14ae229b6914ac08a35f8516fa0bd7c05abd02b5cc14ae409d7104db801f4f00eada06cdf032b601722c0aad604c14022b500f5a4075f0468f8248b28a4590512c449961244 11 2047 5 31 11 2047 21 2097151
def cc_22_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81e80e41d44d01d00cc1cc0c81bc3bc0b81b80b80b41ac2ac0a81a41a01a009c19031201000c10c0042040001000000 0x67cd033a681a0350769a06785033808005344cb80c65cd03308a00514ccb00c6511432269992450c81ac638d40064998a02cc51a062d140060998902ce0a2f70116b7c8b3bd458dda2b6d914b688a3ab450d41ad694d5b1069d6a34dd2126d689264848ba3241d091ee6c8d73429ab5149358a2e645072a27393131c782d63415b1809d7204dc601f6200e7020657e031c3022610512f60898204c 12 4095 6 63 11 2047 21 2097151
def cc_22_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42729c2709c2707a5e0709c0701a2681a064590604ae2809118c6018042100310c02100800 0x37e6b9b545cde1ae6a91634c8a9a7344dd11c6e48d370271b7134c902c6380d3168b9b535cd78926b40935e249ad124d51a6eccd174449ba0245d911d6c48db3029394141d809d6b84db1609380041c901d6b00db22091aa450d49a66401634e6a1a6340769226891433e2819d040 10 1023 4 15 11 2047 21 2097151
def cc_22_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0198720e02bc3782f05a2b03602c0580b01396514a0941282314608c1106203c4780e85d03a007800400000 0xef1a86080d2fe089c802cba0247640b3b0049bc35cd38227540f3a8069d302ce90126d51637e8a189044248127280d39669dc9342e401ee240d436059e345ef0a2977c56bba2addc14eed8a6e20516d2285da05eeb82d75815ba20a5d0046c4022f3c0fa80075ce036750197340bb9805bc702c4781571809b8a04bc40240d01170c07ad203bbf45c 11 2047 5 31 11 2047 21 2097151
def cc_22_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802c015826913305902c41600b001800c00600300158aa815402905480a404c1a6013009414a024045342020e08310102002 0x7f0110030148ad1662a45188c575fb15a8a055a2515589017a2305d88813a2104d880131d104a87c11a1e04586c111730428680fa1703d8580f14403a8540da120358300d0f503282c0ba0602d8140b09702a810099ff0257f80901d0227f4079fb01d5e4d118635c5e4d217b34c7d08e1f32347c84e1f11346380d0e23447b8501ec25c7ac950e224c018510063407e5169f84567dcd79f635a7d4d59f035270cd397134d7bc935ed2454a88f5ea2397a48d5562317a0525e71411c44f5e61397944d4b3131770129db049630119710416300d9d00356f0111cb02c728071e0158788511a90447240b19114478114174014 13 8191 6 63 11 2047 22 4194303
def cc_22_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6f0f0d4d0d0d0ada8a8a8a87e78787878715450505050502d28282828282805 0x5e4264300f2130690482c808123f80721d692d9b417f02543811a190990c0444841a4100b2010490785c85026426110f80790382c8001241cd02116930834183c26c1a1160a099048448201e40e0d04f0490184c808224020f2000680f02c 8 255 3 7 10 1023 21 2097151
def cc_22_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8018008007c27827806c66c06a16a06816806426406406216205e227c2221e21e01a21811801231200e20e0045040002 0x17b35c8b9171bc35c7781218e0348d4936332458b8126270417780ea39036420952353504211423334000cd722e45000c1722d45e7f51763e35e8f4d763c35c7d8d65bb3558ecd4a3a3518e0d423725d5809652e2558d89463424d8c89163115d2ec564751558c05462f05e8901762f04e8b412628042894105dd03a6340da1d0548440d1bf0448400d22905c8700d20e03489d1422605c8340d00305483c0d1a70448640f2140348280b2030246fd1421d358 12 4095 5 31 11 2047 22 4194303
def cc_22_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x91548024011c18e0470238110388044022011008412c59504a805012705302902460a20510088044020090008004001e08c0c018 0xb08d6ac1356b0096abc256aec93ab92429ec8f67923aadc8dab5235ac857ab115dab0572a615aa9455aa4155a8c5529d152a7053a9914da605329214aa4051a8d145a0c5127d1429f04fa7b13d9e84ba7912d5400e51103129c0a42d0212ac0767401a9cc066720189b405a6c01597c050090113ed150fb25c96493258244950d725335090117a2345d704d365d349970d15f034196c9765a2554d0936572499589155e2411ec53655149948514b914193416a4c0598bc15a230518bc11a4b045640551b50447805624f1448a4112260546f0d717b3505d00e1b545891c4f24613090c8e2422305e4131a70443e00f1210340780b04f0249411664e45193457a4c15d8b4555fb15277c5298f14692c15a2d055928139d704a9241197c0429200f94c03a9140d9030329100b89d02a90409826022900079fb01d 13 8191 6 63 11 2047 22 4194303
def cc_22_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa825594241902228822088220755d0741d0741d0741764952044510405003c4d2340d0304c03000c 0x2822b940954a00a64fe0627e0280193400c924c2052782b93b9549d8a64ea510380293885c9c02a4de1326e0893082c0280e0ce4c011240a88382a01405c082662693393499c904d090266269319249ad254d491a69295329469909f4c44ca6125530126544148a8084a80328c011 10 1023 4 15 10 1023 21 2097151
def cc_22_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x84395c0e0702f570b85c2e170b84aa41048040174b051281249041190c06006000000000 0x15115ca84a65405129f0314f014a6cae534552952893b0189bc0a52e572962a94a944a500c526052912814293ca3cae51c552802993a8189b80a50e4d28826944120a252050e4d28c49545a46a28a550c51a8527d42132 9 511 3 7 10 1023 21 2097151
def cc_22_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa14ae0af274b4da0c2602e570b84e1d4e070381c0a85028140a050168a00a00000000000 0x28824933814af91850e492660295fb50af52255a5328626932814a14a24c8052630295d234a44924c4052b827930014ad89e55e952b449156954acca45565529b299479449e00c4e2052b049557a46ab8a555a51aab2a95514caa4a2550062a70295115ca68a651c5127703138014 9 511 3 7 10 1023 21 2097151
def cc_22_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a69a09a09439215fa5e05e05a25a05a05a05a05a05245205205204e24e04e04c14c04a14814804611b61430c4063003 0x544572ab2a94014ca54a2014060380296e84cb70220160b05d27176b5abb1ab5d68faea47b632359e5195d257ae82b572956b90a95c653ae229570946b80a15be4dac626b6f12e9e496aa40e5120626102d10012962076db0336d01504808db0912d72896a35cb4da85a4172d10a167038b341a594530032780193c0fc125acd7ad56b568356b3da9598d3acb69564b46b21a158c8fa7a47b6393e9f09ed8e4bac62535b922ad490d8a0f48707231835b10189820743d02b46144ad09a4d6052bd4895794ca2c9a4d40528a289599249a40a57c9128926934014 12 4095 5 31 10 1023 21 2097151
def cc_22_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8550290d20a41482714c1981302604828c318230441234400708c1142204400801001081082000200000000 0xc01265fe912b44797d25cbe52a594532f46a16b95cb289a0c84b3014bd7f25abf52b5f894afb49d7c24abdd235ec90ade47d3da3dbd4ad5e655af229d78942bac9d5d44e6c726d3d931b1c935be4946905b78029bbc12902084a903217811b60ae570492b62696c244b9dae5ccd42b32594892c 11 2047 5 31 10 1023 21 2097151
def cc_22_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7188300da3b41606c0561ac1582b0560a8340a80500a01402804658c110620402800f85d13a007800400000 0x32e45ecb516b2b456ca914b2134ec18d372924dbe0926c9245ca09072723dc988d72515ac8c55b2214ec285372213ec844e719132c5c4c72004d23c1246b045c7c10713044c4855314144c701131a14cc6053313034c50d4312340c404f30f134c384b30d018c3005003144a444c2ba12000c4900604c06c0b31d45ec6d14b0924dc1492b19246c5c916f123eae48cb1615ec5456b11156c2c54b0a14ec245370813eb804eb071369f44cb0612ec144b5e704d64c114c302d10c094b301dc1006703015050046d7144 11 2047 5 31 11 2047 22 4194303
def cc_22_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xac140e80500985286504a0941282504628c04e8901201c4380700c1142280408800c21803004104200400000 0x33f248cf89130e148cf00633b014cb0d71961440141134845ed1514b4425ad0895b4124ed0093721245c1490b3d15ece856b39156ce054b37146c845173613eb884eb35136a484cb3412ec144b5e804d654114b501dccc0673201506804730248cbc9132c35cc904d295244a54d032435000c9300314c 11 2047 5 31 11 2047 22 4194303
def cc_22_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618608605f45e05c15c05c05c05c05c05255015004e14e04e04834614224200fa0c10c00c0082061060041021001000 0xc926c89775e4b5b4256d992aeca57b642bbb194ece0a56c451b0b285b093eb909d6c04da9d265af92ed78969720775d033ae01507408e28d3357471ab234c909a6aa0e35406940344d44a069e9734e4a94024cb28a608c49049049ad35ed65ad6b0d5b536a59a34ec25a6ea49375048b6623dd351ce988d6f6463a094ad00a4e4451b0928391136cdc9ade44babb2443883dd2c1ce940d48b0626201d1140ae5851347489a3044c3892686d431a2698c144 12 4095 5 31 10 1023 21 2097151
def cc_22_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9af41f40f40f01e82e80c88c41c01c00c00b82b41a83a80a029c19c09421601401011000c1042001000000000000000 0xe2897b8925ddb49575e252d1092b25246bd48fac0232e2055b6d155e1c53b3a14ae1851b15142e144fae813ae104daa6132e0c4bb5e12d31c0b4510252ec07780019dfc05426011c50d732c35cd0c52324134dd093771245d0c4eb78136bd04babf12231807450015b5c512ab254dd0d4373148af8482ab450dc4d02bd12000cd736f13800c5704b12413c0936d45ed7d1777d35edf0d777b35cd64d672b355de8d4b79351ddcd437625dbf8966d0255dd49477224ddc09176e15ed945776e14edb452768142d985074213ac8c4daf312eaf048b6c05d27416475055dac144c501d1280576915cd9c572b4248b6091003154 12 4095 6 63 11 2047 22 4194303
def cc_22_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xce998330641c4378af05e0ac9582b056094d20640480901200ad14020438451081100200308600c018001800 0x3a734de8cd2bb5346eccd17b225eec096baf256ea494ba824ee9c937a423ee8c8f6f612de884a7a11259f44855602de800a79f02537c086a2454e54922d8244dbc51395354a889739824ce5c912b024de549179423de4c8d78b14adbc51ab435ce0d17b6445dcb8d379d349e70d1753341e6c9779a255b589379924ae5892792248e4491b90245e3c912fc241e2856b89159db855b64151db851b881451ec1378e049e3411497041e2c92369144d9c5532c35cc50d430e138acc4c38204ce041101e02c 11 2047 5 31 11 2047 22 4194303
def cc_22_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2d81b88b80b023203002c12c02812802802412402402402402402401051000c10c00c0042001000000000000 0x288124ef4093bc230f04d3bbf342ef892bbb246d444f6841357b80f59e035670510ed044f7917bdd45af6115bd7452f54d7bd1352f1cd3ba434df3c96bca256f2493ba824df248fbc7239ed48cbb3231f1853bc514df10532e2149b24517c3142f08507ba140d404f726135ee413540049490117b80417b40f59b035ed8933b424cec4933ae23ceb44a3ac124eac0a3aa02400c913a625ce9495003234 12 4095 6 63 11 2047 22 4194303
def cc_22_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x994a65128944a21901803c9e0e2692b5509a4c24512732d944a0421c8e07031110803203 0xf80a47be513d6689ee15cf6ca87b4173d90a1e7234f59a47824c289461e6944f30a27800c3cb4a9ea238efca07a64d3d2069e823cef8a0510483bd041de130f3492798093ce6a1e5a40eec98006933c84b801a4ca45a6594533514994a944ef49a77891289269e0034 9 511 3 7 10 1023 21 2097151
def cc_22_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c096396063a6015e15c15825805805044c24c04c04c04c04c04063c23c03a13a038134234034034034034001a000000 0x710263ff02c7fc04903517a0522940935e8106b501cd5a011a93e634e74e69afe0929fb924bc924674e482f248d9f391ab5214d64e28ab304f60089cc001355c02627bc134d082292a03d7fa072ff00d49e018bae2347e2498ed88d1f812e3b42447e24a8eb8921fb0a43f514474a4a8f20911f91253f12467e047af208d5f78a53ee14674a4a8f58911d312e3a625c594298a44501fd1ad3f93567f069cfdcd35e39a2ba33427e84bcfcc975f692e3ec25a7d64acfa8955f492a3e82527ce48cf1c915f311f3a323d5f025af944a5f2092a921212b405af8c0a5f10128ea021 12 4095 5 31 11 2047 23 8388607
def cc_22_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c326813009414a024051048414202100f847813c01e00f0078014a0a005002800e187003801810c006003001800228004000000 0x2100a90881321082212103484005907c0921322f41445d8606bb020d65ec1aac2f35185c6930a8d061412f41825d85049d0989260d9214192417f2474f288da128aeae81595a02ab090545cd0a6b701455d8252b044861182e94c05925c0ab0781452d026a320452cc05a4800960e12e41a25c566290b5c5100192a3b124c7ac48800c8d20b9aec1335a8366ad064d560c12f41725d82c49cfa092a0a9233a924282847d04c8f57e096c1212982224aa74484af016c1002981e04a3d4085d89a240c134816068ec4d41e711a40613880a2690100e20181a28014c 13 8191 6 63 11 2047 23 8388607
def cc_22_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a0b40680c09802f0de0bc1782e0da1b407f8e09a1302600b0941188300410800840840080000000000000 0x7a0488eb88e21392a3d624487849b09c9161d91d3d0236762498ad08c07c01e44135e8806bb098d56099a93fa34a79e68d0fc95a1312ac3e24e87a49b0e8931f612543924687048b0dc911d812143623e82647abb44e561098afe12d86a2530d04955309096703d24406a5800b619814c32025206042e95151e711a3a535c79a268f304d1e592242d2388582690ac0d0019ae4291380064b909c9316c12a2ab154 11 2047 5 31 11 2047 23 8388607
def cc_22_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe22f103881c40e207103881ac6cc2e60330168c6153001800c005a1ad01602a8250124111828c0460220510011e0800208004000 0x23111c4612348c027117c4d0c701a45524c2e847916c4a22d0924590288b00486fcd40bd9a024f0583c40906101022a9a545434649e4926b0904f111ca3923189e29b0ac5160589ebd213568c072c700c63aa2ec7345a8f28ad1dd1563b1af47535d8e869d1ccd362712ec2a25581449af449160111ec7223a8e24731c08e23791b46e2358da468ea48c5a28a4b1b1416a627b1a84ea3489cc681388ca26d1904d63189a30b13149c0b28a8144f08249830413e007b1780ea2e81cc5c0388ae06d1580d62981a17303174c6a91404d22781a3a6450852488b5c511b992a2a215c8844950a4919570a6b731455666983ec1721b22f41745d8a26b3138d45ef1a6c4d34989868b008d062092d4402598504ad05c9461412343f2457362badc85556b0a6c4b14a894293124522240a344714588c288b905052d82ea3405526809b114126220229440418384891085220d12a43c24c 13 8191 6 63 11 2047 23 8388607
def cc_22_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208015565405025004e14e04c14c04823e53642e42452402402402401a51a01a01a01a01050c2006000000000000 0x1a70449048bd1d1176419af47635d90669d208d263c9a14773419024bafb0965ec12ac802518fe2bace8565958aac7e1518fa0ba75c164dd82ac7c0513f007a6940d63d1ae4540348f06b800cd50019a245503479c4691b04e23389a4620388b60690b4d51ea1a23a625c762498fc893616922c3b23d7a846aeb88f2358944661248c20511680923611c46b2346482691800e22c81a30e23c8ce2511984922f814458024628680d1c521a391cb782318a029b0b05160609ebd3135 12 4095 5 31 11 2047 23 8388607
def cc_22_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08e08c18c08a157a5415215204664414404404024004004004003a338105a021001000000000 0x7ac488cb0d30de1a648f45e8ea8bb248d6a489acc833568ea6a320cd1a481a2bde24d932493260915f4120c0d23d7aa46acb85364b8a4c96145670282d204e58e8989c104d92a093250114e88209e303930a0631e8d123c1aa3ae23879c468c384e19209a17403831c068e949524689e48c1302f20992200b2438121b53589248bd2451764122ac734529206ad208d56479a747334d8a24bb0b89560411ec8e23991646aec08c5ac89ec8a13991226ac544c52802ca2b0513f209a6a0114fb01ec8603990a06a5f00c4019ae00335c 12 4095 5 31 11 2047 23 8388607
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_36 (Nat.sub p 1152)) (cc_22_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_22_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_22_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_22_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_22_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_22_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_22_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_22_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_22_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_22_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_22_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_22_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_22_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_22_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_22_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_22_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_22_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_22_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_22_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_22_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_22_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_22_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_22_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_22_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_22_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_22_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_22_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_22_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_22_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_22_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x9289264a2459285264a1459281264a045002d3e42c5e90b17642b5690ad3a42a399184f24613090a8d64293990a4d64382c90e0924283990a0d400b4b8f8d3a3e3498f89763e2518f85763e1518f81763e051002d1e3d35c8a715a3c35c8a715629b5e8a6d7629b4e8a6d3629a3a8a68e629a388a68da29a358a68d235a388d68d22993a8a64e6299388cc4a2331248a64da299358a64d22fa388be8d22f9388be4d22983a8a60e6298388b04a22c1248b00a22c0248a60da298358a8d2a2a3468a60d000b43888d662793489e0d222351888d262234588852a2214988852222146888516221448881262204500293e21148864d7a1935d86495a1924e8649361da4d8768ea1924c86491a192458649121923e8644a6191258640a61902500292e0f35d83cd460f3498568e2159348560d20f3418524e20f24e84e9320f24983c5760f15183c1760f84c83e1120f82c83e0920f05100291e0e25c81ed5a0d25c81ed5607a5e81e97607a4e81e91a07a3e81e8f60792981e4960782981e09400a437f917a059348160d1fe4527f8d79fe35a7f8d5a019388064d2018388060d1fe3527f84e5fe1357fc0b1ff0247f80e5fe0350028fdf135a7c4d59f134e7c4d35fa9487ea511f125e7c4975f724a7dc919f723d7dc529f71467c4971f125a7c4959f12557c4951f12527c4919f123e7c44a5f11257c40a5f10250028edef9487be511dc45e771169ec95c7b2541ec85c7b2141dc456771149eb348770d79e92387a44d1e9034770d49e823c770969e5b50798491e6024796901dc2567708f9e425c7708e5dc14e770535dc14c770509dc141776d39e0034776d09dda4a77a091de230776919dc140770135dc0410028dddb24c73ed19da24c73ed15cfa5e762931cfa5a73e959d523c7544a1d51247540a1d502473e949cfa4e73e935d2a5c74a951cfa3e73e8f5cf92973e495cf82973e09400a3371ad25c6b4571a975c6a5571a929cba4c72e911c6a49726915c9a3d7268d5c6a4871a919c6a4571a911c684971a1140094f716921bfa5e6fe975bf9566fe539bf9466fe4f9bf9366fe4b9c084c702111bf8196fe0540094b6d6d79b5b5d6d6d71b5b526d6d45bc1366d6d41b5a5d6d6945b9b506e6521b5a4d6e2d01b5a456de4e1b594e6d6525b585d6d6144009476d2571ae2566ce571ae2556b8579ae15d6b8539ae1466b84f9ae1366b84b9ae12d6b8065ae01500250da535e694d69a53566a88e1aa2346a80e1aa034694d49a524d6a2501a524569c971a72546948e5a52356940e5a50350024fd9945e68c911a30446651499925a686d41992566649399924d67c9219f2446645799d8186760519915a664559991526645199913e6644d99912e664065990150024ed97a4865e9118fc5e63f1699635c63f1598fc5263e9358fa4163e8f58fa3563e5699235063e5598f93e63e4e58f84d63e104009376071798e0446071498d14c6069198c14c6069158195e606569893506260d1893406065598613c6184d18612c618061860146065498194e6065358193e6064d98192e6064b581819606054009335de9797fa4c5fe91177a5a5de95977a525de9397ca5c5f295177a4a5de91977a425de5697a3505de5597794e5de509778295de0940092f5b4d696d3565b48f96d23d5b45796d15a5ccd71733505b45596d1525b45396d14a5b45196d1425b44d96d12e5b81316e0445b40656d0150024ad6ba445ae5116235e588d6968b5c5a2d416885c5a214162356588d496683859a0d16234e588d296514c588d19623425884b9621295880f56203100249d2fb5a4bed592fa5a57ad415f23057a9112fa564be9395d2344be9095c13c4be8d95b13c4be8d559a485665212f95e4be57556a4a55a9195694a55a5192f95c54e5515394c54e5115381854e0512f95a4be5592f9554be5514f15c53c5314f14453c0614f0144be5492f94e5345714d1544be5352f94c52657149954526511498185260512f94a5225012f94651c571471544be5154224a5089194214a50e9014412050e4d1421465084f9421324be5113f15c4fc5513f14c4fc0613f0144be5092f93e4be4f52f92e4be4b53a95c4ea5513a94c4ea5112f81a4be0652f8184dc171370544dc131370444be0592f8154c0929302464c0529332404ce481331344c05193013e4c6491301324c04a9301264be050009234a4d25293454a4975292554b09312c2444a4925292454a452529b5c4a6d412914500213d2045949e511204514805792015d4801592004e4801192003e48c4f1231304800d92002e4848e1212304800992001e00212d16b5e45ad7516b5c45ad4916b514720d916b5045a97516a5146ad4116a4d466d0116a4545a5751695145a1391745045a124008473f7164fdc51452170fd95644d1411305c3f6554fd85e3f6174fd84e3f6134fd84c3f6118fd845438d250e0463f6110fd83e4301310c0443f60f4fd83c3f60d90984c426110fd83541ad2506b4141a1350734041a114fd8343f60b90384c40e1110383c40e0d0fd82d3f60b0fd826400131000444000f1000343f6094fd8243f6078fe0443f6074008433cb168f2c563cad78f2b5a3cad58f8a383e28d0f89383e24d0f2b523ca934f71403ca914f5a5c3d6950f2a393ca8d4f29493ca504f29393ca4d40083f387178f1144387148f0450386568ef350386558e194e386534e185e3b00b0ec024386168e18563a40f0e90343a40b0e9024386148e18463860f8e18363860b8e182d390d38e5034390d08e403d3860b0e1826386094e18243860780083b311178c445a37ed70c4459311160de35c311158dba3836e8d0db93836e4d0c445236ad70c4451358d14d623a3588d8d613a35e490d613635a490d6036311140d4c50352d30c435a34cd40d3340310d58c424d310904d14503108f4ce35033ed00ce14033ad00ce0403108d4c414d310504cb45032ed00cb0183104e4ca4503104c4c8450322d30c8358310168c7350310158c403e313140c53403120b0c40390020dcc30442d3178c21442d3148c104c2d2518bfc502fe130b49452d2178b485a2f6d40b48562e8130ba03c2e80d0ba02c2e8090ba01c2d2148b484e2d2134b483e2dc4f0b71302d20d8b482e2d2098b481e2d2074008332a8d68aa3562c8520b21442a8978b0a4c2c2910aa25a2a8958aa2522a8938ada5c2b6950aa24a2b0530ac1402a8918aa2422a84a4aa1250020bc9c2392a24909c2312704f89c13d2701789c05a294d70a5350270158a284c28a110a282c28a0909c052270138a082c2820909c04a27d1609f4502701189c0422700d89c02e2700989c01e0020ac9a94826a5108a35e228d6897b5c25ed409795c25e5408a356228d48959382564d08a34e228d2892c5824b1409294c24a5008a346228d088a25a2429408a2562284f88a13d2284f08a1322284c48c24a2309188c0162284c08a02e22a8c08a02900209c64a391928c48803c1924d886a3021a0f0649351921786485d19217082054208130820442080b082024192168648561921547e9291fa4847f1201fa094648541ec1707b04c1ec1107b03c1ec0b07b0241921486484e1e4170790541921346484c1d6170758541d61107582c1d60906484a1921187385c1ce150648451921107005c1c01507004c1c00b0700241921086483e1ba1506483d1920b86b85c1ae1506b84c1ae1106482d1920b0648261a0170680541a0130680441920946692919a0986482419207865024192074008231569686335015695855a4e15690855a3a1568d85fa4817e9105595e1785305e144156568559561565485594e16c5705b154156528559461565085593e1564e85593615857056154158530561441564c80081f0fe8f8541240fe8c8532300fe4e8521300fe4d83f92e0fe4b43f85e13c1304f0440fe1683f8561301304c0441300f04c0340fe1483f84e0fe1344892e126050489221220743f84c0fe1283f8460fe1143f8440fe1083f83e110130440440fe0e83f83610417041054104130410440fe0c83f8260fe0780081b0f89203e2440649781925a0ecd703b3500ec9703b250064958192520e48e0392340649381924a0d9160364500d893036240064918192420648f81923a0ce4f0192390648e03213c0648d82f95c0be5502f94c0be510192320ba4f0192310a85342a1450a84f42c1440a84d42a1250aa1102a0160648c02923006456825b5009654027240096480261200961401915608c4e02312008e480230380645382223006450820a300824b01913a07c4c01f1200644d81d2300764b01d1380640e81c1300640d81901e0668c01a1200661301901900205c180240048f8171240048c81602c00449814a300520b0011250041780105a048d70123500041580f04c03c1100f03c03c0d00f02c0041480104e0360b00104a0041180a85c02a1500a83c02a0d0010420040f80103a0224c00103601417005054014130050440140b00501c0040c80102e0040b40284c00a1100101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 1178 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 224 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_7 : treeBlockF 224 256 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_8 : treeBlockF 256 288 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_9 : treeBlockF 288 320 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_10 : treeBlockF 320 352 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_11 : treeBlockF 352 384 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_12 : treeBlockF 384 416 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_13 : treeBlockF 416 448 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_14 : treeBlockF 448 480 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_15 : treeBlockF 480 512 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_16 : treeBlockF 512 544 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_17 : treeBlockF 544 576 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_18 : treeBlockF 576 608 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_19 : treeBlockF 608 640 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_20 : treeBlockF 640 672 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_21 : treeBlockF 672 704 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_22 : treeBlockF 704 736 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_23 : treeBlockF 736 768 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_24 : treeBlockF 768 800 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_25 : treeBlockF 800 832 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_26 : treeBlockF 832 864 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_27 : treeBlockF 864 896 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_28 : treeBlockF 896 928 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_29 : treeBlockF 928 960 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_30 : treeBlockF 960 992 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_36 : treeBlockF 1152 1178 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nj_22_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_6 (fun _ h1 h2 => treeBlockF_at nb_22_7 h1 h2)
theorem nj_22_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_7 (fun _ h1 h2 => treeBlockF_at nb_22_8 h1 h2)
theorem nj_22_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_8 (fun _ h1 h2 => treeBlockF_at nb_22_9 h1 h2)
theorem nj_22_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_9 (fun _ h1 h2 => treeBlockF_at nb_22_10 h1 h2)
theorem nj_22_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_10 (fun _ h1 h2 => treeBlockF_at nb_22_11 h1 h2)
theorem nj_22_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_11 (fun _ h1 h2 => treeBlockF_at nb_22_12 h1 h2)
theorem nj_22_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_12 (fun _ h1 h2 => treeBlockF_at nb_22_13 h1 h2)
theorem nj_22_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_13 (fun _ h1 h2 => treeBlockF_at nb_22_14 h1 h2)
theorem nj_22_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_14 (fun _ h1 h2 => treeBlockF_at nb_22_15 h1 h2)
theorem nj_22_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_15 (fun _ h1 h2 => treeBlockF_at nb_22_16 h1 h2)
theorem nj_22_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_16 (fun _ h1 h2 => treeBlockF_at nb_22_17 h1 h2)
theorem nj_22_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_17 (fun _ h1 h2 => treeBlockF_at nb_22_18 h1 h2)
theorem nj_22_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_18 (fun _ h1 h2 => treeBlockF_at nb_22_19 h1 h2)
theorem nj_22_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_19 (fun _ h1 h2 => treeBlockF_at nb_22_20 h1 h2)
theorem nj_22_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_20 (fun _ h1 h2 => treeBlockF_at nb_22_21 h1 h2)
theorem nj_22_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_21 (fun _ h1 h2 => treeBlockF_at nb_22_22 h1 h2)
theorem nj_22_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_22 (fun _ h1 h2 => treeBlockF_at nb_22_23 h1 h2)
theorem nj_22_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_23 (fun _ h1 h2 => treeBlockF_at nb_22_24 h1 h2)
theorem nj_22_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_24 (fun _ h1 h2 => treeBlockF_at nb_22_25 h1 h2)
theorem nj_22_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_25 (fun _ h1 h2 => treeBlockF_at nb_22_26 h1 h2)
theorem nj_22_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_26 (fun _ h1 h2 => treeBlockF_at nb_22_27 h1 h2)
theorem nj_22_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_27 (fun _ h1 h2 => treeBlockF_at nb_22_28 h1 h2)
theorem nj_22_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_28 (fun _ h1 h2 => treeBlockF_at nb_22_29 h1 h2)
theorem nj_22_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_29 (fun _ h1 h2 => treeBlockF_at nb_22_30 h1 h2)
theorem nj_22_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_30 (fun _ h1 h2 => treeBlockF_at nb_22_31 h1 h2)
theorem nj_22_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_31 (fun _ h1 h2 => treeBlockF_at nb_22_32 h1 h2)
theorem nj_22_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_32 (fun _ h1 h2 => treeBlockF_at nb_22_33 h1 h2)
theorem nj_22_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_33 (fun _ h1 h2 => treeBlockF_at nb_22_34 h1 h2)
theorem nj_22_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_34 (fun _ h1 h2 => treeBlockF_at nb_22_35 h1 h2)
theorem nj_22_36 : ∀ i, 0 ≤ i → i < 1178 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_35 (fun _ h1 h2 => treeBlockF_at nb_22_36 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 1178 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := nj_22_36
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def g_23 : Nat := 0x111f151f113f5f7f
def ep_23 : Nat := 0x204a600000040000004e40000e000a002e0020000e040e000c0a0811101010113000201110151011005040
theorem epk_23 : ep_23 = edgePack fullMask g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 8, g_16), (m_17, s_17, 7, g_17), (m_15, s_15, 7, g_15), (m_13, s_13, 7, g_13), (m_12, s_12, 6, g_12), (m_14, s_14, 6, g_14), (m_20, s_20, 8, g_20), (m_18, s_18, 8, g_18), (m_3, s_3, 5, g_3), (m_5, s_5, 5, g_5), (m_21, s_21, 7, g_21), (m_19, s_19, 7, g_19), (m_22, s_22, 8, g_22), (m_4, s_4, 5, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_15
  · exact lb_13
  · exact lb_12
  · exact lb_14
  · exact lb_20
  · exact lb_18
  · exact lb_3
  · exact lb_5
  · exact lb_21
  · exact lb_19
  · exact lb_22
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8304416060a030481824041005e840f40079c0bcc05e502f1827703bb605da02e9877401acbad6500b18257432b805364c68e5344019e08c90c6401299107ba401780001 0x7d7c03d7005978019741f1680487c1d068160600086c03c6c07c6c00d601d56e1356d1c46e07c6d07c6c03c6907c651b46203c6103c6001b6d01b6901b6504b611a35d1935509a6d02a6909a6502a610096d0096900965009610186d01869018650186101859018510081e008121706c0084c008140a82c008240497c16174150540284c068441402c1301c0084c008140396c08964110540284c068441002c0381c0386c08858038503456f03d6b07d6703d633346f05c6b3146705c6303c5f05c5b3045703c5309b6f02b6b09b6702b6303b5f02b5b09b5702b5305b4f02b4b06b4702b4300a6f00a6b00a6700a6300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330196f0196b2d16a0196701966019630195f0195b01957019530194f0194e0194d019470194501943059420193f0193b0993a0193701936019330092f0092e0092b0092700923009222b06f0486e2606b2006a1e0671806612063048620385f0385e0f05b0885a0e0570885603853038520184701846018450283f0283e0683b0683a098370683602833028320082f0082e0082b0082a008270082600823008220181f0181e0581d0095c0c1500486c058680b064048600385c088540096c05d6e05d6d07c6d03c6907c6503c6103c5903c5104b6d01b6901b6501b6105b5905b5109a6d02a6909a6502a6109a5d09a550096e0096d0096c009690096509162009610b9600095d009550186d01869018650186101859018510583a018360a56f03d6b07d6703d6305c6f05c6b05c6705c6303c5f05c5b05c5703c5309b6f02b6b09b6702b6303b5f02b5b09b5702b5305b4f02b4b05b4702b4300a6f00a6b00a6700a6300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330196f0196b01967019630195f0195b01957019530194f0194d0194b0594a0194701946019450193f0193b01937019330092f0092b00927009230586f0486e0586b0586a058670806605863048620385f0385e0585b0585a058570885603853038520184f0184e0184d0283f0283e0583b0583a058370983602833028320082f0082e0082b0082a008270082600823008220181f0181e0581d0095c061500486c0986805064048600385c088540096c09d6e09d6d07c6d03c6907c6503c6109b6d05b6909b6505b6101a6d01a6901a6502a6102a5d02a5509a3e02a320096e0096d0096c009690096503162009610b9600186d01869018650186101859018510983a018360456f03d6b07d6703d6309c6f09c6b09c6709c6303c5f09c5b09c5703c5302b6f02b6b02b6702b6302b5f02b5b02b5702b5302b4f09b4e02b4b02b4702b4302b4200a6f00a6b00a6700a6300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330196f0196b01967019630195f0195b01957019530194f0194b0994a0194701946019430193f0193e0193d019370193501933029320092f0092b00927009230986f0486e0986b0986a098670206609863048620385f0385e0985b0885a098570885603853038520984f0584e0684b0684a098470684609843058420183701836018350082f0082e0082b0082a008270082600823008220181f0181e0281d8945f03c5b07c5703c538735f8235b773577435303b4f7234b7034703b436e25f02a5b6c25702a5303a4f02a4b6b24702a436223f02a3b06a3702a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230185f4405b018573e0530184f3804b01847038430183f0d03b01837070330182f0102b01827028230081f0081b00817008130003f 17 131071 7 127 11 2047 20 1048575
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8365830082027f067e816da2396938813782370133082e0a2e00290a240a2400240017991780148614011381138013010f870e820d820d010c810c0100180000 0x135bc1eb584d6707ac6131bc263584c67098c60f17c462d88c57078a612dbc15b584b67056c60ed7c15ad88b57056a704d3c15a586b4705686029bc053580a67014c60297c052d80a57014a60293c052580a4701486028fc051d80a3701466065bc0cb68196b092d40659c0cb301965032be0656c0cab819530329e0652c0ca3819430327e064ec0c9b819330125e024ac049380923030de061b80c368385f070bc1216c242d04857110ac0e14c1c290484f0b09c1212c2425048477e08c1210c24210283f0507c120ec241d048371306c0a0cc14190082f0105c020ac0415008270104c0208c04110181f0303c12074049e3d1300b09822121e0220584005078260d004a608d6e07ac4131b8463508c66098c4071780e2d01c56078a40ed681dab08b4e1169a1a934152486a45054820253804a68094c0129202515d0a10094115280221a80c330184d03092061140c2081839030620f5bc46b703d6b07ace0f58c1eb108c6f118d62319c463183c5f078b60f15c1e2988b6f056d622d9c15b183b5f056b60ed5c15a9bb34f056961ad1c15a180a6f014d60299c053180a5f014b60295c052980a4f014960291c052180a3f01476028dc05198196f032d6225a80cb381966032c60657c0caf0195d032ae065540ca9839520329e0652c0ca3819430327e064ec0c9b819330125e024ac049380923110de121b83c358786a110ce1e198443184862030ae061580c2a8884f0b09c2212c4425088477208c2210c2c210283f0507c220ec441d088371306c0a0cc14190082f0105c020ac0415008270104c0208c04110181f0303c0e074240a0a82c010481f171b8b401964090d8d81a1a83204860110b00e14015b406b64282d006590243e1a074030d84c1a00c3201860014f8c89c00cbe27170030f8061e00c3a04870090d86419035b602b60032d8405800c3601868030c80e1801c2e08854092dcb05b4f8b284962112b4225580ca3019450125c024880c33018650b09cbc13570228584213074260d80417008220903a160682c0b0481509028b05e02cb401964540f0121c1283217064010980205150be1d174520a8a00f0041a2702c090381f1b01e3006a4c05480021300412008140125c0248928331d065070bc1e1683c2b038524808c8c114141f0683a0d06c0a0c804172202d15058020a804130082501048020880c0f2101d 16 65535 7 127 11 2047 19 524287
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf715ec07d017981eb11ca1b900f181e301c4076c3e988d301a407440e801b0416002bc0d701ad034c1e940d2019d0f340cbf597802d044e189808026 0x7d7c07ae0065f238b80187c030f0061d014380283c13068120505c16008240d479745200ca20584cb80916c1102c200983805060bc56024a401944b00b01614120224d044010d802052c0ae23154ae0e9580f0041a5502c0b0381ad7015a804958032a8b85202c2e230489808002d80152606a4c038dc071a80e3304c62078bc23168462b03c52a46d544d9919a71334da049c1a934352602a490d48b3c908152082a400129a0252404a2809410309a061240c228184103072060c4040f008129a098021b0040a0595c982a92c1d01c3607864940584c0700436008140529826512403a0386c0f0c91c0b0140e0284c130700a0c026b783d6b0face0f58c2637e146bbe8ce1318c1e2f88c5b118ae0f14c25b782b6bbc6ce0ad8c1daf82b5b116ae0ad4ed1a782b4b0d68e0ad0c053780a6b014ce0298c052f80a5b014ae0294c052780a4b0148e0290c051f80a3b0146e028cc0cb78196e032da0659c0cb281963092c40657c0cad8895a032ae065580ca98194f03296b45280ca38194603286064fc0c9d8193703266024bc04970092b0124e0248c049101867030cc061941c2f8385e0f0b61e168442b87856070a60e14ac8278584ea80968012a9823ce0469208616108141f8283e8c076260ea281b89836050660a0c804178082e01056020a804138082601046020880c0f8181e0903a024f218980584c090910811024200283c13068025300e3704c6a038cc071881e2f08c5a118ac0f14825b704b62116b422d5825a704b4d0d49a0a924352282a41054720a8c404a70094d012980252404a2c0142012822a500049e80935090d4061980c26818490308a061040c1c81831 15 32767 7 127 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x99af266019940a6089982025e0593c7a18ed80ea9e5bc6c5a5a1205b79d5da0495c515203879cd1a0265c464e919200638217c245e8117a004f9e13a083f9e029ac050a01400000a 0x4c5f03c5b07c5703c5304b5f05b5b00b5704b5303b4f05b4b08b4703b4304a5f02a5b09a5702a5303a4f02a4b08a4702a4305a3f02a3b06a3702a330095f0595b00957009530394f0894b08947039430093f0493b00937009330292f0992b09927029230185f6005b01857048530184f0884b01847038430183f3203b01837058330182f0982b01827028230181f8001b018177f0130c8240096c0096000a7c7d2700197c211700187419064510447c02c0082400a7c7a27021178019740187c5516a019660195e039522714a019460193e029320186e0586a01866018620385e0885a08856038520184e0484a01846018420283e0983a09836028320082e0082a00826008220181e2101d05d6f05d6e05d6d08c6f07c6d03c6b03c6907c6707c6503c6303c6104c5f03c5b07c5703c5304b6f04b6e04b6d04b5f04b5e05b5b05b5904b5304b5205b5103b4f05b4b08b4a08b4708b4603b4309a6f06a6d02a6b02a6906a6706a6502a6302a6104a5f09a5d02a5b09a5709a5502a5303a4f02a4b08a4702a4305a3f02a3b06a3702a330096f0096e0096d0096c0096b0096900967009650096381162009617e1600095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230186f0186d7b06b20069018670186579063780610185f5f05b01857048530184f0884b01847038430183f3103b01837058330182f0982b01827028230081f0081b00817008130196e0496a01966049620195e0895a01956039520194e0594a01946059420193e0993a01936029320092e0092a00926009220186e0186a01866048620385e0885a08856038520184e0184a01846058420283e0983a09836028320082e0082a00826008220181e0481d04c5f03c5b04c5703c5304b5f04b5b04b5700b5303b4f05b4b05b4703b4304a5f02a5b04a5702a5303a4f02a4b08a4702a4305a3f02a3b05a3702a330095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092b00927009230485f0485b01857048530384f0884b08847038430583f0583b01837058330282f0982b09827028230081f0081b008170081304d6f03d6b04d6703d6304c6f04c6d04c6b04c6a04c6704c6605c6503c5f05c5b05c5703c5304b6f04b6e04b6d03b5f03b5e04b5b04b5a04b5708b5603b5303b5204b4f05b4e04b4d04a6f02a6b04a6702a6303a5f02a5b08a5702a5305a4f02a4b05a4702a4304a3f04a3d02a3b02a3904a3709a3502a3302a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230186f0486b01867048630185f0885b01857038530184f0584b01847058430183f0183d0483b0483a76039750380183704836018350183404833048310182f0982b01827028230081f0081b00817008130896a019660395a019560194e059420993a019360092e009220486e0886a08866048620185e0385a01856018520184e0184a01846038420283e0983a09836028320082e0082a00826008220181e0581d03d6f03d6b03d6703d6305c6f05c6b05c6a05c6708c6605c6303c5f03c5e03c5d03c5705c5503c5303c5205b6f04b6e05b6b05b6a05b6707b6605b6304b6203b5703b5605b5503b4f03b4e03b4d08a6f02a6b08a6702a6303a5f02a5b03a5702a5305a4f02a4b05a4702a4305a3f05a3d02a3b02a3905a3709a3502a3302a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230186f0886b01867088630185f0385b01857038530184f0584b01847058430183f0183d0583b73039018370183505833058310182f0982b01827028230081f0081b008170081308d6e03d620196e089620395a019561014a019460092e009220486e0886a08866048620185e0385a01856018520184e0384a01846018420283e0983a09836028320082e0082a00826008220181e0881d08d6f04d6e08d6b07d6a07d6707d6608d6304d6203c6f08c6e03c6b03c6703c6303c6203c5f05c5e03c5d08b6f05b6b08b6a08b6708b6605b6303b5f03b5e03b5d03b4f03b4e03b4b05b4903b4303b4203b4108a6f02a6b08a6702a6308a5f08a5e06a5d06a5c02a5b02a5906a5706a5502a5308a5202a5102a5003a4f03a4d02a4b03a4708a4502a4305a3f02a3b06a3702a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094d0094b0094700945009430093f0093b00937009330092f0092b00927009230186f0886b01867088630185f0185d0885b08859018570185508853710510184f0384b01847038430183f3003b01837058330182f0982b01827028230081f0081b00817008130196e049620895a019560994a019460293a019360092e009220186e0186a01866028620385e0885a08856038520584e0984a09846058420183e0283a01836018320082e0082a00826008220181e0481d02d6f02d6e02d6d04c6f03c6b04c6703c6304c5f04c5d03c5b03c5904c5708c5503c5303c5104b6f04b6d04b6b04b6709b6504b6304b5f04b5d04b5b05b5904b5706b5504b5304b5103b4f08b4b08b4703b4302a6b02a6a02a6902a6704a6602a6302a6102a5704a5602a5502a4f02a4b02a4702a4302a3f02a3b02a3702a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230186f0486b01867048630185f0185d0485b6f059018570185504853048510184f0884b01847038430183f0983b01837098330182f0282b01827028230081f0081b008170081309b4e02b424716a019660194e099420293a019360092e009220186e0286a01866018620385e0885a08856038520584e0984a09846058420183e0283a01836018320082e0082a00826008220181e0981d02d6f02d6e02d6d08c6f09c6e07c6d07c6c03c6b03c6907c6707c6503c6309c6203c6103c6004c5f03c5b07c5703c5309b6f06b6d09b6b05b6906b6706b6509b6305b6104b5f09b5d09b5b09b5709b5504b5303b4f08b4b08b4703b4302a6f04a6e02a6d02a5f04a5e02a5b02a5902a5302a5202a5102a4f02a4b02a4a02a4708a4602a4302a3f09a3e02a3b02a3702a3302a320096f0096d0096b00969009670096500963009610095f0095b00957009530094f0094b00947009430093f0093b00937009330092f0092d0092b0092700925009230186f0186d0986b098690186701865098636d0610185f5e05b01857048530184f0884b01847038430183f0983b01837098330182f0282b01827028230081f0081b008170081308d6f04d6e08d6b07d6a07d6707d6608d6304d6203c6f03c6b03c6703c6302c5f02c5e02c5d08b6f08b6b08b6708b6308b5f06b5d08b5b05b5906b5706b5508b5305b5103b4f03b4d03b4b03b4708b4503b4302a6f02a6b02a6a02a6708a6602a6302a5f03a5e02a5d02a4f03a4e02a4b02a4902a4302a4202a4102a3f02a3b02a3702a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230186f0886b01867088630185f0185d0885b088590185701855088530d8510184f0384b01847038430183f0983b01837098330182f0282b01827028230081f0081b00817008130095c6a15004b6c05b686936404b6003b5c08b5402a6809a6402a500096c05d6e05d6d07c6d03c6907c6503c6104b6d02b6902b6502b6105b5905b5102a6d02a6902a6502a6102a5d02a550096e0096d0096c009690096567162009610b9600186d5c069018656606107c6c03c605d16a019660194e059420293a019360092e009220486e5c06a64066048620385e0885a08856038520184e0184a01846028420183e0283a01836018320082e0082a00826008220181e0581d6856f03d6b07d6703d6305c6f05c6b05c6705c6303c5f05c5b05c5703c5305b6f04b6e05b6b05b6a05b676536605b6304b6203b5f03b5e05b5b05b5a05b5708b5603b5303b5202b4f02b4e02b4d02a6f02a6b02a6a02a6709a6602a6302a5f03a5e02a5b02a5702a5302a5202a4b02a4a02a4902a4705a4602a4302a4102a3705a3602a350096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230186f5a06b01867410630185f3b05b01857038530184f0584b01847058430183f0183d0583b63039018370183505833058310182f0282b098290182702823028210081f0081b008170081303c6c07c644a148019440585c520540184c13048018440184000a7c602700197c551700187c0187801874058700584c51044 18 262143 7 127 11 2047 20 1048575
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xff81ff80f09eef82e09eab6b9c1e66eb660166005620471e11eb041b04000008 0x95c03d6e04d6a03d6603d6203c5d03c5903c5503c5104b6e04b6204b5e04b5d03b4a03b4606a5d02a5906a5502a510095e0095d0095c00959009558e152009510a9500185d36059018558d05106a4c02a400196e049620395a019563714a019460092e009220186e0186a01866038620185e0385a01856018520584e3604a8b046058420283e0983a09836028320082e0082a00826008220181e0481d03d6f03d6e03d6d03c6b03c6a03c6903c6704c6603c6303c6103c5704c5603c5504b6f04b6b04b6704b6304b5f04b5d04b5b05b5904b578c35504b5304b5103b4f03b4d03b4b03b4708b4503b4304a6f02a6b04a6702a6304a5f04a5d02a5b02a5904a5709a5502a5302a5103a4f02a4b02a4903a4702a4302a416823f02a3b06a3702a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230186f0486b01867048630185f0185d0485b8a059018570185504853048510184f0384b088490184703843038410183f3403b018370a0330182f0402b01827028230081f0081b00817008130196e049620895a019561414a019460092e009220186e0186a01866048620385e0885a08856038520184e1304a01846018420283e0983a09836028320082e0082a00826008220181e0481d04d6f04d6e04d6d04c6f03c6b04c6703c6304c5f04c5d03c5b03c5904c5708c5503c5303c5104b6b04b6a05b6904b6704b6604b6304b6104b5704b568435503b4f05b4b08b4703b4304a6f04a6d02a6b04a6709a6502a6304a5f04a5d02a5b04a5a02a5902a5804a5704a5606a5506a5402a5302a5103a4f02a4b08a4702a4305a3f02a3b06a3702a330096f0096b00967009630095f0095d0095b00959009570095500953009510094f0094b00947009430093f0093b00937009330092f0092b00927009230186f0486b01867048630185f0185d0485b88059018570185504853048510184f0884b01847038430183f3303b01837058330182f0982b01827028230081f0081b00817008130096c00d6e00d6d07c6d03c6907c6503c6104b6e04b6d04b5e00b5904b5204b5105b4a08b4606a6d02a6906a6502a6104a5d09a550096e0096d0096c009690096586162009610a9600186d1306901865850614a16a019660194e059420993a019360092e009220186e1306a01866018620385e0885a08856038520184e0184a01846048420283e0983a09836028320082e0082a00826008220181e0581d04d6f03d6b07d6703d6304c6f04c6e05c6d05c6705c6504c6304c6203c5f05c5b05c5a05c5708c5603c5305b678436605b6503b5f03b5e05b5d03b5c05b5b05b5a05b5707b5605b5507b5403b5303b5204b4f04b4e04b4d04a6f02a6b09a6702a6303a5f02a5b08a5702a5305a4f02a4b05a4702a4305a3f05a3d02a3b02a3905a3709a3502a3302a310096f0096b00967009630095f0095b00957009530094f0094b00947009430093f0093d0093b00939009370093500933009310092f0092b00927009230186f6106b01867048630185f0885b01857038530184f0584b01847058430183f0183d0583b83039018370183505833058310182f0982b01827028230081f0081b008170081305d6e05d6d08c6d03c6907c6503c6104b6e04b6d04b5e05b5904b5205b5108b4a08b4609a6d02a6906a6502a6109a5d09a550096e0096d0096c0186d7d069018657a0610486c058640385c088540584c048440283c09834 16 65535 7 127 11 2047 20 1048575
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_4 (Nat.sub p 128)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x11a54a3428c53558b08d14164062fc4059016bf0a58a1430c1b668307202d6de0b13f81b7f026f0581f1383e02c780d6f49c1e031bc061016aeea0e5d41c00b537307202d2dc42880b476f0b20297db43080a570148ed4541a5b231d6f662c4cc1858db33206663072028fd1635b0270458ce8ad9d6ca42d8485b0888ad3d1427aa95c550e8aa0f154162284b4508e9eda93db327a4e4f4848a1193426251544a0e8940b11421a3874470588a0ed141b8085b4326084110fda7a01423f08c0214cf4981e0443969e74508e4230084b352d06a1a0d4320756f0e8de649c03a33874572e09a5c11438b5161780e0de4e5f09c2a1383c270581c1ac8433108462108a420b4840e8706a1f2d01c19c66b70cc6e198c432d7465aa87066170d8265d04c2a0982c130381c18c402a0802c0e0b61c15c041d861500b0c8115bc24b104066010660c54014320156f032c40419804158003f 8 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 fullMask g_23 ep_23 143 bds_23 (dagTraceF fullMask rootStock 9 f_23) (cur_23 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 143 (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 143 → (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 143 → (dagCheckNodeV4 fullMask g_23 ep_23 bds_23 143 (dagTraceF fullMask rootStock 9 f_23) cur_23) i = true := nj_23_4
theorem lb_23 : LowerBin fullMask rootStock g_23 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def wg : List Gate := [⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [15, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717600 * 2 ^ 32 + 4005601408)) (11 - 1) := by
  rw [show canon fullMask (4007717600 * 2 ^ 32 + 4005601408) = g_23 by decide]
  exact lb_23

end PEqualNP.Outside.L_meta_123296

theorem PEqualNP.Outside.L_meta_123296 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717600 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123296.table2_from_lowerBin (4007717600 * 2 ^ 32 + 4005601408) 11 PEqualNP.Outside.L_meta_123296.root_lb PEqualNP.Outside.L_meta_123296.wg 16 rfl PEqualNP.Outside.L_meta_123296.wfits PEqualNP.Outside.L_meta_123296.weval
