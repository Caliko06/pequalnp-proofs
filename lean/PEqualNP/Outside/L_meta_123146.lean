import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123146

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

def m_0 : Nat := 0xaa00aa00000000
def s_0 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_0 : Nat := 0x2002a00000000
def ep_0 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0xaa00aa00000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xcc00cc
def s_1 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_1 : Nat := 0x4004c
def ep_1 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_1 : ep_1 = edgePack 0xcc00cc g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcccc
def s_2 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_2 : Nat := 0x44c
def ep_2 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_2 : ep_2 = edgePack 0xcccc g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0f0
def s_3 : List Nat := [0x5050, 0x3030, 0xf0]
def g_3 : Nat := 0x1070
def ep_3 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_3 : ep_3 = edgePack 0xf0f0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xff000000000000
def s_4 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_4 : Nat := 0x17000000000000
def ep_4 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_4 : ep_4 = edgePack 0xff000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaa00aa00aa00aa
def s_5 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_5 : Nat := 0x2002a0022002a
def ep_5 : Nat := 0x20000000000028000000080000000000000000000200080000000800020020002200200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaa00aa00aa00aa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xcc00cc00cc00cc
def s_6 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_6 : Nat := 0x4000c0004004c
def ep_6 : Nat := 0x40000000080000004800000000000000000004000c0004000800000000000000000004000000040040
theorem epk_6 : ep_6 = edgePack 0xcc00cc00cc00cc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf000f000f000f0
def s_7 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_7 : Nat := 0x10003000300070
def ep_7 : Nat := 0x20004000000020000000400000000000000000000000000000000000100030003000200010000000000040
theorem epk_7 : ep_7 = edgePack 0xf000f000f000f0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cc_7_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_7_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_7_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_7 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_7_2 (Nat.sub p 64)) (cc_7_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_7_0 p) (Nat.blt p 32)
def f_7 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 64 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_0 : treeBlockF 0 32 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_1 : treeBlockF 32 64 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
theorem nj_7_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_7_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_7_1 h1 h2)
theorem nc_7 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := nj_7_1
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcccc0000cccc
def s_8 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_8 : Nat := 0x40c0000044c
def ep_8 : Nat := 0x40000000000000000000000008000000480000040c0000040800000000000000000000040000000440
theorem epk_8 : ep_8 = edgePack 0xcccc0000cccc g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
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
def g_9 : Nat := 0x103000001070
def ep_9 : Nat := 0x4000000000000000000000002000000060000000000000000000001030000010200000100000001040
theorem epk_9 : ep_9 = edgePack 0xf0f00000f0f0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff000000ff0000
def s_10 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_10 : Nat := 0x17000000370000
def ep_10 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_10 : ep_10 = edgePack 0xff000000ff0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaaaaaa00000000
def s_11 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_11 : Nat := 0x2002a00000000
def ep_11 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaaaaaa00000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccccccc
def s_12 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_12 : Nat := 0x404044c
def ep_12 : Nat := 0x480000000000000048000000000404040800000000000000000000000004040440
theorem epk_12 : ep_12 = edgePack 0xcccccccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f0
def s_13 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_13 : Nat := 0x10301070
def ep_13 : Nat := 0x400000000000200060000000000000000000000000103010200000000010001040
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff00ff
def s_14 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_14 : Nat := 0x37007f
def ep_14 : Nat := 0x480000000000000000000000000004000800000000003200200000000000040040
theorem epk_14 : ep_14 = edgePack 0xff00ff g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00000000
def s_15 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_15 : Nat := 0x17003f00000000
def ep_15 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_15 : ep_15 = edgePack 0xff00ff00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffff
def s_16 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_16 : Nat := 0x157f
def ep_16 : Nat := 0x6a000000000000040800000000000010200000000000001540
theorem epk_16 : ep_16 = edgePack 0xffff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff000000000000
def s_17 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_17 : Nat := 0x1517000000000000
def ep_17 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_17 : ep_17 = edgePack 0xffff000000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaaaaaaaaaa
def s_18 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_18 : Nat := 0x2002a0022002a
def ep_18 : Nat := 0x20000000000028000000080002002a0022002a000200080000000800020020002200200000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaaaaaaaaaa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 5 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccccccccccc
def s_19 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_19 : Nat := 0x404040c0404044c
def ep_19 : Nat := 0x40000000080000004800000008000000480404040c0404040800000000000000000404040004040440
theorem epk_19 : ep_19 = edgePack 0xcccccccccccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 5 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0f0f0f0f0
def s_20 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_20 : Nat := 0x1010103010301070
def ep_20 : Nat := 0x20004000000020000000400000002000200060000000000000000010101030103010201010100010001040
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0f0f0f0f0 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_13
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac02b00ac02986a40a19e840a1008401fc57f01fc07a15e807a0179c5c097005c016825a016415901640590150553053c44d08b6001b0001 0x2c5000a4c1d2400194c1c1400a0400192400814204591f45100a3e00a320295d1a15a02956029550294e0e1420093e009320192a019260285e0285d1e04e1004a1b046050420083e0083a00836008320382e0182a01826038220281e1a01d01824060141724800a441614801944060481403c008341302c018240a01c00a3e00a321815a029560294e0294d02945021420093e009320192a019261505e1205a110561005202846028450083e0083a00836008320382e0182a01826038220281e0201d018240a0140c02c018240a0500803c008340702c018240601c018240092e009220082e00822038240081400a3e00a320295e0e1520294d0214a02946029450093e009320292e039220d05e0b05a09056050520284e0284d0083e0083a00836008320382e0402d0302c0182a018260382501824038220281e0201d9c34f9334b763475334300a4f00a4b00a4700a4300a3f00a3b00a3700a330194f4a14b01947421430193f3813b019372a1330092f0092e0092b0092700923009220284f2104b02847190430283f0f03b02837010330082f0082e0082b0082700823008220281f0181b01817038130001f 14 16383 6 63 11 2047 20 1048575
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82160808201f457d01f4061717c25f017c05d097405c057005c01700571554254054043080b822c08ac12a04a412900a4023180620100001 0x1009200522301487e0900a111e89e0093466258f0060140a4125a034ac069380d2681a455a484028f805193e15e762b4e8559c8a9019460328a024f8049d0093601264064b968968083e010640a0b40c128281d070320a0541c08b312405028d4060140a3315062278024d180962f01805028024901c0a028140125c02488041700822034bcdc9480d26ad24a0348c06914051f00a326c2bcd056990ab2e1520329c06534049f0093a0126c024c80c972d12d0107c020c80c14838210503ab00681c0cab0180702c0a054140a0381105088900b014a22302c0c0700b1600c122434946682024b804910082e01044a5165422880a3e014640a57814ae82955342a46052814a30093e012640a4b81c9102856050aa9c13890252604616084020f8041d00836010640e0b92816a202c03054060981c1281824070440a078d00e82844 14 16383 6 63 11 2047 19 524287
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9702485920248092023458d022448902240841562c56095025305481510544051012c62988a402804a002800a00221880202780020000000 0xc08f2f09400924b40500e092e11c00a34b6271684d0141a0092e01244020b804110623cac25002492a81403824d88bba916b9a2b6e455da6bdb0d7759a76a34d014b202944052480a410147ba48e8051ce32380146c028d4051a00a31a22b3205440c9ee113ac02737c4e2e89b0193503268b84c4049700922500b27c144141ed903ab00735c0e2a01b0283505068140c404170082203289340600d224c0186027007160140a4d34998682024b804910082e01045491668a2881a5e034ba0695619294124a0348c028f8051901956032ab40539d8a54f14668284024f8049d0093601264064ba18968083e01064060a41c108281d9c0340e066580c038160502a0a0501c0881944038a0029323120331400509914100049202824928b3211440d2ec325a034ac069540d27372420147c028c80caf0195d8e29ce452a20a32e1420127c024e8049b009320325d0c4b4041f008320505a06094140e838190502a0e045809202814 14 16383 6 63 11 2047 19 524287
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x982cc026013008c346023010063921c00e006823401a00d006802c21600a825402808f147803811c00e006822441200414200004 0xa45c0095c801500385c7f0507845c00a5c7d2507c15c7b1500285c783496f3410092e009220082e008229145e6b45d9235e6d35d9234e91349733426e34100a5e00a5d00a5c00a5900a559025200a51882508615e0195d0195c3b159019558415283151811500092e009227e05e0285d0285c12059028557a05279051770500082e008227535c742507235c71250701506f05000b5400b4400a34621385e1345c0385603465020651206812e671226602e640226223800a34019345b038550340092e009220082e00822 13 8191 6 63 11 2047 20 1048575
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00dc2a9aa61a41a409869808c68c08c051e4c24443673603603603413403403212282201851800c60c00c0006000000 0x9e02c018249645e6c45d9b35a9a359923566c351923469834500a4d00a4900a4500a4100a3900a310194d9f14901945391410092e009220284d9d04902845100410082e00822753447235400a5c992500195c331500285c0a0509723800a34301380193406038028349b45e9a45d914556a45298356913559634e6a34d00a5900a5100a3d00a3900a3500a3152159491510193d9513901935341310092e0092229059200510283d94039028350b0310082e0082200b5c8f25000b5c8e25082150780508e45c8f35c00a5c8715c851508005c7d0508a0208a1208f34e8e34974342713418d12e8c1228b02e890223345c0095c871500385c7c0508245c00a5c852500195c7f05c7b05082349703410092e009220082e00822 12 4095 5 31 11 2047 20 1048575
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xa0600b4 4 15 2 3 5 31 14 16383
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_5 (Nat.sub p 160)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x500189d2933c0b2742480b4f948bd2917665284a3569747128d3a509cca03901696eed39dda4bba528969d12d262497449228905d1448224113ba50872a0ee57a15283b952772a304d25dca83f9507f0a0ee179ed283d95c7b2a0ee149dc28bc349770a002d1dd1ae3a250548acded71bd28379506f0a0a915551af2a35d5469ca8d35511d3212e64244c80b994903202254470c48e1509d2a13954270bc4a1509b2d2385a270b44d1501d2a03954070aa4a154142a03601686971652e28a594e4b28c9606931a4a63414b0300252d0e2ca1c514329c8a9011420219464325a0250ce52d1fa483f09072578f09e1e018392b472558e4a90093b2b4a456578d40c1595a332a056558bc9e1792c2f03056548ac969581a2b030024cc8a2c914512209c44118881691b4923682440b004258d4591a8a23413871200e1401a08c3407404218815a164902c520402f0983c1305820168402b080520107604548082f0602c020b414140082b0303c060580c07008290102d020580407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 161 bds_20 (dagTraceF m_20 s_20 7 f_20) (cur_20 0) s_20 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 128 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_4 : treeBlockF 128 160 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_5 : treeBlockF 160 161 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nj_20_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_3 (fun _ h1 h2 => treeBlockF_at nb_20_4 h1 h2)
theorem nj_20_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_4 (fun _ h1 h2 => treeBlockF_at nb_20_5 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 161 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := nj_20_5
theorem lb_20 : LowerBin m_20 s_20 g_20 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff
def s_21 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_21 : Nat := 0x17003f0037007f
def ep_21 : Nat := 0x200040000000280000004800000000000000000006000c0004000800120030003200200014000000040040
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_6, s_6, 5, g_6), (m_5, s_5, 5, g_5), (m_15, s_15, 5, g_15), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_6
  · exact lb_5
  · exact lb_15
  · exact lb_10
  · exact lb_14
  · exact lb_1
  · exact lb_0
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01ea27a01dc3548d50054014044d0cae201a8001 0x1c5e1c5d2b5e1b5d2b4e1b491b421b410a5d0a590a550a510a4d0a450a3d0a35a15d495931554951294d7145685e585d585c38595855785238513850284d5845082a08261c50495038504c5e2c5d835d1b5933551b512b4d73450a5d0a590a550a510a4d0a45295e295d294e4949294229412940493a2136092a0926585d38595855385138492841082a082638193811425c0a50585c38501b502b4038302c5e545a34562c524b4e1b4d0a4d0a490a450a410a3d0a35495a2156194e194d193e493919321931092a0926684e584d584c38495845884238413840082a0826481d58152b4f1b4b93471b430a4f0a4b0a470a430a3f0a3b0a370a33294f494b61472943193f493b11371933092f092b09270923284f384b58472843183f383b58371833082f082b082a082708260823481f381b58173813001f 14 16383 6 63 11 2047 16 65535
def f_21 : Nat → Nat × Nat := unpackForestF 0x145745a3bb5d768a251ca2d225c28ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 11 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21 : treeBlockF 0 11 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 11 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 11 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := fun _ h1 h2 => treeBlockF_at nb_21 h1 h2
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000ffff
def s_22 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_22 : Nat := 0x153f0000157f
def ep_22 : Nat := 0x4000000000000000000000002a0000006a0000040c0000040800001030000010200000150000001540
theorem epk_22 : ep_22 = edgePack 0xffff0000ffff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff0000ffff0000
def s_23 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_23 : Nat := 0x1517000015370000
def ep_23 : Nat := 0x20000000000000000000000002000000220000040600000404000010120000103200001514000015040000
theorem epk_23 : ep_23 = edgePack 0xffff0000ffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_23 : ∀ b ∈ bds_23, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffffffff
def s_24 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_24 : Nat := 0x1537157f
def ep_24 : Nat := 0x48000000000022006a000000000404040800000000103210200000000015041540
theorem epk_24 : ep_24 = edgePack 0xffffffff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_13
  · exact lb_14
  · exact lb_16
theorem sub_24 : ∀ b ∈ bds_24, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x3701 0x1d3ce967473a1b93dc96e4772198fcc7663a31b98d8c6754faa5d51ea8653f29d94dca66d2f695b49da47c4fe25f11f88643f21d90e886e436219b0bd856c27611d07e83d41ba0bd04e82401f 7 127 6 63 10 1023 13 8191
def f_24 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 1 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 1 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffffffff00000000
def s_25 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_25 : Nat := 0x1517153f00000000
def ep_25 : Nat := 0x28000000000002002a000000000406040c0000000010121030000000001514150000000000
theorem epk_25 : ep_25 = edgePack 0xffffffff00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_25 : ∀ b ∈ bds_25, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x6666666666666666
def s_26 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_26 : Nat := 0x406042604260466
def ep_26 : Nat := 0x20004000000020000000400002002200220062040604040404040000000000000000000000000000000000
theorem epk_26 : ep_26 = edgePack 0x6666666666666666 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06b0b581ac0d606a0728b940ca0630b1818c0c606302f89742ba05d02e03700b805b06b0b580a815402a01500a4131840e0001 0xf82c01e0380340800709800a12c01b0600240b00640a00b82c0160380284f004c9800903c01106001a1100281a00681400a02801e4900382e00605400b098012110010920018240042480060501912f030a5205f4940bc9181751f02da320592bc0ac548150a502994605227c0a04c80189680112a04e24c0984940fc9201f05e03c0b40681580bc2901604e0270940401180742100c03e0150740200d80201900382e00605a00a0780080eda534fb16697608d1eb75a1d54a4fa924974e091e94921d1aa3fa0747739e8de63d19cc214f97529729e51e470a1c8093f8de2771224ea1989bbf69367c5266f324bdd189738a12b6e324ed3a48d8509130184f5ee096b6411d5a421aa283f51e07694a0e91cc1b9cc8363630666660bcabc1713a02b23904e3d808c3dc1106901f0a90360cc05c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0d9d8d1d0d0d0d0c29d989898987c78785c51505049333030303030290500 0xf4926e0537281b040ed2e7494392a1c050d40a661332089882cc00e5c4e262696838901a5211290295924a82e5015220513144949c4811230710814 8 255 3 7 10 1023 17 131071
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa06719c24390222882207cdf070db1685a05cd705856054550541324852048102400f1384e03800e 0x22944864b2e124380f0982496532d044b0512b92470052a9244611168148a512192ca2490d83c22052782c9a0b251346c05110348ed02313088530d02c9653a4942904ea2936864ba11227a129a846560e90836320b878228207a001d 10 1023 4 15 10 1023 18 262143
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f80f80f80ec3e81e80e02e00e00e00d43d01d00d00d00c43c40c40c40b83b41ac2a422212001821801800c30c0003 0x4094080270fe101f4983e1287b0501e041e0161e810764a0ea541d0281581071280e04e1bc20369306c250d60a03c080182c04038060b0100e5425ea74b54495a7d294e24e9b4952c91a4d214823e8f475188da25194395a832ad04529f8a33d13e79264ce4b81496bb85a730ace4129b8233503e69064d00b81c16b401e670329c04930089f8104b298ca1118d223112439048c0490942217024 12 4095 6 63 10 1023 19 524287
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e25505803e5f0f166b2190ac50a81166c341a0b4582c0d4602210080400b008000000 0x9e1349d034802449512070044480209401047010460109a458994509824c97240450109512c811249401871014440109225c91254430108b12c7c1248a0186c0148e13c8d03c7d23c8b1206d03c420208a0108812c3d0108625085150840502b010 9 511 3 7 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90048022871018804402086f447a03d01e80e446e13701b80cc46212d11680b015608b805022801400a005002800c20600282005 0xbe0797a0d0e00e5215cba0997211214124a9389e2683c0e0901a4a948b526848112d01c408242d039624f22c905803012058f8090440e4713c8b260240f058180201004249a297b392966a4acc48d968fb29196495ac62ad8a52b10a36193ec2265824bb0096b3925022457e17af02d5d856b80a56e13ad82559846b20855e0fab81d56836ac065560999c12d501e0203a96042992e52a50a42b94617128085094ca02890a49124103a814 13 8191 6 63 10 1023 19 524287
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec4ec0e81e80e80dc3dc0dc0d42d40cc2cc04e04814804803c33c03422c22c02812802801c31421401400c2081041001 0x284f05c984683c8a061461136c226d024780293a1335c1a6a83c8d049ec96bcd2b7924af148de08fbbd197715eeb2b5d455b9ca97314ee5295c651b88a17013edf275bc4db74995512e0625bb817b64296c04ad608da80fb4c196082ac0052d00981810b4016ab02b48113412267924880493c132d41a5883c8e048600532128639505a0b968510780a5813c160289e051341218048 12 4095 6 63 10 1023 19 524287
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05702b03580ac0550678c82f3e09f00f807033411a00d006022e09700b8050326093009804031820c006002040c10600108002 0x7e8147d0147f9247f05c7e0547d84c7c8440d83cf5b4ff234bf0b47edb43eaa4fe5a4ee4a4be2a47e2243dea42dca3fdc23bd9237d6a33d614fd494bd1947cf143cd93fcd13bca93ac9137bf936bd933bd12fba92eb912bb8127b7923b1922b084faf84bac047a7843a483fa383b9e03a9c8378d036898338802f8402e8182d8101f8081b800177c013189247aa503295c7a050722440f92470a3c0b924189487693c761341c92c5185c7494c741443a8140f938131344a0384e83413144721384a0486b8341712c38814709300a12c6a83c450200992c36014 13 8191 6 63 10 1023 20 1048575
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb43682d05626a2d01a0340680d01a0286500a012124048090120240480900a4140280500a008610018420802 0x8f8288e9308e0249b24a9aa469a23e8a23d9914e98942879399813197929961219582d9482a9382693025900248f01e8d8128c85c8c0548b83c8b02c8a8248a01c8913c889308793a871364512e8692d8603a858368502e8482283a4e832428293a8213609026450255803c7f8107e8447d034 11 2047 5 31 10 1023 20 1048575
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x802005a960545324c1304490140100388d1304b12c0b024881200711c06118060180601806001800 0xa324ea2a42a213aa1136a092ea01229f8369a0359f02e9e82d9d9309d1349a0389c1289b8249993c9994492814920248e8208f81c97144968149502495024940309283e920329182e8f8299102290821 10 1023 4 15 10 1023 20 1048575
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8e8e8e8e8e1b6a2a0a099989898916660525050492c281a181818180a080801 0xad134af25caea50ae240ad95cac950ab840aa834a8814aa844a8844ab954ab04caa044a983ca902ca8024a713095024a5930a6944a6138a51349f8349a144a403ca19309502495024 8 255 3 7 10 1023 20 1048575
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0ac2839c6709c252941ba6c1b0649905c96158151541505412348120409004004c1001304001 0xbf12cbe818be014b2130b392c8f834bca4ebc242bb93abb136ba12eb212da083a8f0368502e8902dba12cb9814b293cb883cb223cb7238b524cb39248e824b39308e024b6a4eb6242b5a3eb4a32b413ab3136b292eb212da003a8d8368482e8882db1250af24c83240b003c 10 1023 4 15 10 1023 20 1048575
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8248208207a478178078074274060a6006005845615034c24c04a14a04624034004003c2382342321301300300246012 0xd114cd0944d0018cf814cb93495844ce838ce034c7244b393095024cca4ecc242cb936c7135cb12eb4122a203a948368602e8282dca24cc9a40c713893034c4030c3940c1130c8824c593cc0920c6234c4a3cc6128c6a38c594492814c4924c4024c3a4892024b393c918249102490834c123ac0a36a702da182a940269d825c824ac7a46c723ebf23dc514ec3142c293ebb939c2132c1931c0130a682da102a938269d025900248581e8201d 12 4095 5 31 10 1023 20 1048575
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb461c84210841d46158060180601804d521445103c8781c0701c0521405014050104040000000000 0x37e691c1349e01a0d7893b7c49b9813ac309b588136b808b4503a9881b4180b6ba04bbc138dd89a5ac483740697712cb40904bc1121e05914020dba2c6d91436a299b4140d98265a84825c069671209681a6c4973604a969130d78946b84925808914028980126ac4f354269a5034d412e69c9434c0b9a4050 10 1023 4 15 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0700c02b5a4a90a4290a4218841e3709c0701b16c1b06c0de340c1300c03008414c410c40300000 0xef920e0250f0138ef134ee838ee034dfa40b7120ed348ecb44df250ec148eb944bc92cb6920eb044e1b4cc592499824dfb4ce8138e8238e534edf34dea24de9a45e923ae8a36e793ae7136cc92ac5126e6836e6035a302a99026e523caf25ce415ce3950e305cdf35cbc13cb6130c4934c4034e1a34c3944e1034 10 1023 4 15 10 1023 20 1048575
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f027812c49604b025812c09604616283101860c109f06f807c03b0c9d048122091008804012000e082921400a00014000000 0x3fc4d024088fe8407f01c3f4171f90a8fc02c7dc123ec0710d060018340580c022080510200b82c1f012114071ef258f712400c0a46ed7a366a51aa4a8cd234648fa314651815e8b8ad45455a252a51094e880a543e51a1c2848813e7cc9ea064f1ed2750c1368589a9a64b8c2254349261409142817a130b50505681429400139ff094fd8467d4213e80f9f307af902e2b0153e209808044f801e7b40eba8971380689b834708a03220d1c14a0f52387a51a320511e8270f39344d8223cc0e1e5068f1a5c789283a69318f2689a834 13 8191 6 63 10 1023 21 2097151
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0bdb8b8b8a3a09290898888888881808080724d484848482c282828280500 0x45c9e43c4b21d2488a0187f40a4364f21a2610c83c4349e42e0f215091081348341a418052124a10895c83ca841c1420b0810484c8202240e0b2060490214480c9c4044d20107012034 8 255 3 7 10 1023 21 2097151
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c58c08c086384147f4604414023e13e03643413213013002a32a02a02a02242202012001e11071000e10e0083004000 0x21e9224248120a389001647e080032791e83c8f0180060f26e6bd36b5a9a1ab4ced4a6369d3134a971a34b2d0a3a47cf823d95ca54aa51a5427d2993d9409e1be4e48c26b2793293898c964c24925d2392290c2547c11a3b07cfa03d4201e4760ba3a0530c02285810c7051106279090344149e468901042590203c7f81a2244f111278832405809e45e4d21502916a5c575284585722b2a1068448302245253228288a993c89c9644c4920b0a90701452c984484e223269110345209e3f8112010288a010 12 4095 5 31 10 1023 21 2097151
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a09565094214841e3781b36499064190460f23c0f03c0781c052140320c0300c0030000000000 0x9851626045097c5325e1409741325b128968490940289080925813c9344c10c03c9489225624042c0b01313c8f40f25213a9444d88b12e05048a4603a9000da3d02e86c0888e13c8f00f24d13a9304d81412e22c48a4503a8fc0da3c02e86808a4a13c4280f24813c4240f24613c9144c24403c 10 1023 4 15 11 2047 22 4194303
def cc_26_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0450a2811408a04502280f48780b2288c244022011008804401828c006003001800c0040820010008004001430028000000000 0x2e0b1ee0393e13a9ec9b0284b88b2453d03a9e41b4f00b9ee0448693c579273949097e274cb936594972e8489140749f8360481721a0b6ae6bd56b52aad2555091aa747d53232a94a554851aa327d5113d8e89abda4caa10bd4f05aa742b53014a9509d4804aa382351610a8a06d1d035a24175100b67f0585702a9f8134fa096770480a8229d80f3da0767503939b489c9a24e252270289378449b12e4d65726a2a13485c9989c4ca4d2640692912c934904821110f0584a020 13 8191 6 63 10 1023 21 2097151
def cc_26_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0e719c2709c27089620881e4781e0781e065590515405011338ce0308c0300c02c4b02c0a12800a 0x5400b29f0490701c9b12e5381329b0894d02ca641242a072972714b1347d81c0480d2940b949854a4816522091fd039429489eca22281202408947838a3416518092010384713c04c980240f07c048f781ca08125040928749d43242a149d5084d81425c45922a0c1d5020da8005cf7822 10 1023 4 15 10 1023 21 2097151
def cc_26_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc15e02f01780ba0dd02995481a404e12701341980cc025827ad3619908c805832a095008883c21a108142860830010000000000 0x474965760d2bb0516024eafd2157c4eabd26cba12e44496d780eaba06c8502eae416d68062b72b95b1541b49e5660a2b42995992c3541e664d3f2b69795347c95a1e4093f1f4978e247c6d21e308ff1747789237c3519e0e53f002977f947bf4a1df44fef82777a13abcc9bdde4dae92668812f9d4972064b6e809f7384bb8823dba10eda07f6c83bb541d5a80decd06d65033b2417d880bac305761027b0411d7008ab503f5901bac40bd6004e6c0894382c5780e50c0b1ca0394282cab0122fc0716703955240aa4264f611197039240245940e4940917403947944a0c964f449114030fb01488826502072790290c824a000e4f0052170688681c 13 8191 6 63 10 1023 21 2097151
def cc_26_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4294a429098e5194250941d8705c0701c06c5b06c11a4411038cd1340d0340d0160320480100000 0x17084cb80225be0b2de0496e138b6c9a2160d2d12896c13ab5c9b2fc4b90525a85836b441adac0babc0456883859c965a692ad248d68a3e4311ed8c4e6d02636782ab381332e0790403b6602cb2c12218072b90616413ab1c9b2ca4b91225b6303ab141b2120bab905ab88244240e2e64f10a0795c93c 10 1023 4 15 10 1023 21 2097151
def cc_26_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x982429024084e107c9f07c1f05694150140500aa280a0280a0280461004010040100400100000000 0x1064797f13c4389a5f80e2fb06979244be49e5eed2af668c87136bc89aa604baf525b6c03ab3c1b5900babe04579138bc91f21e8f5142729f131bc494de0486d705567026b1c0f57a04aee2b976954bb09e21e4b2eb03175014b992e5ca942e42b971950 10 1023 4 15 10 1023 21 2097151
def cc_26_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0502571a8c46206dd6c361b0d85aac160b0581fcf0783c1e0e246190c05228108800800 0x7585731e05cc74141ca23cafc0c1b3134c680e319034bc49111412843c482c601caf004316458c55141ba14cc5013313040bc09131115cc405510f12c4f84930f018c3805309130c30d230b344c185610712cc2812308044c144b303018c149330314cc189730413cc0806301014 9 511 3 7 11 2047 22 4194303
def cc_26_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x960c7123811c0842c202100f847c03e01d865662a01500a805402a01500a803481610b005802c016007103801c00e0070000e000 0xc2410682133400899f81ccf80a5d88e10f2712e934cf01c6760d2f94813214c43ca46704d2440499b01ccd40a6bc97b5b4b5ad256d65296ac93b55495aa246d3d214ec8f9f347ba714ad34a36984fb4b2644812dd2894e92494dd243a405ed1c2d68415b3d0a59d04ece42566e11b340855183aa881cc760d910064f983140c1847609a8a04a6a01e30c0d0d40585202598a38cc11a5ee5232f27197134b4c2265a0e32c0697b138b481a6524e32826993838c981a648d2323688e3144578966441232108960020 13 8191 6 63 10 1023 21 2097151
def cc_26_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bc4220fb78ba5d0e86632166b0582c1608d409e4e2692d1448440190c06029028000000 0x1b1348d85a26c05235f289a30549bc2220e08212479ae928d70924d217106061ac138d5c9a1280e2640692e84c250246700d3534b9a9254d44946a04924204882830410102240c111060358241b00a11a0f2fe49134944c14a068810344299822509bcae68c533450b9a1850 9 511 3 7 10 1023 21 2097151
def cc_26_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9018658608607e47e07a27a07a07a06a86a06626606606605685415405404e34e04e04e04e04e03e801f000000000000 0x1844dc4966ec481170600902c450106f84f37b2600903c7f4181020936c0384a93a0989b6ee4bb76245b603add41b66c0ba1e0440f82cdac0e12a4e82626db892edc0916d60eb6f06d9a82e874116ca5136c059b582400c0a6d24eb6826db392ed98910480db6506a9f02e4501172e92b9548dc9a3ee45196fc5376a295c7946e34a2e684fa1c265c605ee182d70a15b800a5bf84edf826efa0fa8b075bd0367d4196f20bb7805bba02c2c8156e609b7204bb7024074116da07b6a03bb201c 12 4095 5 31 10 1023 21 2097151
def cc_26_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc405c1ae017009491bbcd806423201708b80503280110c8803831c00c086003001800c006003000e287003801c00e00700188003 0x7440f9d08327400795d81973e049cf011778929dda467748f9b323d76c539d91427624f95f1397604c9d79317584c1d502d74e0a9d2826746095ce824738079cd81d8e2d3e3834b8d4d1e31b438c493e2e24b8a692a2924789891a23a4388c8fe21a3e6c88f61d14f87052e1894785850e1493f8504ed7a1398464de111338344c60b12f8284ae0612780c48e0184f80412dfe8477ee10dfb03f7ea0edf80377d80cdf502f7d20adf102a7c209dea8267a408de881f794079e281b78405ddf013734049cc0246d2071cb04c6d0071b882c728091b381c6ec0b1c90246cc071c804c6ea071b781471c131b281c7160f1c50347120b1c402470e071c204c7060b1c10247020701713813c4d012034 13 8191 6 63 10 1023 22 4194303
def cc_26_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x823e5c6d26832590ba51a814092411c8d261301806c30110804012080241001000000000 0xf05207364b3c0079df834ed018766503ae261de824edc9e75a483b8469daa3cee0947728e3b7289d1014ed492768093b3491d08244749e7400939f049cf034eb91d75a8dbab05bd482ae9813748097ab261d4024ea498750093a6041d2120 9 511 3 7 10 1023 21 2097151
def cc_26_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0ac292a42729c27090d8c60180589515415054141501402a891240901c8340c03000c0000000 0x7b44c3a8049ed1304a8127aed23a846095130f7ca57bc51bdd27de993df70976d04b7cc073ed831b3c14fb2087d803beb015f50267a60739b0408e92cf412579e91bce47db3a3db209cf9a4c7cc055e5826f180f7360751d0388e930ea012792903c8099e3844f180e788923c3481ce02c 10 1023 4 15 10 1023 21 2097151
def cc_26_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x942148421080600801c4701b16c1a1681914d9304c11240500388d1340d0340c1300c00a81104001 0x40135c8006a0ffc571ff0a83fb1307f8098fe8111fc81e3f80341ae068fbc101f70183f44587e68a01c0931f90a63f11407da060fbcd01f70983ed1447d6498f90091ee89a3a90207d0494f9c919f311f36923d5b0272f944c5f20133dd0257c603ce9c049ee8143e0014 10 1023 4 15 11 2047 23 8388607
def cc_26_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc188b106017e2f81f03e06c8d0552a814c298111220440788740e01c0380700e008a1002000200000000000 0x107c8d20f01c41c348842695080d1a0e92741b24282a4750408d88a09d13f13621e25cbd44b5f281d3d903679a05cf240a5d78113c1021758041064931ec01a41802882e048ea40820a92010f148228280f30071d38083d7034822281044d020701840e13075004904d1620922810f34c27e6810404c20782640d0407ac04902c572050aa40914c81003101c05202924404244 11 2047 5 31 11 2047 23 8388607
def cc_26_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42c1ac6b08a620846108421084210805b5685735c17049511440d42c8b02c0b02c0560c81200400 0x41f12083c261108d22209a243f25487c4910f49120e89843c048876088ed80421c9ac43302486e6b90d8d421a92243405c8640a0ed40420e1204301347660410bcd620d92042e13c85a268ec80814101213024c8560510a8091d88082f524067026909d1621322810f34c482499094132120202f5248760041070901d70103ad020 10 1023 4 15 11 2047 23 8388607
def cc_26_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3b0ce330cc330cc312c4310c062e7cdf0785e0781e04b12048120480e4308c030066108400c403 0x2283548c2932301288be491f40387be0d22f0288ba092289448aa0522a8148b691a282458b48fa2ca3d872526179415ee4e6109318b04aa2b9268ac0aa2a0267a0079de0128a0921f38287bc092289248a0d3a2534d88a92627a4189c8e626a3187e4f61a9355ec4a61012179e079dd8128969322523c8920a2240247cc4e1ee13479c4b9dd12288a12a220460480f84a03d880d11dc8107700421834c8808e1db810 10 1023 4 15 10 1023 22 4194303
def cc_26_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004f0640f2009004802209100880410e0026283001704a0650028013049804811830c006002821400a004820c60408200100002 0x8fc681210d42419a046f25c9042b92005423f82e47d0508f607913c0d23d00e4790140064991dc0a23b01200304c9488bd28d16a4f22b49a4529306b5258d5a3a1a736d34d92649ad549252e122c9224192229a3945244b0a2c9014191e2752384da4689748912290c0bd21416a3e02b4780528ea09cdfc1363a81f44603a8e807310c0e1c781938d03166e05ca900a91f01321f0221ac03c3100683700b0530128e4489138d522291c44a2308d26811a0d02339a046f25c8dc2b91b45423602e46b0508d22811a01023280846745489a6a91288f22791a4660288c804916c912289223e0024 13 8191 6 63 11 2047 23 8388607
def cc_26_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e462311176ba1c2e069341a0ad46204e46930964b0582c0f0703811864300a040200200 0x25125c9429425015c93e5424e12092ed124e9389364d2418549080d24c83892ed422285892a4e24a134918480450384c80d2459305f20f1210241140804e8340de090388147cc0e1ee02879c0e24624c916902451347740e24434890e9223924488a0e2409408fc10240b40 9 511 3 7 10 1023 22 4194303
def cc_26_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x960cb025812c09604b0258104a82041020810407633b01d80e036c13601a82d01660b301980c815c201b40800010000000000000 0x27a0c25ea3a9788d88793a21c4d88a12e27a4b65d83a9740da5c82e97008a5b05c96a151478449680b2598242280725893c9604c09f03c27a4f0fe04416811255010950112540149544925485c94e15011844a3ad3e8c34ba2ed1e8a343a1a93e8624ba0e91e83243a068fe8123b9fa8de7c2339ee53e7b14b9e251e761439d64fe7513b9d04ea739379c44da709339c04be6e92e9b44ae6b9279ac48e6812299e13e6684b98e11e6004388c0de5f8368860d65f02f96e0ba5902b95e09e5702327808a5681f95806e5581794c04e44034 13 8191 6 63 10 1023 22 4194303
def cc_26_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xd42d8b42d0a8ea0a82739866098260946506e9b06c192641906419060526409003c4f03c0e12900a 0x26f93a9bc4d9b312e9a24b5ce03679c0d65c82e282089b312c9b80626d8146ce4f26c83c9b00c268a3c7500926aa4e9a890a6993a9a44d9b392e9a24b5e30367740d65c02e28008a2294499c1126493499897265a509945726415098c1022203498a0d26101498a1126104498c552620449860b26082489492a2da466ca8f84a23d21e4e4981317a60a9f2026738079e3012 10 1023 4 15 10 1023 22 4194303
def cc_26_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82779c2709c270896208822088220881e4781e0781e0691825c5703e0e1380e0380d10e81200400 0x280a2c5004509fe2993f8500870261140409780593f09727d92a4fa1289f22490640927a92e4f42509e60b93c8142780a64ef1449dc0313b4051b409a3d40349c8488da04da7209ace912e9a6244f4c0d9f301acbb02e2880453904e0a18104e624a9ca48d3908f9b491ecdf1399c6262f90099ee012cba01e284024da44b1f580a4d1130 10 1023 4 15 11 2047 23 8388607
def cc_26_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a68808808808808806c7642640640583580580580580580580388380380380380380284202200200143005000000000 0xa8892aa1a46a848faa0a32a8057a9f95aa7455a9b952a6853a9994d88c51a3a145886511b51426724f95293a4864d9101321b04b86292a0e44982a122a6417a9885aa5415a93852a4c11a3a045a4a0f94803aa440d8ff832a420b85b02aa4009813822a3e079b501da388e28da349cc5128d138a324d2250448960d2729348b60d28b138a2a4d230834a26d2289344a22522881449aa48287848a1c110a3020a1657285150a12172840509a84c0a2830a0a4e2821348120d26f92c9a64825e83c21e0b08a020 12 4095 6 63 10 1023 22 4194303
def cc_26_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0582c1599e4e2630d84421e6e26cb45a0d068341a0c247a2110733494ca0501a0a43403 0x9924d29f25ca7a9429e15ca7654296044a5655262044a720b29c02470e0529b138a6a4d1c80346ca511c70447021222294498a0d296014a6097297a50a5c5729695070e142958408880d24b844a520b2940246ca0e0a40300240b0fb028a484f2919300240f10083003c060168200aa0400f82c1020904a01c 9 511 3 7 10 1023 22 4194303
def cc_26_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0530e70b3809c04a124051828814402200f087413a01d00e80720af29780bc0581ab05580ac04e206842821010608204100002 0x2af89c55e1349080695304b2a40902ec03c21e058228082ad8a655a1404ba098228101cb09a3d3034730498f900904f09a47703412a2740984daaa097548122a6c0751dc0d99e01722402205c4991d8090a581055024aa9e48c2548f41311ad4c139a9c2634d40aa3b01333b01e4460255304e2a589a39c034750049524512a409c54713478c0695a116ab3a2b56635eac26b5580d5aae9a951f34e6fc69a98c8f6ae11cd5923569e46356052aab8a309c13daac2755544e6a989c552136aa226b5344d071098d4a12ea8c2454d012a99824c750466fc0831d40da9301acbf03467405c884089f30a23dc13479c288ee851267022381014 13 8191 6 63 11 2047 23 8388607
def cc_26_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6053029812c8901c80240110488044021830c0840c2020050006863401a00d006218b984061820a085002801400a00014000000 0x2bf93aafc4dabe92eaf848a9c83a8f40d99f82e44e0881c0201b40702b810af2132bc0440620b2b581caea4c18482cae25001b040aec4eaba136ae64bab9122ad612ab8046a700ea3c83667c0b9130221b407ab7812ad8112b5824006052d824ab5c91ad623eb548cad115dad456ad3156b485569b94a8f05199e93e44a4c86c92e0ac48ad185eb44176ce84eb38136cb04ca4e12ac9846b24116c404470010ac383e5300eac203640a0cac182eb000b6bd82c1700aabd026aee096b702405e08ab681ead4075c2344aa051225044a9e4d22d834708d22b2a38ac88d2b1938ac44d244034 13 8191 6 63 10 1023 22 4194303
def cc_26_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0317b8ee0b82e0b82e09a260981f76d1b06c1a1681a0681a0609712f0741c0700d0300c03000c00 0xb42a45a0512cfa71679348f6223870e01206925c44b0416579092cda7566936b329759848acb8751ec366821722908abfa915d144b2a9c5944d0120893103889e1a384132c08595e024ad80e5904c2c628162c4098a225914eac7a6d6392eb1a9156c12ac508d6243a89e1b3400b91404436c1e0b0095734b2be24054c30024165864f2c2a600483c41c18582132c088821424 10 1023 4 15 9 511 21 2097151
def cc_26_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c04a125012809404a024831448a045021070413731b00b885c026213007883c016209083841c004282000820400008000000000 0x2e092e5c0250b7e2b96f8542dc89a5bc25cb764a16e8572dc0a800335cb6c2a16d41400182e5b345eada8bb7b4d76b09acc9e355bd46a37a497af312ede225c6b64b29a0956f09295e0251bb64a176057aeb8aedd415c1d62b2288556e88a95d0151b982a171c4eae109b5bd12eb6e2456d017ad182edb404eb6609369810ad2020d3a03a8f806cd080b9150110c601a0e602d684132ca82257f02cb620496bc132ba0225a003cb28069664132c702257302cb5a049660132c682257c02cb560496300d2b880a58b03406c0296a4942d40a85a705cb140695c0052d282e003054 13 8191 6 63 11 2047 23 8388607
def cc_26_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4341cc67c9c27090e4090240721c07018454d415014023080200802004410040100400100000000 0x2ef13460a532e513ab864daef92ebba48adb04eb5210a9e83a9000daee02e2ba0886401a0ec0581cb5cbb4572ec950b8c8f6eb235baa4e6df131a780aa3f82668a07916012ba6972e9250148572da85c18e0a03a0240ea05264828b904eae7936b9c4badc122b6a13ad4042a760ea3e8366860b91582218e06ae6816b96972e5250b92572e4150b8cd72e2b50b88572e1950 10 1023 4 15 10 1023 22 4194303
def cc_26_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81b61ae4ae0ae0a64a22a209c39c09c09c09068e18e08644be4244204203a43433403402672602602601680e4007000 0x2d3844b4a1513625c4249405215c072542fd938bf44d1c08380480d01204499c0e2fb9302c00c00902cbea4f2fa130be64800903c42a0c117820060061c204c92e1101882c10a0930124ac0291b0023ebfe8caff15ebfa576d9955ad454a9f94a90a519a393e45c4c86492a0ee49afe056b66156fc84ea6212afc04670c10afb03e53c0eaf90364260caf882e1780aaf802607808af781ead4076e314cb905004a0408de0d2f6138bd64d04a0389080d10935cbb4572e9950bd0522f3944b824b2de1201141213784445a082f293abc84dae592ab884991683abc60da9f02a9040993625cbb2572e9150b6c172e013cb764c2df12cb704818203c2ba0c045020 12 4095 5 31 10 1023 22 4194303
def cc_26_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806b07485a40d206807401a00ce0e11995ec806402c194869c24e027011888c0440a201100880401200100009e0400200100002 0xc380218681130b81a61a014c2e0298704930d82e619054c300998581100e01e69c34fd2a697a48d1f461a1e8624fcf849d9e892f3b123e75243cdc4859a88ff3491de63237cbc46797053f2d0a5e53147c942879184ff2209de3e13ac7a26f8bc4db14099e2712fc4625d8804b702027dff04bb6e08f6a810ea301fd4103b9a00752240ddcd01b39103369605eae00b953015a4702746204658c08b0f80fe1e01bc3a02f85404f040a2613138c2426921c1104a01c488034c0e2682501623901a2fe03c114041838573068a826905c1140a028c17304124607244bde8bd689176521a6e11349c2068b574d0537126e0f249c1848ad64904540a6e0b149c1428a39c5070489d606136c0a25d81048aff02d5fd059b680ad688146da0235fc045a800752180d9a40172300221b803c16404afb81e5f3034 13 8191 6 63 11 2047 23 8388607
def cc_26_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1590b20640c05786f05e0b45606b0d41a81502812f15c0b81702e05c0b81131e23c0780f00e81c038013001 0xc8693b21242c824db1c135c804bb1f92d9a60e9d38365780b8b4022c704e1d1834c784a31d824c6e4f31b944744051d08242ce0815d81cc6451318814c7492b1ca46c708fb15a3dc6c53b1a942c4c4e71a131c664a718121a920b66902a74a09a4502573a0915d01e2cc04b1715cc5a5531613cc564b315018c520515c83c2c80c31313ac4a4d84592ec484b5b383a7380d88502e2ca08b1124ec429080a1261164966883a7360d87093c 11 2047 5 31 10 1023 22 4194303
def cc_26_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xec74347a0c8e432190c864303268140200f1783c1e0e14320100711a0c02410080040000 0x33125ccc295318144c564a31a1242d20c330028cbe0932ea50cb293310a40cb64f32a834cb29732c250cae90329140cac1732a050ca04d326014ca051326144ca49532894cc9e5132713cc9a06325814c904832093475411324838c8e0d31c244c8a4f1d4024 9 511 4 15 10 1023 22 4194303
def cc_26_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xe87a0b3ac0ac6b0ac2b09d2438c6217cdf07c1e14b12048120390952409024090240450c42108002 0x19fc8e33d9a766f34dd0a49ba109174191d682236d0226da004d721895636126cfc0759f40da6a8153b6026cf64799649733c8ae67805ccee0a19bcd715f81e16c03076a068ed00d33a11a6731347660899c0d23391a4e71341cb249d9bc9372e8a6e57145c842758d44db10896e581259a8074ec80db3689a66c038cd60685ac083198a262612cc56240af80b0a0010668458cce8a1998533328266640402d40418c84d08e890631034 10 1023 4 15 11 2047 23 8388607
def cc_26_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0128a13829814c026012049004609a24d006802a29500a805402a0140478a3421a00d006803400a405001060020000000000000 0x264802e020dc2d7b70352dbe97b6ea5adb295b6a252da093b67a4ad9c91b65a42c4e8fb5223dc408f35023ad8e8db62a35d8657b6115ad7255b5a152d6053b5794ad5851b53142d4a4fb5213dd464bb5012d9ac129df0465820f8b78321de0b4650290f20942d8211ba0774f819d3c05404011d0a9731e134ce6501de834c760d339250d368e34d234c745134c938d304d1de044d2e0e34b034d2897349a50d089331c9347760d347120ce294348938d204d347838d1a0d3382402dc08345b48d14d1337a50d1251344048d0e1116002c2da0833a34cc6e491db824ce0d333f838 13 8191 6 63 10 1023 22 4194303
def cc_26_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c42a110880b75b0d86c36178b85c2e12a9048240e870381c0e070269047223100801601 0x35f934d7c0535d834d8294360150d7a5035e05cd741435c14cd6e5135b018d6a0535993804c4d1e0044d640e35883404c51357140d5a4e1df834d5657355154d524b354018d4e053121300064d04592c02c0603601400649351028d420900b82c 9 511 3 7 10 1023 22 4194303
def cc_26_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c40e010080391c0d96c3453e984c244f65c2c160b035180c0601b0c0281001000000000 0x32da3cdbc8d362124db89732c250db61736d050d7e5135f044db09336ba44c9c8f35e954d804936b028daa09324120da64d369038da20d322a3cd5a51359924c564831623cc564a357124d9a0a366024d944f36483cd900c31223cd8c4f362148 9 511 3 7 10 1023 22 4194303
def cc_26_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809808e58e08e08648608038008007657036e16a26a06a06a06a06a05a856256056056056056046809f080061022001 0xe028b1c011437f8a66fe04cdfa0802544a37b0926fb028df4049be04f37701e6e8030c4c491bd89037a91c6ed02cdce04000c4f37601e6e60300062780448f37601e3c423adde46c2284a409090eee03adda06dbb007b648096e613c11a079ba04eb7389b6e612ed902453600eb7281b01202e114045c38d7b869ad708356e0e6a5c0cd3b811a56fc346df2685bc88fb5191eef714ade828dbcc4fb5289ee2313cde625dbc84a7638916c51219ae094f0811b7881f6f003ddd60782b80e44601aeea032dd2063b900c161017170022dc44898848f36089a621240 12 4095 5 31 11 2047 23 8388607
def cc_26_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e04605e14e827403a01d00e8074032208c244022011008804401828c006003001800c0040820010008004001430028000000000 0x38f024e4693b91242e424eb90136e3e4bb511229b80eb8e8360240b845022d420b00b01ce324eb8c136e2e4bb50922e2c0e9e38360240b845022e8ad7ba2352e8692ba1246e828fba023dde48d750232e7e57b9e15ae7655b9b152e6653b9714ae5851b94942e504db79135e4e4bb5012de4c4b26d04a78a1196183e2e40c86f81de4a06b92019e380638d816e340578a81402a04789b48e24d1388944e2012387844e189738595ce1417384850e0c4d382838e080d37a944c4c4b04a9207880b26c020 13 8191 6 63 10 1023 22 4194303
def cc_26_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0a0e719c2709c27089620881e4781e0781e065590515405011338cd10e812040100401000400 0x36012ce7c0639e814e189739d14ce725136212ce700639b814d524e013134e6a0e39a034e6457398954d5c4b398018e5e0531594804c513969389b8121e3844d664b395818e540500a13c11a0f008830c488f32ca4ecf690b1593ac824d80a12ec484b5b303a78c0d88482e2e808b5112c0d80538f024 10 1023 4 15 10 1023 22 4194303
def cc_26_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xc416203101880b055706b815c0ae04d2a6813409a04d026811c68c0c602109080820c006000fc12568f0c6842050a1820c004000 0xeb0913af93cebad2bae346c4a4dbac135c684bbad92d9be0e9e603658c0b8bb822eb04e3ac23ec4c8f715939c804c7ab929eac4866f02a7960996281e2ec04baa15cea6553a913cc4c4b3a8818ea0053a5818e9c573a69540fa4f3a5028e96533a512c1620f3cc34ff22d2fc8347f16d0fc324ff0a92fc1247f0290fbf23fefa8efbc237ee68cfb694fecc52fb2947ec650fb013febc4efad13aeb24dfaa936e9e4cf1392fe4c4bb1012dc0a13f0004bb7a11ed6043a940fea103b9ba0ea468377940d9c98336980bd6202e54e0ad2482746408cba822e9807fa481be9005fa3813e185132c92ce460633d92ce4406396a44c564a354924e420a38c824da653390018e3005365124e3e0638b814d8c4d31212c 13 8191 6 63 10 1023 22 4194303
def cc_26_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x95c16010080401bad86c361b0a75028140a04c9b8b458289409248160a0501a0c0600600 0xccc269e000e3bf81a757244c562518984816400e141010ef88b1ded143368a677a04cef2081d58913bb8ae776154c4c259900493ba80c774014ede261dc8d23b89a276c158c44259dc0123b702276b12ced2031dac933b48a676c25ced4279da0063b380a62123cec82798944d3b101c761034 9 511 3 7 11 2047 23 8388607
def cc_26_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046021870428009a98d006803401a00d00680340122080440020010008003041800c006003000a385002801400418008000000 0xdf0493cf018f3a0503d9240f80904712cf8097bdea5af7895bdda52f7093bdba4af6c91bd8a42e4e8fb5223df6057bd795af5455bd2952f4453bd094af3e51bce142e824eba0139de64db13932d484c710130de649b941259c0129e88465920f8bd0321200b7cd829f34094560211e0074658190f40542e811f2e8e3cb234eba523ca938f284d1e8044f260e3c9034eb84e1e7834f1e4e3c7134f1a0e3c6034f14d23c4b44cf25132c92cf10123c38442f20834495cf08173c1850cf68f0bc030 13 8191 6 63 10 1023 22 4194303
def cc_26_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xa44ce532190482090075ba1d0e87431564b05128140993a9c0e070349309048128804004 0x360a3cf7e0a3df024e165731093012a4e383134f740e3dc834dfe5304a948f404d3daa5cf689537b124f660a3d9024ec892385944ed6503d6040f58533b5250e22573d714cf5a173d5850ede083d494cf50513d3818f4c053a9238c4c4e37f934f480e3d1834ebe9038314cc4c523d0134 9 511 3 7 10 1023 22 4194303
def cc_26_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ae0a64a039e19459409408c48a18438407487027007007007006085c25c05c05c05c04c80ff0e00e00e00e0007000 0x3f014cfbe4b3ef018fba0501313405a0e04e834006513161300284b3159205980b0be8200284f357130fb00f3eb830fa691001924f9e063e481404c4dbe9935c804bb159226d20e9e98362180b8bf022f9e4b038814f9e4ebe7136f3c4bb669221280e812036f9a0b8be822f920b00f01cf924ebe4136f3a4bb661221280e8120365980bbe3822fb4937ea24afd691bf4a45f388fb65a32fd057bf115afc255bee152fb653bed14dfb24fb9493afac4db53132faa4bbea12dfa44b27084a7a41196503e2f60c87101dfa206be8019f98063e5816f94057e301403a047e2348f86d13d7154e2251311120f84123e0844 12 4095 5 31 10 1023 22 4194303
def cc_26_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x9404a02501280940451628110188043061810817833c01e00e827208abc5001c30e005082801400a005002801400028000000000 0x7fe15c7fd1547fc14c7fb0187fa0140b50347f10407f00307f64587f545008024c7f414c7f31407ef0307f13407f01307ef14486434f86334b85d34785634385524f84f24b84624a84524783f24683a24383923f83623e7d223d82d14f82b14b82414781f14381c13f81b13b75a13981613781513380d13180912f80712b7ff1277f912360604f60104b5c20475ae0437f803f7f703b7f20377ee03355702f54302b4e202a48e0273d502639502334d01f2cd01e2a801b25501723301317f0127ec14c7ce0187c80147ea14c7d312c7e713c7e61347e512c7e40187e3014 13 8191 6 63 11 2047 24 16777215
def cc_26_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43e83926e2dc1b83706e0c4d78ad1581b01602a1540a42c4580300600a11309c5342604c014228050081008 0x71e02463424c81e02881d02418501075b2407a013481a45881945062634c6f524c81804c81704075b24818402080f24018202018102081223481103880f34881434a81334681024e80e24280823a80323662b13a64113662612e75b12d4e303a3db0362d002e2aa02918302223402118002080c24c3d803480b02880a02414302080824062614862b1402cf01c1420103d703480414080434080103080113012a02480645880545062634c64134080313080204c8000403d6024 11 2047 5 31 11 2047 24 16777215
def cc_26_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42d0b42d0a52729c270859f27c1e16cdb06859164109400f13c0f03c0f03c0e12548114c5014005 0x41f24c83d4790780a20ec122720383dd06907052a0dca301313e09527a5a20b863811419b4418d02031804208da6419a3818b0210244820449841ab488346890649520c52441824481026105e1220b8220c501082c6b104c0920a9ae414b5082848904e172094280c481080f4810464d061c1041135880e4810424f20809a0c3020 10 1023 4 15 10 1023 23 8388607
def cc_26_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xec756d4350ccb30cc321b1ab1ac2b0a4a90a421884210842107c9f07c1e1438d3340c1300c03000c 0x85b34085a34086225c86115c86015085f05c85e05085c14085b04085801085a45484035483d23c84223485902885702484e2448442443e002484335485424c8531288521244e60383df03485102885002484414484801484801484e24684324584d23e84c23d82c14982214175d13981413184b12a84a12684902a8470262d301e1900128432484e50283de02484412484334e83d34d83824984224184123984023183213d82813575c1298131212d201e18f012 10 1023 4 15 11 2047 24 16777215
def cc_26_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e24702381103860c30208504082040060010007e0b81dc00e007003411a00d00621b005782b420b405002020430200100002000 0x75f13c6f612408b12019303087d34887c24886524483813887614087304087634087334087935087834086225c87715c87515087405c87205087013c84213486f01886e01400324c86c02886b02400314c09e14407f12408102489045e88f45a88a45688645288435a88235686934e7d534d87f24d7b72496fc24587e24187b15e87a15a87115686d15286a14e7db14d86a13e83913a8691398361387eb1327e913179f12e74212a6f41266ce12286804d0b60490960458670414e703a3e10362d402e1920220f101d0cc01907e01505e01186524484135483823883d23085c340 13 8191 6 63 11 2047 24 16777215
def cc_26_68 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a34d0268128390147063811818a0c50228110180213b498048124012009004801c20e0070034110288003821c00a10500280005 0x1144572284aa39694462b25914006227c0a32013c89d0791380c18fd1e3569440e428912c0422502244a01489624912a17224c2a0128448dd69f1b0d2e35da3c6a3438cd49f19892e31d23c632438c347f1848ee2f51bc5c2338b729f16a52e2bca3c5414383926f14e4da0d89ac5312f8a325d13c4ae26c93c4d12363e244c1213d80825ae38475b0086ab00fd5101da7403a48f06e7c40d8e5c199a702f2d505c5560ac95c1391a82319504513207e2600dc4b8178920270fa4d22392e446a5088c0b911614222090441b448782a90f24d22241c443834885271106d420e0ac0459387062691020e22001a0ca020 13 8191 6 63 10 1023 23 8388607
def cc_26_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82b7ac2b0ac2b0996609824290240902408c5d66c9b0685a068191550ba284a02800a0000000000 0x8c14588c045062514c62b1408a412c8bf04c8be0408bc25c8bb25480c1248ba0288b90248382448b61448b10348b425c8b32508ae1408371348b205c8b00508ad1348aa0148ad1448aa1448ae2548ac1448ab0188a901483d24a84e2467d323e09523d62613963413136802a3e402610b01e19701263f1308a523a8a423662613a62513662b12e63f12d4e903a3e30362d602e196022 10 1023 4 15 11 2047 24 16777215
def cc_26_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a68808808808808806c7642640640583580580580580580580388380380380380380284202200200143005000000000 0x9004bd1fe96a3e92b47ba528f449d1e69360e523434a45836488fa8909e851f3a1a3a6f746cd9e8ca3c8af47895a8ea2ad1ce54a398a34349458e527ce5c4ea3889b3579328e125cfa84b53a8251f48462d907c3340c83c81686682908204a0be0843940ec700198df02a04e0463711c46da3483d28907c4d0fa02246d0388d906909c4d0f9c1a42a1348d60711aa0d234da44693448d12911a051190c904678488ce08833208232cae4651508c90b9190141908980cc0307fc26918a0e23101a45293c626258c56480b60160a2020 12 4095 6 63 10 1023 23 8388607
def cc_26_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0582c1599e4e2630d84421e6e26cb45a0d06830980c047a2110733494ca0501a06c2202 0x8b10691fc9723f52847e05c8fb0a11dc5123b52a4561447e52491f20623e00a3f61348f60711ea0d1f4d223f51447df2910709122b49a4770148f04b91de941f94a84769408372691d81723ac284419448e90311d0051f4c9c322930014258d524a00509e3599308e40791c60c02549600f01807102803e0b00b890030020 9 511 3 7 10 1023 23 8388607
def cc_26_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x8305dcc51993834c092c14b012c04b012c046151804601180430cf853e00f803a10e023800e003020b822e00b802e00b4123280a10200002 0x76f12c92214a9201468f813a86e1367a612e6d512291f03a3fa0362df02e91e0220cf0195cd01194725d92e25a94b2569492558f724a86d2467a523e6d423294815e94715d94414e94314d93f14c8e714a93e14693d1459351447dc14293413e73613a9311366b413293012e92e12d4ec04a3f70462dd03e19e0320ce0290610210e701d92b01a92a01992701892401692301591d01402f0117e034483d14490504484e1349040347e034891823891723487d13491603891503487913491203891103475213c62612c08b1202dc02c19d0206ff14c08b14090e04c90d04086c13409d0348f613a86c1367a412e6d212209403a02403690902e19d02202d23c86b02464802090534a90434609423a0242362dc1299031218f503a86b0367a301e6d101291b45a91a45691935e91435a9133569103528e134e7da34d70323d90f23990c2357b12318f414a8f314986a1467da14186a1368e61358a71347a212e6d01224eb04a3ea04609c03d90b03a90a0399080389070369060359020340b20312da02e19b0228b61447df124 14 16383 6 63 11 2047 24 16777215
def cc_26_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xcdef4bc2f0b4ac1b02c0ac5fc6d1b06c1745c17050d4050113441104409824090150230802000800 0x265122b1388424d13b8483fa1113bc383f80d1f814c92f4b24b0189250524f14093b1022b5449374c24bd4a93a51a4e53a8424d9ea12e6d748a4e03a9360d8b802e1a108834019063045939300144b0b7c2c1a00800513c6c04c24cc3c9320c24bd440034924881492d5324b1440750523e53a86f4d9e9d2e6d64893b83a9290da4a02e1a008a4984c9251124882c0300700e5200cf0a0188209215000d840 10 1023 4 15 9 511 22 4194303
def cc_26_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406202f877c0be05f02b915c0ae053128074009e0cf021987663611b00c845052801304980481240120058e2031000800400008 0x3845c95e15c95d15040124d95a2459591492e31418fc02a8740267ad01e6db01295725c95625095315c0a305c0f412c0841240850248b102895314e94c1428fb13a8721367ab12e6da1224f203a95203695102e1a40220f401d56f01595f45e93045d97435d91435988a35597135197025e96d25d96925c7bd25970825596825296725196225096015e94815d96014e95f14994b1429491418fa13a8711367aa12e6d912295c05e95b05d95805c0bc0590a20559550529540519500504f103a3fd0362e202e1a30220f301d08301593c13492101493b13403601494e25094d15c93a13494c05092001494a15c0031548701447e51380261344f00483f904494603894503488314492d01892601494213a8701367a912e6d812294103a9400362e102e1a2022 13 8191 6 63 11 2047 24 16777215
def cc_26_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xca4c62c03c00c00b46ac4aa1aa06fe6646606605e45835805804a74a04a04a03a832424722122022020108c080023001 0x3ef9380262693000e25fc1a0131448b6270cb64c0050960d5830014278d884c1b78904bd83c97a060354081f80a64419440300300ea0500c4164c1a5e9824bb2be9564b92947fa4a87a48cf5e8f9b75194c095695f2ab2fc53a3c4a54be9467e22852f84f9cf09d4bc9366c22652f04ba4b896a7b04a40208c5ce0f86a41907b02d08704a1d60765dc0ccbb01503c02212a5021889a20084c4f208012a4e21e49a4b9838972068d82d725782e4ab85008b290e22511b70904b784896e0885cc0b06a01036e13a96c26d1fc4aa1dc934b583a96a06c9ea0a8ffc1338625c9612b92ba172558283b513c658260116480b941e0d38302e3058348081daca64b203496129d29c50a3f49d43a93696625ccb04893d01d1ff03696505d2c60883d40e8430150036b92c254254c2800195c 12 4095 5 31 10 1023 23 8388607
def cc_26_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xf407a03d01d45ea06d23681b40da06d0340ba00d006802f14d2a680340170cac352129014809444a0240433c1410808010000000 0x99f25c99e25499d12899c1242420248ba13a7fb13677512e66012209403a02403613e02e11402299815c9971541f612c99601899501499234a99134609413a02413610f12e1301228b903a7fa03677402e65f0229ce45a9cd4569af34d9ac34a9cb3469c83459c625e9c525d9c125c9ba25a9b92569b82559b72549b12529b024e9af24d9ae23e9ac23d8b814a7f914677313e65e1327b112d9a912a9a81299a71289a41269a31259a01246a61214f804a40604630d03e1ad03234f02d99b02a99a0299990289940269930259900241f502187c14409513887d13440504498e03898d03409515886513440403476413c08b12070b15c08b15098905c9880500a414c97845e94745d89034d98c34998b34591034170e24d98a2499872457bb24198315a98215996015694715196014698114590013a87b1367b012e6df1220a804d9860499850450b80414f703a4030362e802e1ac0220d101906401194d14494a15470c25c6c12500a305c038050 13 8191 6 63 11 2047 24 16777215
def cc_26_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f0fc3f0e5b90d16c8b02c0b02c0b02758d221791e0709c0701755c0f83c0f0294a0280a002800 0x13809526fd1e4df1289bd2493780a26ec124db25c9aa25134a492678144cb8248bb274ffa4d9dd8973309224fb0748140d8c40170d80229b64b936a4a26d0924d98289b2048d664e1c189a1008382640680069118989631592010f0582280826b52e001a349ab4b9354951bd8924ce82899604812a4e80989b32012e62b2449f40e90201b18782e1af04534c572694aa35492c99c03132a052689a54d0b4609527404c4d98989731a1224f907480e0d8c38170d7022 10 1023 4 15 10 1023 23 8388607
def cc_26_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8064032017c5be05722b815c0ae0570290b480a4052024147aa361980cc005822c01600a045002410c186003001800030000000 0x9df4589de4501fd34c9dd04c9dc04010f23d10e23508a1390121318bf02a80202677a01e6650129d84589d74509d614c9d514025d04c9d224e9d12428be13a80013677912e66412211403a13f03601202e08a022a0145ea0045a9fe4599fc4589f74569f64529f44519f34509ec34e9ae34d9f125e9ef2529ee24e9b024d9ee23e9ec2399cb2329c82319e914e9e814d9e714c72e1496fc1459e41429e31419e01408bd13a7ff13677812e6631229db04e9da04d9d904c29004925c0459d40429d30419d00404fd03a40c03631202e1b20229c72449a21249920249c324c9a11249910249c225c9cc24c9ca4589c924c9c33549c73489c02549ad23c9ab1289a612499f0289980249c434a9c33469ad23a9c22368bc13a7fe13677712e6621224fc03a40b03631102e1b1022 13 8191 6 63 11 2047 24 16777215
def cc_26_79 : Nat → List (Nat × Nat) := unpackCursorV4 0x86d0c1be3706e0dc1b8325640c816aa584a088d101f33c2780e11c03805d4b80f81e03c0528a014028005000 0x9ed45c9ff35c9eb15c9e61509df05c9d80509ed2499ca2419f023a9fd2368c114a80614677c12e66812250104a41304631602e1b70229f545c9fb15c9fa1509f905c9f80509f535c9ea15c9e51509de05c9d70508c014a80514677b12e66712250004a41204631502e1b60229f23489e21309d20309f04589e11409d104000324c9ed45800324c9eb4589ea4506ae34c9dd04c9d604062623d62523508b1390141314ff02a40f02631401e1b50129e64589e54506ff14c9dc04c9d50409e224e9e124262b13a64113601412e08b1224fe03a40d03631302e1b4022 11 2047 4 15 11 2047 24 16777215
def cc_26_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xc005a1aa0d3c59e04f02607300980490e20b1008413d15e80f40741ba01d00dc36a1350180a22810008004002001000218004000 0x9f54589ff4506ff14c6ae14025d04c1fd0409b625c9c02546a91286f61241f602824202475714480813c62b12ca1302ca0a02062b12ca1a018a1901462612ca1702ca160206331448a513c62612ca1202ca090203a912c2bb0342f114441513c11412ca1302ca12020a1002ca0f02411401ca0d12ca0c12010f02c14312c11f034a0a12ca0912012f0444bd03c10f02ca3345aa32456a2f35ea2c352a2b34ea2a34d9ec3459ac342a2525ea2425aa1f256a1e252a1d2469ec245a1c23e9ac23d8c214a80714677d13e669132a1b12e7b712d75a12ca18129a15125a141226af12163e12050204a41404631703e1b8032a1102e35502d2f402ca0e029a0b025a080221ff02113c0209ff45ca06344a05148a04144a03048a020449f02509f2234 13 8191 6 63 11 2047 24 16777215
def cc_26_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00550ea813489a04d025072808441e90f006842c21504a8044422010046082c11408a0050028014005142801400a00500280005 0xa3f138a3e1342640348c513a80b13678012e66c12209403a02403601202e08a02220123ca3a028a3902409423a02423601212908a1218c403a80a03677f01e66b012a5135ea4c35aa4b356a46352a1c34e9af34da2b24aa2a2499ee2469af2419ee236a1d2358c314a80914670313da4513aa44139a43138a42136a41135a4013472913177e12e66a12250304a41604626303da3d03aa3c039a3b038a38036a37035a3603428b03131802e1b9022a2d350a3434475d12c2f702ca3134ca0625c75c12c2f602ca2e34ca31354a30348643120146020a2e244a2d4589bf2346421301450309cc2349c9244a06344a29148a28144a27048a260449bf250a2315ca22150a2105ca20050 13 8191 6 63 11 2047 24 16777215
def cc_26_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xa03cd0e6813019804c02601243920490248118341320010008004002000d8a6c03601b00d806c02c2930c9802c81018800010000 0x9bf238821144a62138a6113442e044a60038a5f0349ff45082013442d0340032346c1230a5902ca58020212230a5512ca54120a6d459a6c451a6335da5b35aa68356a66355a2c34a9ef346a6525ea6325da5e24ea1e24aa5d2469b1242a5c23ea5b23d8c614a81f14678113e7441396751326e013166e1307bb12da5a129a571256b412150604a42c04631b03e2ad0391c40322360311bd03035902da56029a530252050219f2234a50138a4f134a4e038a4d0349c734ca4a138a49134a48038a47034706134a3f038a3a03409513a02613601412e08b12250503a41803631a02e1bc0226b323ca3e028a3902409523a02623601412908b12150403a41703631901e1bb012 13 8191 6 63 11 2047 24 16777215
def cc_26_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xc256103081783bc05e02b11580ac05212901480a20c7290cc840382951c90648024012007863c01c086202040040000000000000 0xa8024ea6a2428ca13aa7f13601412e08b12250a03a43203631d02e1c702220e45ca7d05ca7c05043724da7924508a1490121418c902a82702678401e678012a7325ca7715ca7615026905c826024a7324ea692428c813a82513678312e67712250803aa7203601202e08a022a8745ea5c45da9135da4c3599f7355a8c351a8a34da89345a8825ea6525da8824ea87249a68242a66241a8615ea8515da8315c73c159708155a82152a81151a7e1508c713a82413678212e676122a7b05ea7a05da7805c29e059268055a75052a74051a7105050703a43103631c02e1c5022a2e2488231446741204300441c3020a2d358a6f344a6e24482215467213042f0541c10309ff2446711301c0030a6b25ca6a150a69050a6725c9c7348a063446c414871114465912021504826f04415e0206701301bf030a6445800325466f1301be030 13 8191 6 63 11 2047 24 16777215
def cc_26_84 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408c48a18628608608228208208207e27e043e3a43a03a03a03a03053002e12832232011a31a01a00a8024020020001 0xaa1138aa0134a9f038a9e0349f545867b1301ca030a9a018a99014a9602ca95024aa7459aa6451aa535eaa335da87355a5b352aa2256a87255a9d24ea2424aa9c2469ba242a9b23ea5b23d8cc14a82b14678513e67a1327bd12da98129a971256c212150c04a43804631f03e1c903235b02da94029a9302521302182a14c8ca14043704c5080409c0354a90138a8f134a8e038a8d034a8b45c9c045082813443503400335ca80150a7305000325c6c045ca7d05ca7705082a24da8424508b14901414150b02a43402631e01e1c8012a8025c70b15ca7c05ca76050433024 12 4095 5 31 11 2047 24 16777215
def cc_26_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xe806d1f585ac0c256007001800c00591ec81640a245102881440a204a1e4052007c50cc86002040e086043001020020000000000 0x6c434cabf238abe234659140ab6038aae0341ce01070c24c6e2120abb23d83423596c13e0141396e213208b13151002a43b02632101e1d701267f120ab9348ab8344ab7148ab614467e12026f04415e0208cf13a82f13678812e68812250f03aab303601202e08a02221534cab1238ab023415e140aaf038aae03467d01026c24c238020aab23d4412355e313e01213923813208a1318ce02a82e02678701e687012a9b45ea6345dadc35dadb355a0134dada34aad4349acd348acc346acb345ac6344a46341aa525aaa3259a88256a63251a88246aa2245a2f23a9f123670e14dac314aac2149ac0148abd146abc145aba1447361418cd13a82d13678612e7451296861226e112167c12026e04dab504aab4049ab2048aad046aac045aaa04429804150d03a43a03632002e2ae0291d50222370211cb020aa83449f524482c154439054a8b244a6b244aa4458a6725470b15c6c015026905c20e050 13 8191 6 63 11 2047 24 16777215
def cc_26_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa5579a98930788444022011008804401b9adc06e03701b80dc06e0293910e6883401904c806012040f047802071000800010000 0xae134aae034609423a024236329129adf1218d503a83b03678c01e68d012afe45dafc45ab02456b00455aff35eafe35dafd34eafc34daa6259a6c251a4623dafb239af62359b12318d414a83a14691013daf513aaf4139af2138af1136af0135aec1347dc13178b12e68c12251404a44704655d03dae903aae8039ae6038ae3036ae2035ade03438003132502e1db0229b6454ad93586851201d4020a6e45cad3348a3123883213468412043f0341d3020a6445ca06344ac5148abf144683120ab9048ab10441d2020ad945cad34549b635ca302489f22348d3148831144ad8138ad713451304843e044ad6038ad50349c434dad3345aa4249a64241a3023aad2236ad113aad013678a12e68b122acf03aace03632402e1da0229c735cac4138abe134682120ab8038ab00341d10208d11588341548d213883013450f05844105451203843d03481214041f140aca14aac914678912e68a122ac804aac704632302e1d90221d0020ac5348ac4344711144659120ab7048aaf0441cf0208d113aac113601412e08b12251103a43c03632202e1d8022 13 8191 6 63 11 2047 24 16777215
def cc_26_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8768ccef4bc2f0bc2f0a96739c2707e1b46c1b06c1a142900400d3340d016050140140401004001 0x6d526fd1c4f923483d288fca4e21f49a2250443870709100d000da2577934ae1068f1e4b1a449019482c1dd0413fed42be89e57c930af80795ee0c21e49a575838ae506812a4e80989b57992e691244a2c0e91241b19382e1e00455de931f7d1e575028ae40483be082bbda557734609547404c8d9e3c94d769215150748900d8c980f0ef012aeb2715d44d12101a46b13a83c26cf1a4b9a3c9104a03a02406d5ce0b877411570a4c3814795ca0a2b9012347020 10 1023 4 15 10 1023 23 8388607
def cc_26_88 : Nat → List (Nat × Nat) := unpackCursorV4 0x830208182020807b1dec07b01cc841c90013e08e843a00e803a00e80331cc033000c003000b432d00b402d00a830498100010c0400004000 0x84803444a34438723cb1e128b1d124847044b1c028b1b02409423a02423632f129b181218d903a85003679201e696012b4945eb4845db13455afc452b47356b13355b4634eafc34daa7259a6d251a332499ce241a4c23db4523ab44239b3f238b3e236b39235b332349ba23191b14d8d814a84f14688414584614491413db3013ab2f139b2d138b2a136b29135b271347e213179112e69512256804d51804a45c04649804545304456103db2203ab21039b1f038b1a036b19035b1703438603132b02e1e402200335c84413445103400335cb14234843144450044a06354b12158b11154694120b10058b0f0541e30209c02546931301e2030883144b0b018b0a014497044b0702cb06024b1345eafd45db1535eaff35db1534eb13349b02342b00341b0e25da242599f7255b0d251adb24da89245a322399cd231b0c15d8f115988a155b0915191a13d8d713a84513688213583f13479012e692122b0805d53105949e055b0505156703d51703a45203649603544c03432a02e1e1022b0335caee134ae0034b0135c 14 16383 6 63 11 2047 24 16777215
def cc_26_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3144288510a21136204408811022036e6c0d817bad25a08e91822136e6c0d81382604c09813018e2885000a 0x58a2549bf479094512cc49459592445708964a0a2c74124fab589c76815509629bd2851a248b3d2796784c1e589634d120b3b0796740c0cc0160f4820b3869b628d167f524d37a41a344735a48c636c9d429136b3725d66c48946c1d22f836b3505d66808acc91c598a3483d2890fa4d115822592038b1c06910a911f80a64a113d09527404c4da2149ad9712e699244a340e91781b19682e1e80448aa0d20f5a23f2a3cb2c25165649115022591828b1b04812a8e80991b3ca929b28242a320e91741b19601e1e702564c8e2c951a424944b242716464d1128222440344992887081323689d42893679325cd2e48965c1e84a03a02406c9320d6c80170f3022 11 2047 4 15 10 1023 23 8388607
def cc_26_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x90190090090090088488088088084284084084080245e4213e23a2324247148140121120101008 0x9b625cb5714cb56140b5504cb54040b5104cb50040b4d14cb4c140b4645eafe45db4935ab48359b15356afe351b15346b47345adc25da8a255a0124db58249b53245a1e24189014db52149b4f1458e71418dd13a85513679812e69c1224a404db4e049b4b04552704151d03a46203633202e1eb022b03344b01354b3823484e13445b0347df1388791343810384840349f223484b144b32138b2c134458044b26038b1e03479713c69b13079512c69912033103c1ea03032f02c1e602063c1341380348dc13a853136b4312eb4212251c03a460036b4102eb40022 12 4095 5 31 11 2047 24 16777215
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_90 (Nat.sub p 2880)) (cc_26_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_26_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_26_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_26_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_26_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_26_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_26_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_26_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_26_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_26_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_26_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_26_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_26_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_26_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_26_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_26_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_26_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_26_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_26_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_26_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_26_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_26_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_26_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_26_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_26_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_26_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_26_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_26_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_26_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_26_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_26_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_26_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_26_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_26_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_26_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_26_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_26_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_26_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_26_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_26_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_26_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_26_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_26_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_26_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_26_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_26_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_26_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_26_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_26_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_26_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_26_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_26_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_26_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_26_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_26_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_26_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_26_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_26_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_26_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_26_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_26_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_26_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_26_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_26_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_26_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_26_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_26_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_26_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_26_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_26_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_26_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_26_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x5a5a49b542996a8502d50265aa040b4b48b696526d40265a8040b4b28b696126d30a65a6140b4b08a002d3ec5e2f58bc5db176ad62ed3ac5d1d58ba39b4025d68048ad00175a0022b1747162e8dace89e59d130b3a0796740c2c5d1ad9a34db3425d66848acd01759a022b174696628e2cc51a58b93ab1727365c4bac5c9c595928b2b24962e4dac5c9ad94121b172696468e2c8d1a591938b2326962e0eac5c1cd9002eb170716364a2c6c9258d828b1b04962e0dac5c1ad8c121b17068002d2ec15a758a234b0569361e562c3caa587858b0f0a960a976c1528d8295db0a031614052c14a8d8285db0605960c092c1428800b47b036b95bd15ac05ae56f455ade6bd5bcd76b79a756f34dade4735ee4f2bdc9857b83caf70615bc8d6b789d56f139af325d5bc4e2b789b56f135aed6955dad1abb490d6f134aea2715d44d2b781d56f039ae705d5bc0e2b9014572024ade06d5bc0d6b7da556fb46adf2435bc0d0005a1d5535daaa6ab554d2ab562e56a938ad52695aa0e2b541a555349ace68b59c8dab389d567136ace07559c0daaa9a4555346aaa68b58e52ab1ca356384aac708d554d12b11a4562344aaa295554526b049b555148abe47157c8d2aa8a3555145abb47b554512ad9a455b344ab629156c512aa825555049ab306d554122ab91c557234aae07155c0d2aa823555045aab47b55411000527d54344a938b3527146a4daf552458a936bb52695aa789c54f134a9e07153c0d2a4d27549a46a9347d532062a640a549929a9324b52a0b2a5412549829a9304a00292e9c5aed46938a8d26951a0e2a341a538b51a8b8b94e2d369c5a2d38a4ea714934e257a9c4aed42245a712b94e254a9c4a8d3fa4ea7f26d4e25429f02e53e050a710bd4e21769e522d3885ca762b94ec5429c429538851a7249d4e40da9c428000a47a6e6894dc91294e2cd29c51a694b94d25429a428529b56a674b94a6d5694d2f532458a534bb4be4e297c9a52f838a5f0694a693a94d23529a3ea5347b4a64a69601652c020a5324b4a60a69509652a120a5304a00290e8d9af526938a4d26949a0e29341a51b35aa366ad48e4e291c9a523838a4706946cd4a8d89d51b139a3627146c4da8d89ad1b134a3e27147c4d28d81d51b039a360714720a28e41251b036a3606b46c0d00051fd1a344a088b541115a8c1aa518348a086bd45c9128b62c504352a0869d410d36898a4513144a2609144c1128212f50425aa202b94405428802e510050a084ad41094a8212350423ea0825d4320628640a504129a1605942c08282092d04122a120594240828201750782ca0f0494100a683096506120a0804b4124b282490504022001477404d12808a4501144a020914041127422f4e845a9ff6b93a11667f51b4e84589f82b93f05427e02e4fc0509d08ad3a114a7d5ae4e84519d08a13e4d227412f4f84589d04a53a08fa7b62c4e82399ea8b13d5142740a74e814d9d02993cb162796284e81429d02833c293a785214e81409dc8b13b9142770264ee0409d009d3a0136740264eac589d58a13aa532754a04e80429d00833a293a745214e804000146f32116a6422b4e624c99068d393162725264c83459c769132097a6412ece134a9c268d3848da6412e4dda549bb4793764a26ec924dd8289bb04932096a6412b4c82559904a93649726c8944d91249b2051364092641294c824e99049b3208fa6b52e4c823d9aa4b9354952640954c812999025134a572694aa4c812699024b342d2a685a34c812499c4b9338952670944ce1249900553200a6640144ca95c9952a932a0626540a4c802699004b322d2a645a34c802400146731a0e26341a4c2b4998568b30a9266202e4c405098548b30a1266142280094f9764bd2ec9765d8ab4bf83897f0692ec53a5d8a34bb13e97a0792f40c25d89b4bb12e9760332ec054004a5ca835d9720712e40d2541a8ca825e96e0912dc1125412ecb513696a0752d40da5412e4a82529504a32c64ba58c174b20349630452a0942584a84a814e9502932ba572574a84a805e9500bb2b2916564a4ca805c9564b92ac942540294a805195129d2a20da544174a805000128f298942530ae4a605091d4ad2945724752ac8e95e91d2bb28a0e25141a48e94e91d29b2804ea5001d4a003691d29923a51a474a2c9d94093b08126c51a4d89d49b03a93726126c0da474a248e93e9320792640c24749b48e92e92f28923a4b64b0a649614491d03523a0664a01b49402e91d03124a1324942248e81691d02b23c52a484a048f14691e07523c08a4740a0009439028b520515a409af48aa3891546922a0e24541a48135a9026ad2220e24441a48135290247321a132434204812359020752040e64241748103890206d2040d640da5481b469032432040d00049fc6fa5e8df4b51f69723ed2847d85c8fb0a11be95a3e00c47c0148df4a51ea0e23d41a46fa4e8df49b1be57a37cad475a5c8eb4a11dc0523aca047585c8eb0a11be55a3a00c4740148df2a51be51a37c9f47183c8e30611be4da37c9746f8198df02a0024ee249a7c6ca388d94691b20e23641a44934b89268f1aa0e23541a4493438ce69119cd12338a44671448ce09119c11224927c4924b8c82b91905423202e46405089248f12490e3101c46203489247f1248ee2fa2c45f4508be09917c1022491bc5ca5c8b94a91720a22e41244923389229f16c512248a5c5825c8b04a11601722c41a45805089228f1529522b4a24549448a90311545122a40a44914389226d1244be2911d45223689225d13e57227caa44f81889f0291244ae2701e44e03089224f12448e2480fc4901b89202f12649224c2e44a0148930a912404c0049d433c5e8678b511697222d2844585c88b0a10cf15a21c1c4441208870690cf14a2149c433b5a8836a10ced5a2001c44003486749b0ce9061f1a443e2488672bd0ce56a1c9a84393408722b90ecd021c8a843905c8736810e414219cab43713c86e0310dc05219ca943582886b0490ce4fa19c9cc3384d8670820024de195223f734f7ee6970bc972178ae42f15085e0b90bc141fb9a3c2d94085b0810af15215c1442c010857048fdcd0dfb927c2824c8502510a0492140144280247ee49708e91a11d1f423a3d84725508e49a11c1542401484704cfdc929fb923c2212484069d0809061011cc202317ee48d0769320ed1e41d82883b048fdc90dfb91fc1b94a83728cfdc8fa0b9a441734483347105c9520b92441724482e09105c111fb8a7c163587ee29704ad72095a8412a448250b904c092094283f7147823269040d620809e4101347ee28703a0a2074123f713f7ee27702f16205e2840b84c817080fdc4ddfb899c0734a80e68d0228d20441c40724e80f69101c909fb898c0524c80a051014091fb897c042407ee25700116200228402340800261000132004984000407ee24eff4571fe8aa3fd14c7fa030ff4051fb891bf703f7ee076fe7161fce283f994c7f3280fdc0ddfc1a03f81307ef288fdc0cc0049b3f614c7c648cfd4531f1922be315e7e3278fc64d1f8c963f18187e3028f8c569f18ab3ee94c7dd258fba061f740a3e31527c629cf8c535f189f3eb83c7d7060f8c4d9f18973e312d7d326af8c4b1f180d3e30197cd274f9a4d9f34173e30187c602cf8c055f1c9d3e39367c7044f8c05000499be0b487c1688f82121f04223cd25e7be050f7c091e692d3cd25679a4a4f720e1ee41a3cd24e79a494f34919ec92e3d92547b2050f64091e69213cd15e79a2b4f56531eac2e3d614c7ab0a0f34559e98a63d31447a6030f4c051e68a93d18387a3068f34539e68a53d013479a28cf3a061e740a3cd14279a052f3409400497ba3b4f792470f248d1e489c3c9134792070f240d1d1da5ba3b4778c270f184d1e301c3c6034747686f0ed21e1da23c3848787088e8e93dd1d25bc185c7830a0e8e91dd1d21bbf83877f068e8e8fdd1d1dbbcc587798a0ef2131de4203a3a377742b8ee8551dd00c3ba014747466edcd21db9a23b704876f260edc111d1ca7bb3a5c76b498ece4f1da4a63b3818767028e8e52dd1ca3bb213c747286ec20e1d841a3a393f75f278e8e4edd6da53adb4675b25ae8e4e9d1c9bbab23e756252eac485d1c9b3a815c7502a8ea04f1d400c3a8014747266e9a571d34aa3a381f74b298e944b1d1c0dba38177470260024b9c55af38ab52715494e2a919c551f38aa3d7152bce7a061cf40a38a95a7152ace6e531cdca239b818737028e2a549cd01c39a03471529ce5e571cbcaa39781872f028e2a529cb49c38a94672a030e54051c54a138a93671525ce2a4b1c540d38a81971d49ce3a909c749d38e93671d25ce3c091c741b38a81871502ce2a055c589d38b13671625ce2c0e9c540a00092b70f690e1ed11c3ca238784870f088dc8d79b91ad384a5c7092b8e12171c24283723566e46a4e084d1c101c3820346e469cdc8d29bf62c37ec506fd298dfa131bf4203723466fa050df4091b91a137c13c6e4294dea901bd51c3721466e425cdc84a5b901f37203d6ec46cdd80e9bb01b37601e6e4078dc80c9b9018b7293a6e526cdca4b9b941b37203000124edc4911a79af34f35269e4bcdbc8d1a792d36d25c6da0b8db4141a792b36aa4c6d5488daa0a1b541234f2526d1268da20e1b441a34f24e69e494d3c919b301436602469e484d904f1b201e36403069e46cd8c4f1a791ab6214869e2bcd3c569ae92835d1506be268d7c051ae8a035d05c6bb068d74141a78ab35a94c6b5288d6a061ad40a34f1526b1270d620e1ac41a34f14e69e294d5a501ab49c34f1466a72b8d4e551a9c963538186a7028d3c509a789f34f13d69e25cd420a1a841234f12d69e032d3c05400491b0ab4f696470d2c8d1a589c34b134696070d2c0d1855a5b49a5c6934a0c2ad1da349c34693468d070d1c481a341a30ab43687690d0ed11a1ca2343848687088c2a93d9f526b3ea4567d474cfa8d99f49b33e93567f470cfa0e99f41b30aa4e67b478c2a92d9dcae33b85c6770a0c2a91d85521b39a34673268cded259bda0b3834866f49ac2a9099ac9a33583866b068c2a8fd8551db324586648a0cc85319902633204061546ecbe97197d2a32f82865f048c2a8cd9752830a94f65b278c2a52d9512e32a250654480ca81719541a32a05061528ec9695192ca632814464b288c964f192c0c32614464b028c2a50d91c1c324120647068c2a4fd9149e30a93b63f49cc7e9098fc9b31f92e63f25ac2a4e98549bb1d92863b048c609298c12331823e637288c605398c0a1318131630252c625118c40a31812161526cc525718a4aa31493c629258c520618a40a30a93361525ec484e98909b31212d61525cc429398852130a92d61503ec2a06d8540bb0b1246160b8c340518582a30b04c617028c2c11185409800922612270c244d1811a4b02345604492c1a571834a8302245604292c085158109d303a48607488c084d98109730212200109ebde9297bd232f7a3e5ef464bde5797bcaeaf78565fa270bf44d17bc272f78465f7260bde0f97cc9e2f99305f3240bde0d97bc172f78265ef03c00212d6cdaeaf59385eb268b66d456cd2f2f39485e7288b6697578c9d2f19365e306cb669716cd292d9a515dc25cbbc4d1770912ee02e5b34a0bb2571764a82d995e5b32babaa8d57549cad995c5d24b8ba49416cca92d99515cd26cb9a4b97340b2d99505c84b8b90941720ae2e41505b3274b86d7170da82e195c5c32a0b664d96f92e2df2505be2b8b7c5416cc972dc25c5b84a0b705716e49a2dc1505b3244b6a5416d4282d984e5b309200211d6c4122b524a5af098ad49196b4122b523e5ab048ad48c969d282d39505a70b8ad45596942e2b515556a0bcad4175678a42cf14459e270b3c4d15a8272b504d597274b2e4d965c972cb922597074ad41316509c2ca13456a08cad41156249d2c813058926cb124b9624912c594058b080b121196241d2b504456a07cb0a4f1614982b503656a05cb02131604222b502d57c274af84d95f0972be12256a058ad40995e0262bc04456a04aade4e95d4982b793656f25cade4895c4a02b784656f024ad40915a80f2b584456b048ad407400421aa345a5468aca8cd795891c2b1234562270ac44d1519ad2a335655e270abc4d1519a92a323955a298ab45015191aaa314a54628ca8c4e95189caaa12e546270a8c4d95189aaa724a54e48ca9c4c55189a2a593854b268a8c4b951ca22a3938547268a8c4880041fa8fa4a51f48ca3e8f947d1928f95e51f2b4a769714ed2829d95c53b2a0a3e5594e01629c02451f2a4a6a4e14d49a28f94e51f29aa3e17947c2d295a5c52b4a0a565714aca829601452b080a3e1594a01629402451f0a4a3e11947c1f29193c523260a3e0d947c1728f82651f03c0020ed299a7a8ca38519468a324e14649a25334b4a668ea2a4e14549a25334350e690a1cd11438a428714450e090a1c11129927a5324b5082b8a105414202e2840504a648e94c90d4109c2821344a647e94c8ed3fa2c27f4504fe2989fc5012991ba7ca5c4f94a89f24a13e4922532334a629e94c52d3c92e2792504f20b89e4141298a3a7694c4ed2889da0613b40a2531434a627e94c4ed3a49725313a4a626e9c692938d23271a3e4e326294c4d929899a5312f4de2749bc4d92989726d8184db02894c4ad3601e26c0304a624e94c48d34527268a424d12749a24d934496a531224a609e99c11129825a6425c4c84a09905713249a2641504a608e982551314222608444c1058984111304122530434a606c94c0bd2e11d25c2364b80749700d92e01725c0224a605c9661712cc2a25982c4b304894c0ad2c09e2581304a604e94c08d2980fa5301b4a602e94e49129c2e2540144a70a894c04c0041d23a45e4748b493e97127d2824f95c49f2a08e915926c9c24e12049b2688e91492641c23a35a4976a08e8d592509c24a13447449a8e89051d0a6a3a1414742748e84d91d09724524c48a4809144d11d091243b484874908e81791d02d23eb5047d6808fa571205a023e95047d0b88fcd011f42823a0564790788f20711e40a23a0524760508ec0911d01f23a03900106e8e4910e69a79cd34b46b4b88d65711aca823585c46b0a0734d1d1a0a02340404648a88c80a11940823202439a68673493d1752622e92845d2488ba0a1174121cd24b45448c8a88f91511ea2a12a45424c8a80a91540a22a02639a49473491d14492226b4e44d48289a8e5135189cd2464484988908f11201422402439a4867348fd1102522204639a47c876d210eda222023843b4a88769210ed2221d84843b08873453d0e5ac1cd14b4326b8864d410c92221905c433048864140e68a3a1813442d6b085a4f10b49a1cd14342a050854090e689f9cd13b4248b08491410902621204039a26e7344cd06da520db4641e46883c0e106d2720e34841b4847344c505d2620b8284170487344bd055201cd12b40d8b081b141045a020693040d09881c4c1034201cd1274072b880e55101ca620381840702873448d0112420224439a09e73412cff9ae1ff3503fe2b87fc540e68239fc04c3fb2607f0110fe01e1fc03439a0867340fce681d9f8c583f18a07e2530fc4a01cd0373ee6807dc4c0fb4a21cd0333eb4987340bce68159f1a4a3e348c7c68f8f8c989f18263e303c7340a8e68139f00143d62947ac518f589f1eb12e3d60627b44c0f58109eb01d3d76907ac054e68131e984c3d303873408ce680f9e5a4a3cb48c7968f8f2c989e582a3cb04c734078f19201e304c3c608878c070e680d9e1a483c348073405cefd201df83c3bf06873404cef4121cda4a39b48c7368f8edd1c1dc1283b7288736538ed0921da0243b3490736508e6c9f1cd93239b26275a8e8eb51b1cd9303ab2607360b4ea0981d402439b05474c080e6c131d212039b04a73c0f8e78191cf01e39e02473c044e6c121cd81e39b03a7340480041b1cc02436449472c130d91231ca02436447c724090d91191c804c36428c71c130d90a29b205e38707870e0d0e1c161c38243870386c8168d902b1c084c381058702090e040e1b205236409c6c8134d901f1bd93c37b2606c80d8d90171b202d37525c6ea488dd41b1b202c36404c6c8094dbc971b792236f06c6c8090d900f1b582c36b0486c8074d949d1b293636525c6ca488d941a9b201c0010666bed20d7da21af94835f288668978d70941ae1243344b4668958cd1291ab938357268668938cd12519a2463504b86a0950d40941a8124334484668528cd0a319a13e3342646684a4cd09299a05e3340b4686530d0c2e1a214c3430a0668158cf82619f04433e03867c050cd02919d83833b068668138cd02519c13433408c66a070cd40a19a04200105e560d3ccb11c19623432c2706584d0cb01c1960342b0696560d1cc989c19313432607064c0d0ac1a1990b48321688642120c842215824f2b049663a170c74281582472b04866320e0c641a15823f2b0476627160c4e2818984c3130805608dcc38ae18715430e03061c050ac119984348308688610120c24981840442b029e602970c152618093c303298602060c040a15814b2b028e5fc4f0ac0a197d8382fb0685604fcbe49e15813b2f56945ead18bd49695813a2b026e5e08f8bc0949781212b026c5d4570ba8aa17513c2ea0305d4050ac09995804f2b00965c6970b8d2817195c2e32a056011cb782616f0442de0585bc090ac02196d9382db2685600fcac01d96b13a2d626c5ac0b8ac01d1580372ce49459c918b391f1671312ce05459c098ac01b16582c2cb0485600ccac01796293a2c526c58a0e8b141b15802e2b005656009cac01195ca4e2b94845724e8ae49b15c83a2bb0505720d8ae4169580222b62b856c550ac00f95a14c2b325856006cac00b95801300105c4ead789d5a9156024275494552900aa42613aa4627547c4ea8c89d4a513a94627527c4ea4f49d42f14f82c29f0484ea1689d42b14c84c2990885320b0a641213a85229627052c4d09d42714885c2910a85220b0a441213a84a28f0704ea118a30161460242750844ea0d89d41713a82d28049c500908a009d140136280074504090a001b14002e2750584ea0989d41293c13a27826c4f00e89e01b13c02e2750484ea0789d40e00082b26f6904ded109bca413794426f088474d788e9ad134a5c2692b84d25409a42e11d35623a6a44c84e09909a13203423a69c474d289762c12ec5025d2984ba5009742611d34625a2504b44908e9a112c13c23a2944ac9008e8a311d13e23a27a4a24e89449b11d13c23a2644744c49309d12613623a2604944f08e89712413c23a2444884f09109812203c23a09447e9008fd1c11f82c23f0404741188f01e11e03023a05c4740a40041391c1441ed6bc3dad487b52511a2401ed48c3da8f87b5190f695e22f2683da5688ad2e11595c22b2a03da558898a611314422625844c4907b4a91111382222684440d07b4a70f694a1ed28c43a4b0874920f69422192784324c08641e0f69362170783da4d4854240f685e1ed0b441694082cae10813420b2a04161408301a10601420b0803da1588182610304420605840c0907b4291009442012704024d08041c0f684e1ed0943f84d07f0200fe0381ed08c3ec1707d82a0fb02c1f60483ec0707b4210f683e1ed07a3da0b87b4130f681e1ee2583dc4907b40e8008230f869e3ca8e07951a0f29381e52683ca0e07941a07c34b1e24b83c49403e1a38ee1381df2403b84d07701c0ee0340f86863acd20759a20eb1481d62883ac1103e1278e624d1cc48a3988e87311b0e82381cc2743984d87301b0e60350f849c3948f03e1258e315c1c62a038c1703e12387c2431c24683840d06f9a48df3411bf69037c9343e1210dd1381ba2683740d03e11f87c23b1b38b03671406cca60d99401b30981f08dc6b92e0d72541ae25035c4903e11987c14f1aa2783544d03e0a58d225c1a44a03481706941a0d20500f828e33e53067ca20cf81819f0281f050c6701c0ce0340f827e1f04ec659270cb24219626c32c4b83e09d0c9a4c1934801f04dc644120c024a18048c3008f862d1c0c612818b288300538620920c40241874903005086009f0c01321802623028e86051b0c01300f826c2f84b05f00c0be0140f82661f04bc5d9270bb2421762742ec4d83e0970b992c1730281f04ac5c41e07c1270f82462dc8e0591270b224216447c2d4930591190b213a1672602c84d8590970b212d0f82442c49403e0278b003c0f80962b2970565280aca401592b82b44d0564a807c0471502a82a0130554220a80441500782a00b0544220a80240f808629c4c0528a20a513814b2602944d03e01f8a403c0f807627a9384f52109e93a14326027a4d84f49709e92213d06c27a0b84f41687c03a13b2602744d03e01b89b92813704823692846d2308da3e13328823653846ca108d93111b25225a5104b40a08d92111b05a25409046c1509403011b04c2360944841f09083212105c2420884841088d82411f0502360784709808e02411b0241f00d84502e08a0541140782280b04501208a01c0f80662224f04449807c02f1092742124d84249688483a10906c2120b84241107c02e10449c2089084109d0821360f805a1f007c3e00d87c0170f92481f21703f40a07c8540f90981f40503e42207c0130010441a69683d12807a0500d34ac1a692834d23069a3e0d34641a65783b09e0761340d32b41a65583a0a60741440d32a41a653834ca50721380d328c1a65083849806993e0d32741a64d834c9906985e0da0881b409034c2906984a0d70681a61183541e06983e0d306400207c2a92f067a440cf2481549482a9250552460aa47c1548c82a8ad063a500c72a01545582a8a50551460aa27c1544c82a89705512d0aa0bc17a0f02f41a05505a0aa0ac1721302e4220550520aa09c1541282d09a05a0380aa08c1541082c09e0580300aa07c1540e82a81b0550320aa04c1540780040d833a5e0674b414697028d2805195c0a30b80ce958280a60501440674a413a4d02741a033a4e06749412f16025e2804ba4c0974800ce9182509604a0180674841229702452a033a3e06747411a4f02341e033a3608a24011404019d1904412c0672b4108940210a80420500672ac0ce5281fca003f93807f0800ce5181ec9803d92807b0500ce4f819c9903c02c0670b40e89401d0a803a0500670ac0ce1281bca003793806f0800ce1181ac9803592806b0500ce0f819c1903381e06703200205c1942200125e0624880c4490009290301240024940049180091f02e1240024640b4110008af02b9440572480045481549200114a00228c0044f81449200113204f0580044981341600112504029c0944d0100a102013a04668008c4c01009b02214c04025c0804881000f02001d0022480041780f49200105a0354b806a9400d4a801a85003628006c1000d40a0010560300980601100c01601801c0020a405a4e00b41c00104e0282480501700a40a0140540020940425100849c0108440210700440a00840a00104601e05803c0700082100c9300190600340800640a00103e01605802c0700081d00893c0112600220f0044180010360092480121700340a0048540090980140500242200103200205c0040b40080f0019240030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 2905 bds_26 (dagTraceF m_26 s_26 7 f_26) (cur_26 0) s_26 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 608 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_19 : treeBlockF 608 640 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_20 : treeBlockF 640 672 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_21 : treeBlockF 672 704 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_22 : treeBlockF 704 736 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_23 : treeBlockF 736 768 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_24 : treeBlockF 768 800 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_25 : treeBlockF 800 832 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_26 : treeBlockF 832 864 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_27 : treeBlockF 864 896 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_28 : treeBlockF 896 928 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_29 : treeBlockF 928 960 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_30 : treeBlockF 960 992 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_90 : treeBlockF 2880 2905 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nj_26_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_18 (fun _ h1 h2 => treeBlockF_at nb_26_19 h1 h2)
theorem nj_26_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_19 (fun _ h1 h2 => treeBlockF_at nb_26_20 h1 h2)
theorem nj_26_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_20 (fun _ h1 h2 => treeBlockF_at nb_26_21 h1 h2)
theorem nj_26_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_21 (fun _ h1 h2 => treeBlockF_at nb_26_22 h1 h2)
theorem nj_26_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_22 (fun _ h1 h2 => treeBlockF_at nb_26_23 h1 h2)
theorem nj_26_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_23 (fun _ h1 h2 => treeBlockF_at nb_26_24 h1 h2)
theorem nj_26_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_24 (fun _ h1 h2 => treeBlockF_at nb_26_25 h1 h2)
theorem nj_26_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_25 (fun _ h1 h2 => treeBlockF_at nb_26_26 h1 h2)
theorem nj_26_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_26 (fun _ h1 h2 => treeBlockF_at nb_26_27 h1 h2)
theorem nj_26_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_27 (fun _ h1 h2 => treeBlockF_at nb_26_28 h1 h2)
theorem nj_26_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_28 (fun _ h1 h2 => treeBlockF_at nb_26_29 h1 h2)
theorem nj_26_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_29 (fun _ h1 h2 => treeBlockF_at nb_26_30 h1 h2)
theorem nj_26_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_30 (fun _ h1 h2 => treeBlockF_at nb_26_31 h1 h2)
theorem nj_26_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_31 (fun _ h1 h2 => treeBlockF_at nb_26_32 h1 h2)
theorem nj_26_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_32 (fun _ h1 h2 => treeBlockF_at nb_26_33 h1 h2)
theorem nj_26_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_33 (fun _ h1 h2 => treeBlockF_at nb_26_34 h1 h2)
theorem nj_26_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_34 (fun _ h1 h2 => treeBlockF_at nb_26_35 h1 h2)
theorem nj_26_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_35 (fun _ h1 h2 => treeBlockF_at nb_26_36 h1 h2)
theorem nj_26_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_36 (fun _ h1 h2 => treeBlockF_at nb_26_37 h1 h2)
theorem nj_26_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_37 (fun _ h1 h2 => treeBlockF_at nb_26_38 h1 h2)
theorem nj_26_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_38 (fun _ h1 h2 => treeBlockF_at nb_26_39 h1 h2)
theorem nj_26_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_39 (fun _ h1 h2 => treeBlockF_at nb_26_40 h1 h2)
theorem nj_26_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_40 (fun _ h1 h2 => treeBlockF_at nb_26_41 h1 h2)
theorem nj_26_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_41 (fun _ h1 h2 => treeBlockF_at nb_26_42 h1 h2)
theorem nj_26_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_42 (fun _ h1 h2 => treeBlockF_at nb_26_43 h1 h2)
theorem nj_26_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_43 (fun _ h1 h2 => treeBlockF_at nb_26_44 h1 h2)
theorem nj_26_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_44 (fun _ h1 h2 => treeBlockF_at nb_26_45 h1 h2)
theorem nj_26_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_45 (fun _ h1 h2 => treeBlockF_at nb_26_46 h1 h2)
theorem nj_26_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_46 (fun _ h1 h2 => treeBlockF_at nb_26_47 h1 h2)
theorem nj_26_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_47 (fun _ h1 h2 => treeBlockF_at nb_26_48 h1 h2)
theorem nj_26_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_48 (fun _ h1 h2 => treeBlockF_at nb_26_49 h1 h2)
theorem nj_26_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_49 (fun _ h1 h2 => treeBlockF_at nb_26_50 h1 h2)
theorem nj_26_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_50 (fun _ h1 h2 => treeBlockF_at nb_26_51 h1 h2)
theorem nj_26_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_51 (fun _ h1 h2 => treeBlockF_at nb_26_52 h1 h2)
theorem nj_26_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_52 (fun _ h1 h2 => treeBlockF_at nb_26_53 h1 h2)
theorem nj_26_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_53 (fun _ h1 h2 => treeBlockF_at nb_26_54 h1 h2)
theorem nj_26_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_54 (fun _ h1 h2 => treeBlockF_at nb_26_55 h1 h2)
theorem nj_26_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_55 (fun _ h1 h2 => treeBlockF_at nb_26_56 h1 h2)
theorem nj_26_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_56 (fun _ h1 h2 => treeBlockF_at nb_26_57 h1 h2)
theorem nj_26_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_57 (fun _ h1 h2 => treeBlockF_at nb_26_58 h1 h2)
theorem nj_26_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_58 (fun _ h1 h2 => treeBlockF_at nb_26_59 h1 h2)
theorem nj_26_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_59 (fun _ h1 h2 => treeBlockF_at nb_26_60 h1 h2)
theorem nj_26_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_60 (fun _ h1 h2 => treeBlockF_at nb_26_61 h1 h2)
theorem nj_26_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_61 (fun _ h1 h2 => treeBlockF_at nb_26_62 h1 h2)
theorem nj_26_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_62 (fun _ h1 h2 => treeBlockF_at nb_26_63 h1 h2)
theorem nj_26_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_63 (fun _ h1 h2 => treeBlockF_at nb_26_64 h1 h2)
theorem nj_26_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_64 (fun _ h1 h2 => treeBlockF_at nb_26_65 h1 h2)
theorem nj_26_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_65 (fun _ h1 h2 => treeBlockF_at nb_26_66 h1 h2)
theorem nj_26_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_66 (fun _ h1 h2 => treeBlockF_at nb_26_67 h1 h2)
theorem nj_26_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_67 (fun _ h1 h2 => treeBlockF_at nb_26_68 h1 h2)
theorem nj_26_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_68 (fun _ h1 h2 => treeBlockF_at nb_26_69 h1 h2)
theorem nj_26_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_69 (fun _ h1 h2 => treeBlockF_at nb_26_70 h1 h2)
theorem nj_26_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_70 (fun _ h1 h2 => treeBlockF_at nb_26_71 h1 h2)
theorem nj_26_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_71 (fun _ h1 h2 => treeBlockF_at nb_26_72 h1 h2)
theorem nj_26_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_72 (fun _ h1 h2 => treeBlockF_at nb_26_73 h1 h2)
theorem nj_26_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_73 (fun _ h1 h2 => treeBlockF_at nb_26_74 h1 h2)
theorem nj_26_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_74 (fun _ h1 h2 => treeBlockF_at nb_26_75 h1 h2)
theorem nj_26_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_75 (fun _ h1 h2 => treeBlockF_at nb_26_76 h1 h2)
theorem nj_26_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_76 (fun _ h1 h2 => treeBlockF_at nb_26_77 h1 h2)
theorem nj_26_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_77 (fun _ h1 h2 => treeBlockF_at nb_26_78 h1 h2)
theorem nj_26_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_78 (fun _ h1 h2 => treeBlockF_at nb_26_79 h1 h2)
theorem nj_26_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_79 (fun _ h1 h2 => treeBlockF_at nb_26_80 h1 h2)
theorem nj_26_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_80 (fun _ h1 h2 => treeBlockF_at nb_26_81 h1 h2)
theorem nj_26_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_81 (fun _ h1 h2 => treeBlockF_at nb_26_82 h1 h2)
theorem nj_26_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_82 (fun _ h1 h2 => treeBlockF_at nb_26_83 h1 h2)
theorem nj_26_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_83 (fun _ h1 h2 => treeBlockF_at nb_26_84 h1 h2)
theorem nj_26_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_84 (fun _ h1 h2 => treeBlockF_at nb_26_85 h1 h2)
theorem nj_26_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_85 (fun _ h1 h2 => treeBlockF_at nb_26_86 h1 h2)
theorem nj_26_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_86 (fun _ h1 h2 => treeBlockF_at nb_26_87 h1 h2)
theorem nj_26_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_87 (fun _ h1 h2 => treeBlockF_at nb_26_88 h1 h2)
theorem nj_26_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_88 (fun _ h1 h2 => treeBlockF_at nb_26_89 h1 h2)
theorem nj_26_90 : ∀ i, 0 ≤ i → i < 2905 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_89 (fun _ h1 h2 => treeBlockF_at nb_26_90 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 2905 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 2905 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := nj_26_90
theorem lb_26 : LowerBin m_26 s_26 g_26 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaa5555aaaa5555
def s_27 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_27 : Nat := 0x2151500221555
def ep_27 : Nat := 0x20004000000000000000000002000000220040000204040000040000021010002210000000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaa5555aaaa5555 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_27 : KnownBin bds_27 := by intro b hb; simp [bds_27] at hb
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_27] at hb
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_27] at hb
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0cc0e5832c0940ca0240520090047063811c08c0c6023011808c04409f0cf807c03135880c405e12f01780b425a02d000d8001 0xe0483e9007918068341b068360d064980912c16250264f03c98071201527c284c84897089221003a1a0549527122422247c428c880968e9251c07a340e8601b0b8350c068160b828168413c072680a130102252b4fa06973ed1e6da1cb24f954972291e4121c5a3f8a4770e8de1119c194f82296f651dd0a1b813f6f276dc4dd9c99b312f62256b649d6891ac84f58096aa11d4821a883f500769a0e9281b9983631066600bcb4171582b2a04e4e08c24110301f030360405c04098001f 13 8191 6 63 10 1023 19 524287
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02f1b4ac1b02b1a4a90a067190d7d5c16154541501043c4e1344d0340a324472184510c82104401 0x7c8d1fa447a4c0da30748c1b8341c091b9201c481c2306c111a8249092a3a468c8f9923d8a4f97939884ca1931804c1e12d76495c82968085901c140c0c92c5e4e97136584b8512d360d1601c160f0513c5213140442c09132382a090a034260911a4c240d0c824200d07834 10 1023 4 15 10 1023 18 262143
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x90c8240ef743a1d0e874369b0d86530572b15825120903d9c4c4592c144a0421c8e01c01 0xf030c2d630350bed22f340ba0f2e0303a082ba5cac942a04ca611278348c510c9309e0da30359c0b8d022989325a408c0e0b120844c2492482480c93c7a8f0d9342c492123a828d9e92d22495d02970085f120 9 511 3 7 10 1023 18 262143
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f0f0c6c0c0c0c0c0c0969090897a71707069686160602f212019180a080100 0x205ae403507f4b8fc941f42e3e0507a298f2511e09e3b93476030ea051c890398387106872110d81a1a8346d2b8d8551ac9e3513434088d2061a00a1003065068c80618c0a0f830 8 255 3 7 10 1023 19 524287
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8f1e2d9d8d8d8b5b0b0b0a99a918981808056424039232019030000000000 0x13a482781c4e0342604134d2265a24c048970884a0824c1a4a05c920a0480c08c101f8348f6b91cd50f022468388c06844080bc160d0201b0691213220201d83419240420c2181442824 8 255 3 7 10 1023 19 524287
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e31c30341 0x920d2911c51a3448089440e2841a23834 6 63 3 7 10 1023 19 524287
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_5 (Nat.sub p 160)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x1d3e8638a18d28438a10d0074b01d1e70389d482703401d0e5f4897d125c4897110064f0192e485c930d248500191c06438cd7233548c0e23034018fc063b881322040018de14288509006330153c054b7cd71f3507c971f2507c171f0500151dd54c75511d53c754d1d418750500543710e1c920710d0053f014ec053768571a154684f1a13468061a014014cc052f650d18c1863050052b5cd6173505cd2173405c0f170300149c05230113c044b569715a500111d4c4c531100443010fc043b4e0d9382e010e92e4c4b900043749490d24a34918d23e344f8d132344c5063a418d8d1303d910fa343d4c0d12d34494ea30340a4d63037480d44435090d021010d8c81c010cc042f2e4e8b936010b8b01c010ac042728130a0440108c9a380a9382a42239302a3e0a8c8292d1e9007a300a494283d1b0d0283a194c028360a0d459280d4f83532134f0352e0d488341d0e4c039200d05428340a0b8282d010881d3c074d0041f0413010440106c04170104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 166 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 166 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 166 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := nj_27_5
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaa55555555
def s_28 : List Nat := [0x55555555, 0x2222222211111111, 0xa0a0a0a05050505, 0xaa00aa00550055, 0xaaaa00005555]
def g_28 : Nat := 0x2002a15151555
def ep_28 : Nat := 0x28000000400002002a00000040000200080404040000020020101010000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaa55555555 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_0
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaa55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0064132018c1be25f02f817c0be05f02d896c0b40d612b01541a80d4029834429c1ce026833019804b064851838a0ab680d4001 0x80d701f3500069701e2500305100b2540705301b1440024901745805914001a4c054900051340109101315c048550009240385000d1340344c00e2400304d00f2500025400b14001c4c0061340184800723001451008240002500041300020b02225e0849681d2560689481924e0609281424604490801a3e0068e801a360068c81015a0285580914a00c5180193e0064c80092e0024b40202e0020b40201e002064008120020460f34f818d2dff34773cd0c01a4f71092c01a476f090c01a3f6bc8ec01a3767c8cd9814f63c52d7e14759c50d5c13f5384ed2d1374404ccf312f3484b80192b00649cae1231bc4886704f00212c5904700210c4903f0020ec360370020cc0182f0020ac0182700208c2301f00206c0101700204c0001f 13 8191 6 63 11 2047 22 4194303
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408408218017a37a07a07814984614604414214204013e13e03e03e03e03a238138038038038034201a000000000000 0x1e8903c134016a0ecd00042800a4c908bd1d16a1a2b3f4527c6b4e8d5805a700b4d0349a069240d2281a417229aa0524a0a2b81410325c06489b8270084d6e07c020e404190083101248d094004923124001290b053158a2009384c2b894551a92d3325664494c09180d1f01a325e2bcb856968ab2a1525229ca052938a3241420327c064e80c9b019320125c024b40415008290404c02084100b00815 12 4095 5 31 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9819239209209016185e15c15a15a05a05815805615605415024a34a04a04621781601601601601600e40e00c1082004 0x5f134018a178d00042800b5c018bc0317731aed5359866ab88d4709a6dd345034ba069640d2a81a51b82bab8564e8aadb1510325c0648ad02f0085db409c02124042100841016894cd0005a451134a0241408d289a24f120a68a9484e2709a01a4c964816116aba2b5635eaa6b550d5a69a900b4e0169a068f40d1c81a3503462644f6609cca13548262064b80c910084a01092dc1180420b70360106a0697231284515c882a0f48d1e1a241120768a802d12109c40134 12 4095 5 31 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8164032018c1c606303103706b805b06d816c0b40da0291096d480a305102880440220100421810008003821420220100080001 0x7c144790147c134791347e2447d15c7b1547a13c0081878014762387324c7524e742427223e7123201926009250182d01825ac34faa34ba8347a334301a4f01a4e01a4b01a4701a439f24201a3f01a3e01a3b01a3701a33952329314f9114b8e147861438413f8213b7f137771330192f0192e7012d0184f0084b01847008430183f0083b01837008330182f0182d0082b0182701825008230181f0081b018170081300c545334000b5c01a5c6925000c5e00c5d6e35d6d3554834d6c3496b3454d34101a4d01a4901a4501a412214d6a149681452a1410192e019220085a008595a056008515a04600845602345f344641205e45400b54651386313460120 13 8191 6 63 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4701bc6d2b42c1b02b1a0dae681735c1615816049102401003c4f03c0e12188014c501044010004 0x71a4da3001c713449260124d2349846936d1264924b8249e6953ad1a71274b24201c7c038f6149ec01357125b02494021c804310185a03096512800e4c74481244f0072e482508f4811a5022c9a440148b28910512352a4614c8a289124f0020c4381485480038f1c5184193c01c990290201183f130 10 1023 4 15 10 1023 19 524287
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81dc02e01700b025706b815c0ae056069874c0a6053027893814d426011868c0401a000d8a6423201804b044452008f0470200e 0xc125001950bf140bd14cbc14400818bb01401938b6144b724001940b5130b315cb215400818b10140093401b5ed135201b4ed0342cf25ece25acd256ca252c924ec824ac7246c424201a3eaf23d7023c01a3a01a3601a35c315ec215abe156ba152b914eb814ab4146b01420193eaf13d0192e0192d0183d018350182d0082901825008210181d008190181500811a2250ad24801a449e240ab23801a34a734001a5ca9250a12409d2309b230a51349a120a534499120a745401a3c96230a6138a413401a449b23001a4ca234da134501a4e01a4da023e962329414d8f1457412d9012500849008410182d01825 13 8191 6 63 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60d2067093419614b025032418e147023811423d39c08d046412c19408a004c11c28d04506202100070410a0410200100080001 0x73259b64e379ae6eb54da290e44b364966db44d8259b28d3611e6d24cd7278e28f3509e7934ff1697e0d1fada180e4f01c960391c072180e3f01c76038dc0719f414fe2297c251f7ca1ee13fd6277aa4df4c9980d2f01a5ce04b406278044b0188e0110c061f8043b0186e010cc06178042b0184e0108c060f8041b0182e0104dd11e60934714796e4d1d1204923c01c6803490072e48250c0289989332d2244a3cbf2a803491c51841a3c01c6803490072640a40b62698c973152a3d23cb52880349006a460134 13 8191 6 63 10 1023 19 524287
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045021850428204005f04ec37603b01c845e22e01700b0254128092089003c31c08d044882010c106002821010410200100002 0xfe14c7e8a23508e003268d91207c9223604c1ae4800194c7c09e3d8571ea2a90d25e8612d42c95a144a50724e8312541491a0848401a3e5791ec0c57a042b4ff1567e0a93ec539f4294f71467a0a10064e8032720193600c992bc4c4e02600192600c928060b4010520182500410806074010320181500408bbcd01dc2709a12c771a22644b1de8a8ed1387609a1d84b1ce270ea348749a2398560ea258e512c739a23904b1ca468e424c7312e38c4f0e8478e013c 13 8191 6 63 11 2047 21 2097151
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a07e67e07e07e07837807807427027007006c26c039a3613412a52812612412212011651411211010c20c00a1062003 0x8b93d8993a8f9368f1357a92e629228e15c8d94c8d12c8b954005443d13000d2c89954005248b24d8924a95246942457a23e622329395e9315d9295c9195a91156909558e9548c9528c14e8b14d8a93e00d3a00d36581328a12e8912d1201d0041988815004113b1208093487b48873448015400d443a92060a3c00d5c3a130399207c93484b5c843547c14400d34391205ba3c00d4c389307024800d447292080a347214071a5000d5c8014c 12 4095 5 31 10 1023 20 1048575
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0cc06115080820bf09f02ec3740b809b82d426223101784b815c00e806823401418a004042000e08508280101080010c080001 0x268268d813c9f9a54f8d1a76295331469889f4b04ca7a25c811221880e82005676481383444c89026848270461361309a0902684826c488991304d0904d08d132281393509b9224d45426626000a4c988a0002532988bd4b45aa422b51d14a8c6b543356979a7450d368449c01a4d00d264189240348b41242a0120cf0902742b532156980a74605366027d2f139950994a04c5ee25cc7122970268021242808a008411800e80c056402892c2408f8aa4ac5323c2a92914c920aa3d84b98c245241548e0ae45c5322625920130 13 8191 6 63 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa62a607787417407217016e16c16c06c06a16626225e25e02ba2a02622602602601e41831611601410c40a1062003000 0xd413c00c9059916aca8ad6435eb11ad584d5abe6a55034e8b1a68068f6bc47201a3582118d6052aae293301468b0a0cc04daa426afb12e648910640f4010735d03500418c68492b44a12b134948a24685228a28801a4c5b92020c4c0032591c15c920aa56c96ab24ad5824eab926cbc91624484fa23e6411955857aaa2b554156a98a954851a5e28b5113e00c9d0064d9702655012e890968c80b41204a2801d0040cd3c054010234d24800d22006972944a14905c004285111528a689391349f9204e04d28a6a1443409f1184dc5116e49801a4c988a635c4f10226001920 12 4095 5 31 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0e81e80dc3dc0d42d40cc2cc0c81c02c00b43b40b40b01b0098690290090088288021a1c11811411400c20c0081002 0x60117ad68bb8e35db11acd20d571a6a38c34dc51a2e24978034ba01a5c8612c806957104a587251c192860457af02bb8114ec00a4dec50af22835913a9909b3fc4b99a2457f05d0042c874154010a23301d0500adc04d2fa4a17c15cb789a5e8572dc28800954b88a2514511fc25ccc122b88ae46c532d425970140b88a6da852ade28d6e1457e89732c489122600192cb50a2002492ee4bb6925abd92b5e4955f847cca232bc0af5dc576ec29d7514dba0a654c52ae628d72145b68a246450ad827c0193a00c9b2e84cad625d6912d1500e802066d002a008118d9a2580d02366916323800d1a4e04d2c08a939134 12 4095 6 63 11 2047 21 2097151
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xba1b81b61b60b22b208388017e17a27817807427027003da3c03633413212a42812421e31e01c11a106a060022001000 0x2388a9603408e1ae3804f0032419145ebba2ee78d773a6ab4c34dce1a4e6cd16be68201a4dcd124806916144839715acb0ace0455aee2a381146ca8a2c0c4b99e2442204d00424e64114010837c144bd0aa006971824a11a138490980064b23629945144cb92f658977004ab69252ad9254e891a0447cce232ca8ab6005572829d5514ac98a348c50b2427c0193a00c9b3084cb2225d6912d1a8168400945c03a00819c800a802047168a9243549c89a6189427026924450c59a06149026e268c135c00d2e608571c62789013000c904d84d1c82998634dc29a2e0853afa2855a13a9a89b6104b9202443401d0780a802d73042a00095c 12 4095 5 31 11 2047 21 2097151
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ee1b5db40b02ae1ae0ac1a82a04a00a00a00a00a0069c6426025c25c05c05635605415024e14a23e63c13c03a101d 0x6091870d177848aa01b5ddf9ad006d58036aa01a5e00d2ef0493b64495c0246d19210068fb7e47a0193e00c9c8064c9a22629f13085096ef84a77a24aba1210042c8021440305a0082900c12802084034b9b924cdb89a2684836e48899130dc9aa006d1370291b6144dda2d6e91580369c01b4d00da2e88d0b6a4bdb425ad992b6c89480348c01a4500d1f6888f40327c0193283096ec44a76024ab8121004248021040307a0183500c168020a40304a0082100d222784c3524809d13000da427048136261a7124d28122684834e688991204c010694d112e041a94544b0986a04a34c24800828d20120028d16e461ae45ad6a2b006d374469401b4600da2eb097b564b5aa256d19290069380349a01a3ed111e8064f8032720193268098a544c20825ba1129d0092ac0484010920084100c168020a40304a00821 12 4095 5 31 11 2047 21 2097151
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1b82b80b61b60b41b21b01b00b00b00a6592a9209015bb5a05625415405214e24644604604600fc0a2062022020001 0x2684b3bc6889912cee1a2768d11344689a234ec11ef5c8ebac46dd5235ea11a78cd37c4695e1346f01a2f7cd13ba25ced129ed891764487a6241d1454fb22efcd16bfa8adfb455fc22a7dcd7bec6bbf534ef99a68068f7e247201a35d1918d7c4f7de275ee139f609c7a04dbc826bd21348c898bac4b9462444d03d0041cf400d40106201a5ce61267284d134241ca3444c890731150036a9cb138e489a7391779a8aa01b5e00dae806d577e6a401a5600d2af2093b68495c7246d59210068fb7e47a0193e00c994304b78c253c512561090802164010a20183d00c1a8060b401052018250041080695144261a924050898006d714024000a34 12 4095 5 31 11 2047 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8382e0362d8360a769098e6094623845e3745b26c1b06498160153414f13c0e12cc921c86114405 0x3fc6b9e1134fe1ae7804d3f469df934df911cea48c6c027bf013af589b79c4d7be268ef12e5389114c0f7a206bf4454005aa78c4d270269f4454005a27884d1dc259f24547689629848270269f04549c89a7b44b94c245ea130f51a2760933ae479eb454f192e78893234479e9130f3118798d13ce8a801a3cf29184e0d13b024138344eb890758483aa241de12e77094f7048bb4243d4120 10 1023 4 15 11 2047 21 2097151
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1ac1d40ea0350139c9a0cc065832038e0c60630118054e28093049414a02309180023 0x2b44c11c15c82d179f645d838d6a0d359814d59f6351814d1a0c345738965c325100693613249006915b22416785758c15553053612149844515531413c84b8ac1221b81746105512013400849840114008417f8d11fc3547d0d01f44544684e1391342ac4c11b14c83917a0d45d811155f3452830d5a0435582cd39f334d6ec925ae2410068f60a2390068d5ab231598535461455884f6091398204d5231313c44b8aa1221601343e0451540f40083981c0d400831002d71f434c002d71f434c2a44c1241545145120445e7d51760535e7dcd760534e810d25fd3427ecd05f8340006975b425900695603251734925c22416e88e5ad23180857555159520556011516745358a1455944f5431353c04b8a81228001740085910c154008511b41345d04515c0f43a035 13 8191 6 63 11 2047 22 4194303
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_16 (Nat.sub p 512)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x84124c205261028b08045005a7c0f17a078bb03b5681da740e8e6072730393581c1a802d2e0069d0034980128c00576002a30005d005a3bfcd71d08acfe35c7422abf2d39f969ae8454741af3a0d75d069cfa454741a6be5151d0472f84547409d3a04e5ed25ce81387a62a3d4d11e9260e81367962a3ccd11e5460e813574da6ba6d29d368ce9b4574da23bcd11d325cee34474c913b4d11d3242ea23d7511d3a88d9d446aea23474c903a04d1d18a8e8035005a1b8b175c58aae4c547249c394d11c9268e2a4e7152338a4a5c524a00a4b6f62eb7b155bd49cdea466f51eb7a4a5bd24a00a436c22d361159b66a8db1486dd2236c511b04bcd825a6c12b360949b0252d81250051db41169a08acd025e6812d340959a48a8d212869da2348491a5688d2024681293408f5a0252d012500519b32d75996aaccb49665a2b329259908a0094f6412f320975902acc814e640a33204f99025cc8015004a5afed757f6a2bfb4d62da02fed157f4bcbfa525fd28b08d358468ac212e5fd283045417f29cbf9495fc2e80251d7c4a0be15c5a12b2f4571684aab415e5a0aead05396829ab414c5a0a32d05156e29ab81405b8a32dc51568288b413e5a0972d45116825ab4015004a1abb1695d8acaeb5e58d1c2bad695d6acb0454575a92ba8e55d06a0093f53d2d2b49414f4aca7a4e53d26a9e5794f2b4a795653ca929e5194f27ca792e53c0a8024ed4d4909745e4ba2d292941490b8974564ba2925cd69446a0a23404b9ab25c9392e484972414f5a527ad193d25c972404ed2025c569336a09c2304cd2226c911332a09a2344cc9825c559312809713e4b89ca5c1340126e95a404aca62229192929888a45444af222575112b892154444ad222559112aa901304789b23c4d5112a88d15c468a62344b1112a48894e45caa2225351127c8892e44caa2224b51102a00933439a421cd10f44bc7a25a3d12b1e8949086b8843543d1271e8928f448c7a2423d0af1e8569014688014c3d0ab1fa530fd2887a1523d0a71e8528f94887c13c3d0a31ea570f52a87a142004979a6d3cd369669b473b22a1dcd10ec2707613434da19d2d20e96886994f39da21c6970e54687224c38c9e1a652cd328e7013c34ca19bad70dd6a86993f36da21ae930d94686c23c35c9e1a64ecd326e6a13c34c998024b8af6a457b422bd2f15e968af4ac65a4c32d2215e948af49c57a4a2bd2318a970c54a857a422bcaf15e568bf4a0601342fca015e558bb2985d9442ec0a15e548af29c5794a2d52016c510b5260579462c4ae162550b1028579422bc9e80248cad4903834f2ad1c0e0d2ca94a0383472922a1484e0a5688521341c1a1940d34a068a5023e1c12112cd289668c4b24e25da21348d0972484c23425c1212c908704644a2501c0a79244f07029647a5023d200e051c874a84394c22ca210e510872784414421c0a0e050c854803813f20c9e0e04ec80480402301c09b8f0910782b83e1341e0aa0f04f0792683c0141c0998ec8e07149c38a421cd260e28f8714643812d004910d0d74686aa343491a1a28d0524694a034145004278b4d74632703212018c9a0b4d445a69a3012017c9a0bcd005a68a2d15d168a88b41380108e2545a12a2b094d784a6b42535613a2a09c4e04f6882823413c9009c4d04a6a42513912d200944d40107e1bc5e0de2d088940442b8221500de2b0804e041240201340de2906ed683d2401e1340eda006ed583729a1b9410dc1f0020dc244b41a2500912b0489283148012246090af048568242ac1594c0aca20485482429c1214a090a304a570252a8121420040f804978024b40f35c079a803c940024ac0d94c06ca20049480249c0124a0562c02b1401548001246048ae024550024840115a02d280189000d2600613402ca000455802294022400151800c4800528802130008a30040780102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 532 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 532 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 532 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 532 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 532 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_16
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333cccc3333cccc
def s_29 : List Nat := [0x1111444411114444, 0xcccc0000cccc, 0x3030c0c03030c0c, 0x3300cc003300cc, 0x3333cccc]
def g_29 : Nat := 0x1113040c1133044c
def ep_29 : Nat := 0x200040000000000000000000020008002200480002040c0000040800000000000000001110040011000440
theorem epk_29 : ep_29 = edgePack 0x3333cccc3333cccc g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_2, s_2, 4, g_2)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_2
theorem sub_29 : ∀ b ∈ bds_29, 0x3333cccc3333cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd61eb03485a40ce167033817c8bc0de02e83701b21cc365832c08a3450228110188043060070007c13c09e00ec17212f280dc001 0x142900c2c101003131d0809938241036971a4a891486494014908060c0280612030d0185838204d220c0c01848b34a55a3288e524620536029a830f500740c36061a830d0185c2822061a204e80a6c0c36061a9e0b8404462401c941291062700c241d1a03090646018340690034c030506a4a2d23148f88464293a029b080e8206c0c2e0616e8d3f16978347ada1d293e84971a478921be8fde476e2375d198153c0a96054702a1814fc0a76893a029b814d80a66052f02958149c0a460c4f06258311c18860c3f061d9c0e8186e0c360619830bc185c0c2b06138308c1044041f020d8105c0826001f 13 8191 6 63 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0bdb1b0b0b0b086807269686160602f28282805 0x58a4664e00a699038061a2a4e2f4717234b49c014d2c0700c34a82403110d06060209dae4cd400ab92950062e48140b0410938029a400e018685020 8 255 3 7 10 1023 17 131071
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x74fc938c838074b0747b238b234b138b0380743a848064f064b935c9350915090500647064381388038063f063b74400637625c62546128602806334b4a4b464a394e444a31053a3d3a3c2e043a0a4a32400a460a3e26440a321e341a30093a083a0c2808360422001f 6 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 53 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 53 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 53 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 53 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 53 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 53 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 53 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 53 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x33333333cccccccc
def s_30 : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def g_30 : Nat := 0x111311330404044c
def ep_30 : Nat := 0x20000000480002002200000048000200000404040800000000000000001110110004040440
theorem epk_30 : ep_30 = edgePack 0x33333333cccccccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_2
  · exact lb_1
theorem sub_30 : ∀ b ∈ bds_30, 0x33333333cccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0028009f061d886060c38205fc37f01fc07f01fc07721dc07701cc47301cc0508d3c14f013814e013804e013804e012454708adc01a8001 0x81401a3e02a320095d1c15a00956009550093e029320085e0085d1e04e0d04a1d046030420283e0283a02836028320182e0182a01826018220081e1c01d0094c0095c0085c1604c019341315c1804c040141635400b441524802a44141480194413058040481103c028341002c018241a45a1945602b4902b4101a4d01a4501a3e02a321715a009560094e0094d0094c00945021420093e029320192a009261205e0f05a0e0560d05200846008450283e0283a02836028320182e0182a01826018220081e0201d0084400b480603c028340502c018240401c0084c008140b45a0a45602b4902b4101a4d01a4501a3e02a320094d0214a00946009450905e0805a07056030520084e0084d0283e0283a02836028320182e0182a01826018220081e0201ded34fe534bdf347bb34302a4fb524b02a47b024302a3fa523b02a37962330194f9214b019478d1430193f8513b01937771330192f6f12e0292b0192756123231220084f1f04b008471b0430083f0c03b00837010330082f0282b00827028230081f0181b00817018130001f 14 16383 6 63 11 2047 20 1048575
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41ea03483a40ca2630b1818c0c40e203101841b635b02c07600ae0d702989442a205102803400a004f0648c72d3801810c00018 0x1fa580392016447a4f00e5805951da4872501b93468061b94468511ca5470531b1446a4f19818010518a40058f00e305e4f0164c039016a30564c149444c06149344c4d15a445457141544e4f1281801052a34fa6d2e8b4798d0c164f0592e524a0591c16460590c163f058f8163b058dc1633808c9f14f7852dd1476450d813f5c4ed6137484cc0d2f034b80d2d0113c144b0111c1443010fc143b010dc1433010bc042d050ac04270109414230107c141b0105c1413444e00d34301202038038f8163201578055d01554e1522e528054601158045542138784a401184042050f8143a050d81432030b80c2a030980c2201078e01d 13 8191 6 63 10 1023 18 262143
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6063031037c3be05f02f816c46743301806b825c02c09600b00560aa0518e8813051800b8258124212009004802010e0801c000 0x2e818039001540b84c2d15cb2552c01801053735a05d58174edad080e5ed89680e56d69480e4ed49280e46d09080e3e038f40e3c058e80e36038d7395ecc56b2156c054af94ebc52ad946ae5080d3e034f40d2e054b4043d010d4042d030a4042503084041d03064041503046aa48059124a30058f22a30059729250904c23a308c9028238058d279389c4d26838010d00424059181645968fa2a327e535d945034b40d25010b40425884d21a34849101634904d2383888492182805902123092d3a33428a92a0a46058f8163d624f56935034b40d25050e41431010b40425 13 8191 6 63 10 1023 18 262143
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xea07017705b02d21e90318d25a9204902481240920490218c7273411808b044841e18e0448a1c20e007002841400a00500088001 0x4013c02a68fe4b1f80c0041427260034b002923c81801a98f24b0020a00d3d79274034d8069a80d2e6924403935ed2500e4601c8a038f9a1194215e822b502559f4a900d4e01a9af84f80a9d0153657264034b9ec968041d7a03403065e00c00c160082a010500608b9a3802c68034e1c89a3883800868ecd3dd5a5ba347706860593c0b258164702c86058fc0b1d8163702c660353c06a580d4701a86034fc069d80d3701a66034bc0a9700d2d0089e0312c022380c430087e030ec021b80c330085e030ac021380c230083e0306c020b80c1301c78034d0071e00d343d47805490d51e01634652a805490bd1e0163402a48ba4d09d1e2e14402a48d20a0021200e4802a900554194a03194c62288c2060020a01538 13 8191 6 63 10 1023 19 524287
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2f63f60f60f60ec5ea1ea0b1dae1ae0aa277a7607607227014564214203c33c03c03c038205a040040002000000000 0x421209f03802b509e340411209c23c9b128019249a0280082400a34a445ea245202b4d9834a02b4602b45a125ea025a9d2569925202a4e02a4d02a3e9823d0293e02939029326d131401300192d97129019255712102849028410082d0282900825028217f1383d1300192c01a5e01a5d01a558e2528c24a01a4601a3e6c23201956019559514e8914a94146821429313e0293a02936661320192e8e12d01829018210081d018190081501811351300192c0092401a5d8e25a01a5601a5501a3e6b2320195e0195d9114e8714a901467d1428f13e0293a02936601320192e8e12d0081d0181900815018117f1248b24802a447f1482f1300192c8c25a01a5601a4e01a4d01a457b24201a3e6a2328a15e8915a881568715201946019458613e0293a029365e1320192e7b12d01829018210081d0181900815018118301800814 12 4095 5 31 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90024008b159e467019c06119840610111d440110043050c02d58b012c00a822904a40260c9802504940250025c080418202100800104001 0x423cbe12802924bd02801824d945dd745add456db455da35ed935dd834ed734dad249a224102a3dd623ad5239d2238d123602a3502a34992310193dce13acd139cb138c813601935019347d1317012e4c1220083dc303ac2039bf038bc0360083500834030319c238ba138019344b120b90380083402b5e02b5d02b55b2352ac34a02b4602a5602a55b824ea924ab7246a024202a3eb223d0293e02939029326e1314a1300192db6129019256612102839028310082d02829008250282100a3402b5db235a02b5602b5502a5e02a5db424ea724ab32469924202a3eb223d0293e029320192db112901925601210082d02829008250282102a4402b44ae0489c2349c248ab1480194402b5caf45ead452ac35a02b5602b4e02b4d02b4598342aa25ea925aa8256a725202a4602a4502a3e9823d0293e029320192da6129019255e12102849028410082d028290082502821491309f244471309e25402a4446130a30484513043120 14 16383 6 63 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb858ac159ac546a1428ebf1f0f87531580c04ea61308a44220ca6030180c036180c06006 0x379ae60038dc6b801d5003a26083802c69a04e3289a63838be068e64f1409800d2c4f241a84bb4c914e23ccf25192493181401424d04719e8d0069a62838bd069984b93c913fa3cca25192493101400c24c16998e8e3191a62938c4268010d305a560346ae473468c5c49726922 9 511 3 7 10 1023 19 524287
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a60a60778741721720666660660660378341321301300300018 0x55130e945ed945dec35aeb359e4356d9351e4346ea34502a4df024902a45a7241af239a42310194def14901945871417612e541220084dee049008450d041de344dc3549c23802a347f138019340403800834ec45eeb45de3455d7452ea356e3355e934ed734d02a3de823902a35a02310193de713901935821317512e531221a0490b0410083de6039008350803100b5c00b5c52130e345ed845de435eda35de434ee3349dd342db34102a5da925902a55e22510195d8915901955e11517412e511220085d0f05900855e0051190390a031 12 4095 5 31 11 2047 20 1048575
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_7 (Nat.sub p 224)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x77249ee293dc12405a7f345ee68bbccd5b99a773239e6273cc0e405a5f034ee0693c094780a8f00510168fbcd72f22b6e35cbc8ab78d7af1aede34ebc69b788eaf11ce992ed3245788e2f11b67a38cf469784eaf09ce612ebc271924a324925e136c4471888d3109c62134bc075780e701a560346bc0717a4a2f4145e03601687724e2e41c5b24eb648d6c4a40525d8a4eb148d628f6c49480a43a68bd5c1229a295335aab2914c97a992d53256a64a54c4a4051dcbc5ea30912f14a5d2f4ba5a9f0713cd025d2b4d23c9a251340a25d294ba3d97252028ce4ca7499469327c0252e38a7471468e27d1c4b404a1c325a8b4910c57a18ad43156862a50c4f8049dbc15e83030f0569e0ab3f13c7e258fc061e0a93c13e7825af0069e49d3c01801266e0d3dc1a5b834771470e24d1c41c383430125caed695da12ba5a574a4ae929a4142ba42572bcae56994a02b95661298c2511840c2b9525729cae529740c2e1305728cb057160aa2c018572840248d55241234f24696a494091a3a6a384d2709a4d1341c123434b47c4892905a7239344707082d0905252192443050848c10523122323f4b04853cf49e1214b3b4904851ccd2a1994c3728866510cc9e1a144330304850cc5201213f2f278484ecb51812137254884a570a49a12954252784c4d0940c1213301244444e0802710046010963813870230e01d010861b168362b0c04c0d2b426d504d2409948130b01a178401e0802c0d0b41a15834290083b028b405158082f0105a020ac080f010160201c020a40407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 241 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 241 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 241 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 241 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 241 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := nj_30_7
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff00000000ffff
def s_31 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_31 : Nat := 0x151700000000157f
def ep_31 : Nat := 0x200000000006a040600000000040810120000000010201514000000001540
theorem epk_31 : ep_31 = edgePack 0xffff00000000ffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_4
  · exact lb_2
  · exact lb_3
theorem sub_31 : ∀ b ∈ bds_31, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc07643d903601d803600bc72ec1b90ae01b50ed40b406d00b402d009871c677101b836e01b026c01a4369019c267018855828aed01a8001 0x1924065200848061100b5c811781c5206d35f345789680a56029380a4d029141a4274579c15a6c559a1520251809450a4f9013a644d82932024b8192d020b8082202074081902054081102510094c064f029240a5200848061100a5c5cd782b520ad296346549680a56028f80a3d028d42a3250579315a48559115206539014a3c5181942024d80935024b8292d020b8082202074081902054081106d3c1b4b06d1c1b430a93c2a4b0a91c2a43068fc1a3b068dc1a330253c094b0251c0943024fc093b024dc0933024bc092b0249c09230213c084b0211c0843020fc083b020dc0833020bc082b0209c08230207c081e02074c14802510193002570a1502052009440a480095c185401a30025304140064c02920025180945064f819320a4b829220213408450207408152cd3c1b4b24d1c1b431c93c2a4b1491c2a43068fc2a3b0c8dc1a330253c094b085280947025180943024fc093e024ec0937024cc1932024bc092e024ac09270248c29220213c084b0211c0843020fc083b020dc0833020bc082b0209c08230207c081e02077f34f06d2fb34706d0f824f0a92f42470a90c1a3f0a8ee8237068cc094f9452c09478450c093f604ec0937064cc092f384ac09270a48c184f0212c18470210c183f020ec1837020cc182f020ac18270208c081f34078081b0205c081304048001f 14 16383 6 63 11 2047 18 262143
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb906e40b806818a0027c187621c086061416d61b406d01b406911a4061218405e0d7805b0d681378cdc0370069d1a0068019040d60204002 0x2d70a020071781c5df8d781b5df8d381b4906d081b41f49742a59c09542a51068f6c23502575c15902557c151061740859061540851060789012200802c5e0b177334d06d27a34506d042a5a0a96762560a94762460a914094de452409454450571290a484184d02124184502104281e1c0480b5c180802c5e0b177735d06d67035506d47625e0a977624e0a9242a420a9042a3aa88d8095d4c5640955d4544185d02164185502144281e14048095cc4540185c02142d4540ad12b254068d2f138024d00838060d02b50b4d002a5006d42b340069404020cd17b245ac115ae45206d6ac3560ad381b4d0a96aa256069381a4d068f82a39068c81a31068c0094d405240945a4505f139064c561290a484184d02124184502104183d060d4182d06094181e0c0480a5e029740a5588949e24a02919523a028d8095602554194e7052a714606508293e4c4ea61360a4c8092e884b4082e020a40822020842020020740819020540811024900a5d889680a5602954095e02574194e6852a414606508293e444ea31360a4c8092e884b4082e02088081d02064081502044094402530293c 14 16383 6 63 11 2047 18 262143
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x320c0418 0xc020038bc071740dad01b597c6ac06d45f1a301b456649a0a926092282a410129b0052404a29a14140272064c40c26808490308a021040c0f0b012 10 1023 5 31 11 2047 19 524287
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_31_2 (Nat.sub p 64)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x80916014902d3de34e78975e15102d1dcb45725240a4f6ad75aa4e6a5440a47531794c5a625414c565e4e14c525ad014b5656d014a56525040a374c51931360252d1146444d9112d0250ccc5e32d14ca5a32578c95a32558c952324d8093b1ed787b461e968795e1e56879561e548794a1e518092b02078614804d3c515004d1c41480493c31500491c2140048dc114a02048001f 7 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 66 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 66 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 66 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 66 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 66 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def g_32 : Nat := 0x1517153f1537157f
def ep_32 : Nat := 0x20004000000028000000480002002a0022006a0406040c0404040810121030103210201514150015041540
theorem epk_32 : ep_32 = edgePack fullMask g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 8, g_21), (m_20, s_20, 8, g_20), (m_24, s_24, 7, g_24), (m_26, s_26, 8, g_26), (m_29, s_29, 7, g_29), (m_31, s_31, 8, g_31), (m_28, s_28, 8, g_28), (m_30, s_30, 8, g_30), (m_27, s_27, 7, g_27), (m_22, s_22, 6, g_22), (m_23, s_23, 6, g_23), (m_19, s_19, 6, g_19), (m_18, s_18, 6, g_18), (m_25, s_25, 6, g_25), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_8, s_8, 5, g_8), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_20
  · exact lb_24
  · exact lb_26
  · exact lb_29
  · exact lb_31
  · exact lb_28
  · exact lb_30
  · exact lb_27
  · exact lb_22
  · exact lb_23
  · exact lb_19
  · exact lb_18
  · exact lb_25
  · exact lb_11
  · exact lb_12
  · exact lb_8
  · exact lb_16
  · exact lb_17
  · exact lb_2
theorem sub_32 : ∀ b ∈ bds_32, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a7ae6901954a21eed799c5e40478811e20077429dc0277001dc0074c49ad4c6b205a31364295537b504914100500093f024fc013b0846118def3324ac91ef169bc21f1003080001 0x335bccd6b0f59c3d63071bc1c6b0719c1c630717c1c5b0715c1c5302dbc0b6b02d9c0b6302d7c0b5b02d5c0b5302d3c0b4b02d1c0b43229bc8a6d229ac8a6a2699cca66269949a5f2a96c9a572a94c1a4f0692c1a470690c0a3f028f80a3b028dc0a33028c8896f225b8896d2a57c395e2a56ca95a2a55df1560e54c39520653c194e0652c194a0651c19460650c1942024fc093e024ec093a024dc0936024cc0932224bc892e224b4286f1a1ac28673218c285f3a16c28571e14c184f0612c184a0611c18460610c083f020f8083b020dc0833020c8282f160ac28272a08c281f0a074a81b3606428170a054a8132a044286c275b89d6d0f1b44c690f1944c612f1643c5106db41b6906d941b6106d341b45029b40a69029940a610e5b489690e59489612657499552e5284946024b809223e1b8286d0a1b068690a195d0621a1846860060e81836020b808222f5bcbd6b0f59c3d63271bc3c6e271ac9c6a2719dc4660f18c3c621317c4c5e131741b6f06dac1b6706d8c1b5f06d741b5b06d5c1b5506d4c1b4f06d341b4b06d241b4706d141b4306d040a6f029ac0a670298c0a5f0296c0a570294c0a4f029340a4b029240a47029140a43029040a3f028ec0a37028cc996f265ac99672658c995b2e56899591255c49561254c49511251c494612514193f064ec1937064cc092f024b8092b0249c092302488286f1a1ac28673e18c285f2e16c28571e14c284f0a134984b1612428470a114584316104183f060ec183a060dc1836060cc082f020b8082b0209c082302088281f1606c28172604d0d6f2f5ac3d670f58c1c6f071ac1c670718c1c5f0716c1c570714c0b6f02dac0b6702d8c0b5f02d6c0b5702d4c0b4f02d2c0b4702d0c9a6f2a9acaa6a2699d0a662a98c9a5f2e9789a5d1295c4a551294c4a520693c1a4b069281a47069181a43028fc0a3e028ec0a37028cc0a322a5bcc96e0e5ac396a2a59c39662a58ca9621255c495612554194f06538194b06528194706518194306508093f024f8093b024e80937024d80933024c8492f124b8492d0a1bc686b0a19d28630a17cf85b0a15c78530613c184b061281847061181843020fc083e020ec0837020cc08320a0bc282d160ac28270a094a8230a07c281d2a06cd8190a05c28152a04ca8110256099544a1602854024c0992c2248140300f1b00c605cdb01b60265b0096002480286c1a18130202a4a0392406d341b455096932564a5689956125384942064e81936264b80922060e818360a0b8282d4a07498154317cbc5b0f15c3c5306d7c1b5b06d5c1b5306d3c1b4d06d2c1b4706d141b436497d825b5895d52530293caa4b0291c0a43068fc1a3b068dc1a332657c995b3c56899572655899531253c494e1252c09471250c4942064fc193b064e81937064d81933264bc992e024ac09270248c09220a17c685b0a15d18530a13cf84b0a11c7843060fc183b060e81837060d818330a0bd182e460ac28274608d20220a07c281d1606c28170a05498130a0701b4d06d14995622554494e12508193a064d9012e02488183a060d9182e4a088281d2206888160a0542814135b88d6213178ac5d06d741b5506d341b45029780a59129480a513c940996622594495e22574494e12508193a064d8092e02488485e121644852161445850060e81836020b808220a074881a2205828150a0504d6f135b84d6b0f5a83d670f5984d63335890c6f2f1ac3c670f18c4c5f13178ac5d06dbc1b6b06d9c1b6306d7c1b5d06d6c1b5906d5c1b5506d4c1b5106d3c1b4d06d2c1b4706d141b43029bc0a6b0299c0a630297c0a5e029740a5c0296c0a590295c0a550294c4a520294512500293c0a4b0291c0a43028fc0a3b028dc0a33265bc996b385a899672659899631257c495e26574494f12538494b125244943125084941064fc193b064e81937064d81933024bc092e024ac09270248c09220a1bc686b0a19d18630a17c485e0a174285c1216c48590a15c28551214c48521614458500a13cf84b0a11c7843060fc183b060e81837060d81833020bc082e020ac08270208c08220a07c281d1606c28170a0549813135b84d6d0f1b49c690f1949c612f1643c5106db41b6906d941b61029b40a69029940a61029740a55225b43969225943961225648951125284946024b809220a1b468690a1946861060e81836020b808221a0e02834265b039600ed701b54208e00a342a4e019344a0e028342f17cbc5b0f15c3c532cd7ca35b24d5c735326d3c1b4b06d1c1b430297c0a5b0295c0a530293c0a4b0291c0a43028fc0a3b028dc0a332657ca95b2655ca9531253c494d1252c494a1251c4946125140943064fca93b064dc1933024bc092e024ac09270248c09220a17c685b0a15cf8530a13cb84b0a11c78430a0fcf83b4a0e828373e0d8f833020bc082e020ac08270208c08220a07c581b0a05ca8132f5bcbd6b0f59c3d63071bc1c6b0719c1c630717c1c5b0715c1c5302dbc0b6b02d9c0b6302d7c0b5b02d5c0b5302d3c0b4b02d1c0b43269bcaa6b2699caa631297c4a5d1296c4a5a1295c4a56129541a4f0692c1a470690c0a3f028f80a3b028dc0a33028c8496f0e5b8496b125a849673059839630e588495f26578495d0653c194e06534194c0652c194a0651c19461251461440650c1942024fc093e024ec093a024dc0936024cc0932124bca92e124b4286f1a1ac28673e18c285f2e16c28571e14c184f0612c184a0611c18460610c083f020f8083b020dc0833020c8282f160ac28272a08c281f0a074481b1206878191e06028171205828150a0504813120442d6e0f5a82d660b588cc6e0f188cc5e331741b5d06d641b5506d441b4d06d140a5d029640a5502944495d2a56449552a544092e02488686a0a198285e0a17428590a15468520a14438500a13828491e1082841060e81836020b80822160682816335bccd6b0f59c3d63071bc1c6b0719c1c630717c1c5b0715c1c5302dbc0b6b02d9c0b6302d7c0b5b02d5c0b5302d3c0b4b02d1c0b43329bcca6b3299cca633e97d2a5b4695cfa530693c1a4b0691c1a43028fc0a3e028ec0a37028cc0a320a5bc296d0a5ac696a0a59c29660a594295f0a578295b0a55c29531e548194f0652c194a0651c19460650c093f024f8093b024dc0933024c8292f0a4ac592a0a49c29260a48c286f0a1b8286d3217c385e3216cc85a3215c40560e14c38520613c184e0612c184a0611c18460610c1842020fc083e020ec083a020dc0836020cc0832320bca82e160ac582a3209c58263208ca8220a07c281e1a074ed6f2f5ac3d670f58c1c6f071ac1c670718c1c5f0716c1c570714c0b6f02dac0b6702d8c0b5f02d6c0b5702d4c0b4f02d2c0b4702d0cea6f3a9acea673a98cba5f3e96cfa572e94c1a4f0692c1a470690c0a3f028f80a3b028dc0a33028c8296f0a5ac696a0a59c29660a58c295f0a578295d0a55c29550a54c79520653c194b065281947065181943024fc093e024ec0937024cc09320a4bc292b164a829270a4982923361bcc86e0e1ac386a3619c38663618cc8620a15c28560a154184f06138184b06128184706118184306108083f020f8083b020e80837020d80833020c8d82f2a0b8582b120a8d82716098d8232a088281f0a078781d3b5bced6b0f59c3d63071bc1c6b0719c1c630717c1c5b0715c1c5302dbc0b6b02d9c0b6302d7c0b5b02d5c0b5302d3c0b4b02d1c0b43269bcaa6b2a9a89a673a998aa632697caa5b2695caa530693c1a4b0691c1a43028fc0a3e028ec0a37028cc0a320a5bc296b1a5a829670a59829630a57c295e0a56c29570a54c79520653c194b065281947065181943024fc093e024ec0937024cc09320a4bc292d0a4ac592a0a49c29260a494a86f321b8686b1a1a8a8671a198a8632a188a85f1e178a85b2a168a85746158785312148184f06138184b06128184706118184306108083f020f8083b020e80837020d80833020c8282f0a0b8282d0a07c281e16076545f9116c3c570f14c1b5f06d6c1b5706d4c1b4f06d2c1b4706d0c0a5f0296c0a570294c0a4f0292c0a470290c0a3f028ec0a37028ce215f8456e01577854db14f6852cd1471450c193f064ec1937064cc092f024b8092b0249c092302488285f1a16c28570c14c284f0812c28471e10c183f060ec183a060dc1836060cc082f020b8082b0209c082302088281f1606c28170404c003f 18 262143 7 127 11 2047 18 262143
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x465b5c5dac0c443b9933d428e20028 0x3d6f0f5b83d6d0f1ac3c6a0f1a43c670f1983c630f1843c570f1583c5506dbc1b6b06d9c1b6306d7c1b5d06d6c1b5906d5c1b5506d4c1b5106d3c1b4b06d1c1b43029bc0a6b0299c0a630297c0a5d0296c0a590295c0a550294c0a510293c0a4b029240a470290c0a41028fc0a3b028dc0a33325bcc96b3259cc9633257c495d3256ca9593255c99553254ca9512e53d094b4251cb943064fc193b064dc1933024bc092e024ac09270248c09220a1bc686b0a19cc8630a17c285d3216cd8590a15c28553214cc8510a13ce84b0a11c7843060fc183b060e81837060d81833020bc082e020ac08270208c08220a07c581b0a05ce8130f5bc3d6e0f5b43d670f5943d630f5883c670f1983c650f17c3c5e0f1741b6f06dac1b6706d8c1b5f06d741b5b06d5c1b5506d4c1b4f06d341b4b06d241b4706d141b4306d040a6f029ac0a670298c0a5f0296c0a570294c0a4f029340a4b029240a47029140a43029040a3f028ec0a37028ccc96f425ad09673258cb95f2e56cb9572e54cb94f26534b94b2a524b94726514b94312504193f064ec1937064cc092f024b8092b0249c092302488286f1a1ac28673218c285f2e16c28571e14c284f0a134b84b1a12428470a11468431a104183f060ec183a060dc1836060cc082f020b8082b0209c082302088281f1606c28173a04ccc5f3316c3c570f14c1b5f06d6c1b5706d4c1b4f06d2c1b4706d0c0a5f0296c0a572a94d0a4f4292d0a474290c1a3f068ec1a37068cc095f2256c895a2255c89562254c994f2652c99472650c193f064ec1937064cc992f264b8092b0249c092302488285f1a16c28573214c284f3a12c28471e10c183f060ec183a060dc1836060cc282f460b8e82b0a09ce8233a088281f1606c28172604c8d6f2b5b88d6d331bccc6b0f19c3c632317c4c5d2316c3c592315d0c550f14c3c5106dbc1b6b06d9c1b6306d7c1b5d06d6c1b5906d5c1b5506d4c1b5106d3c1b4b06d1c1b43029bc0a6b0299c0a630297c0a5d0296c8a5a0296632580295c0a56029540a540294c0a510293c0a4b0291c0a43028fc0a3b028dc0a33225ac896a225a489672259889632258489572255899552653c994b2651c9943064fc193b064dc1933024bc092e024ac09270248c09220a1bc686b0a19cc8630a17c285d2216c885a1616458580a15c88560a15428541614c58510a13ce84b0a11c7843060fc183b060e81837060d81833020bc082e020ac08270208c08220a07c581b0a05c9813335bd0d6b0f59c3d63071bc1c6b0719c1c630717c1c5b0715c1c5302dbc0b6b02d9c0b6302d7c0b5b02d5c0b5302d3c0b4b02d1c0b43229bc8a6e229b48a67229948a63229889a5f2a96caa5a2695ce2562a94c1a4f0692c1a4a0691c1a460690c0a3f028f80a3b028dc0a33028c889672659889652257cb95e0e56c395a2255c39562254c49520653c194e0652c194a0651c19460650c1942024fc093e024ec093a024dc0936024cc0932224bca92e224b4286f1a1ac28673218c285f3a16c28571e14c184f0612c184a0611c18460610c083f020f8083b020dc0833020c8282f160ac58290a09ca8232a084281f0a074881b2206868191a06028172205828150a05068131a0448d6f235b88d6d271bc3c6d271ac9c690f19c3c652718cbc613317d0c5b0f15c3c5306dbc1b6d06dac1b6906d9c1b6506d8c1b6106d7c1b5b06d5c1b5306d3c1b4b06d1c1b43029bc0a6d029ac0a690299c0a650298c0a610297c0a5b0295c0a530293c0a4b0291c0a43028fc0a3b028dc0a33225bc896e225b4895f22578895b2256499533254899512653c994b425289947265189943064fc193b064e81937064d81933024bc092e024ac09270248c09220a1bc286d161ac58690a19c28652618c58610a17c685b0a15cc8530a13ce84b0a11c7843060fc183b060e81837060d81833020bc082e020ac08270208c08220a07c581b1606428172604ce811135b83d6a0f5984d62331b83c622b178ac5d06d741b5906d541b5106d341b45029740a59029540a51225a8c9661257439591255439512a524a941024b809224e178285d0a170d8590a154e85236144d850060e81836020b80822 17 131071 7 127 11 2047 18 262143
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x18be0c5b8d2c0257c12b609577cab0254dd0c4e46604a78252d24be925b5db62495d24a69a5a4d2b24088e4a0812e3d281c5a8128e31661daf8ed6c76ae42381da98c5101286205604298212c1026003f 6 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 fullMask g_32 ep_32 38 bds_32 (dagTraceF fullMask rootStock 9 f_32) (cur_32 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 38 (dagTraceF fullMask rootStock 9 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 38 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 38 (dagTraceF fullMask rootStock 9 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 38 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 38 (dagTraceF fullMask rootStock 9 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 38 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 38 (dagTraceF fullMask rootStock 9 f_32) cur_32) i = true := nj_32_1
theorem lb_32 : LowerBin fullMask rootStock g_32 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def wg : List Gate := [⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [10, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132992 * 2 ^ 32 + 3939035776)) (11 - 1) := by
  rw [show canon fullMask (3941132992 * 2 ^ 32 + 3939035776) = g_32 by decide]
  exact lb_32

end PEqualNP.Outside.L_meta_123146

theorem PEqualNP.Outside.L_meta_123146 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123146.table2_from_lowerBin (3941132992 * 2 ^ 32 + 3939035776) 11 PEqualNP.Outside.L_meta_123146.root_lb PEqualNP.Outside.L_meta_123146.wg 16 rfl PEqualNP.Outside.L_meta_123146.wfits PEqualNP.Outside.L_meta_123146.weval
