import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86313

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

def m_0 : Nat := 0x202020202020202
def s_0 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_0 : Nat := 0x200020202
def ep_0 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x202020202020202 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x202020202020202 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xc000c000c000c00
def s_1 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_1 : Nat := 0x40004000c00
def ep_1 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_1 : ep_1 = edgePack 0xc000c000c000c00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x222200002222
def s_2 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_2 : Nat := 0x200000222
def ep_2 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x222200002222 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xc0c0c0c00000000
def s_4 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_4 : Nat := 0x4040c00000000
def ep_4 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_4 : ep_4 = edgePack 0xc0c0c0c00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcc00cc
def s_5 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_5 : Nat := 0x4004c
def ep_5 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_5 : ep_5 = edgePack 0xcc00cc g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcc00cc00000000
def s_6 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_6 : Nat := 0x4004c00000000
def ep_6 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_6 : ep_6 = edgePack 0xcc00cc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xcccc00000000
def s_7 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_7 : Nat := 0x44c00000000
def ep_7 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_7 : ep_7 = edgePack 0xcccc00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f0
def s_8 : List Nat := [0x5050, 0x3030, 0xf0]
def g_8 : Nat := 0x1070
def ep_8 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_8 : ep_8 = edgePack 0xf0f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x2222222222222222
def s_9 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_9 : Nat := 0x200220222
def ep_9 : Nat := 0x22022000000002000002000000000200220020000000020000020000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x2222222222222222 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x4444444444444444
def s_10 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_10 : Nat := 0x4044404040444
def ep_10 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x4444444444444444 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0xa00020a0a
def ep_11 : Nat := 0x20a000000000a00000a080000000a00020000000000000000000000000000000200000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x303030303030303
def s_12 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_12 : Nat := 0x101010301030303
def ep_12 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_12 : ep_12 = edgePack 0x303030303030303 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xc0c0c0c0c0c0c0c
def s_13 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_13 : Nat := 0x4040c04040c0c
def ep_13 : Nat := 0x400080000000408000008080004000800000000000000000000000000000000000000000004040004040000
theorem epk_13 : ep_13 = edgePack 0xc0c0c0c0c0c0c0c g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc00
def s_14 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_14 : Nat := 0x40004000c00
def ep_14 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf000f000f000f00
def s_15 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_15 : Nat := 0x100050005000f00
def ep_15 : Nat := 0x4000a000000040000000a000000000000000000000000000000000001000000000000000100050005000000
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaa0000aaaa
def s_16 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_16 : Nat := 0xa00000a2a
def ep_16 : Nat := 0xa2000000000000000000000000a000000200000000a00000a0800000000000000200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaa0000aaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x333300003333
def s_17 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_17 : Nat := 0x111300001333
def ep_17 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_17 : ep_17 = edgePack 0x333300003333 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccc0000cccc
def s_18 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_18 : Nat := 0x44c00000c4c
def ep_18 : Nat := 0x800000000000000000000000048000000400000040800000c0800000000000000000000044000000040
theorem epk_18 : ep_18 = edgePack 0xcccc0000cccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f00000f0f0
def s_19 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_19 : Nat := 0x105000001070
def ep_19 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_19 : ep_19 = edgePack 0xf0f00000f0f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f00000f0f0000
def s_20 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_20 : Nat := 0x105000005070000
def ep_20 : Nat := 0x402000000000000000000000004000000020000000000000000000001000000000200000105000005040000
theorem epk_20 : ep_20 = edgePack 0xf0f00000f0f0000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_20_2 (Nat.sub p 64)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 64 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc
def s_21 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_21 : Nat := 0x4040c4c
def ep_21 : Nat := 0x84800000000000000400000000004040c0800000000000000000000000004040040
theorem epk_21 : ep_21 = edgePack 0xcccccccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccc00000000
def s_22 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_22 : Nat := 0x4044c00000000
def ep_22 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_22 : ep_22 = edgePack 0xcccccccc00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_6
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_22_1 (Nat.sub p 32)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 43 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 43 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 43 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f0
def s_23 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_23 : Nat := 0x10301070
def ep_23 : Nat := 0x400000000000200060000000000000000000000000103010200000000010001040
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f0 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f00000000
def s_24 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_24 : Nat := 0x105050f00000000
def ep_24 : Nat := 0x40a000000000004000a00000000000000000000000001000000000000000105050000000000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff
def s_25 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_25 : Nat := 0x37007f
def ep_25 : Nat := 0x480000000000000000000000000004000800000000003200200000000000040040
theorem epk_25 : ep_25 = edgePack 0xff00ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00000000
def s_26 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_26 : Nat := 0x15005f00000000
def ep_26 : Nat := 0x4a0000000000000000000000000004000a0000000000100000000000000015005000000000
theorem epk_26 : ep_26 = edgePack 0xff00ff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff
def s_27 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_27 : Nat := 0x1f7f
def ep_27 : Nat := 0x600000000000000e0800000000000010200000000000001040
theorem epk_27 : ep_27 = edgePack 0xffff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_27 : ∀ b ∈ bds_27, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff00000000
def s_28 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_28 : Nat := 0x155f00000000
def ep_28 : Nat := 0x4a000000000000040a0000000000001000000000000000155000000000
theorem epk_28 : ep_28 = edgePack 0xffff00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_28 : ∀ b ∈ bds_28, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x5555555555555555
def s_29 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_29 : Nat := 0x1115155515151555
def ep_29 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_29 : ep_29 = edgePack 0x5555555555555555 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_29 : ∀ b ∈ bds_29, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xaaaaaaaaaaaaaaaa
def s_30 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_30 : Nat := 0xa00220a2a
def ep_30 : Nat := 0x220a200000000a00000a080000000a002200200000000a00000a0800000000002200200000000000000000
theorem epk_30 : ep_30 = edgePack 0xaaaaaaaaaaaaaaaa g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_30 : ∀ b ∈ bds_30, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xcccccccccccccccc
def s_31 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_31 : Nat := 0x4044c04040c4c
def ep_31 : Nat := 0x4000800000004480000084800040048000000400004040804040c0800000000000000000004044004040040
theorem epk_31 : ep_31 = edgePack 0xcccccccccccccccc g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 7, g_22)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_22
theorem sub_31 : ∀ b ∈ bds_31, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f0f0f0f0f
def s_32 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_32 : Nat := 0x105050f05070f0f
def ep_32 : Nat := 0x4020a000000040a00000a080004000a00020000000000000000000001000000000200000105050005040000
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f0f0f0f0f g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20), (m_15, s_15, 5, g_15), (m_13, s_13, 5, g_13), (m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11), (m_24, s_24, 5, g_24), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_15
  · exact lb_13
  · exact lb_12
  · exact lb_11
  · exact lb_24
  · exact lb_0
  · exact lb_1
  · exact lb_4
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01ea27a01622580160054114434e0cae301a8001 0x1c5e1c5d6b5e3b5d3b5c2b593b557b522b512b504a5e1a5d4a4e1a491a421a411a3a3a36095d095909550951094d0945093d0935092d0925a05d585940555851182d30255c5e4c5d6b5e3b5d3b5c2b593b558b522b512b50825d1a5942551a51095d095909550951094d0945093d0935485e485d484e584948424841383a3836582a2026081a08163b5c2b50515c09502b504a5058502b501a5019504b5e635a43564b522b4e3b4a3b462b421a5a32562a4e1a425a3e1a3d094d0945093d093909350931092d0925585a2056284e2842183e183d182e5829182218211820081a08163b4f2b4b3b472b434a4f1a4b92471a432a3f1a3b3a371a33094f094b09470943093f093d093b093709350933092f092b09270923484f584b70474843283f383b38372833182f582b10271823081f081b08170813001f 14 16383 6 63 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0x285d191e25d111cb5a5570b562958856109c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 11 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 11 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 11 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 11 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f0f0f0f0f0f0f0
def s_33 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_33 : Nat := 0x1010105010301070
def ep_33 : Nat := 0x20002000000040000000400000004000200060000000000000000010101000103010201010105010001040
theorem epk_33 : ep_33 = edgePack 0xf0f0f0f0f0f0f0f0 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00ff00ff
def s_34 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_34 : Nat := 0x15005f0037007f
def ep_34 : Nat := 0x2200200000004a0000004800000000000000000004000a0004000800100000003200200015005000040040
theorem epk_34 : ep_34 = edgePack 0xff00ff00ff00ff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 5, g_25), (m_5, s_5, 4, g_5), (m_26, s_26, 5, g_26)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_5
  · exact lb_26
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x124292049024811c28e047023810467e13f01f80fc07a13d01e80f406e33701b80d816a0b501a80d016802d1c0d8001 0x14480444c95cc1500e4cb244a928a1241428042414480444825c7a500d4c6944613c5934141804143120214421243234295c19540d4c1144141804140f4f0f4b0f470f43da4fd24bba479a430e3f0e3b0e370e33914f894b714751430d3f0d3b0d370d33492f412b39270923044f044b144a044704460443043f043e043b043704330c32042f042b04270423041f041b04170413001f 13 8191 6 63 10 1023 16 65535
def f_34 : Nat → Nat × Nat := unpackForestF 0xc9e192f0ae61500c8f491289451240c86153c2a5be5c7ca0151d6a22d3c5a68150c297852b0a4e28d04ae112412a82510291801f 5 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 28 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 28 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff00
def s_35 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_35 : Nat := 0x1100150015001f00
def ep_35 : Nat := 0x4000a000000040000000a0000000000000000000000040004000e0011001000100010001100150015001000
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff00 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_14
  · exact lb_15
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1531e288e35c03a803971b4a0d05c64282c0817030a81402262411106b80750072e1e940e2b869502890160b090481820071c0a8c020201920089201d3e069c074b03a381d0c0e840e4f07258391c1c86063f031d818dc0c66f94f74a5b051d4286053f029d814dc0a660d2f0697034ac1a4e0d2306912613d109660472021810fc087604370219830bc185c0c2b06138308c1844381f180d8805c1026001f 13 8191 6 63 10 1023 17 131071
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd2ed22c2ec22 3 7 3 7 10 1023 12 4095
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_35_1 (Nat.sub p 32)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 33 bds_35 (dagTraceF m_35 s_35 6 f_35) (cur_35 0) s_35 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 33 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 33 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 33 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 33 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 33 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := nj_35_1
theorem lb_35 : LowerBin m_35 s_35 g_35 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff
def s_36 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_36 : Nat := 0x155f00001f7f
def ep_36 : Nat := 0xa2000000000000000000000004a000000600000040a00000e0800001000000010200000155000001040
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_27, s_27, 5, g_27), (m_28, s_28, 5, g_28), (m_2, s_2, 4, g_2), (m_8, s_8, 4, g_8), (m_7, s_7, 4, g_7)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_19
  · exact lb_17
  · exact lb_18
  · exact lb_27
  · exact lb_28
  · exact lb_2
  · exact lb_8
  · exact lb_7
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e5b1c023413f9c7e82fb09f01be007b04f505a7134816900d201a012d1c5904ae11561aac05580a909500a9c142c485010a020c22d522db40360001 0xb4f0ad2c2b4702d0c0a4f0692c1a4a0691c6a460290c1a3f0a8f81a3d0253c694b1a51c09430a4fc293b0a4dc2933064bc192b0649c19230213c584b1a12848471a11808430a0fc283e0a0ec28370a0cc2832060bc182b0609c18231207c581b1205c5813120f0583074d346b45029780a5d549540a520a9282a464c8e8b2360255951550e538294a0a5183942064f9113a704d81932024b8092d0216808561207458191205458110ad702b4c0ed001c501a8d0a1245cd703b5002571545e031746b5e0ad742b5c0ed642b5568d483b510ed41925d06964d255069440a4d60915623d1a8d4095e02574094e54524094202504293a0a4d9212a24498485d16164485516144084a0211809240ad703b5006d341b454c9692256068f81a3d208d41a3202579115a4055809520e538294a0a5183942064d88135064b8192d141687856120b44825120745819120545811120b058200ad703b5012170585002940a1441e1100a5028510093c120f00b5e38d68d35602d483b4e0ad282b460ed081a5a309581a4d06914823e068f4b15a24558193e064f4192e204a4192206484305a1e158783e120f4483c160e448351c0c85831160c0481d12054403c160c00b4f02d2c0b4702d0c0a4f0292c0a470290c3a3f228f41a3b0a8dc6a35068cc094f0252c09470250c393f0a4ec29370e4cc192f144ac31270648c08470211848450e0fc283b0a0dc3833060bc582b1609c18231607c581b1605c581302d3c4b4e02d342a4f129383a4b0a91c3a43129080a3f028ec0a37028cc494f0652c49470650c093f024f4093b024dc7935024cc392f1e4b4192b0a49c69250648c484f1212c48471210c083f020ec0837020cc382f0a0ac28270e08c181f1e06c78170604c0b4f0ed2c2b4702d0c0a4f0692e02470290c3a3f7c8f41a3b0a8dde235068cc094f6c52d41470250c393f0a4ec29370e4cc192f3c4ac61270648c084f1612c204a1211c10460210c383f0a0ec28370e0cc182f160ac48270608c481f1606c48171604c001f 15 32767 6 63 11 2047 18 262143
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204b194c4029 0x19540e5302944024d05818120501c5e031742b5d0ed642b550ed440a5e029740a4e069240a42029041a3d068e82a36068d46a34885751159345561151025358145064b4c12512174585912154585102134084a0211848451e1100b4f0ed2c3b4702d0c0a4f0692c1a470290c1a370a8d81a350253dd14b5851c09430e4fc393b0e4dc3933064bc192b0649c19230213c584b2212848471e11808430e0fc383b0e0dc3833060bc182b0609c18231207c581b1205c5813 13 8191 6 63 11 2047 18 262143
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_36_1 (Nat.sub p 32)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x855d85510647063d0635734d7136054b5752565d56455f5c563d55490547425a4256415a4156052b1f5a1f561e561d5a29441d561d291c3205270d2b103c0d27044a0446001f 6 10
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 35 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 35 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 35 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 35 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 35 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 35 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_1
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffff0000ffff0000
def s_37 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_37 : Nat := 0x1115000015370000
def ep_37 : Nat := 0x422000000000000000000000004000000220000000400000404000011100000103200001115000015040000
theorem epk_37 : ep_37 = edgePack 0xffff0000ffff0000 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20
theorem sub_37 : ∀ b ∈ bds_37, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 6 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff
def s_38 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_38 : Nat := 0x15371f7f
def ep_38 : Nat := 0xa4800000000002200600000000004040e0800000000103210200000000015041040
theorem epk_38 : ep_38 = edgePack 0xffffffff g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21), (m_25, s_25, 5, g_25), (m_23, s_23, 5, g_23), (m_27, s_27, 5, g_27), (m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_25
  · exact lb_23
  · exact lb_27
  · exact lb_5
  · exact lb_8
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc02e82ba02e80a06a800a00219a860210284020c16d59b016c01a4369019c267019c04d693014b05242490124049012404510a5c01a0001 0x3c0601c14429680e56019380642038f80e3d038d416323e578e95a38558d95201538254a095180542034d80d35034b8152d070b40c25070742c19070542c11075781d5d075549952225281d460b4e81d36074b84122071581c5501138684a321180442050f82c3a0b0d81432300b80c2a03098302207078981d03530b140010501d5d265681d5607554153e054c81c5e07174044e16128a84601108143e0b0e82c36050c8a02e030a80c26040881c1e260740414205200d4401120702c03090895a07558054e015341d4501508153e054c80d2a03498785e1a168605616148044607114143e0b0e82c36050c8242e030a80c2609088041e010741c24030501d4803120044c08110143c060d04a5a03958064e01908415a07558153e054c81d2d034a80d2603494385e0c168285604148044e09128244601108143e0b0e82c36050c80c2e070b40c1e030764b4f01d2e134701d0df24f0592dba470590c063f058ed5237018cc0d4f4e52c0d474450c053f094ec0d37014cc0d2f344ac0d270548c1c4f2e12c1c472410c043f140ec1c37010cc142f0b0ac1c270508c1c1f0306c0c170204c001f 14 16383 6 63 10 1023 18 262143
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b622c0890a240870a1c0811995c65019406501940611184061016c65b0164259015c23780dc0370075a1d006c21a0468004580c10300003 0xb178162eb634d0169300d1405a082a5a054b2f09581528bc2460548a06535f8a481945362820e1741c2a8384d0b0920e1142c20858290504202d71c8283925c070b8e4938152102a3a5846c0e134142282c5e058baf4d7405acb2355016a2f0978152ebc24e054920a908152082a3a5646c06574e8ac81955762a2161781c2e8385c0b0b20e155d02905851700a00e1341c228195c682a00e171982802b4401468c44e00c9a30038070680ad4170a800b50580a0d9179aa2d324565e8a402d6969ab02b4e0169a0a969592b00a4e0149a028f8151c80a32014620653424a48194509282124e404988192d0324a0e1342c24838450b082020f41c1a8582905042069780d2e81a55484a4129280d232123a0346c065580caa8094e092941251804a10293e3a274a44d814990192e4825a060a448108381d500320e05430088383c4c060024900d2ea425a034ac06954052700a42032bc0657404a70494a0928c02508149f1b13a4a26c0a4c80c972412d0703a8c0641c0a82011052480a521002403844 14 16383 6 63 11 2047 19 524287
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408028005184c24c04824803c63c005c040002000 0x1c264c040018bc0317405ad00b59906ac02d4641a300b456c49a0a926592282a41032ba065540ca6849490328a12504249c809310709b281241c228b041016b91454229ae0195c8a69c02d08051eae2350329a02514062f00c5d906bc02d7641a700b490168402d06392e82a59644aa0a944051ead235092bc065740cae04959032ab1854824a8c41500329a065141c2e8d059070ab0c1440cae41150 12 4095 5 31 11 2047 19 524287
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_38_2 (Nat.sub p 64)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x2604094916504902d3e1b4e8697619528ad3a1950861440b4782541fb457e5240a4f70d75c24e70545c05272939c0500291d5c5e571699950661415c56604e1803857149715056d596050569580a37504d940190252d3030464d9192d46064094336969004836578f01836568d95636548092b30118c02e0212cb14026118982e26074084316568814816178702c16168585616148083b04968115a04178105a041581844060d010520204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 77 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 77 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 77 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := nj_38_2
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffffffff00000000
def s_39 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_39 : Nat := 0x1115155f00000000
def ep_39 : Nat := 0x44a000000000004004a000000000004040a0000000011101000000000001115155000000000
theorem epk_39 : ep_39 = edgePack 0xffffffff00000000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 7, g_22)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_22
theorem sub_39 : ∀ b ∈ bds_39, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 7 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x6666666666666666
def s_40 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_40 : Nat := 0x4044604260666
def ep_40 : Nat := 0x422022000000442000002400004004200220060000404020404060000000000000000000000000000000000
theorem epk_40 : ep_40 = edgePack 0x6666666666666666 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_0
  · exact lb_2
theorem sub_40 : ∀ b ∈ bds_40, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb09b603680ed00c23182070405f82be037c02f805e81bd014a629405201a40146068c05101a201146228045008a0114022804500762853340540001 0x71600062800194c003098002510005af000b5a0016ac002d48005a7000b4d04449a0809140811e81f23903c46a0548c40e8a481c14100327a06c4e400c9a8071310010920021040041e80083900106a0020c40051a0181400010800028e00049a01934a02e68c0029780052d000a560014a405893800d25001a4602a4840028f80051e81413902626200a4b4090948029250062420020e40041880082d00105200209400410800a340014800024f0005af000b5a0016ac002d48081a7001b4a00368c03cd080712500d24600147c0028f40149e80513900526a0304c40589480a12100107a0020e40041a800831001052002084004af00095a0012ac002548040a700194a00328c01c5080309f00513a00826c00c4c80049700092d0010540020a40141300082100502c0020540062f800c5b0018ae00314c005af800b5b0016ae002d4c221a784234b07c68e0f0d0c0052f800a5b0014ae00294c0152783a24b00548e0e090c0151f83623b00546e0d08cc004af80095b0012ae00254c004a780094b00128e00250c0049f80093b00126e0024cc0049780092d0012560024a80049380292600124a00217c0042f00085d0480b800216c0042d0008570010ac0021541182a0008530010a400213c0d02700084b00109400211c00c230008430010840020fc0881f00083b0010740020dc0481b0008330010640020bc0101700082d00103e0020780040ed5734fa9e697500d1e9f9a1d3a24fa6a4974cc91e95121d1223fa144773c88de64919cad14f93829725051e480a1c8013f8ee2771bc4de19899c1e12f7b8256f1c49da7091b1504f624096c4411d75821aaf03f5300769f80dd2a0199ee02f3840564a809c7101188a01f0ea03611805c0080980001f 15 32767 7 127 11 2047 23 8388607
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d42740971a5818b2e2817f2df817429cc167319c067019c067019c0611984061017835e017025c016825a015842ca812803040c00108001 0x2d6801ac00a97209284015c012a0b81b00c323f05c010b00615004282004c030885c0f0681a2d06c030c8540f0041c3d03401060b0170149a0092876248ac1b00c321d05c030a8060b004141b02401040a817015aa0092872248a41b00c321c05c030a81c0b004140182401040a01700494371244e0d80a190a0260b0440a058020a09012008204c0b80ad10149a009286a248941b014321304c140880c0b004140c02401040c516006280294c60280bc13004200282401030b0050040c2a01401030a0050151a02824010309805005a780b4b0168e02d0c052780a4b0148e0290d991fb223b5c46eb48cc04a78094b0128e0250c149fab13b0526ea44cc1497a712b0524e9448c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081b010340205c140b008130169e02d2c05a380b430149e0292c052380a430347e068ec0d1b81a330129e0252c04a3809430327e064ec0c9b819330525e0a4ac1493829230109e0212c0423808430107e020ec041b808330105e020ac0413808230103e0206c040b808130168884500042000a4c 14 16383 6 63 11 2047 19 524287
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xae015c02ac1d580ab014e1234d45828b0106220c041808300f425e803c027800f001bc4b7806e02dc01b8033081b9636004c409800b100c141010004 0x151a01934ba068025700caa00924b40280ad6815ab5e34eb86840a8f4151a8095e032b40655804a95b14e032940651ac8a10293e0527a0a4b8049500926052453c0f6481a8301d010332c054040882a440128806962b92802a4c0349006910392056148052880a9700d2c01a54a84a00692299200295ca42a002040151a00934a04913c900151e4e238054680c8c2689c0293401020024f0152605248054892c902511c492300529920500062f82c5b058ae0314c05af82b5b056ae02d4f99a7f134bda68fa4d0c052f80a5e054b606968152b81a56014a602948152782a4e0549606928152381a460548790908151f82a3e054777c8e8151b82a3605467608c804af8295b052ae0254c14a78294b0528e0a50c149f8293b0526e0a4cc04978092e0125a0217c142f0085b010ae0214c14295504f010974411c0421cc03f010771c0dc04198282f0505c080b4140f8281e010360206404098281201022cc1b00c322205c030a84013004244504401080c81b00c321904c1c088060f0041c4303401060c01700c2a2104c3007806091782e01854038b0031400ca60184c 15 32767 7 127 11 2047 19 524287
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x80807f82729a72807201661866006600591a33cb3380308630802d862c822c802c01270a270027002602200c20001f021f001c850e9c0e010e000e000e00001c 0x19400184c00c5a00c5600b5e00b5a00b5600b5200b4e00b4d7823d7e2397d2357a2310294d029450293d0193902935019310085e0085200849008410083d0083900835008310082800b5e00b5200a5e00a5a00a5600a527b24e01a4a01a467a24200a3e00a3d0293d029350292d02929029250292100839008310082d00829008250082100b5e00b5a00b5600b527834e01b4a01b467734200a5e00a5200a3e00a3d0293d0293902935029310292d029250085e008520083d008390083500831008290082100c5f00c5b00c5700c5300b5f00b5b00b5700b538834f8634b823477f34300a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f02a3b02a3702a330095f0095e0095b0095700953009520094f0094b00947009430093f0093b00937009330092f0292e0092d009270092500923009220085f0085e0085b0085a008570085600853008520084f7c04e0084b0084a008470184600843008420083f7903e0083b0083a008377603600833008320082702826008250081f0081e0081d02a4c7424802a4460240632385e23001a586825001a3c7223802a3401a3001920008100194802d6800d6002a5c01a5801a54702500295c6f1506e05c008505d1305a12001a5867250622485c24002a3c6c23802a34592306b13802934008386a03402a340293401b5800b5002b40019300083002c5a02c56683496734102a4d02a450095e0195a01956009520294e0294d6613e6013a65136591320192e0092a00926019220285e028525704d530450701d0081954015008110193402b5a02b566334e6234202a3d02a350095e0195a01956009526114e0194a019466014202936029350292e0092a00926029220285e028525003d4a0350501d008194e01500811 16 65535 7 127 11 2047 20 1048575
def cc_40_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f073c06740ce018e1d1a06300c20882050401e843c817802f001c0437026e00dc01b0131891a9234005820b0012082400480080206140c001800006 0x95c019545a01400934009240081c0095e0195a01956009529f14e0194a019469e1420613e9d13d1212e9c12d9b0164b0150092400b449924802a449815c019540294c01948019440714001a440092402a5c962500295c0195801954071509514c019440092400a349323802a349214c911440293c0513802934031308d2340092400a308d12002a4c8f2400294c0514802944031408e13c8c1340083000c5f02c5b02c5700c5300b5f02b5b02b5700b53df34fdc34bd7347d334300a5f02a5b02a5700a5302a4fd224b02a47d124302a3fd023b02a37cf2330095f0095e0295b0195a02957019560095300952ce14fc914ec614b0194ac514701946c1143ba142b913fb413eb113bab13aaa137a4136a01339a1320092f0092e0092d0085f0085b00857008539704f0084b94047008439003f0083b8b037008330082b0282a00829028270282600823008210281702816028157804c0084889044008400183c008388703400830019400184c02d6800d6002a5c852508415c009508305c00858018540085000938811347a03c008388003400830 15 32767 7 127 11 2047 20 1048575
def cc_40_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d02d00cc2b0eaa3aa0a81a80a617b67817616c56c06c066366062246e4034004003c23a13a00f60e00c10a1005000 0x2925e014bc0580107002af00d5a01aac0154820a76014dbf27d5e4eaf89b4f1321b25d7a4b6ec0b2a015b32913a500109a0052800a6801978072d00e5600ca570938072500e46b7484068fa751edb139b5262054b402948152500a43240f6381a8142d00852050940210d193400831669329d224793c0325964052351a00524ad0495a0b0020e0055e01ab40355802a95814e01a940351abca102136a726a184bab896d60164e02a0c5329c9c5113000a791a4b0029e0075e01eb403d5803a954b4e01e9403d1aa1a153a3e0547a054f4029c8153500a634c4a694908143d00872050d40218c882d8c04b464f0020c4ea4ca2489264f0149650814 12 4095 5 31 10 1023 19 524287
def cc_40_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0ce0c64c41c02c00be1aaaa81a80a809c68c87c86c85c85635605225205012562212011651031000e10c1025001000 0x193cde138dd13401930009240194c008400184402d6800d6002a5cdb250da15c0195801954d9150d805c0085000924d623802a34b713cd5138d41349e130cb25c01a540712c00928009240192000818c7014ca25c01a540192c00928009240712000818c2014b624ca62440312c00928009240512000818b2014b524ca52440512c00928009240312000818a1014c8158c0150019440194c008400094400b5e01b5a01b5600b520734ec034da923dcd239cc235b7231cb149ca1410193d0093901935009319804d950450283d008390283500831c414400818c825c01a549613c0712cc70140815c01948c3140c414c00818c025cc32549913c0192cc201400944 12 4095 5 31 11 2047 20 1048575
def cc_40_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7056e02d80d904b2016402c805900a1234202800d0009f033e02780c21a840108020c0c1016c2cd605ac035806a02d205a40279a049608001000004 0xff3487e8983f48c2008b000a407f1183f05020669d023420052d00295a02494fb2460051f0028f5f4252f91210042f002149f007c0083d7b81e3ac0b80105a00a44005a2002530018b400c56005af002d68016ac00b52005a7002d35ea492f424100d1ebcc8e40346aed231790a6bc45140527af01390149ab904c401092008410041e8020e40106a0083100c9a0024f0014bc00a5a0052b002949dc49c01a4a00d233b49080147c00a3d014968484a40524a031217602700210801074008397581b0020c5d604c00825004920024900127000a5a0052b3a4929d048ce723e73119002578012b400956004a93945380329401946720a10184f80527402936018990024b80125a008290041080207401032008150040880317c018b600c5700629802d7c016b600b57005a9ca0d3e4c697203478e9a180297c014b600a5700529c6c93e304971324788921c3c8fe1a4770b2378411980257c012b600957004a980253e0a29c0094b004a380250c012840093f0049e8024ec01274009377b09b0024d40125e0092b0049380248c010be0085e0042d802168010ae00856004298021480109eef04e004258021280108e01846004218021080107eea03e0041e8020bdc605c0082b0041500209c0504c008230041100207c0103c0081d548a6384521c0288af140 15 32767 7 127 11 2047 21 2097151
def cc_40_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e11a630406801001c43806e2dc1b82bc5609d1381f83e0748e81b23606c08d1012001302003102404000800 0x47d150012711e1347a02e006151da0780083800c1a0020c1e40b80185401426002122380880084000494468491d20780283400c160020a2320480082000c1a45cd722c6a11515c004a8450170010b001854004283c413003088e802c014123900b00105112024004100024e2202680283c0041c0180d001060e702c014123e85121c0490a23086026428d11f228800928848923980f0050680302c0041400a090010400184c005a7002d360647b072350042f00214801094018468301b0020d5d805c0082d8201a3f8d1001468ff240 11 2047 4 15 11 2047 21 2097151
def cc_40_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0134026804c818b1d120a24044808704fc25f803f007e00fa05f403a097008de05bc0320b199630045418a800c1216042c005010a0012040048000 0x127800b5a005ab4f8d3a7a68400a3e0051e80a4f40526a0085e0042ecf00f80107b3b02e004114dcd100148800a409b918006d62726a13434c00da4006d11da681382489b1223b00f0014713435c00dac006d52666a001b48991a04c4972604a000820005a60028f0010700083000c9a4b4d3a5868400a3e0051e802578012a40093e0049e8024f00125c0092d0062feed16f6c8ae00c53005af802d7b6a6b601b5ada1ab806d58016a600b52d99a7eb4d3b5469601b4ad31a3806d1b426879a3420052fe6496f2e4ae00a53ca127e4892f1248f872430051f8028f80147a0095fc08addec55c012a77814fba0a5dc451ed22876813f0149ed984ed56273621370149ad744cea62635112fa7095d2c49e922460085f9f82f00216c010ae008539d0294d413c010972f04700421cb80fe5607cea03d97017cac0b8010560082900411bd8088010428b01f0040d91c05c0102600830818a600250252089011440049c49c4d1ea0b80185400c1e0020e1e6068008308009a3f04d00309925568006b047cd02484b923250910ae002541f62692105c 15 32767 7 127 11 2047 21 2097151
def cc_40_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83c23c20be2be0be0be0be0b83b80b047da7c07a17627226096005e14e84e04a24a04814234013e13e03e0364322019 0x584d62c06815f13c571245789100529800924ae0125608d00324957024004ae006550012685a014ad92d56895ab249d56242a811d5348d8012bc0195a00cab00254aaa29c0194a00ca35505080527c0093a0049b00a4c80a25cae12d478169200940603a008192580a802046a449800924568122b44c00106002a4ca81200025300a29002944004a03e80c0010314f0140051c014d300169002b44005a000a4f29a2614c04c00420528531f20600092000d2a00691286291422480049e50c8fa844640092e004968069600505800c5e0062e80296a904b201a580052b002944014954724900d24002918014834623ea291900252a8829341148004a30025040125c0092d0042ed001540505a02825 12 4095 5 31 11 2047 21 2097151
def cc_40_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9632c250bfb7e0f85c3380700dc58b310620b51592b04e89c1382434445b0999211aa2c85809201200000000 0x524006963006d801b6800db25fcd82fc4d97d2600149e5684c2f80d800860a002e006530056997a348bc9a200ad00052795913000da4007162ee8a17614c00ca45d4510032817335c00dac006d52e46a16c1440149a006d60016a002b4000c985b09000146158120ab8981680c0038b17045001526558902de298af148b70a2550502da2796b1340040c5a80501849967148014a257c492ce498ae240014a22304d29e0280294cb08a000a532c02816546800630591162c68a00534c2512600a4f2bc2614c04c 11 2047 4 15 11 2047 21 2097151
def cc_40_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0da1d62d609be9248e27c97a17816886806425e35c15445405214c34c04822ed2e02c12a12a022422016602a001000 0x33c0b9373440052267d16b3a8ad9634dc79a2802978034b401a56005294d093b3849a01a3e0051d0028d80346577149b80a080a4b73625202925aa090d1417a7a0a53904d99022cb00fa04064ed02d00414ccc0940104200a4c004180020a28e04800a5800d24002db0016d000b64005b0006d60016a19806c004300020800148800a3000dac658d426869800b4800da2002d000109195044c99264040c0036b190350800103fc0c3208b18d140c58263f80c1fa06001b48c69a03f0080014918b230c8ab4003582686b800b5800daa002d40036918f340c70ae630543140b8008507d8106209300104001b5800da4614d000126001b58005a800a4f2b826001830c18100071a0018c002a4cad920618530032918414400ca00020630402800944 12 4095 5 31 11 2047 21 2097151
def cc_40_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00ba3b629ec9c19a19a09438487866e56265e25c15c05a15a03723413402e32a22a02621491401401400c4044040002 0xd2c6809000146001a5800d18006da0016c001b58cf9a8006d3382691bf34400da06f89237a48800848de022002d500104001a58cf1186e0563746d801b6800db26e4d80036919d340db836002180018d801c64005265201b00105147024005b6006d60016a000a6ccc0366b0d63386a001b449b1226541125a07800a4c9b91e0061300147800b5e00dad006d58016a5ab34ece1a6ec88db6246a0293dd809c80a4d55e2634605e9f0296bc0db5c06b2d02e81811690913588b801c54d5926006d634a6a001b48d19a06a55a001ac13435c00da4688d02624b9a815cd38a86281734a8b1a424cd18a062c133388b9a245400d264b01334068800a44 12 4095 5 31 11 2047 21 2097151
def cc_40_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0198031836300c6017c22f40de80b5116a02b04d600aa0554027c5cf019d033a02740419a6d2cda01ac135016a00d401a40a79a049608001000004 0xef9ae778d43ba0b80085800c2a00214001251db124e401e00a0d38805800828ed0120020829406800928eb89271c0f0050680502c0041400a09001041d3230ea8a60025000809800848014220021038c05802824e99a2548090014bc00a520051f0028f79809c008427581b0020d7a204c008257b812002d100108000b5e005ad002d58016a400b4e005a6f3c9379c48b3423d00d1cec48d4034620293de689c80a4d7882620085e00429002124010820083d0041c8020d401063cc02e00411002d78016b400b56005a94d0d380369401b46d59a10028f80147a0293d0289c80a4d4182620085e004293ac0f80107aeb02e004148020880104201a44004920024900103000a5e0052972493b90485c723ae311b002578012b400956004a97145380329401946e20a100a4f80a27404136014990024b80125a008290041080207401032008150040880317c018b600c5700629802d7c016b600b57005a9fb0d3fd6697e6347f21a180297c014b600a5700529f8893fc0497dc247ec921f608ffac477d4237e911980257c012bc0095b004ab80254c012a40094f004a580251c012860093fe809f0024f40126e00935004998024c80125e0092b0049380248c010be0085e0042d802168010ae00856004298021480109fcb04e004258021280108e01846004218021080106fca0360041a8020bf8605c0082b0041500209c0504c008230041100207c0103c0081d00dac002d0005279c0130 15 32767 7 127 11 2047 21 2097151
def cc_40_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7033a2a7404e809c0338027004e00892712021c143807e12f809ec0b78c249646046c40d011a0034006800d000d1a1a002c10580050c0a000420001 0x2d12003487fcd11fe25c0069513424c00692001a443b4900008500020c10414c002d3800b4d4b48f5fc23a7ec8d9fa235002578009527e45340194a006519f81454b44f40193a0064d9f71350064d00092e0024b401b440028d1f535c7d0d41ae25c00696001a543b4941f324c006910ec05c0024f00092c0024b000a5e00294801a4a00691800a3e0028f4ec04e0021340083a7c40d9f002600209400c5f93d16e4b45700314c00b5f928d6e49357002d4e4834f91cd2e43347908d0c00a5f00297a4025b00696a3f25700695800a5300294a3e24f8e893a3724b00692a3624700691a322438b090800a3f0028f800a3d00257e2815b88c55c0095388053e1c14b86051e131438484fe1113b8404de0f1338344bc0292d82c4ae0612981449c0292580448c9a12100217c0085b00215c008537f413df604e00212df204700210def0420020edd003a0020e52e0374ac0d8008330020c52e0274ac099ca02524007c0081b13005c008134100f0009487b4511cf05c0061513404c00212001844002101880347a95a000d60794d01e925c7a0941e715c002541b105c00216001854002141ce04c006111e545464c0d00284c002121e3044002101c902c00a0900182c0020a1e102400208001834 15 32767 7 127 11 2047 22 4194303
def cc_40_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a619a69a09a09818c68a18a08a08a07e66e86c16a15a85814e54c14634604414404211761031000e10c1025001000 0x61443e4f001a710f134006980010621d02800d4486d2e00396001ca90d2508642e00114000c690b94c858a242a4f2072710a134278980068f000c700063400b184144e002a6800428838122184d10e49904a3800b1a0054f000a700053400c98001062020280052813d260068f20c27001534838124084920c4784e23000a9a00149000a790523e8251900157801ab400d56002a941053801a9400d4681ca10014f802a7401536002990064b89c25a4982d1341280a07400832270150020882493002a59019208109e0010a09c47101a34248a60054f20202800634 12 4095 5 31 10 1023 21 2097151
def cc_40_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa26a20a01a007567217016655a65a05815614c54a146246046042226e260241221166160141140140086080080004000 0x472962314a000e447e42e25a1300088000644003af003d6801eac007523b5a7462d363d4931e2410071e8018e401c6a0063100a9ec764e402a6b039317f826be61153407a004396b81a8010c635488005288e5ae003d51f449876a3c8e0121dc97001c911a2407dc2e001141f80991aa4c00294462d72346a90024c0071e46609000c88006348b81245c4f000a580065e0072d00395800ca47724e8c5269e68fa3047a0152d8bc948054949e243168264cc128010e0018511593c0069c4544d001a60004188a40a0018d2276d913360895360039a001cc91226000b264449222148801640 12 4095 5 31 10 1023 21 2097151
def cc_40_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7454e02980d281a50148068c0d180a3011268f269d813b007600ec01a8634026800cc09686251048048418c881900320064009070a1010080c28003 0xb5e002d6800b56002d493434e006d2801b466acd0800a5e00294a6324e98890800a3e0028f40293d9604e4029359844c66012d97c4940085e002149f103e0020f4008390020d4008320020c4008307c40b80082900208800821002080009240024900092800206000a5e00294a5d24e97090a5b23a9688d80095e002568009560025480814e0065280194601c50a5913e9604ea571369584c80092e0024b4008290020840081d0020640081500204400c5f00316c00c5700314c00b5f002d6c00b57002d4e7c34f006d2c01b479e8d0c00a5f00296c00a5700294e7824f00692c01a479d890e7423f9c48ee6d2379ac8cc0095f0025780095b00255c009530025480094f0025340094b00252800947006518009450024fdef13e0024ec009370024cc009320024bc0092b00249c0092300217c0085e00216c0085a00215c0085600214c0085200213e6a04e0021340083f9900f80083b0020e8008379780d8008330020c80082f9540b80082b0020a80082700a098008230020880081f0020780081d0028d253348948d1001a4c94492250244006900008500065524e26c0069a001a649349824c06c00218000b6c006d9000a3c0028e000a340028c00082890409000a6c4849112d04c0021023d35c006d50ed23c0028e000a340068c0008288e0092465680035812925c914572441507dc170008508f0d7001b540068f000a380028d0ed2300020a23302400297000928002db001b6400293000a3c90409000a6c00696000a50 15 32767 7 127 11 2047 22 4194303
def cc_40_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf727d80e623980d427500c423100b226c80a61a980a60258894065009401f0c7c01d04446110042050014000f810a6818206001010400002 0x317c00c5e00716c01c5a00715c01c5600314c00c52002d7c01b5b006d5c00b53002d3c00b4e002d3400a5f00696c01a5700294c01a4fa5893401a4b00692401a4700691401a43a5090401a3f0068ec01a370068cc0095f00656c0195700254c0194f00a5340194b0065240194700651401943a445040193f0064ec019370064ce8e12fa244ae871279fc48c0085f00216c0085700214c0184f00613a6a04d0060fc0183e0020ec008390020cc018320020c5f202f0020ad2f02700208c9401f00206c5101700204c009489f45113404c002120ee0440021026903c98c0d001c540024e27b1349a0132620443b40f0008386ac0d0008300025227914400a13000848020110008409740b002824006d50009289dc4925c03c00a0d00702c0020a0028240020826704c9801100283c0020e2750340020c0009289cc4925b03c00a0d25802c0020a27202400208002834007162704509bc530009409b81300084800a110008409980f25f0349680b0028249580b0008289b009000820002d7800b5a002d5800b52002d3800b4d4d08f4f32396c48d4ed23100a4f41b13900a4d4071310021780085200212800849006118008410060d8008353b00b8008220028d000a340024f000b5e002d4a6934e9a0d0800a5e00296800a56002948ee24e00692801a463b490800a3e0028f66713d9984d40292d9944a402925958484008390020c40082d0020a40082500208400a380020e0009340028c000830 14 16383 7 127 11 2047 22 4194303
def cc_40_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd01ba037406d82da038069de4bb805d34ba0104e208040024c689801300200c3e047c00f801f0032186400a841500260844108800d081a00300800c 0x930a704800081800296800a5600692801a46a808fa9f2320025780095a002558009520065380194a00651801942a784fa9d13aa6c4da9a1320024b80092d0020a400821002074008190020540081100317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c01b4b006d1c01b4300297c00a5b00295c00a5300693c01a4b00691c01a43ab48feab23baa08dea523300257c0095b00255c0095300253c0194e00253400947002514009430025080093f0024ec009370024cc0092f0024ac0092700248c0085f0021780085b002168008570021580085300214800847006118008450020fea303e0020ec0083a0020dea10360020cc008320020be9902e0020ac0082a00209c0282600208c0082200207c0081e00207400b5e006d6801b56002d4801b4e002d2800b46006d0801a5a00695801a4a00691801a360068d40293da5c4e402935a284c68d129a184853403d0020e5ae0350020c5f502d4c409401b5a006d5801b4a006d1800a5e00696801a5600294801a4e00292800a4600690801a3e0068f68c139a144c40292da544a402925a084840184e006109f403d4c00d4ed02d0020a5330250020840193000696801a5600692801a46a3c8fa842320025780195a006558009520065380094a00251801942a4c4fa8a13aa484da821320064b80192d2580b45202501c0740081915005400811a4097001a5800695002a5000a5728f1500064d28d35ca30d428b15c00656001954a2854002b5c006d6001b54a20d40019440064d0019440064900095c006550009441680505a040a18d728535000a97284250a0c5700195800655282150a045300194400206280014 15 32767 7 127 11 2047 22 4194303
def cc_40_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd101a203400e506c9039203200e400c20d8207040539aa6034a06548244d480084190801f043e007c00e031c0038006020c000c18180004580800002 0x1a3400ad32be34800ad12bd340af00f000830002d100094cae857001954ae4532b8148adc5109e14050c8f000c5e00317400b4d002d2800b46006d1400a5d00296800a5600695401a5400293400a4a00291801a4500691000a3e0028f6b51490025054612dad04940085d0061540282d00a0940184c0064d000b5a002d5800b4e002d353e23dac88d40293d00a4d40085e0021740084a006118018360020d6b102e00208800c5f00716c01c5700314c00b5f002d7801b5b006d6801b57006d5800b53002d4800b4f002d3800b4d00297c01a5b00695c00a53ba893c01a4b00691ee9243b9c8fdad23db948eee1239b808dedb235b5c8ce2c23100257c0195b00655c00953b5853c0194b00651ed5143b4c4fc0293db444eecc139b2c4dc02935b1c4ccba131b104bebf12baec49eb612300217eb305e00216c0085700214eb005200212c0184a0021240184700611800843002104018370060d8018357f40bdf602e0020ad3502700208d0502225c07c0081b15405c0081300a0f000838ab80d000830a800b002824a740b000828ab009000820007162aa450aa41300084800a110008400024a2a7124a7c0f002834a680b000828a9809000820006d2801b4600297800a5a00295800a5200693801a4a00691801a420028f800a3d00a4b6a412900a4969a121006138008420020e4008310020b40082900209400821002d7800b5a002d5800b52006d3801b4a006d1801b4200692801a460028f800a3d00a4f69d13900a4d6a21310020f4008390020d4008310020a400821a708d000924 15 32767 7 127 11 2047 22 4194303
def cc_40_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00e00e00a7da60a41a029658687687416a56816236205e25e05e03362c32c02a12621c51c01c01441400e30e00c1006 0x317801c5a00715800c52006d3400b49006d1400b416c89393424db7c8fade23200a536c214900a516dd141ad017ab2052b701380184d0061300084900611507042002105fa02e7fc0b53602541c08ada24c8b88e0009388c0d22d93447f89713424cb600900734c002d2000b4400ad02d014800a51000838b500d2cf24800a9100294c0025200094401c50000818b2005000a3815cd700734cb4852002944b500d2ca134b48930bd24000a510009242f0052d024eb3c9080095e006568019560025480094e0065280194600250ace13eb084eacd136ae04c80712e2f44b49902d1580940181d002064018150020441b35c00a4f2c9130b28530bc1380020e0bd248b249109815c00a532c8014b1893002a48b1491002a400025700195400605001838b0c532c2148b04510af140002062c0014 12 4095 5 31 11 2047 22 4194303
def cc_40_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe01c86b9007181e3018c771806300c601605abc0d701ae015a06b00d581ab0154062cf9e4f34105820ac0930525023e187c00e821d000e580430001 0x317800c52002d7800b5a002d5800b52002d3800b4dc0893401a45be08f701239c008d6fb231006526ff14100a4f6fe13900a4d6f1131002124008410020f4008390020d4008310020a000b5e002d4800a5e00296800a5600294afc24e00692801a46bec90800a3e0028f40292dbe84a402925bb4486b104e0021080083a0020e53b0360020c40082d0020a8008290020a13b02600209400821002d7800b5a002d5800b52be0d3801b4a006d1af734200297800a520028f800a3d00a4f6ef13900a4d6f61310020f4008390020d4008310020a40082100249000924002060009280020600081800297800a5200a93af4242bcc8e802a360025780095a00255800952bc85380194a00651af1142bc04faef13abb84daed1320024b80092d0020a80082900a098008210020740081a0020640081800a0580081500204400c5f00316c00c5700314c00b5f002d6c00b57002d4f0f34f006d2c01b47c30d0c00a5f00296c00a5700294c02a4f00692c01a47c2490c02a3fc188ec02a37c0c8cc0095f0025740095b002568009570025580095500253eb014e00252c0094700250c009420024fc0093b0024e8009374e84d8009330024bc0092b0024a80092700a4980092300217c0085e0021740084fbf41380084b00212800847006118008430021080083fbe40f80083b0020e800837bd40d8008330020c80082fbb00b80082b0020a80082700a098008230020880081f0020780081d3b4d3000b48002d1134340b90922df2440020e2e8034b8cd22de3444d093000a48002910ed2400020a2d80240028e13935c3b4d32e62486c8912e8034b688d2e634c8c0d01b12447f00f00182c00208000a348b8092e434eb8cd0800a5e00696801a5600294800a4e00692801a46002908ed23e8c08f40292db884a402925ae04860003d4e00d40182d0020a401825002084f335c6c88f2d9230006170008507ec0b000a4c 15 32767 7 127 11 2047 22 4194303
def cc_40_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xad83ad80ac82ac80aa84aa80aa80a982a38c7b516e1a601c3bc9164b15811188118011800e860e800e80098a0980098005880580058002860201018100820001 0x257000934c600500095c0024900095cc6c53001944006053182480061231e358c74d531c25800a9500096c0065900095cc685631915400254000818c5c05000c5f00317800c5d002d7c00b5b002d5c00b53002d3c00b4d002d2f49349002d1c01b45002d0c00b4100297c00a5b00295c00a5300293c00a4d00292f4524900291f4224500290c00a41cf48fc01a3b0068df3423300257c0095d00256c00957ccc5540095300253c0094d00252f2f14900251c0294500250c0094100a4fc0193b0064df2513300a4bf1f12b00a49f1612300216c0085a002164008570021580085300214400847002118008450020feb303e0020ec008370020cc008320020bc0082b0020a8008274fc0980082300207c0081b0020680081700a05800813002d6800b56006d2801b4600297800a5a00295800a5200693801a4a00691801a420028f800a3d00a4e40293100a4b40292900a494029210020e4008310020b40082900209400821002d7800b5a002d5800b52006d3801b4a006d1801b4200296800a5600692801a460028f800a3d00a4f40293900a4d40293100a4a402921002178008520020f4008390020d4008310020a40082100317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c01b4b006d1c01b4300297c00a5b00295c00a5300693c01a4b00691c01a4300a8fc02a3b00a8dc02a3300257c0095e00257400957002554009530025480094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c008570021580085500213c0184e00212c0084a00211c0184600210c008420020ff1403e0020ec0083a0020df130360020cc008320020bc0282e0020ac0082a00209c0282600208c0082200207c0081e00207400c5f00317800c5d002d7c00b5d002d6c01b59002d5c01b55002d4c00b51002d3c00b4b002d1c00b4300297c00a5d00296c01a5900295c01a5500294c00a5100293c00a4b00291c00a430068fc01a3b0068dc01a3300257c0095d00256c0195900255c0195500254c0095100253c0094d00252c00947006514009430064fc0193b0064dc0193300a4bc0292b00a49c0292300217c0085e0021740084f0021380084b00212400843002108008410020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c008130020c13e14c0025030205c006152f804c0021231004400210000938c384d2fb03c0020e30d0340020c000928c2c492ff05c006152f403c00a0d2f102c0020a30a02400208000928c20492f303c00a0d2ef02c0020a30702400208000928c14492ed02c0020a30402400208000b4400293001c5800613000944 16 65535 7 127 11 2047 22 4194303
def cc_40_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8105e487709d037401d007011c007001b8262313944e013804d04a25250c88322008801e107801e007801b0c38d0e003410b082c00a0400a 0x297000b5cd04d6340354002d433f258cf89514603c0020c000a5c00291000a5c0028d3360240029733912800a49001824cd892001948cf116001c54cecd633a3540029b001a6400297338258cdc95000a500020a33502400717800c5d0025780095d00a524009410064f8019320021680085900615800851002118008450060f8008320020a940026002068028160024c000a5e00297400a5c00a95400a5200a93b2d24200a8fb1c2320025780095d0025700095a0025580295500254b3214e00652801946ca850b3113ec884eb30136c684c80092e0024b40082d0020a8028260020940081d0020680081900a058008150060500081100257000944ca00500095c002493270140025732c13ccac4d001814ca0d23271480061232e45800715001a64cb496002a540025b0019640025732a158ca455000950002063260140025700095c00605001848c90d63233540025b00196400257322158c845500095000206320014 14 16383 6 63 11 2047 22 4194303
def cc_40_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe905c0276c2ed01d707a80f4c0dc9ab9016c0ed805a02b4016802c8154895e96bc017802c8559007e68fc01f803e0238887000e00023404000408001 0x35f2340064936024ed7890802a3600a8d40293e00a4f40292600a494009242d45320913c0024b35b02826c09356014d6c4b00092012c0900092c26c073550101680500095e0065680195600254ab914e00652801946d605080293e0024e80093600a4c80512e0024a80092603048b1705ec1414aa704aa0011a0203e4240c8a102e0d40889b01e00c0775405cd441135601c00206354014002063510140024a355124d4c1b002864d481735005404c130e603c00c0b3c145f00b16c02c57f0114fbf35f00ad6c02b57ef8d4fbc34feecd2fb6347ed4d0c02a5f00a96c02a5700a94c02a4fec893baf24b00a91fad243e9490802a3f00a8f76523bd748e802a37e748d802a35e7057c0095e00a56c0195a00a55c01956e6854c00952e6053f8e14ee2452c0194ae1851c01946df050f6614200a4fc0293e00a4f76512fd844bb5d12dc5817c0285b00a15f03053ad813ea504b9fc11e6b04383c0fdd203b5240dd0803333c0bc0282b00a09c34023d7007c9a01dd6806c00819d6405f57015d3c04c00811006d6000b4000a4f34c1300020c000c5e00314800b5e002d6800b56002d4800b4e002d3401a49cf09074123dd348e74b235ce08c401949cb85040293dd284e402935ca84c40084d0021140083d0020e4008350020c400a34002d7800b52cfcd3b3b34200297800a5a00295800a52d2093801a4a00691b382420028f800a3dc904e71e13100a4b74712900a4971a121ad4138008420020f40083a5100d8008355040d00082d0020a800829d18098008250060900082100317400c5900315400c51006d7741359006d574435100297800a5d00293800a42cf88fb3a23200a5772215900a55743151c8c4a71d12100217400859002154008510020b4008250061714303c 15 32767 7 127 11 2047 22 4194303
def cc_40_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0a629498868238208207c37c07c07637607607037006a36a06a06a06a06a05e65e05e03362a42a02a0281014000000 0x1b614cdf8a26ee973844a9c116c00ab27025338027800d2cdfc0c6fa05001aa9bc14cdd49e6e44b000831b7014002ae6e00636d029bc15c002a26d8053752b800534dac0a6e457000a49b5014002ae6e05505a029b705cdb42a6d81336b079b502c0020e00157b7b2ba0055c006ad00355b7a2aa00d54002a96f253b7729bbb13edd09eee64bb7125a4f01ddbc0d00106400831b4816da00aece050008220174c00ba200591002a980052400b1f0058f402c6bb1232002af00356801aac00552d90a700352801a8db194200a9b0054d402a5db112d0140e8010644e02a00411 12 4095 5 31 10 1023 21 2097151
def cc_40_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2094f8e38c18258017467407217017006e16e06c16c06c039a3613222e22641c51a11a00e60e0083080042021001000 0x2b4ee90d0802a5e00a94ba324ae8091802a3ed888f40293ee7c4f79e13c00a4b80292d74c0a50a02100a5a000960006550009240029b002a6400a5339b13c0064b001944e6494002a4cd789038d158ddc54001944e5c52001b4400291000944e5917b95452002d7801b5a006d5800b52e28d3b7734de50927932410068f402a390068d402a31e48527911410064f7901390064d763131ae813681045ae40f400839e3c0d400831e14510019440024d0019440024900095c006550008181680538d25c0069538c14ce2c4f38a12cd7c8d002a5ce2094387240de457001948e105038315ce145337e014de0533831440024d000924 12 4095 5 31 11 2047 22 4194303
def cc_40_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc69c41be3ac9aa1a81a80a619688688418406cc6c066352a5203ea3c13c03a13a03a03a0362097061060060060003000 0xa9139b23800a8d00096c0065900093c0064e0019340024c00193000a9335e240ef4513a3244e2c8e002a34e50570019540064f38a13800a4d001930e888d00194ce848d002d68ee958002a5ce20943a0234ee4573b805cedc1438023800a8d39315c0065500293c0064e001934e284c00194cec0d3802b4d00a8f7b4235006568019560065280194600a4dbb313500a4b80292dd7c8d00194400649002b44e30933b1244ec08f39215c0065500192ce284a39012400648002b5c00ad338124ceb89139115c0065536312c0064a001924e284835f234eac4f3a812ee9c4b402c5a00b15802a4e00a937ac23dd788ebaa236ea48d7a623400656801956e645340194a00651b871450065100293e00a4f75e12d0064a801926e2049401924d7c8d3a2450d7c903a1040 12 4095 5 31 11 2047 22 4194303
def cc_40_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8882850760c96001521c518151014d084d004c024b814a8249034900490049004783408e408040803f823f80329a0e490e000b850b8009840901040a01060002 0x2061ef80a0009287c0248f781b00143200b04438e0780140b20d22f802c5b0058af06514e0c1af802b5b0056af05cd4e0b1a7c1534b82268f040d0c0152f802a5b0054ae00a94c01527c0e24b00548f03090c0151fc0a23e00547a00a8dc0151ab652336ba46502457c004af00295b0032b400a55c00cab4071530012a501853dff8a73f714b003294fd851c00ca33f11437d228400a4dc0149b0029356ca25efa04b9ae896b1f05f0050b600a15d83029abf04f556096a2411d38821a1103f3ac0765380dc868198d002f00505600a09c1b011be701f15603af9406c0040cbe40177c402af7404c00408802a400058b400b159ec9a6bd23450014bc00696800d2b000a5200549c00a93400d1f36323a7a646c0068c8014a680294500527ce904c80149680192900524a00648555024a7004157a05a0020a5ed812800821001488eac4f000dac3d9350005698006d2000da23633407b029000a511eb1263a31307442400064c1af890002c58005298f3c10000da43cf34074224000b5a1ea2b0002b5c0036b0006d51e99a8001b487a4680f30900014ae3d1150740240f40171e70283cc354796498002d7800dad001b560016a4f24d3800da5001b4657a6840148f40051c80423500146200a4f40049c80293500126200a1680142b2bc04e4de08400a0d80141a9d502a29804c00a0680140b002c5f0058b600b15c01629802b5f0016bc00ad6c00dad002b570036ac00ad4c005a9002b4f00569c00ad2c00da5002b4700368c00ad0ded1a1002a5f0054b600a95c01529bd724f7aa496f3491de5121802a3f00547cd848f4014af80295b0052ae00a54c014a780294b00528e00a50c0149f80293e00527a00a4bc0149700292b00525200a48dce8910029210050be00a16c0142b80285357609eaa012d43823a6d04300507ef200f40141d80083900506e00a0d40141980083142005e7500aca581390b02300503e00a06c0140b80281378c468006551cb8a600194400124800257000ca2000818788028002511e292c002a540012d8006590004ae3c31587842a8002541cb0a600194472a2b8006550004a60019480032880025000151a002954 16 65535 7 127 11 2047 23 8388607
def cc_40_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xe02e00de1de0da2da0da0c89c23c20c01ba3b81ac6aa1a62a60a03a009c29c07d05164654413e338338005a040002000 0x3f5289fd92c0029e7f693000a49ff25c0072a7fa5b002ac9fe144fe89e6c64b3f9031fc014d90ae003523f4281fa94cfb8a60014f35f25800524fbd2e7e89535e479f9944fc89e0034b3ab24800544fb89a7dc53000a79f612cfb09a001493f047daf232002af00356801aac00552d90a77de537d326df6935e40977d64b4af03a00419fa80a80104402c9dd824200b1eec48e802c6c01635002af00356801aac00552de4a700352801a8dc514200a9f0054f402a5db112d00c0e8010644b02a00411298a22a04f000a59f30282b0127c2053e625800520138120014b0ac039f0010002af00356801aac00552b0ca700352801a8df19420029f0054e802a6c0053200c970014a800a4c09122c802f61014ac009d3984275c1d29e0d8b205c1b8222b00f00a077df0b9f081c 12 4095 5 31 10 1023 21 2097151
def cc_40_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe52f881e203801d41b206b822d81a622901a402900a40230c8a062807a21e80662998054253834a090053810d813404d003008c003000018 0x2c5f0058b600b15c01629802b5f0056b600ad5c015a9c3234f8606970acd1e141a1802a5f0014bc00a96c00d2d002a570034ac00a94c00529002a4f84849c00a92c00d25002a4700348c00a90c01521002a3f7d047c00a8f4014af80295b0052ae00a54c014a780294e00529600a51c014a1c211420052770284e80149c80293700526c00a4cc0149880292700524c00a4940142f80285b0050ae00a14d62027aad04b51c08e9d010d0901f9d803b2a206e43c0cc0141780282d0050560020a401413c1f0250050460020840140f80281b00502e00a04c0049200094483a4b000a950004ae41c1588362a8002540004b600196400129800652000ca20009408104b000a950004b60019640012b800656000caa000950005268fc89200152240515c0032a800a53000ca40019446c6280f2c4d0016b44145600054b8fe8940014ae0019580032a8d8c542020a60019448260b9048141eb09a40325c0034a903c531fe0a236312c003250dcc49000c90002b548044b8006951d811e40d14c7e62880064b1c50940019246c6240d888f80151ec0114e7e028400a4d80149a80292681624ae78490014b40009600032a800297000492000a6c0054c800a5120409e00192c7fc2b0fbc54000ca236012c001688fec500004a23ee1340016bc006d6800dab000b526c669cfbcd3602926c0424500547a0068e40151a801a3180629300850400c9eb7313900326ae284c60089736012258607a0020e60001a800831 14 16383 7 127 11 2047 23 8388607
def cc_40_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd801ae06f4d5e80ba077402e015c00b8016c0ab44af4f5b06b6014c429805300a6014c025884b009601084a10040048000a0c1302260030386000018 0xb402800257800cad0019560012a400a538004a50009460052848544fa1f09d16e13687a2640064b800495000926003244c98179858292c804e4ee08476c0e8b501b0c202e0720442ec0780380ec3905c86c0690ec0700040c4390140010310d80500049443a1248700d80061900e02e43704c86a0889700f003816001c5f0038b600b16800e2b802c560038a71a4d7c00dad801b578c86a718cd3c00da5801b478c468600a97c00d2d801a5a0034ae00695801529802a4f00549a00692c00d25001a4700348c00a9140151fc2123e81847600a8ddd6919ba52328c22be00257800cad80195a0032ae00655a300a980095200529e00a538014a6c5f13f8b227d1584edf489d45513789826d10c4cdb309900192f00325c0064b59282f80185b0030aec2414d6a82780184b00308e9d810d0981f9d903b2d206e4440cc6881780282b00504e0e008e2100f8ba01d8800360020661f80bc3c015868026002045dc92200294c7e028109cd7000daa002a3c003470dd88d000d1843112800524800b5a217ab042a34077a4b800a572170a842d05c8580a10a9152131ae001b54003478e288e000d1a002a3085225000a490005220029240058b400b158005af001b5a0036ac002d48015a7002b4d84e49309890400d1eb7623900346ae288c4014a680294500527a0064e40149a80193158c07a0020e61281a800831003278d7c4b00162d002c560034b400695800d25001a4676047c00a8f4014a700294d7e027508c4d8014934221250014bc00696800d2b000a5258c49c00692800d2342024200647c0028e80051b00623200525a0024a4014928009210050bc00a1490701f11003200505c00a0b40140d002816 15 32767 7 127 11 2047 23 8388607
def cc_40_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06c07601ac1d60516a803382922c31a1810c0801c001f04f807a0bd00ec07403419a00c045c12e01700a843090e28604186003 0xe340018d22f35e8bad4a2e34e8b6d080065e00396800e560019480164e00392800e46005909c523e6e88f6069397024c40152d0034a4015250034850b83d2da0d50a82d0010a62d025001086259347d84d0005248b0931f6a448045722b93c7144b00164c003901d4a306ec531f69388944c22a348003922299480018e1f61386be4800075e003d6800f56001d480174e003d2800f46005d0a2925e8a294a2824e89e909f6a3e6c68f61193e0054f400d390054d6271320034c400d308464b9f9929754489d712174c4822683d0010e4b70350010c50b02d2d60962495c8964f2228146ea4f224934001491b593c88a4d1ba24c8949122416c003591c895c88e4f1b192c88c062220141945716793c0014b2208281760921d8148824b0005200a80900052c1760721d010 13 8191 6 63 10 1023 22 4194303
def cc_40_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd18bd00b216a51aa481a480979a724b7181649a6401561c56005581489a24492302218321801f841f80198c1901188118011800128b0e090a08058903050006 0xda5001b460014bc00696800d2b000a5200349c00692800d23001a4200347c0068f400ca700194281e272e304c401496b7312900524ae284850f8168008298fe04a002084005af001b5a0036ac002d4800da7001b4a00368c006d0800d25001a4600347c0068f40149eb6313900526ae404c5fe094bb11218fa07a0020e4ba81a8008310038b400715800d2d001a5600549a00692800d23001a4500547cec08c8004af00195a0032ac00254800ca700294d6ec27cd8c4e9e989b38a13200325c0064b40380e8008190a802a00204400c0a00095e0032b4006558004a900094e003294006518004a121f13e8f42745d44da3c89900712e0012540024980d89100185e0030a400612800c2321d03e23406431c0b81d81100181e00303a00717c00e2d801c5a0038ae00715800e29801b5f0036b6006d5c00da9801b4f003696006d1c00da1801a5f0034b600695c00d29801a4f00349c00a93400d23801a450034860069080151fc0e23b00546eebc8cc00caf80095e0032b600656800cab8019560032a600254800ca380194600328a0064fe3f09f00193b0032740064de3e09b0019330032640064be3d89700192d0030be00616c00c2b80185300309e00612c00c2380184343807e7800ecba01b9180331a405e00a0ac0141383a02300303e00607400c0d80081900302f1e005400c09800811003478002d7800dad001b560016a4006d3800da5001b4600368400697800d29001a4a00348c0068d800d1a80293d00527200a4d40149880292d00524a5cc0f40041cc7603500106277c0a48b810801a300036bc006d4800da5001b460014bc00696800d2b000a5200349c00692800d23001a4200347c0068f400ca700194200527a00a4d40149680292900524a00a484ef01c91603143405a0020a63a01280082100309800317800e2d001c560018a4006d34005a4801b450016825cc93639124c7124543448200a534004a480294500128200617800c2900184600308a0060e800c1b21902e22a04400a0680140b001c5f0018bc00716c00e2d001c570038ac00714c00629001b5f0036b6006d5c00da9801b4f00369c006d3400d2f801a5b0034ae00694c00d27c7524d00349600692400d23801a450034871cc90400d1f801a3b00346e0068cc00caf80195b0032ae00654c00ca780194e00529a0064fc00c9f00193b0032720064cc00c9900293100525e00a4ac014938029230030be00616c00c2b80185300309f1c013400c2580084900308e00611400c2180084100307e0060ec00c1b80183343005e7700acb881391302300503e00a06c0140b8028130012891504d0004ae45313400124800257000c9a0008188d80291b916000e2a46d2580054a80025b000cb200095c8d62b11a8550004a845e13c8a42680025100049200193c005ad11a0d7000daa467238005469174532288a200093c8cc2711944d000498001a548ae49000a910014a638a148005288d8c5022e09e45013488e47000a8d22d8a644f144005278d8c4e00149a38a1300058d000b16000e2a001a680034b000695000cb40009600032a80029b000d3200295c0032780064b1d6120002a3c003461160521ba0a03d3134 16 65535 7 127 11 2047 23 8388607
def cc_40_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x84c0bd2a99a9ecd00600d300016438b18158c029268fc9a7c043dc09e218a892540028041400097124b80254112a007f2c3f011f800fc006336318018c009a58009a0000 0x93e268002d3c00da5801b4700168600293c00d25801a470014860068fc00d1d801a3700346600253c014a680194b00328e006514004a180193f0032760064dc00c9980292f00525600a49c0149180084f00309600611c0042180183f0030760060dc00c19ca402f94605728409e4f01180081f00103600a05c01409800c5f0038b600715c00629800b5f0036b6006d5c005a9801b4f003696006d1c00da1800a5f0014bc00a97400d2b801a550014a600294800d27801a4e00349600691c00d21801a4200547e00a8ec0151b802a330032ae00655800caa80194f00329c00652c00ca500194700328c00650c00ca100193f95627c0064ec00c9d00193795226c0064cc00c9900092f00125c0024b40042f80085b0010ae00214c00c2780084b00308e00210d1401f80083b30206e0020cc0141780082b00504e00208c00c0f80181d0010360060680040cca801800302e00605a5280ac9d0140010260020440062f001c5a0038ac00314800da6801b4900368a006d0400d2d001a5600348c00691400d1f001a3200129a00a524004a280294100525a00a494c002680084993608a0021051381697e0250036b4006d5800da7001b420014bc00696800d2b000a5200349c00692800d23001a4200347c0068f400ca700194200527a00a4d40049680292900124a00a4851301e97d03544805a0020a64c8128008210030480031740062c800c550018a2006d7400dac801b550036a26009764b92cc962554484a2002574004ac8009550012a20061580042a80084a00108c0060f80041900082a2f804c0020680140b001c5f0038bc00717400daf801b5d0036b6006d6400dab801b550036a6006d44005a7801b4b00368e002d0c00d2fc9a25d0034b600696400d2b801a550034a726094400527801a4b00348e00290c00d1f801a3b00346e0068cc004af80095e0012ba00253c004a700194b00329200250c004a100294100327e0064f800c9d8019370032660064c80149780292b00524e00a48c00c2fc9505d0010b600216400c2b8018550010a600214400427b3304d00109600211c00c2280084300307e0020ec00c1b80083344605e0020acbd81380082300503e00206c0140b800813005298002520014a20009400032492488e00151a00293c00127000a4d000498000c5f0018b600315c00629800b5f0016b6002d5c005a9c9334f003696006d1e489a1800a5f0014ba00296c0052d000a570014ac00a95401527801a4b00348e00a90c0151f802a3b00546e00a8cc004af80095e0012ba00253c014a700094b00129400251c00ca30009430012840024fc0149f00093b0012740024dc0149b0009330012640024bc00c9700092d0010be00216c0042b80085300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e0020740040d80081900102e00205400409800811005698d8cd21bc9a2002b4091649121c9124789c0029340036a9228d22431a2002a4c714490d909100152048d1280052480028d00149248b34e91468400297800d2d001a560014a4de493800d25001a4671448400a8f80151e80293d00526a0064b4014948019250052428880b400414c890250010420029300062f001c5a0038ac00314800da6b6334900368ad90d0401527002a4d90e47d2188c8014a700194d00329800a52400ca2bb414200528200a4b80149680292576824521413400424979045001082002d7800dad001b560016a401cd38005a5000b4601068520c8f51111c9792359044620064f40049c801935001262b501393c82100283e00507a00a0680140b001c5f0038b600715c00e29802b5f0016bc006d6c00dad001b570036ac00ad4c005a9002b4f8f669c00ad340152f801a5b0034ae00a94e47127801a4b00348f23090c0151f802a3d0054772208e40151bc8423500546600a8c4014af80195b0032b400655c00cab002953003296006528014a480194700328c00a50c014a080193700326c0064d40149780292e00525600a49c01491bb21220050be00616c00c2b8028535ac09e00612c00c23a7804300507e00a0f40141d80083900506f2040d40141980083144005e7880acbc01391b02300503e00a06c0140b802813 17 131071 7 127 11 2047 23 8388607
def cc_40_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6aa92a89280869886807a987a017a00798176867484748072847201720071816c8a454f4500381a38002c1818281781168204a4048004800401008700800001 0x2d3c005a5800b4700168600293c00525800a470014873108fe6191dcc123797e46600253c004a580094a00128e002518004a180193f00327600a4dc0149980292f00525600a49c0149180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409800b4f001696002d1c005a1801a4f00349600691c00d21800a3f0014760028dc0051980194f00329600651c00ca180093f0012760024dc0049980292f00525600a49c0149180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409800b5e0016a40029780052d000a560014a52f093800d25001a469644840028f80051e80293d00526a0064b4014948019250052420020e40041880082d00105200209400410800c5d0018b200315400628801b5d96e6b2006d565d1a8800a5e0014ba0029380052100195d0052b2006554014a880292d00524a0021740042c8008550010a20020a400410800b440016a92e116000e2a000b5c96e6b12d8d50005a8001a540014892c04a001492000a5c0032480020a259812000b549606912d116000e2a000a6c0034c80029725912c4b12540014a12bc4a001492000c5f0018bc003174005af800b5b0016ae002d4c005a7800b4d001696002d2a629a4cbe34800168e002d1800da2cbd344001686002d040052f800a5b0014ae00294c00527800a4d0014972ec92400523cb92450014860029065a91f801a3b00346f2b88cc004ad80095a0052b200255c004ab0009530012a200251c004a300194500527e0064ec00c9b80293300525e00a4ac014938029230010be0021740042d8008570010aa00214c0042780084d001096002124004238008450010860021040041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c00dad001b56003694006d180052f001a5a0034ac00294800d27001a4a00348c00690800d1f001a3d00329c0065080149c80293100525a0024a40149280092145605a0020a6560128008210016bc006d6800dab000b5200369c006d2800da3001b420034b400695800d25001a4600347c0068f40149e80093900526a0024c40149480292195407a0020e4c201a80083100169e002d2c005a3800b4300149e00292c00523800a4300347e0068ec00d1b801a3300129e00252c004a380094300327e0064ec00c9b80193300525e00a4ac0149380292300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b80081300302860c0d000c0a000a5d0034aa002578004ad0009560012a400653800ca50019460032848ac4fa5389d18413694c2640024b8004950009260012440021780042d0008560010a4006138004250018460010848a40f80041d18203600106400a0b8004150028260010440060780040eca00300036b0002d4000da44a23400052780024c24f8104a0230 16 65535 7 127 11 2047 23 8388607
def cc_40_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5078a030c16180c301820ae04d985b2035e0eb01d4838f351e02301c6008a05140228044027f126d24d409a80300a189030006000c000c181800006 0x9ba2b937c4b26d00a3721289ba248da84a26d0923712389bc4693705b000cb239315c8b629800a4f26d80c4d90144784b8b8c9300051e4d603845a0693440926b09e0009302660680028f1168164d00200012b80065502d00a000a5e0034b40069580052913424e001494002918d5921001a3e0014740028d800d1900292d1aa25200a49669890b3505e61c0a4b601393d82123303e23c0648b40b87681688101a0d402d33c172688164cc01400105133c090004144cc0240012713404d2670360018641e80b89a01307681e4cd02c99604800717c00e2d801c570038a73c4d7c00dad801b579e06a73a4d3e731a6801b4b003694006d1c00da34ed3459d84be00297800d2d801a5a0034ae00695a75129800a529d249f39c93a73126801a3f00347c0068f6570af80195b0032af24454e460a780194b00328f18850e1409fc1013b79426eed44ce7289780292d9c62573844a6700938029259b0246d984859a02f80185b0030aec3014d7482780184b00308e9e810d2101f9e403b30e06e4740ce6b817a2c02d9aa0560020a66a013cd20259940460020846980f87f01b0d202e0f004c00526001b580016800064c26381e0008300018bc0031680062b000c520016bc002d68005ab000b5200169c002d365c126801a4900348b2d09065b91ecc823998c46b2c88c4004ad00095600529a00652400ca280294100327a0064e400c9a80193100109a0021240042280084100107a0020e40041a8008310038b0003140014a60019409840980021000052e001a54960250006490004144c0024 15 32767 7 127 11 2047 23 8388607
def cc_40_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf069b28998388a288018800880087028700870073285f2834d5340130083000300027912603258123052104208116941307108510010e830e80019a00030000 0xa000b8006150108260018440300793fc0d000da7801b4b00368e006d0c00d27801a4b00348e00690c00d1f801a3b00346e0068cc00ca780194b00328e00650c00c9f80193b00326e0064ce17097d0412b89c24ee2048c00c2780184b00308e00610c00c1f80183b00306e0060cd220179e802b31804e48c08e8180fd0201ba0202f3f804c004ae00195400302800317800e2d001c560018a4006d34005a4801b450016824d0934005249b124500148200a5367e0a48029451b228200617800c2d0018560030a400611800c2280183e0030740060d800c191f702e3ce054628098910110d801e1080341b80582000918b23c9f00b800615000da7801b4b00368e006d0c00d27801a4b00348e00690c00d1f801a3b00346e0068cc00ca780194b00328e00650e7d09f92213b5b826e7dc4cc00c9780192b00324e00648c00c2780184b00308e00610e7c81fcf703b9ec06f3d40cc00c1780182b00304e00608e1680fc1301b7a002eee004c005a7800b4b00168e002d0c00527800a4b00148e00290c00d1f801a3b00346e0068cc004a780094b00128e00250c00c9f80193b00326e0064ce16097c1212b79c24eedc48c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c00e2f800c5e0038b600716800e2cd094580038ae00715800e29800c520038a342114000daf801b5b0036ae006d4c00da7801b4e00369a00697c00d2d801a570034a600693c00d274e724d00347e0068f800d1d801a390034660068ca7691880195f0032b600655c00ca980194f00329c00a536838a600194b00329200651c00ca28019430032854145067e8a000193f0032760064dc00c99c2b12f822256f3449ddb09180185f0030b600615c00c2980184f00309d3ec1367a02600184b00109200611c00c228018430030840021067982000183f0030760060dc00c19a4302f3cc05662409c900118d701f1040361b405c1f009801a549d66b8006d5000536001a640014780068e000d1a000a300038b200714400da74e834d00349d3bc93677126001a3e00347a00653800ca142a13d79826a00613800c211e503923e0620069a000530001a54001488002db000db24eb25c0034980068f000dac001b540036880068f000522000b5e0036b4006d58005a9001b4e9d069a00692800d24801a469d04820068d800d1a80293d72027200a4d5b189893403d0010726b80d400418801b4600368a00691800d22800a4400347c0068f61312e48a24c7144793904e00149a4df1249c8478dc48c00149a4af25e9244a523493a2392142923e70046400257800cad0019560012a4d9053800ca50019466c62840064f80149d002936003264e284b9b88968d602d0d604a3540740040cce2015001022dcc8f0014964de120 16 65535 7 127 11 2047 23 8388607
def cc_40_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd380d301d085ce05cd81cc03ca83ca80bf96bf80bf01bc859849980094878a948a807e987e8072984e493a2826281228118100a2000100000000000000000000 0x14784f1f592451d24480a2b800a5322809a19635c001698b7c8d28d0241af044a2a069468530004a01ae0440016986bc0f28a018000b5e0036b4006d58005a90ed34e001694002d18771a1001a3d0014720068d40051880293d1c227200a4d68b898ae804e4fa0846bc0f89a01e9ed02a32a04d4540f0004a451414439e0b84d01313181a001c5f0038b600715c00e29d2935f0016bc006d6c00dad001b570036ad4a0d4c005a94e934fa1e69d398d369312f801a5b0034af49494c00d25801a4aa2049200691c00d234e92439cc4820068dc00d1b001a3596a2be00656c00cabc9315391c29e00652c00ca3c63143a4827e00a4f69109dd20139a3e26e00a4d68e099be913186425f0584adeb893bbc12367a0be00616c00c2bb0f0535d409e00612c00c23a7c043a3607e6b40f68c81d800839a3006f4580d68981980083149005e7b00acca0139280231be03e22006c3980b84401300368c006d1688923001a459dc4893a08f800d1ece834d003694006d1800da2800a5e0034b400695800529001a4e9d049a0068f800d1e80292d6e625200a495c50908ed02d0010524cc09400410801a5a0034ac00692800d2343123e71646400257800cad0019560012a400653800ca5001946003284dd84f80149d0029367142640064b800c968de01d00103343805400408800a5e0034b400695800529000a4e003494006918005210ed23e0014740028d87991900292d1bc25200a4968609080185e0030a400612800c2323803e24e0640060b800c16801c5f0038b600715c00e29801b5f0036b6006d5c00da9801b4f00369d440d3400da3801b45003686006d0800d2f800a5e0034b600696800d2b801a560034a600294800d23801a4600348a0068fe8791f001a3d0032be00656c00cab80195300329e00652c00ca380194386027f0544edea89bbbb13300325e0064b400c95d0d12900324e00a49400c918019210030be00616c00c2b80185300309e00612c00c2380184348e07e7ac0ecc901b92603300305e0060b400c1580082900304f42c09400c118008211b803e21806c3880b84201300369e006d2c00da3801b4300349e00692c00d23801a4300347e0068ec00d1b801a3300329e00652c00ca380194300327e0064ec00c9b80193300525e00a4ac0149380292300309e00612c00c2380184300307e0060ec00c1b80183348c05e7a80acc881392502300503e00a06c0140b80281300169e002d2c005a3800b4300349e00692c00d23801a4300147e0028ec0051b800a3300329e00652c00ca380194300127e0024ec0049b80093385e25f0504adea093bba12300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b80081300369e006d2c00da3801b4300349e00692c00d23801a4300347e0068ec00d1b801a3300329e00652c00ca380194300527e00a4ec0149b80293300325e0064ac00c9380192300309e00612c00c2380184300507e00a0ec0141b80283300305e0060ac00c1380182348a03e7a406cc700b92401300324000697800d2d001a560034a400693800d25001a460034850b88f9fd11d3d123671046400257800cad0019560012a400653800ca500194600328400a4f9b189d3d31360052640064b800c968db02d10a0521bc094208108d901d00103341805400408bfb14c 16 65535 7 127 11 2047 23 8388607
def cc_40_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f804c4726201241a7fe4be03dc850d3225f9425f3d15346649328117c30be005a892d40136689b00409a0da58660c2e0a168109440440c1d0a0e01064183200032c0003 0x62f000c520016bc002d68005ab000b5200169c002d3400d2c800a51a4e49a00691400d1e801a3900346a0068c400ca4c6e14100527b4f84e40149ac6b1310010920021040041e80083900106a0020c40052f000a5200549d1b490a0411d002a360012bc002568004ab000952a7829c00652800ca346b14200527c0064e800c9b00293200125c0024b40041480082100103a0020640040a8008110018be0031780062e800b5f0016b6002d5c005a9800b4f00169a002d2e9e9a4800b4700368a002d0c005a0800a5b0014b54e49640052b800a560014a600294400523800a4600348b4988fc00d1d801a379e246600257c004ad8009570012a600253c004a680094ba7629200251c014a280094300128200a4fc00c9d8019378d226600a4be0c09580292777e24600217c0042d8008570010a600213c0042680084b00109200211c004228008430010820020fc0041d8008370010660020bc0041580082700104600207c0040d80081700102600716400628800b560036aa006d2800da3000a560034ab4c09500051f000a3d0010720020c40041500182600169e002d2c005a3800b4300149e00292c00523800a4300347e0068ec00d1b801a3300129e00252c004a380094300327e0064ec00c9b80193300525e00a4ac0149380292300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b8008130014bc0029680052b000a5200349c00692800d23001a4200147c0028e80051b000a3200525a00a4a4014928029210010bc0021680042b00085200309c00212800c2300084248207c0020e8a381b00083200305c0020b40140f00081a00502c002048005a7801b4b00368e002d0c00527801a4b00348e00290c00d1f801a3b00346e0068cc004a780194b00328e00250c00c9f80193b00326e0064cc0049780092b28e24ed1848c0042780184b00308e00210c00c1f80183b00306e0060cc0141780282b00504e00a08c0140f80281b00502e00a04c0062f801c5b0038b200715c00629801c510016be002d7a9c9ae801b570036aa002d4c005a9001b4f003696006d1c00da1801a570034ac00695400d27801a4e00349600692800d23801a460034860069080051f800a3e00147a00257c00cad8019570012a600653c00ca580194700328600a4fc0149d8029370052660064bc00c9680192b00525200649c0149280192300324200217c0042d8008570010a600613c004258018470010869280fc0041d9990370010660060bc00c1680082b0030540020a69c01400182700304d4dc0969b01200082300104200a07c0040d8028170010260031740062c800c550018a2006d7400dac801b550036a20029740052c800a550014a200a574014ac8029550052a20061580042a80084a00108c0060f80041900082a33004c0020680140b001c5f0038bc00717400daf801b5d0036b6006d6400dab801b550036a6006d44005a7801b4b00368e002d0c0052f800a5e0014ba00293c00527001a4b00349200290c0052152f24100347e0068ec00d1b801a330032be00a57400cad8019590032ae00655400ca980295100129e00652c00ca380094300327e0064ec00c9b80193300525e00a4ac014938029230030bf4d01740042d8008590030ae0061540042980085100109e00212c0042380084300307e0020ec00c1b80083349205e0020accb81380082300503e00206c0140b8008130034980068f00062f000c5d00369b4c8d140052d001a5600348c00291400d1f000a3d0032b200a54400e2c801c510016bc002d7400d2f000a5da604b80068f80051e800c5e0018a4002d78005ad000b560016a4002d38005a6801a499d64820068f400d1c801a35003462006526340a080293da5c27200a4d63309880084d00108a0020f40041c80083500106200297800529002a4e8ce48400a8f9cd91900095e0012b4002558004a952c14e00329400651a330a100193e00527400a4d800c9900092e00125a0020b40041280081d00103200205400408800c5f0018b74c51640062b800c530018a2002d7c005ae800b5b0016b4002d5c005ab52f355a4a69e006d2c00da3cf03430014be0029780052e800a4fa5a49c00292c00525000a4700348c00290c00521000a3f00347c0028f4004af80095b0012ae00254c014a780194b00328f19050c0149fc1713b00526eef84cc0049780092d0012574ac4a4004938029250012460024840042f80085b0010ae00214c0042780084b00108e00210c0041f80083b00106e0020cc0041780082d0010560020a4004138008250010460020840040f80081b00102e00204c00db4000b600036a80031b000e3252735c0036980068d0005a25274580038a8002db000db2000b5c0036b0006d50005a8001c680018c0006911ec9ae36334c90e46948c520014a251e134a46498fac900014a248f24e8ae484fc88e9ec11b00095e0032b4006558004a937914e003294006519c50a100293e0032740064d80149936312e7d625a3840740040cd21015001022e40d300149e51d130 17 131071 7 127 11 2047 23 8388607
def cc_40_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xa38051a068d014680a183cb8aa3450f3cd79c039a69cd00d6a06b40358059234a2cd514025a612d00899a444122004ee4475833ac01d404ea0075003094134a04b9e004b 0x2ae09055c2340012b8006551cb8a600194400103156c050005a7800b4b001694002d1c005a3000b4300149e00292c00523800a4300347e0068ec00d1b801a3300129e00252c004a380094300327e0064ec00c9b801933abe25f5784aeae893d5a12300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b80081300169e002d2c005a3800b4300149e00292c00523800a4300347e0068ec00d1b801a3300129e00252c004a380094300527e00a4ec0149b80293300325e0064ac00c9380192300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b8008130018be0031780062e800b5b0016b4006d64005ab800b560016a6002d44005a3800b4600368a00297c0052d800a570014a600293c00526800a4baca49200291eb1922800a430014820068fc00d1d801a3700346600257c004ad8009570012a600253c004a680094b001295580526ac8a400094700128c00a516ac0a20009430012820064fc00c9d80193700326600a4be0d09580292778224600217c0042d8008570010a600213c0042680084b00109200211c004228008430010820020fc0041d8008370010660020bc0041580082700104600207c0040d800817001026006d6800dab001b4e00368400297800d2d001a560014a400293800d25001a460014840068f800d1e80293d00526a00a4b40149480292500524294c0f4df01aa5102d00105355809400410800b5e0036b4006d6400dac001b560016a54c8d44005a7001b4a00368c002d0800d2d001a590034b000695a99128801a4e0034840068f800d1e80293d00527200a4d40149880292d00524b5500f40041c9bf0350010629480b4de8128018240016bc002d68005ab000b5200169c002d28005a3000b42aa447a9448e4df91ad5123100527a00a4e40149a8029310010b400215800c2700084200307c0020f4004151bc02600103400a0580062f800c5e0038ba00715c00e2a800c530018a4006d5c00dab001b5500169e002d38005a6800a5f0034b600696400d2b800a53a624a200693c00d25801a470034860068fc00d1e801a3baaa4720068dea991a801a3300346200257c00cad8019570012a600653c00ca580194900328e00650c014a080193f00327a0064ec0149c80193700526a0064cc00c9880292f00525600a49c0149180085f0010b600215c0042980184f00109600611c0042180183f00307a0020ec0041c801837aa006a0020cc00418a4f02f0010566ec09c0041180281f00103600a05c00409801c5d0018b200715400628800b5d0036b2002d5400da8801a560034aa00692800d23001a3a00346c00a574014ac8029550052a200a4a4014909ba05d0010b353815400428801c590038a2006d6800dab001b4a00368c00297800d2d001a560014a400693800525000a460034840068f800d1e80293900526200a4b4014948029250052429340b400414d4c0250010426e00d000c1200185c0018ba0031640062a800c510016ba002d64005aa800b513744bb528966a492aa4d2510052ba00a564014aa8029510030ac0021540042700084a00108c00210800c1f00083a00306c0020c92601700082a36e04c0020880140f00081a00502c002048cf124000a44a8c2b151897000da7800b4b00368e002d0c00527800a4b00348e00690c0051f801a3b00346e0028cea38a7d4514ba8828f50c50c0049f80193b00326e0024cc00c9780192b00324e00648c0142780284b00508e00a10c0041f80183b00306e0020cc00c1780182b00304e00608c0140f80281b00502e00a04c005a7800b4b00168e002d0c00527800a4b00148e00290c00d1f801a3b00346e0068cc004a780094b00128e00250c00c9f80193b00326e0064cc0149780292b00524e00a48c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c00e2f801c5e0038ba002d7c005af000b5d00169e002d3800da5801b49001686002d0800da0801a5fa9a4ba00696c00d2c801a570034aa00694ea5928800a4f00349600691c00521801a3f0034760068dc00d1980195f0052ba00656c00cac8019570032aa00654c014a880094f00329600651c004a180193f0032760064e400c9b80193300526200a4bc0149580292700524600617c00c2f54805da840b800216c0042c8018570030aa00214c00c29000851a820a000213c004258008470010860060fc0041d80183700106692c0bc004159b602700104600a07c0040d80281700102600317c0062e800c5b0018b400315c0062b001c550016be002d78005ae800b4f00369c002d340052f800a5b0034b200295c00529800a5100349e00692c00d23801a4300147e0028f40051d801a3900146e0068d400519800a310012be00256c004ab80095300329e00652c00ca380194300127e0024f40049d80193900126e0064d40049980093100525f0644ac01493bc01230010be00216c0042b80085300109e00212c0042380084300107e0020f40041d80083900106e0020d40041980083100105e0020ac0041380082300103e00206c0040b800813 17 131071 7 127 11 2047 23 8388607
def cc_40_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xb203f69f809d84c0a408048000 0x1c590018a2002d78005a9001b4a00368c0029780052d000a560014a400693800d25001a460034840028f80051e80292dacc25200a495e18908008390010620020b4004148008250010420031780062d000c560018a4006d3400da4801b4500368200297800529000a4e00149a0068e800d1b00294d83829200a516b20a080084d001092002114004208008290010420024a0004983c61200018b40031580052f000a5a0014ac00294800d27001a4a00348c0069080151f41d23a00546cf148c8004af00095a0012ac00254800ca700194a00328c00650ab109f41c13aac226cf0c4c80049700092d00105a0020a40041280082100103a0020640040a800811 13 8191 6 63 11 2047 23 8388607
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_40_43 (Nat.sub p 1376)) (cc_40_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_40_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_40_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_40_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_40_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_40_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_40_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_40_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_40_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_40_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_40_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_40_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_40_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_40_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_40_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_40_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_40_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_40_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_40_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_40_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_40_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_40_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_40_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_40_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_40_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_40_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_40_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_40_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_40_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_40_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_40_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_40_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_40_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_40_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_40_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_40_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_40_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_40_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_40_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_40_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0x2b3129ab0926b2141ab0916b093eac24daac149ab44bead12bab449eada34ab6052ad123ab0522ac144002d3eab025aa08e6aa03daa08d6a8a3daa28c6a8035002d2ea7055a82976a6025a82946a4a59a92956a085da8653ea325ca8652ea1947a8650ea085ca8214000b47002d0e9f139a76d269e14ea7652400a4fa6cd769b028a6c0969b02400292e9a05d00291e99345a571669825ca56d5697139a5693a9614ea564a400a43a26d7e89b53a4f16289a5fa2694e8993fa469328993ba4205689939a264de8f13ca3a91289933a260fe8d14ca260ee89837a2e4c689835a2a0f28a144a260cc00a3fa2291a85b4da168fa87015a164a686121a1609400a3b9e716279c509e6532830159e65067f12b9fc07e7f01b9fc05e7f85c9fe0d27f0139e65027e1499e61367a93f9ea0fe7c05c9ea0ee7a8379ea0ce7984c9e610000a37994d7e653539dc9367724c994d166525f9d69726525399493e7424199493a6524d9944be7223c9944ae710159944a6651279be4b26ca349ba4926c96c9b20626d1249b2052651239940be6b13c9940ae650279a6486650259a20b26593499e0926586c9960b266024996092650230028ce6323998e0f26323595cd265fa3f97e8ee6104c97e8de6002497e8ce5734895cd125e24e95c9265d35195c9165b45896cd625b35495c8fe57c5896609257a5895e9525834895e4a25723300253e5602593a4fa5503d93a4da4e81894c4ea5313293a0564f02f93c0ae5134093c09e5023093e4d24f02393a0500094b9361164aa5d9320964aa5192c9664b25592a17400947922d3e49238922d0c0094391e4e240a4f91a4a240a43912d3a44b4291209640a3990a8fa42a3290a13640a359048f6412319020d40093f8fe0963c13e8fa0f63c1368f04ba3c93a8f24ca3c0150024ee3b0358e09363a0258e090638a498e29163804d0024de354588d4962360148d456235154868d7e32b5c8ca8e2329388ca4d21a353868d3e1a34386857e1a1538684fe2d35e8b4d4a2d34e8b4d0a2d0258684fa2ba4c8ae4f21a13b8684de29b488a652226a5e89a94a26a4e89a90a2693289a0f61a1368964f2222448924d22216c8884f22201888a4d2220148684ce1a01f8824b21a01b86805e1e93a87a4ca1a0158760721a9248720521a86c86a1321b01486a1121a0130024ce0fb4f8624a20fb4b859582161508581721605083ed1e14c548524a20fb4384a92612a4184a0d60fa4e8444da1112583e50a1024283e0940092f8369620d958836551eec5f7bb14deeb5f7bad4deeb4f7bad2e09560824172090507bad1deeb4381e531eea4b81a531eea43816495eea3e7ba57e0413c7ba54dee94f80093600245800526001418004ba000357ba539fc25c7f05b1fc1447f6931fc13c7f0061fc0147ba52dee9477ea531f92547e4511f913c7ba50df523e7d4535f714c7d44d5f61347d44b5f50157ba509ee92e7ba07df312c7ba06dee8177c6509ee8157c2071ef1247be051ef06c7ba04c0092b7b6095e43427b0d41ec14879093deb24c79092de756079cd41e734079c541e705c79ed01e705079091de5b54796931e4243792d39e403d00249de3234784961e2014784561e115469f17da7c5369ed7da7b5377a511a7b4f69ed2ddbd6076e571db85c76e141a7b4769ed0dd9a357664d5a7a4e760911d823c69e92dd724469e90dd323d7564f1d323674c8d5d392e74e4b5d323469e909cf34273c929d0c50742101cf24673c4f5cf13c69e8d9a795f7364f1a7953732941a794f72e521c7c5e71f149c7a4971e905c794971e505c793971e0d5a794e714971c514c7144f1c512c69e52dc3a5070e901a794770a531bea54706511be96c6fa531be93c6fa061bf1446fa051a79436ce575b39556ce539bc15c6ce535b393e6ea571b393d6ce4b9b915c6ce4b5b81546ce069b505c6d4151b504c6d40f1b502c6ce059b38156ce051a794269e4bdb114e6c4509b112d69e4b9af24e6be8d1af24269e4b5a781f6b64b1a781b69e05dac14269e055ab01c6a0491aa0146a01b1a805c6a2051a805469e04c009236948e5a61306948d5a513962cd25a324e68c4a5a302662c925a1b516865458b24567cd619f35467c9619f25462c8fd9ac5866ad619ab546724a19aa5866a9519b24866a0918b23362c5559814e6604f99813662c5259345864c9619593c6564d19315864c55193b4864e5219301462c4cd90358640d51901586405519001462c4ad8bb5862ed518ba586365318b95862e5518c24862e0518b12300213d8983e6260d80084b00211d880445d8d3d8693461a0d176343614491850245d890d8392460e0917623b608491820245d88cd7f24d5fc8e57f2355fc5057f1395d81397d24e5f49097d1295d80f97b34e5ecd097b1315d80d976a425da8e97694e5da5097693e5da4e9769365da4c97602e00210d5824f56090d740345608fd7334c5608ed7134e5c4d09711295608e5582375b88f96e2325b85056e04e5608d56d24c5b0d116c0245608cd5814f56050d6a0345604fd6924c5604ed66a4e59a9096693e59a4d9581395604dd6514c590911640145604cd62a4c58a9115812f58053160148580511600145604ad5e348578d015e03c56049d5b95c56e5315b94856e511581235685255a12556017958a355620b9580520020fd570345328fd560245328ed54c505521314ca3754c491530245328cd521295320f9511315320d94d23e5348c94d13e5344e94e1205344d94d1325320b80083b52e4e53fa4d52a4a53fa415244f9491364fe50547a5c51e5413f92f514d7145350514571451504fe4ad443504fe49d4035c500d414025050057140150500531400144fe48c008374fa5112ab4f4f64d12ab434f25112aa4f4ee4912aa434ea0d12aa3f4e4491390244aa8ed374504dc5313704c4aa8dd360244aa8cd2a84e4cad3932b424ca4f5329354ca4a52a83e4be9392fa424be4c52f92d4be4952a8364ac9392b2424ac8e92b2364ac4f92b13a4ac4d92b1324aa0b8008334a0d21283444a0921282443df16d2626c4989812606c3df15cf7b5b3ded5cf7b4f3ded2d22568488571221503ded1cf7b43482090f7a5b3de95cf7a4f4769251da414764e4f7a4e470d711c0243de92cf7a4746a93119b54466090f7a4345a93516a3d45a4a51713c45a098f7a424524f114934452050f795b448db1123604489b1122603de55d10a48442910f794f43a4f10e93443a050f794b4329710ca50432170f79474285310a1444284f10a1343de50cf793f3de4ecf79373de4cd070243de4bd0623c3de4ad03a3e40e8c90394e40e508f79293de49d0213c4048d1010143de48cff3483fcd10ff25c3de13cfba3a3ee8d8fba353ee534fb9453ee4d4f784e3e6d70f9b503e6930f78473e00d8f80263de1080082f3da510e1b4f386d2cf3d683ce970f3a503ce570e1b473cb150e1b433c6110e1a4f3c2090e1a4b3bad70eeb503ba170e1a473b4490ed02438690ce1a3f3ae490e1a3b3aa530e1a373a6d10e1a333a2098e193e398934e62453984e4e602e386138e1836388938e22423888e8e2236388538e21423860b80082b378d20e0130378d10de248378910de04425716cdbb6c36ed80dc15836e1b095c57256d6c95b57256d3cd723635c8d4d713935c0d8d7035256d38d5c5c35693095b4b34f5a0d395c34e54095b47347160d1a4c346500d1454256d0cd0344337168cf05c337158cda4d3364a495b4225696ccc06c25695ccab5032a11095a4f32693095a4b3155a0c8458314d00c515c31ad00c51503168c0c505c25691cc424c25690cc114c30ad00c1144306080c101425656cbe36c2f8d80be26c2f8980be06c25655cbcb482f2d109594f2eb140ba94c2ea5109594b2e4d70b935025651cb54502d4530b51442d44f0b62402d44d0b501425650c9593f2ce9309593b2c71a0b1c582c7140959372bed60afb402be4f0af2442564ccae0242a8968aa2562a8938aba342ae090aa2422a8538aa1422564c4a924c2564bca7a4029e0509592b2984c0a604c25649ca514c25648ca0259280924a023e2808c8a01492848f8a1232280520a00552561789db4e276d089d83e2760b89585226cd409b24826e8c09b24425613c9835c260d40983402609709825025611c9582f258d38963422560b80082725211071b4f24e4d071b4b2435a090a5c2429409095c24217071b4723d1508f1341c6d0c8e0441c693c8c92423209071a4b228d708a3502285708a05c1c691c890241c690c881341c68fc870241c68ec8604c1c68dc84b4421249071a3320c8d4830361c6538820341eed387bb421ee9287e4581fed207e2301fa8c07e1401ee9187b9291ee4847b83e1ee0f0719361e0924782411e08e47814d1e0514781391c613875a4e1d69087584e1d60987183e1c8928722461c88f8722321c8538721421c60b8008231c052070144116d3c6e9381ba4d045b4b1b09406c15c1b05406c05c116d1c6a2381a84e06a134116d0c45a4b11690c45a3b1168cc4594f1948e4652351945246514111653863a5c18e0504594b11651c6214c1849506101411650c5d94d1764f85d9361764b45e02c176058459421164fc5aa4e16a9085a93916a4c44593e164930590141164ec5614e1585085612d15a0b0560161164e84593714ad3852b4214a8f85292914a484459361464f050a44142050459331365384d9421364f44d92d136058459321309204c15c11613c4aa5012a530458471228e04894c1225104583f1189004613c11a480461341160dc0081f1121103b34f10e0d03b34b1069404195c1061703b3471004d0400340ecd0c3ea390fa8d43b04e0f49383d2420ec0f83bb4e0eed083b03600206c3a24808ed3c3923808ed2c372500dc5403705c08ed1c352380d44e03503408ed0c32b490cad043293e0ca4d823a420c0d38303420c05383014208e8e82cb4e0ba0d02cb420b25382d0140b250823a320ac9402b14808e13c292500a49002915008e11c26a4809a90026a3809a4e02383f090900242380908c02414008e0dc0081708a1100134f0860d00134b07e9401f95c07e1700134707a0d0013430764900124b0724900124306e4900123b06a4900123304a8fc12a3b05f1601794005e13012a3704a8cc1601404a4ec1501404a4cc1401404a4ac1301404a48c0105c0041500da4d0425000da450368e40da350365240d9410364e40104e024d280c140024d180924e024908091390244c4091290040f80534e014d080524a014918051310144a4051210040d80194e0065080193e0064e8019360064c80102e00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 1383 bds_40 (dagTraceF m_40 s_40 8 f_40) (cur_40 0) s_40 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 128 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_4 : treeBlockF 128 160 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_5 : treeBlockF 160 192 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_6 : treeBlockF 192 224 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_7 : treeBlockF 224 256 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_8 : treeBlockF 256 288 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_9 : treeBlockF 288 320 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_10 : treeBlockF 320 352 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_11 : treeBlockF 352 384 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_12 : treeBlockF 384 416 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_13 : treeBlockF 416 448 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_14 : treeBlockF 448 480 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_15 : treeBlockF 480 512 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_16 : treeBlockF 512 544 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_17 : treeBlockF 544 576 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_18 : treeBlockF 576 608 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_19 : treeBlockF 608 640 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_20 : treeBlockF 640 672 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_21 : treeBlockF 672 704 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_22 : treeBlockF 704 736 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_23 : treeBlockF 736 768 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_24 : treeBlockF 768 800 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_25 : treeBlockF 800 832 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_26 : treeBlockF 832 864 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_27 : treeBlockF 864 896 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_28 : treeBlockF 896 928 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_29 : treeBlockF 928 960 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_30 : treeBlockF 960 992 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_43 : treeBlockF 1376 1383 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nj_40_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_3 (fun _ h1 h2 => treeBlockF_at nb_40_4 h1 h2)
theorem nj_40_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_4 (fun _ h1 h2 => treeBlockF_at nb_40_5 h1 h2)
theorem nj_40_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_5 (fun _ h1 h2 => treeBlockF_at nb_40_6 h1 h2)
theorem nj_40_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_6 (fun _ h1 h2 => treeBlockF_at nb_40_7 h1 h2)
theorem nj_40_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_7 (fun _ h1 h2 => treeBlockF_at nb_40_8 h1 h2)
theorem nj_40_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_8 (fun _ h1 h2 => treeBlockF_at nb_40_9 h1 h2)
theorem nj_40_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_9 (fun _ h1 h2 => treeBlockF_at nb_40_10 h1 h2)
theorem nj_40_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_10 (fun _ h1 h2 => treeBlockF_at nb_40_11 h1 h2)
theorem nj_40_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_11 (fun _ h1 h2 => treeBlockF_at nb_40_12 h1 h2)
theorem nj_40_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_12 (fun _ h1 h2 => treeBlockF_at nb_40_13 h1 h2)
theorem nj_40_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_13 (fun _ h1 h2 => treeBlockF_at nb_40_14 h1 h2)
theorem nj_40_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_14 (fun _ h1 h2 => treeBlockF_at nb_40_15 h1 h2)
theorem nj_40_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_15 (fun _ h1 h2 => treeBlockF_at nb_40_16 h1 h2)
theorem nj_40_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_16 (fun _ h1 h2 => treeBlockF_at nb_40_17 h1 h2)
theorem nj_40_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_17 (fun _ h1 h2 => treeBlockF_at nb_40_18 h1 h2)
theorem nj_40_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_18 (fun _ h1 h2 => treeBlockF_at nb_40_19 h1 h2)
theorem nj_40_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_19 (fun _ h1 h2 => treeBlockF_at nb_40_20 h1 h2)
theorem nj_40_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_20 (fun _ h1 h2 => treeBlockF_at nb_40_21 h1 h2)
theorem nj_40_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_21 (fun _ h1 h2 => treeBlockF_at nb_40_22 h1 h2)
theorem nj_40_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_22 (fun _ h1 h2 => treeBlockF_at nb_40_23 h1 h2)
theorem nj_40_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_23 (fun _ h1 h2 => treeBlockF_at nb_40_24 h1 h2)
theorem nj_40_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_24 (fun _ h1 h2 => treeBlockF_at nb_40_25 h1 h2)
theorem nj_40_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_25 (fun _ h1 h2 => treeBlockF_at nb_40_26 h1 h2)
theorem nj_40_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_26 (fun _ h1 h2 => treeBlockF_at nb_40_27 h1 h2)
theorem nj_40_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_27 (fun _ h1 h2 => treeBlockF_at nb_40_28 h1 h2)
theorem nj_40_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_28 (fun _ h1 h2 => treeBlockF_at nb_40_29 h1 h2)
theorem nj_40_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_29 (fun _ h1 h2 => treeBlockF_at nb_40_30 h1 h2)
theorem nj_40_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_30 (fun _ h1 h2 => treeBlockF_at nb_40_31 h1 h2)
theorem nj_40_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_31 (fun _ h1 h2 => treeBlockF_at nb_40_32 h1 h2)
theorem nj_40_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_32 (fun _ h1 h2 => treeBlockF_at nb_40_33 h1 h2)
theorem nj_40_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_33 (fun _ h1 h2 => treeBlockF_at nb_40_34 h1 h2)
theorem nj_40_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_34 (fun _ h1 h2 => treeBlockF_at nb_40_35 h1 h2)
theorem nj_40_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_35 (fun _ h1 h2 => treeBlockF_at nb_40_36 h1 h2)
theorem nj_40_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_36 (fun _ h1 h2 => treeBlockF_at nb_40_37 h1 h2)
theorem nj_40_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_37 (fun _ h1 h2 => treeBlockF_at nb_40_38 h1 h2)
theorem nj_40_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_38 (fun _ h1 h2 => treeBlockF_at nb_40_39 h1 h2)
theorem nj_40_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_39 (fun _ h1 h2 => treeBlockF_at nb_40_40 h1 h2)
theorem nj_40_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_40 (fun _ h1 h2 => treeBlockF_at nb_40_41 h1 h2)
theorem nj_40_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_41 (fun _ h1 h2 => treeBlockF_at nb_40_42 h1 h2)
theorem nj_40_43 : ∀ i, 0 ≤ i → i < 1383 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := block_join nj_40_42 (fun _ h1 h2 => treeBlockF_at nb_40_43 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 1383 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 1383 (dagTraceF m_40 s_40 8 f_40) cur_40) i = true := nj_40_43
theorem lb_40 : LowerBin m_40 s_40 g_40 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xc3c3c3c3c3c3c3c3
def s_41 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_41 : Nat := 0x101014301030343
def ep_41 : Nat := 0x2020000000042000002400000004200020040000000000000000000000000000000000101014001000040
theorem epk_41 : ep_41 = edgePack 0xc3c3c3c3c3c3c3c3 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_12
  · exact lb_0
theorem sub_41 : ∀ b ∈ bds_41, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe15f02f81742ba05d02d856c0b215902b855c0ae057029894c0a60510a881401a004f06607300960cb02503280920ad700d8001 0x1023007c1603a8c01c0580d03c0641a003150170900a8400021e003170130a80903c0441a0031700e0a805020028900184c00b2400483001c0e001090008281723e0b519054568292ac1414e094a10464f8212640212d0089503c4981b24a00c5e0602d02c158018a40a04e00225001118100840783e0341d0100d8060640282e010168060780203a0074f007a5801d1c01e8600e4f94925c9491c01c8721a3f0031d8018de3b46600d4f8d0a5c5851c01a871293f0029d8014de1d2670912f80c95bd649da724600c4f67825af61297508ea904600621a9a0fd3207c0043b0021ba500ccfc0647782f36c1596809c910464001f1900d85e05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d0381700e01b0b606a1d41a0711e20bc5782d11fe3c060cc0161206400801001c220c4006108200800000 0x7c8e1ea30768c1d02c6c481b120704c1b9206a0c19a30010b18a30010b00e5ec696afa560394ae24e019280646b690ad23eb28eaba39ac8e29a36a48ca82319c8c1812e064b6585a8a159f84e78109c83a680d9902e0a0b5901e60064f012360451130160d060245848159242e1500c144e48131242a1300414480905014448c04814 11 2047 5 31 10 1023 18 262143
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b0aa2a4690a4281912409021378de06cda142900400e2380e0344d0304751c0701846014405 0xbc8e2ea34881300410b08f2c13c9a12a4846860f9f032a28f2a93ca80f1d8386e0d1c014628f2893c660f1b1209812a4046840f9e832660b9882940088e8217606a78169a8e262308e5023920035425148924a241208c1420928824822140014e21928844820038 10 1023 4 15 10 1023 18 262143
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01c8f716e0dc1a8b50662cc188b00de1bc1782d15a0ac5582a0d219c5306604828851006e08210020040004 0xf04e3f124d60e3895403053794c01053c2300e053b130480f0f814380900c54e21237840010f03828140735a3012072a93c031734054a28e2c230fe8fbea32f856bd956f453bc942ee4eba936e84bb992d6049411220317b905ae01580c52dc138044a0111b6842d80fb503ad20db3832cc0998025ca078101d941500c1001d731350c29730250 11 2047 5 31 10 1023 18 262143
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009c29c09c09c09449409219209018a38a088151c5004c24824804804614414214204203e23e03a23a038136103a001 0x9e080010f0062e4e0549b05934090021a05020584612a4c0241000414b3473648c6bcad57156ad29d5450a5c9ec913aa726d484d6049710922018bd4216a7c2b00c529d09c0112802234c8429807d2e0f658173382a9404c0c08a4c0f4901d018b10e1121426004300c258a80f0e00a00c5c870890a130021a2a0243a0280357a40ad4795601aa51c53802a5005468d285184fa2c9d4513689264ca4b81096c405a860ad0813a0c214103e81064e80a9cc14990260404264059980aaa824 12 4095 5 31 10 1023 19 524287
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e0772ee0dc1a8b50662cc18893f260406800f0983300600c0161206400800c21803004108010010820002 0x5f128c1480018e3009c5f82cbd041764f2e8980053cb80616c8c0021e00f5eda6b5acd5807a969b4e00e9401d1b49a15aa3e9347ba24fb409ee793c8b272a64d7389966931cb2619016b082b5e04eb90856e0fa601edb82eb50534e08a9010ba81a3402c444c2541a2c024b1241604d2802a00c14ac241564d2782600414a9261500f299185283ca305944090062a50048 11 2047 5 31 10 1023 19 524287
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18c18c055c5025005005004844804804424023e13e03643032a328114a1401401021000e10e00e00c1025020001000 0x7030a28e3b91cf6231eb2b5d455ba4a774142e727dcc4f6d49ac91327725472498062f7285ae30ac0314b84270044a0088dc010b7c1b5a835de05cd40ab741306822dc03d240771c2a00c2000eb9b2d4360ae6b950d5271a84d30426004200c2799412b14235f83ebb0656c8f1549e5c03c760506a090e00a1b120c90958611af41f5d032b805d6c0a6a41153021760359805b289e64930c404188500072863a48c62a18a0b30c105f020 12 4095 5 31 10 1023 19 524287
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40dc199d2cc06212f09780bc05c0ae01700b025802a0950041a1e08f006062821400a004041c10c086003001020800208100002 0x7f8148292400c5c810540a84c8083c7f0340074f0074b007470074300e4f00e4b00e4700e430063f0063b006370063300d4f00d4b00d4700d430053f0053b00537005339392f9312b911278d92300c4f00c4b00c4a00c4700c4600c430043f0043e8d03d8c82f8c02b8a827860238581f8501b838177e81300c587a0447904c004302a03c00d5c7a1447914c0053400e5e7da5a7d25600e527ca4e0064a006467c2426e23e4ba3d2d12d7b9297b125449217a85a798567884e780427383a730395b8364b8315b8266f8254101e11812288243c13876924358387215400c147114c00414540245283400c5472048710400043c2a93c06130 13 8191 6 63 10 1023 20 1048575
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa04e6631b8542203007cb8da4bb5c2c552a850a64dc6830980b2431906c3011048201001 0x800108e9248fa348f0188e01400436004357104c8a0208b93c8b1308982089034800148a1208884487014890108882480010870248993400c5c880544f04c8782c868243784c8302084a388423082810820348001483120818447f824820108181480010 9 511 3 7 10 1023 20 1048575
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd606a07501a80d20e903307980ca0e503281883734b805b82dc06c0b211882c40600ac105442801400a004821c20818400104002 0x4284c9b8209d2389ca309b0109b9289b1249a83c9a0340074f0074b007470074300e4f00e4b00e4a00e4700e4600e430063f0063e8d23d00d4f00d4b00d4700d430053f0053b0053700533a512fa392ba3127a292300c4f00c4b00c4700c430043f0043b0043700433a102f9f82b9f0279e8239e01f9d81b9c017998130044400428560209793c971300043055820004181382095a3895230004201301000d5e00d5a00d5600d520054e9894d8d14c0054a00546005457813e7413a5c936551324192e3c92a1e1261292200c5e00c5a00c5600c520044e9884d9803e7003a968364c8329602e3682a94826080220041e0041d9081090120920448f9209283c918309083480014900208e814 13 8191 6 63 10 1023 20 1048575
def cc_41_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd616b03485a40d00e50f281901c8064031838036f4b509a02c826208f887023801420a0048220110007043021800420200082001 0xd4caf94400c4cae844ac020ada58ad250ab810ac140aaa40ab924ab05caa05400f4fba34e00f4d0064f00e4b00e490064700e4300e410063f00e3b0063700e33b994fb914bb7147b514300d3f00d3b00d3700d3300d2f0052b0052700d23b484fb404bb2047b004300c3f00c3b00c3700c3300c2f0042b0042700c23af01fae01bac817a981360034004240044c20024004140044c00f5e00f5a00f5600f520074e98b4d69a3da8a39a82357c2312e13da7939a71354693100c5e00c5a00c5600c520044a004490044600442988418d04000436004357882e7482a5e026568224201e3d01a1f81614012a492860a4ca4138a6028a5824a4828a423c7914ca08282224ca2128a1924a0038a0928a013c 13 8191 6 63 10 1023 20 1048575
def cc_41_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20f0076090e9840c009f82f427809a88c046002e09604b005411e30f007803421808c00582281140090418c0c00600108002000 0x2fe0217e014c089205c153000797d034005a7806d2c0168e01b4300d2780692c0348e01a4300d1f8028ec0146e01a3300ca780652c0328e0194300c9f8024ec0126e01933ce897e704af3224f9312300c2380611ae808a0183f00c1f0020ec0106e0183300c196480bf220578e027c4011e1c07f0c03783017be0098061118c0680182400c22118090030280085cbb22f007174016ba01b59005aa806d46f44bafb2596b12ade4946f02ba901592f8aaddc544030bc0185d00c2700612aec0937404800c210061040307c0083a0041b0060c9e605cea02a610132b80890c03c7b01a2280b0a40480109c0184d7a0a25b4502d8280c735c0052e5c4942d62817005cb78285b4902d80816b2544382258c102c40804a35c0052e59c942cc2b965150b082058c902c428161154 13 8191 6 63 11 2047 21 2097151
def cc_41_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a28808808808417837416c26c06816415835805415405014434013823803413012042001c11c01810c3081002000000 0xd5e00d5d00d56bb155ba15400d5200d4e0054a0054600d427a93e7593a64136579324412e3e12a259261512200c56bb05500c4e0044a0044600c42d303e7283ad183650832d102e3902acf8260c02200c1e00c1dcc120cb920cd83ccd030bf814cc020ca814bf810ca924cba34cb018ca01472054c6820c813cc7930c6020bf814c6920c5014bf810c5024c613450054c582cc482438854c1020c2a38c2230c0810bf814c1120bf024 12 4095 6 63 10 1023 20 1048575
def cc_41_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa055028894409e14f027033029804b0650320290048024011048804306084f447a03d01a903291608b005021840a08500202004 0xd5cdf954df018de814dc2340053405020dc23400524db034da820da2341c014cb04ad8846d803e8f032d7120d6a340381c2c13006120768383f028d504aaa0469a83ed483276829278213f01966011f435af3b56f334ef1b42f025aefa56ef24eeda42dd23ddba3aec236eaa35e2a3400d5ee115ae095600d52e014e0054a00546de142dd93edd13ddc92edb92dc985aa98569984e8d84276039590313e829168214481dd981ad9019d7818d6016d5815d40140301100c2858820d293cd213000c305802000c1816020d0a38d023000c2015810 13 8191 6 63 10 1023 20 1048575
def cc_41_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xac3582a0d02a01402614c098120a30c608c108a104017c2f81e0ba1740e81d03a05cc344600c010410801000 0xe7a3cee820ee23400524ed13cec830eb93ceb030cc020e9a40e9040e802890020da8200512ccc03ae4036e382e90022da81ad7016ea24ae8a46e7a3ee7232e692ee612dcb84aab8469b03e8f832e582e35829e5022e4821e3020da01ad6816e2018e1814cb058aa0549a83c8f030 11 2047 5 31 10 1023 20 1048575
def cc_41_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c59a19a09438e38838237e27e07e07e07646e46c16a168166164152919d1801611221010e10e00c1082080061022001 0x1d72016a0e89208002e3fe141d0240e79207f41c3f80d1ce2609c82c48c100014f1b8258f80300029e3704b1ef06004a3c72c082b6929f548cfa23e4e5193de8f1f0278e51201501e3928c00a2580512c7200838e041f025cf7929764913ac485c6240cd04a7b8233da0f92306400f5e809ad3fcd5801ea4fdb4e003a5001d19fa684fc23e6e51ebf24f9bb27afc92e7e094bb0489d5242e29206642d2b21593809c910427dc1f3ec0f5f30783503914c1abe40c9f1062f60307a8103d28d001a68e8a5473d1e3ca081e446800534788103c28d001a48e8a54 12 4095 5 31 10 1023 21 2097151
def cc_41_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0a7ca60a41a40a40a40a029e19e09e09c161e6005c25a15a05815615605415405404e34834804610be043021020001 0x397801ca51224d0032500191800c8b0aa3e76d1900357801ab400d56006a900153a2429b1193e8209d4404d9bc2640052e00296803168018ac0044e0022111a0761f0330f01504008abe11001ab800d4c0029a0aa4b001cbd0e25a86d2b00394a1a49c0064a0032343290a0647cdd23d860ad42e55a1629d0a9428349d4184e5f926cdd1317e49340e4959d0b4af0564f02724e1085a05b0a02984c128ce0847f03217011006ae00353000a68ed12475c9a2ba111b82402a03c024183708d0070301c0141449c422d6a106ad07b4e839a141a8fa0c47afc2356dd1900357a0b2b505156006a941253800a9400546820a140e4d9f826b0312e6dc96b381695c0ac9d84e498211dc0e4b30624581d8140cc080540d022ea13056c16334081d3240e9120 12 4095 5 31 10 1023 21 2097151
def cc_41_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8424202100d1c68034019c2c64630318117c881440220108482141020809784a0250118888244022003701420a00500204008000 0x28c1e41309000b23f020006d7801b52908d3400b4a002d1800b4500697801a5a00695801a5200293a4224d0028f800a3d8384e5e31318644b6411298f8495bc12100616801856002138008423e00b63d0298f009499021788480019307844823903c8e00c001c5900714401a5e0069762f25500694800a4a00291a1823e7808c8019568bc5540194e0025280094600650a3a13e82c4ea371367084c80192e0064b40185a0061580184e0061089001d8d806635015060044019448c80a2310240025722f45e00717400b5d006d6400b55006d463325d870965fe2558c09440195e0065740194e8bc524019420065040093a0024da1712e77c48a2e05d1c81645f0558b41440184a0061180183e0060ca2b0288a80900094c006d7801b5a006d5801b52002d3a2434d7ec8f6292398a08d619231006578019520025280094900251a241410024d8009358584b9de12200616801856002138008421700f6270398980d46d031002511dd1200024c1dc1208880f221030 13 8191 5 31 11 2047 22 4194303
def cc_41_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c80c61be4be0be083e8017e17e07e07a27a07a043c4204203e23c13c03c005c021020020001 0x7a848001a307a44c25702c95808001c5900714401b5e006d7651355006d4800b4a002d1801a5694495401a4e00292800a4600690801a3e0068f6111397a04c61c12d9604a6551257084840185a0061580184e006108fb02d9500a65302528408400a5c0069524f0189380525145e00717400b5d006d6400b55006d4401a5e00697401a4e94492401a4200690400a3a0028da5015d82c565fe1559345461012979c4864c05d394164d605592c1440184a0061180183e0060ca4901892005000a3c006d7801b5a006d5801b52002d3a4234d00697801a5200292800a4900291a422410028d800a357ec4f6471399184d60813183c4a5e6121006168018560021380084234c0f6450399100d4e0031002911e5120 12 4095 5 31 11 2047 22 4194303
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_18 (Nat.sub p 576)) (cc_41_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_41_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_41_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_41_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_41_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_41_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_41_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_41_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_41_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x94d299582c9582094d2594c2994c250064b92e4992d5d938189381492d5192c5d92c51006479201892014911399113591039910350063f8f24d8f1298fc2c8fc208f1258f0298f025006338d53e8e03c8e0308d5368d4198d4150054b8b65d8c4288c4248b6518b5498b45d8b451005478a8288a82489a3989a3589839898350053f8794d8793e8843c884308793687819878150053384e5a84e5684e4e84e4284d5a84d5684d4e84d4284c2984c250052f8135a813568134e813428123e8123d8115a811568114e81142811368112e81019810150052b7b35a7ff507fc5c7fc507b3567f0387f0347b34e7b3427b12e7b1297b03e7b03d7d2467d23e7b03c7b0327b0317b52e7b5297b4467b43e7b030005277a8207a6346a35a6a3566a34e79420792346a34278820786346a25a6a2566a24e77420772346a2427653c764306a2367593c758306a23571a4a74a407484071a467402871a3e71a327192e7192d7182e718227182171c3671c2e718206a23470c1870c146a15a6a1566a14e6f5546f4186f4146a1426a13e6a13d6a12e6e2346a12d6d8346d4206d2346a01a6a0196c0466c03e6a0186b9206b6346a0166a0156a44a6a4326a0140052367c3e6913c6913067c3667c2e682386823067c260044b5f12f5f12b6683c668305f12766020652346501865524650145f1235f02f5f02b63d3c63d305f02763520625346242c62824624245f0235f01f5f01b61238612305f017609205f5245f43c5fc105f8145f4345f0130044a5da5d5da515d95d5d9515d8490044754f4e54d4f54d4b5be505bc5c5bc5054d475b2405b0405ae5454d4354c4f54c4b596505955c5955054c4758a40589405855454c4357d4454c1f5744454c1b56a5856a5054c1756140551245505c556405505454c130044653a3953a3553939539350043f52c2852c244cd2f524285223c4cd2b4cd274cd2350d2850d244cc2f505285013c4cc2b4cc274cc234cc1f4cc1b4e6384e6304cc174dd284d1244d03c4d0344cc130043e4a44d4a43e4b93c4b9304a4364a42e4aa384aa304a426004333f52f3f52b48c3c4904448c303f5274843448020472344701847524470143f5233f43d3f42f3f42b4593c459303f42745120435344481044424434544342c43824434243f4233f41f3f41b42238422303f417419203f9244101040c143f8543f83c400103fc143f8343f413004323c25a3c2563c24e3c2423c1293c1253c05a3d1443c0563c94c3c04e3c0420042f372393b524372313715a371563714e371423713e3713d3705a3904837056388403704e37042370363702e370263701e0042b2d75a35f5035d5c35d502d75635138351342d74e2d7422d53e2d53d2d53c2d5322d531330162d5303253c325302d45a30e4830d5030c2c3114030c202d4562f6402f5382f42c2f9282f4202d44e2e93c2e9302d4422e0302d42e2da302d4290042724a3924a312c5202c1342495a249562494e2b1202ad34249422a1302a03c24936296302943c249352882c288242485a2804824856278402484e268542682c26824248422483e2483d2482e25530248262481e2481d004232055a205562054e205422053e2053a20536205322045a21c44204562144c2044e204422043e204320041f1963e1f924196321955a195561954e195421e2301953a1d930195361952e1952d1945a1c448194561bc401944e194421943e1ae301943a194361a05419432194261941e0041b0c25a183501825c182500c25617638176340c24e0c2420c23e0c23a1613c0c2390c2381513c1503c0c2360c2321453c0c23113c160c23013238132300c05a11948119281192011d20118500c05610140101281012010520100380c04e0f6380f6300c0420ea300e82c0c03a0d5300d5200d9200d4300c0360ce300c01e0c6300c0190041700a3e00a320b1200ad240095a009560094e09d200992400942090240093e08a300093207e3007c2c00926072300702c009250643c064340085a05c4800856054400084e044540443c04434008420083e038540083a025300252002920024300083601c1c008320082e0082d0081e0081d004130001f 10 10
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 601 bds_41 (dagTraceF m_41 s_41 7 f_41) (cur_41 0) s_41 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 320 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_10 : treeBlockF 320 352 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_11 : treeBlockF 352 384 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_12 : treeBlockF 384 416 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_13 : treeBlockF 416 448 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_14 : treeBlockF 448 480 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_15 : treeBlockF 480 512 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_16 : treeBlockF 512 544 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_17 : treeBlockF 544 576 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_18 : treeBlockF 576 601 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nj_41_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_9 (fun _ h1 h2 => treeBlockF_at nb_41_10 h1 h2)
theorem nj_41_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_10 (fun _ h1 h2 => treeBlockF_at nb_41_11 h1 h2)
theorem nj_41_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_11 (fun _ h1 h2 => treeBlockF_at nb_41_12 h1 h2)
theorem nj_41_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_12 (fun _ h1 h2 => treeBlockF_at nb_41_13 h1 h2)
theorem nj_41_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_13 (fun _ h1 h2 => treeBlockF_at nb_41_14 h1 h2)
theorem nj_41_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_14 (fun _ h1 h2 => treeBlockF_at nb_41_15 h1 h2)
theorem nj_41_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_15 (fun _ h1 h2 => treeBlockF_at nb_41_16 h1 h2)
theorem nj_41_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_16 (fun _ h1 h2 => treeBlockF_at nb_41_17 h1 h2)
theorem nj_41_18 : ∀ i, 0 ≤ i → i < 601 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := block_join nj_41_17 (fun _ h1 h2 => treeBlockF_at nb_41_18 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 601 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 601 (dagTraceF m_41 s_41 7 f_41) cur_41) i = true := nj_41_18
theorem lb_41 : LowerBin m_41 s_41 g_41 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xff00ff00ff00ff0
def s_42 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_42 : Nat := 0x110055005300f70
def ep_42 : Nat := 0x4200a200000044000000a400000000000000000000000000000000001100000003000200110055005000040
theorem epk_42 : ep_42 = edgePack 0xff00ff00ff00ff0 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_15
  · exact lb_1
theorem sub_42 : ∀ b ∈ bds_42, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605a06d01680b015802c01600b005706a85540aa0550280b400a0050028014009824c0260130090248023051808a0ab680d4001 0x3c0b01c2600d82c0589a02e5401528000c4c04c220010f0120680881c0342e0181500189805844006a601051000a7803934015220010900082812a5e08d290449282148c1013907c988084b4022540e92606892832178180b40a056040290031380f09407046006210010f80a074048360021900c0b80405a0181e0080ec30d3c01e9708347007a1c1693c00c9701a47003218038fc00c7600e3700319bf653df1296f49476fca18034fdb2276cf137006998014bd8e256bd12700291ade13d63096a28474e0218030fd2b0768c037006198010bcfb0565302925c1380108c7f0423181f1200d84c05c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c83906a4d4198b20e40c8161ab0d60a8350290d20a4138a704c198120a30c411b83005084304208010001 0x3e4587a8a0f093005200194c74288024f1b89eb613562094b8118040c8081166478cc4f1891c2f1505c250b00f0e0902a03c01058020b2312f4525a824ad009480d273f24a7648c06908051f3923a70472d48e1a11b00a3264462028c138970312d600b4b4159581ca90315005c180b5400f270193a02468044b022242442a0a85c0900c121c234 11 2047 5 31 11 2047 19 524287
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8188700e00bc3782f05c1b8160ac0523a4140680500a01402614c09052008e100184300600c018009400800 0x31308814b6540f014ac910d82401922a24422122115c031326844668e00630c497afa52bc92aea46b856ad156b24e6c131ae4baa92d4e4941122a617a905aa215a80520313a784a9c1180c42010fa603a960d8043294099382592078101d019223a4488d700f50869700650845717814 11 2047 5 31 10 1023 18 262143
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409409408a58a08a08a08057a37a07437406c46446405e35e05835805805805234e24e048348042307e041040040002 0x3533e944014f3e1342e4b00d4cf2510053cf04d17814105100d3cd64d04144014f3a93403533813cd44d0292cce0a72821ac06428110353381440e4d00d4cdc5103934d65335144014f00429010840e4cce9115024039332a4458093f15ef656bd156ee5480d4eec5340d4ce852b9946e4517894403508053ede4f4053cda4eb6136d24d74134014ca492e084b73039c80c6b82aaa0a54026080854016940561044c29130124 12 4095 5 31 10 1023 18 262143
def cc_42_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2de06f01780ba0da0ec8301980040020010007c13e01f00f807c03819c00dc16c0b601b00d806c03019800c005e0af01390027 0xa26b803d42852e5015c9f2a0010920d1e00f5000ca1044b0021e5235ea36b53cd5a75a900f4e01e9403d1807a14c23e00c7b008f2709eb69393426b364c6682d4c8560189c03108021f0043d0085d300a4021100421942b926540072648a44902511e4900214470248c089060b225ae00f50884b90e942182e4101c01c810652a08a300d3e01a64030f6041a8041e0083a03d3c07a580f4701e872c93e5525c92478d486038fc071d80e3701c671653e28a5c294784286034fc069d80d3701a66c84bd6095949271f2460113c02258044700886010fc021d8043700866010bc021580427008460107e000f0041d 13 8191 6 63 10 1023 19 524287
def cc_42_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45500a58b281920c8064012009004609d18e80720b901c80e016823401982cc06603301980b8503681000020000000000000000 0x1c74038db00a55f94601a7c014c8061b408350083c01076042200c2c01a9801500069e00d30018796c510072000c3cb72996c0e2eca55d14601a7d724cae0255a8460187c030f6c815568260083c01076c00e58134b228803132c4225782cad08956172a82a00c4ca9089500b3e1a780f4bf568e03d0fc927f8a4bf048fd490c071ff3a3be446e038cf8ca7f114be1295ba51f48a36894301a7e034fb409de793701a66034c99897ac92b2b24e4048f3427e504bc608f8210c061fdf03dbd077780ded01a80c33b305f5c0aeb013d38230083e01078020ed2a44 13 8191 6 63 10 1023 19 524287
def cc_42_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd02e6b82d1acab0a86a0a0a809c661675815c5525412348120390d1340c119860180601801504001 0xe06b803d437d2e6f250dc2911817007266c94cd7281b25035d206a84cd5080038c371a741b4ddb49c03927692100e4101c81b053b58a16a04ed309b7e0b6e812c182c018580353006266715800a9104512e0a200c4ccc089960b2dc125b134c94b99094002ac41154c72916a0d0062662844c4079860d3081600e40 10 1023 4 15 10 1023 19 524287
def cc_42_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9864b0650282a4002000e867403a01b08d806813011800c006003001800c00600243120090040220010006862c21408028000000 0x64a81a468123e006320052d809258004a7f84600c3e0043240829004210393419a388b35e0075a8a3560075200f4e0074a00f46007420063d8923988a35006318815a8795600d4e00d420053e0053d4c1350053200531005308705e8605a848568285200c4e00c4d00c4c00c4a00c46820457f04400c42004364c0357e82e2602a7e026050220041e0041d7d1487c94400d307b95c7b15000e307a1487994400e4c77a447712876924760287582474928741247314c7294000d3041144430446e2546714d639456013d5d935410466e04500c3e00c320041a00416 13 8191 6 63 10 1023 20 1048575
def cc_42_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08a18a086284149e4804234203853803042a32431e31a21a0162160160103100100100084042040040021020001 0x23a49801b508d89e002132528bd2845a91a2b48914a3269c01b4d909270069364049800a4900d228069080148200a400051c8028c63e29a741491d8a2c78506380b51a05600c270061340307d1903900c190060c59e05201821610a445c511420891535c00da832c5414a0b90303400d2644c9115025033024578984041100e0790014400418002050036a000a507f81a294910010900184c86822284972162b90a15000c264201120e05906024004980061316004001a40 12 4095 5 31 11 2047 21 2097151
def cc_42_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20a20a20a20a019e17367016e16c16a16a06436406216206205c35c025c240202200200200200200165141102008000 0x831380040a4fc576722b543156a08aab444e5082634005e9f82e80613a5e0953e04600c210020fa0a0753d036004194f00b8a00553b026080114e807a7203b2704404026006050036a000a48999220061224e6b8081440049e4b84d26e8bc01c5200d26cd89166a2b53415600ca70065363228a019426809c8064c6640bd3105a9802b4bc1480308d190450041f0060e80306c008329681713c0aa5804c0f02200c0f006074014912a244939ae498970014a12515c920a80060d0014980184c0051ec088d63a0951b04600c1f0060c80105200821 12 4095 5 31 11 2047 21 2097151
def cc_42_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0560680d4009c14e0240d2008e0c7023810468203f09f80f817c03e01c0cd826c03211900c025c105a42801010800304084001 0x60c0016b95e25cae9285545729c2a0820300041c8020c6b26b801b505092e5505729a2a0820286c80c05cd72ae4b956250aa8ae550541b0030df01944008b5c0a2a06b94f350a712e534940842b8d60282d8140bc051bc052870212d80d528058016b9481346e09c0021728c8bd3a45db11af584d76c06b801b59919aad7cd48036a201b50ae12f56c976b44b800a594f12ad60948014a200a50a98af548576a22b87b159208aad3054a962a349150a382f5001768e09d46049a1821504106680751a036878153740a5a405099026428109680685a02d4405ca102e0029214a48800854 13 8191 6 63 11 2047 21 2097151
def cc_42_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8304089fc4fa25ff2f81782b825c02d09680b405432a0150075a3a01c08dc26073001800c006002b29580ac01dd0830400184006 0x5f85100127800a380391a2bc4e0010618d35ec61ad620d5b0a6a401b4e00da5006d180368400a5ac112b0029280348d7d23e0051ee0457afe2a40194a00ca30024f80127a0092ebe894802488012437c03d2601c8d00d6f60631102900410a94910016b948034bb1ae006d42e849d7324200424802106dc07548036b222f4fd1765269a01b49bc9a2806d054849b7824a00524802922ee48d75245b91220029048c29b71149b80a29dc506da0b56c059a382b4fc1468e08d6b04571814a2c086dc48944044a102a49cd70036a0a125c005281085702e2a08202800ca65a051001279671340880c5b457ad82bb461559c8a94d452a3828d1013a7109cb844e13426c8a1312e0950c049ad60ad4605500c274c412ad408c018420041f4300ead206c00832b30171480aaca04c18022b200f4e4074036b95e25cac92855c572a02a0db02870014a240864e6b95d25c00d285585729e2a0da028 13 8191 5 31 11 2047 21 2097151
def cc_42_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe2fc0fc0f42f40f40ec2e81e80e80e80d45cc2bc4b42ac235e3403013003003002042002001431401400c2081080002 0x1b145ed822d6b115b508a401b5ad31ab688d380369a01a4d005248069140148200a3900518e9456b462ac0194e00ca68064fb442720193200c988064a80324da004d278248ec1173e0833603900c18b900a4030425d01910808e70510012480194ccc8a20025400329996144c189a654063280280194cbf09a0024b6fc24b1302900410aa04e001060331380049867497b364a401a4a00d230028f80147b7d2350051966857b302b597156c98a90065380329a0194c00ca500651b2428b9114400ca10024dafa26a0092e00496c480e4010626d01dc800ce3c0541402200924c59ae006d43140b989050c191a61c0a30c0498435cc1928002923002880092c 12 4095 6 63 11 2047 21 2097151
def cc_42_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03b0f60ec1d83b0760d8ba8750624578a81502a0540a8112220440880a3940242480900e218230012801 0xd2400d48d39440053cdc934dc018db81474938da1380053000d2074038df25adea5600e4e00e4dd124500e4200e3a00e36de15edd95add156db15200d46d11450053e00d3a00d360053200d2e00d2d7383900c312f029110213a01dda819d981507811d7a5c00650d705cd6850d3b4400638d5a34d215400d34d5038d4834d3b5000f50d23400054c0434400648d0a4400d447302872938 11 2047 5 31 10 1023 20 1048575
def cc_42_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c44e0248b240920490220b10084142021010028004002001000762b711b80dc06a13501a80d406a03015800a865402a01308026 0xea14aef946ce12ac01267782948821308191201100d4cee944c1934e8018e3814ed14cec9440053ce7818e301476029eb821ea14400524e914ce8944e813ce79341781477138481307603800430e6029e5821e484ce4044e383ce30340881ce2138005300b920768384783030028e1029e082130019a5011f1a5de9a5af3a56f2a55cda3abfa36f215ef195d00d4ef114d00d4cdb14af0946f0145ef14400d420053eee13d0053cc993aed936ec135eb13400532ea92ee992d75039468312f829118213b81de701ae6819e5018e2816e1815e001408011 13 8191 6 63 10 1023 20 1048575
def cc_42_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0de0d269fa9c19a19a09a09a08e68e08e08a25b85a05a05815615605034e11f81e01a21a01811801610c50c0006000 0x1fe34c006d01fd24c0029004214c3cc0a1f545e78d175b134d006d2602345006d058d24d00292600245002905fa15a7e4565ee15678c545ee1467e05159d12a6044984604d7fc125fc045140104f202925808462019094045e81447985500194c69c5100093c60c4d0110180bc051f31380024c1fa25e7e4975ed25574c949be24a694919f81567b45540194e6ec529f71460065080093e6604e9f61360024c9f512e74c4b4f10392540c47b01d7d0065f201506004400b5c00257000a587b09509402024c4c1ed45e755175f035d006d65ac355006d45ef25d00296588255002945ee15e790575ee14e7b4525e7142794505bd13a68c4d9eb05d148164410557a8144f0029248085e815c77c4d1e615c002551a71440064f1da134748061c9014006531dd13c7644d1d412c744061c8014 12 4095 5 31 11 2047 22 4194303
def cc_42_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x88043861c10e087040999f4cc166033018c6c60601af851f08e047022890865962b093909824c0250918884407e0300180044001 0x3e84e12734c87093000a4086c5321a1403e40a001c5e00717401b5a006d6617356006d4617346006d1401a4d00292401a4500290400a390028c5b114d87c5261e1456d85052904d874126190454bc105370390060c4f802900608400b5c69c5100093c8544d000a5884c950f70283d84e001c5e0071761735e006d761734e006d2401b42006d0401a5d00296401a550029461615d6ec565ac1558505440193d6984d61205d4c416523055844144f5029006084c21380020c0a124c0029011702800317800c5d006d3401b49006d1401b4100296800a5982095800a5182091800a456345360f149838515931412901360d049830115050414580a400821006d700092d6104951502900208400b5c60c4d000a58294950cb1380020c000c5e0031760a35e006d760935c006d6401b55006d4801b51006d420825e0029760824e00292400a4200290400a3a0068da0715d660565881558185440092d6084960505d4301649e055810145140290020860135c006d40f4138 13 8191 5 31 11 2047 22 4194303
def cc_42_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_42_17 (Nat.sub p 544)) (cc_42_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_42_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_42_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_42_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_42_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_42_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_42_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_42_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_42_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_42_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_42_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_42_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_42_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_42_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0x864a4c32516190930d24c868a64345021908a00b4f845a7422576152690895184d2a422176110a200b47830a4c185160c0930604500527c08d7a046b90224e810aec08546040bb0205100523bf8d16016b8fe2457f024bfad31fd498fe045004a7be4979f24baf91567c8a33e44d9f225cf90197cc9c3e405401296f535d7a92ebd4539ea292f62547a82ebd41440128ef415c7012b3cc571c04aae015e700aeb80535c028ce014577ca3380511dd288e013d7009b3b2531d9288e013575c10b804d1c025cea14470096b9e531cf288e793c73c9a380069c0032e582972c10b80061c6098e30447181e38c0d1c002ce21387000ab820a5c1042e0014004a1b66969b34acd995e6ccad366559b7268db8186dc0a366549b3032da1386cc0a8024ed9f8bccfc5a6b52e35a171ad0a0cfc566a51a3520e1a9068cfc5269da833ed599f2b4d234067cab33e4e5a1488cf84d67c208024dd8f4bcce14463d2931e57999288c795a63cab32851194030ca01463ca931e5158f288c781963c0a8024ad7b6bcbdb5a625ae312171890a0bdb566181430c0917b6a4c1b5c60d282f69597b2bcc01445eca92fc5117b252bd83d5ec1880249d7068ab824a5c1232ecd717048ab9a4e5cd212e091170292b814500427adc911642bcb215d5902b2c81196406cb394459c9a2c80b96404cb201e00425a8cd79466baa335c519a92ba9715d4a0a325e5192ea8c971596b8a32525512e2a8941542b8aa150518af28c575462b8a6b5c535a829a9714d4a0a3152518a8a94059462a0a41345182728c1240108ea205c4e4ab284171392aa9c85e4e42ea721193906c9c82e4e4132720793903a008434b22f2589152c2b4961564cd222581792c0b4960564b02925c4d12c05c960260041da54911198bc8cc5a491ae248971242b8921504662b2331491949c8ca4c464a6a325051d4988c85a46c9e232159190720083745ca21f8d79156b87e35644d221f88e4fc46a7e15a3f0ab1f81790d0887e05a428ae214540fc0ac830444181620c090fc0a47e0453fd231fe8f8ff24a7f84a3fc231f8110fc05c7e026004159f2520f928853b4f3d8ae1ec540a768e799483cca214e93ca749653a473ad221d64a0eb248758283ac1214e90ce82507412429d1d9ca530e528053a3729ca794e52ca72946f35c3792e1bc940a728e69b4e34d271a6908d92806994e35d201a6508d50806984e34c2694e518a72865393b29c9b99c560a709e6584432c1614e12cc74b863a5031ca414e11cc20886103c3081a1840b0a70865f94a2fca314e0f4a7076538372d4a516a518b52645a84a2d8a616c0e0b508c5383529c1795e510af088581342bc1614e0acad088538272a02e150150a80885402c29c118020a4a54884c35e261ad13ed709f4b84f95c27ca8130d58986a44c13d26098930168980ac4c0290041390093c804964995c24ca810091c8e488471282389211c0908048646044200a790052c866b84325c2192810c1708028e40143204a51025188106a4001e004108c85787c2883e134190ad0c8558782883c134190a90c8534752683214a190a30c851464288381441909e8dc51064274321361a8a60d45106426a3213419d220c80e465488320310040f8929786048830124125290929284948c2495a16ca80925584927224931124970ac9104925a2a2441242f092168490ac24852124250921184d0882483a1241b0920984903c0081b11d2204e978274b42135c1092e084570274ac13a5209d250791603c8a01e24c09d230745102747413a390d89e86c4d42747013a360cc9e04e8c4314701385a0b8a805c4a0270ac1603c09c1c8540f0270621381e09c0c80205c024bc12244009290049280248c011390089883c0b00224c0d93006c16004494020bc0105a054a802c4d01528001056044220220d01103801052008250041180b0b80585402c220040e80206c0394401c9a0040b8054880102d0080f004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 544 bds_42 (dagTraceF m_42 s_42 7 f_42) (cur_42 0) s_42 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 128 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_4 : treeBlockF 128 160 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_5 : treeBlockF 160 192 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_6 : treeBlockF 192 224 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_7 : treeBlockF 224 256 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_8 : treeBlockF 256 288 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_9 : treeBlockF 288 320 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_10 : treeBlockF 320 352 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_11 : treeBlockF 352 384 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_12 : treeBlockF 384 416 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_13 : treeBlockF 416 448 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_14 : treeBlockF 448 480 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_15 : treeBlockF 480 512 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_16 : treeBlockF 512 544 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nj_42_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_3 (fun _ h1 h2 => treeBlockF_at nb_42_4 h1 h2)
theorem nj_42_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_4 (fun _ h1 h2 => treeBlockF_at nb_42_5 h1 h2)
theorem nj_42_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_5 (fun _ h1 h2 => treeBlockF_at nb_42_6 h1 h2)
theorem nj_42_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_6 (fun _ h1 h2 => treeBlockF_at nb_42_7 h1 h2)
theorem nj_42_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_7 (fun _ h1 h2 => treeBlockF_at nb_42_8 h1 h2)
theorem nj_42_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_8 (fun _ h1 h2 => treeBlockF_at nb_42_9 h1 h2)
theorem nj_42_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_9 (fun _ h1 h2 => treeBlockF_at nb_42_10 h1 h2)
theorem nj_42_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_10 (fun _ h1 h2 => treeBlockF_at nb_42_11 h1 h2)
theorem nj_42_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_11 (fun _ h1 h2 => treeBlockF_at nb_42_12 h1 h2)
theorem nj_42_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_12 (fun _ h1 h2 => treeBlockF_at nb_42_13 h1 h2)
theorem nj_42_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_13 (fun _ h1 h2 => treeBlockF_at nb_42_14 h1 h2)
theorem nj_42_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_14 (fun _ h1 h2 => treeBlockF_at nb_42_15 h1 h2)
theorem nj_42_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_15 (fun _ h1 h2 => treeBlockF_at nb_42_16 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 544 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := nj_42_16
theorem lb_42 : LowerBin m_42 s_42 g_42 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xff0000ffff0000ff
def s_43 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_43 : Nat := 0x1100005f1500007f
def ep_43 : Nat := 0x4000020000000000000000000000000000000000000000a0400000811000000100000201100005015000040
theorem epk_43 : ep_43 = edgePack 0xff0000ffff0000ff g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_43 : KnownBin bds_43 := by intro b hb; simp [bds_43] at hb
theorem sub_43 : ∀ b ∈ bds_43, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp [bds_43] at hb
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_43] at hb
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005316981481a405106881440a2051028813449a04d026813019804c0260130098047163811c08a14406201100860a9680d0001 0x44130108440400f00f83403c0700e0380340700b85c02c1500a83c0280d00803001c17006854018130058440140700414c00e510018240060501b15e06a5481a14a0645181813e05c4c80292d0044a8159260524941405e04e1681185603a1480d84e0321280c0460261080903e0220e8078360120c80302e00a0b40201e0040767634f9bad2e67b47948d0e4ca4f90092e382478ba90e2423f8648ee062377d68cded14f78e52dd11476ee50da893f6604ed869375da4cd6b12f56a4ad4792746e48d1304f43012d008473de10cee03f3820ecd50372ec0ccae82f27c0ac8d0271b008c5181f0fe06c1c81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8188700da3b02778e01c0304584a09402424808090018430060082100184300600c01803000300000000000 0x7c091e9207e8c1e04c060b0182cf897bda5aea95ba252e093b7a4ad491b4a42d08fb3a3aca8e72238c48dafa32ba8c6c230744b8212daa16a78569813a3842880ea0036760b8302d76079d01956049481170921b84448050e0146613188245e51080145a8c1602c540b1335c4ad412050 11 2047 5 31 10 1023 18 262143
def cc_43_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f156950541324852048111404d3340d02c8a1280912406318060108401003104801 0x2f13c7e0f2d014b40d2e13db64d6b84aa011a683e960c9f82e5a08a301ab205aba30ac0b28920a40928a40a8d429950a048271389a4825014944825a30920d2402c8c8c2282c840d2193082481e93c 10 1023 4 15 10 1023 18 262143
def cc_43_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0c2c0c0c0c0c0c09d919090907b7170707070545049484841404032302905 0x3f1247d244f46b9e4d43c12e77250ec0b94c053991c72234e206938053722c6d450d8499ac903311e6613cbc4798c0f210126114cc0289180e2081a43014 8 255 3 7 11 2047 19 524287
def cc_43_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc188b00de1bc168ac0d80b0148e90520a4148242c80901202404618c118201be1782f01e03c0704d09a001a 0x13c0d0680a050143107934530b00a15024974912c91078244a04c93089240f2441a1201c1a081140f2241a0e01c0a050200721026418445e470cc8c288ad501569f29d3a50a709d4d9369925d304b4e89281122950bd2016a3c2b470528d09d1812a2c23440428707d0c0ea141b410328104c74096000f0101d 11 2047 5 31 10 1023 19 524287
def cc_43_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03c1761ec1d83b0760d8ba8750681cc380f005c2b8160ac0561a45482714c19812862189e0c218011001 0x2f8a65e9446307974572e4aa5c14cb728886052cc1e5a124b32716a921d8225903cb0298ac052b8a624014ac248e2132ac1e5484c630494c0d2981e5394ca50888a0535caf6a15ad32ad9c54b2ca76514dc52998852b0ca361145c12898050afc9f5e13abb26d6c4ca00970292db10bd5e14ab42555046a807d480ca64154c0293b04c0a084ec0b408151e02942d40dc2e19834 11 2047 5 31 10 1023 19 524287
def cc_43_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510088042090448004002000f047413a01d00e807403029800b8248520110007823c01c084281040800208100002000 0x6f8440183433230080206d044018148cb5a8c3568ba398aa318a15a889568794e869426f13d6c93a85936849355212e171228305e8105a808567e0527d84e7d04d7c84c7b84a7a0467984572844708427003e6f03d6e82e4102a6e026048226d81e6c81d6b14c6a9443b05c6914c689446813c67934298145602466a3866234570485584438834039441e014638246392464a3a642365904e580425703a630365482e538224d01a1e01603944270140414c0414c 13 8191 6 63 10 1023 20 1048575
def cc_43_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x84210751d0705c0701b16c1a15cd4350140501404c5304c12148120445104403e0c0300c00300000 0x8004c7f8447f02c7e8247c0447c044748247b0407503c7a8307204c6f83c6d01c7794476240748247924a78a4678129771217684a758467503e740326f82d6d02a73826730255281e178127204c7183c7101c 10 1023 4 15 10 1023 20 1048575
def cc_43_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8ba0f21778d89a0b21602a8d3124148078cf01a230248c900e21c0288500a00c41803006000600000000 0x8fa408f1340193c0183c9db5e9d35a9ab569a35298b4e9834a9734696b429624a952468da3e6da3d9493d5e13931135941319205e910529004a8e8468e03e7003d8e02e8d82985822848214d81a2001679044840347883478044778348b254770443302476844838147603489b508905c75834750448803474834871347a8447b014738448603c730448503c84248838488284c820448181c 11 2047 5 31 10 1023 20 1048575
def cc_43_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7a80a02428862088220881a4681a068162581605050240100308c0284a028081108400842000400 0xadb5aad356aca39ab231aa15ea9952a914aa8946a813ea793d8d9356c9324e12a22126a705ea685aa5056a4852a404ea384aa3046a2842a20368d835a082e4302aa0026088229f81e6c81d9ea449e044938249cb5c9c3509b95c9b15099938991349784c95a348f82495a408f034218149313493a48929489183c9083c 10 1023 5 31 10 1023 20 1048575
def cc_43_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84d71a0321602b85702e0544a8131241442804f09c1342680d01a0286484808e11c0304600c018018c20802 0xaf83490824bab4ab9b46b925eb7a5ab7256b6a52b624eb4a4ab4246b3a429fa3e6f23d3412db3129b29255b121b205ab1056b004eaf042a803aa78398e0366f0318e026a20255401e18012ae1349e85c2f024ac254ab924aaa488904481814710148804c86024850349ea44a635ca5b50818508381c710387b01c95834a194ca1144050182f2387204c7c044 11 2047 5 31 10 1023 20 1048575
def cc_43_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9004705c9cdc26e03701b80d4227112049004021e08f007803031800b0450228014008083821810c005042021000410200004000 0x7481a620d3b0c6858513dc209ae0813b020858003dbc01d5fc0dafc06b5f02ebe8112780689202c0814c0d00c5e00d006029a945ed3a296989374a48ba215ed08a9638536ee2959f146ce8a2d784fa1a2649d12a2389367017b320b596056c802963c13b1c09b8d03ec601ee2c0f28a0758a036c481adf00d1c20657b02e440155e8098260457901ebb80eb8c8d2e80816103c9e0225c4932e0489270248411e38c8e2d64b96a2549782647c090c607923024b19a84f0572c24892f134 13 8191 6 63 11 2047 21 2097151
def cc_43_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a0a09290908280808080805d584a4841402b1310100908080801000000 0xcf04cbf034cd83ccd034cc350cb850ca83cca034c982cc9024c881c01844c0034958347b030af82c87020c004c7183cbc01cc3934c1938 8 255 3 7 10 1023 20 1048575
def cc_43_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe85d03a0740e05b87706a2d4198b20e40c8188710620c0370ad0d81438784e0963244404708e010610820002 0xe01246fc913786b9bb05cd801a3e09123e048f83408f0121c40d364099af124d81a86b8940064980304cdf22f6f516b748adb9452d59a75e4d377049b6924997122edc9076c47bb5235da0a6b10524d428bb3141d882d6b415b5809d8f04dd601f6ac0e73e0659d031a88154740995403c32012c401a61c0935048998044c301a0201130a06984034c18126909234608982024c081a65c053400997f024 11 2047 5 31 11 2047 21 2097151
def cc_43_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa22a0169c6616606606226206015e15c15c05825615415405404e34c14a14a04a04814804614604604033c201e000000 0x6ec913be291b2034f71af7b4d6bd86ade7352e11a7638d37cc49be42459891ef8c8e7c446b672313809ef844e7c026ac0131ef02f77414ba2095d0049d60236381075806dc9035b001743c0893e0344c016de022768913b2289d714403826644053a66a1a305cd001a6781139e491ce244c882465c073786b8e2028038a27148e3884601c0207181e4ac0d3b68bdd8452eb126f54917a82b5d2156e88a77405375628b77142a909d4804d95a25c34122e682f73016b960adca052e48236ac1179007d4703ae381b3dc0cb8c05c8c02ae181306408b8403d7701d 12 4095 5 31 11 2047 21 2097151
def cc_43_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4588300dc2b43682c0d61ac1582b0560a07402709ba340604b09602c0580b00c51422803104104200400000 0x400d41ff0b8fe85c4212427a910030a8cb84040c143e88e1f34601202000c0a3f4575f02b4ff1567f0aabba539a1284a993a4889b15e4b835244fd85e7e82ebf2139ca094fc046640213ee0f949074fb0363f0193ea0b88e054f9026074113e2079f003acc34c6ec2e3d68e1ea468f49387a09a3600d0e4688f2840584161c89312f09827014 11 2047 5 31 10 1023 21 2097151
def cc_43_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21b20b20ac3ac0ac079a7617607607227207016656606416406214ea4c14c04c04a14814804614413e33c101e000000 0x41c0c21d14c8705101e01889057a2315d808555f0152750529b11465904f9141322884a85512688815a02055884139cc04a8801199904287c0f94d03a8780d90203286c0b89002a86809827022864079f001d660d71bc35c81c171af03484c8e21223474c121ae0446c00d20e0248384921023a83c8da0704e800109d303a8340d96302e44c088a101a1500593c04414c052051388184920524000cd72072508104e00305c809179f145d85cd7a1635d854d71ed3596e8d5614352844d460c35082c9756f2594d49560a251824574d41591d45560815180c179fb05d80c13a020497f8109fc0417480e9ad0365880b9110222800684f016 12 4095 5 31 11 2047 22 4194303
def cc_43_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d0340b982cc06507088ee67603a05c04e006e0b215900c4162030053149414a025012809010cf06002040c10210004000000 0x24005c8fc1523e04c8f41100a01c1984c1570381280c23a23a8e48d9570291640868c35ea2cd4a8a34aa20d1a4a23d9208ea86236a0c8d68215ea045768015c9e856a771569d85566d15499854a6414e9845365e14c96052a571469505165314493450a4c13e9284f64912e9204b5560394540c4b601d90c06a420199040623c0168ec05638014024045bb05c4f4912040444980923324c8c8911550384940d1270248b80922e1348c08f62f23589412a0404677c0f9a40325540aa2d0262d407838012420d707605c865179fa45d6f8d36363498d4d15e73414ec9363424a8c49262c2488ac91a2a2458a49116d2411f05362814989c514ce14189016a2305980c159fa05180c11a220457780f9a20325500a9240262c407836012894921ff0447f4151bc35c660d4191038 13 8191 6 63 11 2047 22 4194303
def cc_43_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xbab8b8b8b8b8959090906d686868686868454040323029282828280500000000 0x13023a97d1b4ba5725c2a92d9449680c4b2052562b92a954940a64880623d0292915c944aa4a05324f0312701492caa0064d0032492395c918aa48a5324428821814 8 255 3 7 10 1023 21 2097151
def cc_43_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x982609826085610841e3619805c5705c17058560544d8340d0340d0340d01d870148501400500000 0x27f2a93f14c9f4a24f80627b0293ca509d1264f09026c2b93114c954a24964f2460311f8149d41c4e20c26f0413a24e9cd214e48ea7046d2592d9b892ab00a5160433615c9aca64d4512692793401899c0a4be912654713195c988aa4b6512450311f014 10 1023 4 15 10 1023 21 2097151
def cc_43_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8207e27e07a27817427217207206e26e06e06e06e066433a3203012a32622031c21441401211201010a30a0005000000 0x14f23ca4c18538942920400193c00c9e5220c01047948a3c18c1e52692a9248d48929a1090d64d7ab16b555b56aa9a954cd3aa569550346a7da153a96a9b4ad4ca3e9251ed344fa4c27b4d12ea6494d0c48a832434c03ea5c1ed2c0f08607231035a54195280c6900613a9449d0aa51c5128d0913c1549e49a4e4552652691d0149c4a2094052702a92f93ca242047205287279379449b8aa50a4f2840613f95498ca64ac5124703120014 12 4095 5 31 10 1023 21 2097151
def cc_43_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0321640c8180aa3540a427e8f01e0344680d01a0340680d01051c2380700e01062004008010020002000 0xaf8062bd01418c0f0100309b05727f1549405325b144028060430141784e2d435eb4cd4ad234ab40d1acf23eb388f6992359208cacd15eb3056ac7156b0854abf14eaf052abb146ae850ab9136a644d6b812e9204b55903945c0c4bc01dadc066b6015044046b4048acc112b035cabcd42ae25cab4172ac050a708d2a9234aa00e2a7034a91162a3450a88132a1040 11 2047 5 31 11 2047 22 4194303
def cc_43_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782d15a0b4150ea054052ca0121221440880f11c1342680d01a0340680d0105200400801000ca18030003 0x5bc132dd08132a3cb6c145b4092ec6b575b56ba12f5c696ae24ad70a52b81275be92adc48d6ca42ae11f4948f6cf27567139a689b4944c69a24d5c9251a016db00a6d704a41021ab8a25aa1229e2695494cb442050e4928526965b5cb29a855c972c90b964050b18a658a5129c26962018b0c0a5528d2c107160034 11 2047 5 31 10 1023 21 2097151
def cc_43_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0180300600c01802a34c4943282504a08c508a00c0080055890901200400518a01402805000500000000000 0xbf8532fd13cbf04d2fb12cbe8062f90149948e2a92340700e07103400c512f403cbcc0c01a01813805003124c2d17b09452bd8936f024ac1c91b05245c1057b0315abfc55af8152bdc53af614dbd44faba13abc84da4d132bc44baf012d300076ef019bb8054130119a48d28e25c9a4922ea048ba4112e724cb989127923cb940a2e4024 11 2047 5 31 11 2047 22 4194303
def cc_43_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5782f05e0b07602c0580a47482905019c338251481900470800e11c028850081100184300600c018030003 0x320350c7c1425b244c700a31b02496cd0318140c5c1031435000c9300314cc4406007344cbd17b2e45aca115b23452c84d6b1e356c40d3af134dc74936df249a809171a241c648f716235c5456b13156c4853af714dc484fb10139c1c4cb05131c3c1348c0491a81170e0417540e5a5031c305130a244c085130814cc1853302350c0417300050 11 2047 5 31 11 2047 22 4194303
def cc_43_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0180300600b85702e05c0b4368292501a01400ce180300600c0180300600728e01c03807002604000400000 0xc445104e014cdc4d33834ecd8d0b3513dc444d41a01cd4117b4e452d3496b4b256d2893b4924dc40916f0242d2057b4515ad1055b3f152cf851b10145cf44fabc13acf04da58132cec4baf012d3100773a01ace406734018ccc05b32015cc405019011cb4d732c25ccac9432a05cca414320344c9c8e326234c504d325038c900d32234c 11 2047 5 31 11 2047 22 4194303
def cc_43_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x860430218100380040020010007a1bb09d80e816c214889044411c18d04680301160890840220010006082821400a00500280005 0x35d238d708d0710340708f358128d5c4900834075c120a623075c8e4c6231d504f753135dd916b74456dccd7b6e35adb4d5b68352cecd3af634dd9c93765245a988f76423ad8c8e761238d808db5f235d788d2d9231d2852b49149c4851af6141c484db3e135758125a60411c00f75b03ad680e759038d580db55035d480d088031cb451338018cdc0634f244c8851336018bec4934c350c204d306144cd4062fb148d1c06346014cb4d7320144d0c4f342134d0406340014 13 8191 6 63 11 2047 22 4194303
def cc_43_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x86043021810c07c2be01f007a03a09d00d846813401a00d006802a29500a805402a0150080a3821a08a0c3861420a00308006000 0x6fc1337d089be03cdec1a03c0739c4bbc325ae812b73c9579d2bdce15de6ca7734537992999f94ae60a372e517952897c142e509f7224f7902796113ae3c9b7184d78926933132e209770c4b4ce03bc081ae000cefe0637a02dbc815de00a03a046fe6898635cdd4285fcd2302699b9238dc51a6e00e36f069b6238dad1a6284d36a071b4834941a26a8110a6069b1238d98206a60d2a9469ae838d601a6c4d12504993023dd891acca9335c051ab824 13 8191 6 63 10 1023 21 2097151
def cc_43_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d462150872b81c0b65828940a0501f4f0783c1e09c48240e87038150a05028140140000 0xe7d5ce293400d54e2d34c8144e4d3ce3934e1418df814bf94ce493ce3534e1d2ce1018df414e1d4ae5946e4d4ce4944a7134e0c18df014e2d5ce394ce35449a53ce0818dec14e2d4de2945e1d4400d24e154ce1144e0d3ce093414c14 9 511 3 7 9 511 20 1048575
def cc_43_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8403d15e80f407a03d01c0ad826813401982c81620b005800c00600300158aac05602b01580ac056026153009800520200004000 0x9e4d73bf25cef8943ae05ce9c143ba35cee4d42ae25ceb4173a6050ed4d727f254ed493673245ed49427f45000cd700315c091173b025cebc943ae15ceb4543a935cea0d43a725ce989407605cec517b8845df18d7bc535df10d736e359ca0d57c3352f08d47c0350ef497bbc25deec972e3259aac957b8252edc947b6250ed0937b3245ec857b9d15dec853bb1149e8050b9e141d2c4eb13136eb017bab05dea8170900591d4157a5052e90147a3050e8457396134 13 8191 6 63 11 2047 22 4194303
def cc_43_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a60a227767417216666606606606605c55c05c05c05c05824c64c04c04c04821d6125120120085042040002000 0x3dd34cf70d03cc45ee711772f34dfa8d27e7345da0d07e625df94956b224df80927df245b84907d915af60567b2156e70547b2146f5c5147c04df78127db045238107a1144e7c5532d35cc08d42ae25c9e49407605c090143d6238f548d2fb138f500e3d3034f3c0f3ce030bf8533201449a44f29c13407806053014f284e3c9130f6497bd825dec495786252d3492b15246f5c55bb1155f4853b4514af4451b03142f404facc13af344da7a132f304bb8612d350077cb019f2005427011c08d73bf25cee8943b005cea41432d35cef8973b9250ebc173a8050d3052314134d304ebc1136 12 4095 5 31 11 2047 22 4194303
def cc_43_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41882c2d80a8550281500a01386704e09072024048090120202118200400800c2142280500a014028002800 0x40123c800250ffc491ff0143fd024006488fc00900191a3ef02423e048fc0531f789e0e212c7e047afbc8e9f711b3ed2357f469afe0d2a051a340834580e4bd00c96a0112b3fc2527f649cfe8935fc91f3f823d5b225afdc4a5fb092a4d1212ce05afd40a9fa014bf30287e404cfc4095f60120e10217d20b8fa01413622a26c25c7c8498f8c911f10143e1024 11 2047 5 31 11 2047 23 8388607
def cc_43_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9004802287101860c206004fc17e03f01f02e847403a01c04dc16e02b303c81c00a105001840c006003001800030000000000000 0x83c6a1074d020701800324c006498aa49118c12225b1441ec6984bc130f28a617413c1f00884ac0d20889a0ec034306049048d3a081a140f24a81c48cd984f58b89aad11295122427940f47401a97402d2fa04b0bd17a1722d4294568508a5098d7a111a941a34e7f269b07c96a0e12b41b24e7f649b06c8fa0d11cc0a2328104630645355e0a4aa0145830282d944f58b09aad012951024305c13a0b026c1504c28e0924b81160a02141304181a0807900f4da81a97302d25404b02c931f701240924c7da04901893202814404024 13 8191 6 63 11 2047 23 8388607
def cc_43_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81b8f706e0d4598b30660cc180ef0de0574a815026248290120240480710c11802845009090110820030803 0x84e9121f82887c0909784c1ec1007102823e09132a3086e0b21b0201c60f22335a88ad5a2234e886d360d3457f0d0a2025e87a96a1e25687694a1d2468349161ca3e7f08f5691395144c56f92d8704a61a9254b0484ba83d2580d4b482d8680a6198251ee0861884886011213b4485a572161508561721505083a9520f23484ed22090308220c07623084a8e212134820102118343064c210a3c81e10210024 11 2047 5 31 10 1023 22 4194303
def cc_43_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c06166006006005a35a05a05a05a05435405405405404a54a04a04434404214200fa0e00a20a0081061060060003000 0x2351aec6435a8dc6ad1b0d563592f46a25d8d249d0ec92a331233fc2428ca47d1908f56989ca8b1315c225b18c4a630092a661212da05b17c0a62f0128fc02180c68916c4d22d01a4063508ac0b91541420f11a4531388a42691440e22801a25014c89c0311340507202645c45e8b28a5160d7a2b9ad45435689e6a50e4d39fd1a6c4424a88649306c919fd120c1b23687446ad9c5358c8a2aa613d89827312c4d55d0989e604d36c08a4c40f62501cc4903528a0630048d22381240b23481248900492221024441044 12 4095 5 31 11 2047 23 8388607
def cc_43_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0351ea0cc590720640c8190320586ac3580fe1e0382700d0962282500a0140204210308600c018001800 0x83c4691f80e23e81a00335c8f607000c9713f8aa47714c8ec288a704d23a80c47401427a4a91e517a32a2ec7f35d8ae6b30a4d563e1a8c7a25e8d64bb1e893a3c924c6e2428d84831148ea0e11b47815d5982b2aac556398a8be514d76628abac4b54d892c7205d29a0b24d41563882895a0292300431bc9723692e10704827808800c9523402646704080c49909c910818141270240064689e48c231016461020 11 2047 5 31 11 2047 23 8388607
def cc_43_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05912c03600b003c71e00e82720b901b84d036803209900bc35e02f01702b805c02e01586ac05602b01580a034c12210044000 0x49824a8f648cb544a54689090734c91a8bd1a9176179a6ca334994468b13cd064b92d4962598f44ad1a89463d1234952457cc2baed0555590a6ca114994028ab085056a094a8c12127609b27c12a4f024c9d04893808d26c1164d0221490418de4892601223692a42124480247109c912450144850249244750848da031264890289080489a44f24512648924424e049214532420a210312c2104605700e22391d4202362b82528b44864b9af49635d8f26ab190d4a231a541f34692a4ad1e49564a12749324d9224990f492a4812348f24591c48900c90a4691f46423d5d827aa744d571896c8c12991624a9e8484ad81c9190312de05b2200aa43814c8602890604d20809640812102021 13 8191 6 63 11 2047 23 8388607
def cc_43_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204c166013009804c0230d0c38604302102e887403a01d00e806a2b501a80d406a03501a80c055c12a1024c1000800304102002 0x4bf23897c468c504d25801c4a903496c498bec8f25d0944b912495e0512a0091811a034f1486142812d41025b1a54b434669e472f048c62d89ec241353b40726a00c65911c4b12349602712bc4d0d801a19123c9562512a8492548144a8024330680764120ec91ca0d2318b427b08c4d66422ecc645a9988ad329156649af4c835d98e69d318d362c926c2224589e47b3148ea6211ccc323898446d3048d66011a3fc23169c292c24505b409ecbd13a9782732ec4e25c09b4b7135966268be04c4ec0249a70413ce07b2b80ea5681ccac03894e06d2980d65281a1900314d82b8ab89323d92213c044 13 8191 6 63 11 2047 23 8388607
def cc_43_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa207767227017007007006e16c16c06c06826806806042da2c02a12432402212202012001c21250e20a2005000000000 0x4eb45e9d48bb36d156632294e93569b66ab3a0d3a631a6c5723d9ce4733908d601918b7614d64228adb84f67089cce01356062627b40f66f81ccde03533206200cd726882800335c64028865d172689ae1bb05c9a269d334d09ba89eb1f1359b68bd31d1766e1af4c935d9b869d36cd26661a14ca3419b44bb0f49661492acd92519b02bad14565940aacd71516e827ac784d66b02f4d505d9a80b8730164dd02acd30529a40a33401425a89a4ce35c968269334142659ae0033540066892d84d20f11a4bf1389742692c80e25581a42534480c4992488f61291ac0123c97c2512e4492588144aa024 12 4095 5 31 11 2047 23 8388607
def cc_43_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x320640bc7782f05e0bc1782f0545a81484fd1c1342588530a0140280310600c000c00000 0x2139224f80289ee048cb4d32799264f22409e20993c0100de1a64e845e9908bb3acd6a751accdc3569906a3370d1a749a2c2f24d9ec4933d49161d920c5c23d84c46acbc5367a0a4cef14567e282d404e5858989be04d9dc0933b4114e50209db039352063338d12659aa1bb05c32e0a10048e20f11a2fb1386282686440e0d801a4e603c9ca060bf85327180c4e2014 11 2047 5 31 11 2047 23 8388607
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_43_39 (Nat.sub p 1248)) (cc_43_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_43_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_43_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_43_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_43_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_43_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_43_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_43_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_43_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_43_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_43_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_43_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_43_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_43_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_43_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_43_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_43_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_43_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_43_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_43_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_43_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_43_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_43_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_43_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_43_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_43_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_43_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_43_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_43_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_43_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_43_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_43_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_43_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_43_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_43_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_43_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_43_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_43_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0x27b8289ee09276a499da916769499e0932782409e0132780409da516768499da11400b4f9bd17a6f45d9bcd5a6f34e9bc8e67283c9ca0c26f2359c4062710149bc4e66f1359bc0e66f035002d2e6834e9a0d266825d9a09466815d9a05466805e9a01766805c9a014a680519a2d3a68050002d1e66b5c99a14252c56996d7252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34a96a1025a34694a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b43934d264d3459345264d14593412a4d0499341224d0469341164d04400293e4c048902d7a40b5d90295a40a4e9029364923a90293240a4690291640a449028fa4092990249644a4c9129124082a9020a6408289085324214490209a4082590209000a4b8e2d763e8388fa0d238b518f60e238a4e8e29263895d8e85323a1448e80623a0148e25463885d8e214400a478de9722f3568da9722f3558bc97a2f25d8bc93a3384c8ce1022f2468bc8fa2f23d8bc4a63082c8c20822f1258bc0a62f02500290e24c5e8b44d22d03489314a24b5e892d6a2a85c8aa14224b568a04e2281348a00e228034892d4a2681889a052249398924d6248398920d400a3f88e09219b5a866d5a19b4e866d362084888211219a5e87c0a21f02486696a19a5686694a19a468668fa1992986c0b21b0208664961982986609400a3b8601221804481b17a06c5a854572151508541721505081b15a06c5284ed2206b5e8468e2119348460d206b528408f21002481a96a0eb5083ad0206a5681a8fa06a3981a5360694181a13a0684d81a1320684281a1060734e8224d20734281c92a0724681a10000a37816931f6346812931f63457d897a0224c8080a2020247d8969f62567fa8f1fe9287fa491fe8287fa091f62527d8939f624d7d88f9f623d7d84a5f61257d80a9f60297d80a1f60267d8095f6a3d7da8e9f6a367da8d5f60240028cdedb497d0171f40507b6d15eda5d7b6955f0a4c7c2911f08287c2091eda497b6915ed8497b8d31ee3407b61140094f790979e425d790559e9a387a68d1e98387a60d1e414e790519e413e79c0f1e70307904d9e412e790065e49387924c1e401500252dd1b5e746d75d1b5c746d49d1b517824d9d1b5077c971df250746979d1a5d746971dcb5c772d41d1a52746945d1a5076a941d1a4d746915d194e746525d6a5c75a941d695c75a541d185e746175d185c74cd71d335074c971d3250746149d185174614000947742571bc25673e571bc2556f0579bc15d6f0539bc14d6f0531bc1466f0515cb1466f0511bc13e724531c91446f04f5bc13c6f04d9c694c71a511bc135714535c51456f04d1bc12e70e511bc12d704531c11447044f1c11346f0069bc0196f0061bd84c6f6111bd83c6f60d1bc0166f0055bc01400250da945a6ea141a94566a4d79b7a386de8d1b78386de0d1a935a6a4d59b4a386d28d1b48386d20d1a93526a4935b30406a4915a923a6a48e5b12356a48e1a92366a48d5a92346b88e1ae2346a40e9a90396a40e1ab9286ae491a90366a40d5a993d6a64d5a90340024fd98c5e69e91198c52662969a635066295998a4e6629359895e68c061a3014662569989566804f1a0134680061a0014662549989466624f9989366624b99881a6620659ab4e66e4d19ab4266a4f598818662059988156620500093b61d1798745a652d7194a5c6529419485c652141874566488e1922346480e19203461d1499134c61cd698fb5063e1418735661c9358d8286360918724161c8f58b94062e1018723561c5698a35061c5598713e6220618713961c135870410024dd861445dd179852445dd1498414c5dc9198314c5dc9157715e5dc56980350600171800505dc5597c94c5f24f17c9345f24b17c8185f2051771525dc5397714d5dc4f97983c5e60c1771365dc4b97712d5dc065770150024cd6bb5a5aed59748485d21116ba5e5c8931722445c80a1720245ae9696ba565ae9496ba4e5ae9296e84c5ba1016ba465b40a16d0245ae9096b8295ae0940092f5aa1215b35e56cd495b34a5a21015b34656c8f95b23d56c5795b15a590d71643505901716405056c5596194c586511618185860515b1525800e16003456c5395e81857a0515b14a56c5195b14256c4d95b12e56c0655b0150024ad598485661114835e520d695635c558d415625c55817156050520d594835254e8d15383854e0d14834e520d2950c585431415084c54210148346520d094f23c5209694e2505209594812e5204a54803e5200f54803c5200c94803152292948a465224a54803000249d4694451a1211c35e470d491c34a5121011c34650e4f11c2365084f1420304708d51c15e4705751c15c4f65513d94c4f65113d8184f60511c15a4f09413c2404705591c1554ea0e13724e4dc9093723a4e20c1372364de081371254705513395c4ce531339444ce4f1338184ce0511c1524ca8e11c14e4c4571311544705352fa3a4be8d91c14c4b25712c9544b25112c8184b20511c14a4705192a95c4aa5511c1454705112715c49c5512714c49c061270144705091c13e4965511c13d4704b91c12d48857122154488531221444700691c0194700611e85c47a1511e84c47a1111c0164700551ca3a4728d91c01400248d13b4944ed1513a4a4649311924444e92516a3d45a8d51713445a09913a4844e91913a4544e9111394944e5140084f44a9210c95e4325750c8564321390c8464320f90c8364385310e1444320b90c8264320780084b404d790135d404d71013524248e109234404d4506a3a41a8d90712441a0d90135040497501251404575011514089410312440a901021384041390104900211cffb503fe170f81563fa170f81553e0178f805d3e0138f80463e00f8f80363e00b8f9a383e68c0f80263e0078f801d00210ceeb5e3bad68eeb563d08e0f42343d04e0f41343bad48eea4d3ca100eea453ba8e4eea353ba4e4ee9353be520ee85e3ba1480083f385178eca443b2510e14523ae510e124d384914e115a3a6d40e1156384538e114d39c920e7244384178e105a384158e1052384118e103e3840d8e102e3888e0e2230384098e101e0020ecdfa4837e910d5c5e357168ddb5c376170d5c56357148d5a4d356904d5a3d3568d4d594d356504d904c356168d735035e490d7250356158d583e3560e4008372ef178d42442ef148bba4d2ee914d1a48346110bb95e2ee548d004c2ee518cf04c2ee514bb85e3340f0cd0342ee168cbb5032e140bb8563220f0c88343220b0c8824322070bb8522ee138bb84d2ee0f8bb83d2ee0f0bb8362ee0d4beb4e30e4d0beb422fa4f4be9353064e0be84e2fa108be83d2fa0d8be8352fa088bb8342ee0b8bb8262ee078bc0342ee074008332bcd28ba0402bcd18af25e2e0930b82442bc968af2562bc948af24e2d4970b52542bc928af2462bc908af1292bc494af05a2c6d40af0562c2910af04e2be0d0af0420020bcae13427ed689fb5627e8e4aba542ae4909fa312aa9209f95e27e5489f94a27e5189f93e27e4f49f85e27e168a5b5c296d409f85627e1489f84e27e1289f84627e1089f836284530a114427e0b89f82627e0780082b2789109e044236d788db5a26cd709b35026c5709b150236d588db522644e099134236d388db4a25e1308db46236d088da4a2569008da462364f48d93124a9209313424a5208d85e2460f08d8522420f08d84a23c9008f1342361188d82e2360a4008271b2d686cb561b28e48b2541b28c46c95a224d408905c1b2558880341b2538871341b25088603c1b24d88503c1b24d483a4820e1206c85e206130818442060706c85a1b21587e84c1fa1107e82c1fa0906c8521b21386c84d1b21307c0441b21287a8401ea0c06c8461b21147324a1cc918731291de510731211cc128762401cc1187303e1d2090730321cc098730251b21107104c1c40f07101c1b21086c83e1be1106c83d1b20b86c8261b20786d0441b2074008231485786a94c1aa5105215a1485586794c19e5106793c19e4d0521521988e0662341485385214d18c8e86323618e490630361485305214a14851852145148510521421484f85e94c17a5105213a1484d85b95c16e5505b94c16e510521321649205a1241664e05903c1481785814c1481485714c148128561241560f0520461521305203e14a5305303c14a1105203200207c4015a142d40401561005384f0341005084013a1004d84d14c1004b84012d12c9204b2441001784884c1221104883c1220d04005a100158400521001384004a1001184483c1120d0400421000f84003a1000d84184c106110400321000984001e00206c3ea480fa9101d25e0749683b35c0ecd403b25c0ec9403b05c0749581d2520e28e038a340e20d01d24e07492835c580d714035a4c0d69001d2460749081d23e0748e83313c0748e41d2380c60f01d2360c0530301440748c82f13c0748c42c93d0b24d42d0340b20581d2300ac8c02b02c074168283500a0540290240a2900281200741582693809a4801d04e0908c0251200900d02402c07410822a3008a0b01d03a0824c0210340824801d0360788c01f02407a4801e04c0740781d01900205c1ba4806e1100115e0045480114a066130011460620900113e05e510011320588c01602c0044981502c0044940105e0041681235c048d40120500041580f04c03c1100f03c03c0d00f01c0041480e0380041380d01c004128010460281700a0540280f00a0340041080103e0040e8080300040d80505c0141500504c0141100501c0040c80394c00e5100102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 1273 bds_43 (dagTraceF m_43 s_43 7 f_43) (cur_43 0) s_43 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 64 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_2 : treeBlockF 64 96 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_3 : treeBlockF 96 128 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_4 : treeBlockF 128 160 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_5 : treeBlockF 160 192 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_6 : treeBlockF 192 224 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_7 : treeBlockF 224 256 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_8 : treeBlockF 256 288 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_9 : treeBlockF 288 320 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_10 : treeBlockF 320 352 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_11 : treeBlockF 352 384 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_12 : treeBlockF 384 416 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_13 : treeBlockF 416 448 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_14 : treeBlockF 448 480 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_15 : treeBlockF 480 512 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_16 : treeBlockF 512 544 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_17 : treeBlockF 544 576 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_18 : treeBlockF 576 608 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_19 : treeBlockF 608 640 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_20 : treeBlockF 640 672 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_21 : treeBlockF 672 704 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_22 : treeBlockF 704 736 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_23 : treeBlockF 736 768 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_24 : treeBlockF 768 800 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_25 : treeBlockF 800 832 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_26 : treeBlockF 832 864 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_27 : treeBlockF 864 896 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_28 : treeBlockF 896 928 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_29 : treeBlockF 928 960 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_30 : treeBlockF 960 992 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nj_43_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_1 (fun _ h1 h2 => treeBlockF_at nb_43_2 h1 h2)
theorem nj_43_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_2 (fun _ h1 h2 => treeBlockF_at nb_43_3 h1 h2)
theorem nj_43_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_3 (fun _ h1 h2 => treeBlockF_at nb_43_4 h1 h2)
theorem nj_43_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_4 (fun _ h1 h2 => treeBlockF_at nb_43_5 h1 h2)
theorem nj_43_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_5 (fun _ h1 h2 => treeBlockF_at nb_43_6 h1 h2)
theorem nj_43_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_6 (fun _ h1 h2 => treeBlockF_at nb_43_7 h1 h2)
theorem nj_43_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_7 (fun _ h1 h2 => treeBlockF_at nb_43_8 h1 h2)
theorem nj_43_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_8 (fun _ h1 h2 => treeBlockF_at nb_43_9 h1 h2)
theorem nj_43_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_9 (fun _ h1 h2 => treeBlockF_at nb_43_10 h1 h2)
theorem nj_43_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_10 (fun _ h1 h2 => treeBlockF_at nb_43_11 h1 h2)
theorem nj_43_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_11 (fun _ h1 h2 => treeBlockF_at nb_43_12 h1 h2)
theorem nj_43_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_12 (fun _ h1 h2 => treeBlockF_at nb_43_13 h1 h2)
theorem nj_43_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_13 (fun _ h1 h2 => treeBlockF_at nb_43_14 h1 h2)
theorem nj_43_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_14 (fun _ h1 h2 => treeBlockF_at nb_43_15 h1 h2)
theorem nj_43_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_15 (fun _ h1 h2 => treeBlockF_at nb_43_16 h1 h2)
theorem nj_43_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_16 (fun _ h1 h2 => treeBlockF_at nb_43_17 h1 h2)
theorem nj_43_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_17 (fun _ h1 h2 => treeBlockF_at nb_43_18 h1 h2)
theorem nj_43_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_18 (fun _ h1 h2 => treeBlockF_at nb_43_19 h1 h2)
theorem nj_43_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_19 (fun _ h1 h2 => treeBlockF_at nb_43_20 h1 h2)
theorem nj_43_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_20 (fun _ h1 h2 => treeBlockF_at nb_43_21 h1 h2)
theorem nj_43_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_21 (fun _ h1 h2 => treeBlockF_at nb_43_22 h1 h2)
theorem nj_43_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_22 (fun _ h1 h2 => treeBlockF_at nb_43_23 h1 h2)
theorem nj_43_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_23 (fun _ h1 h2 => treeBlockF_at nb_43_24 h1 h2)
theorem nj_43_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_24 (fun _ h1 h2 => treeBlockF_at nb_43_25 h1 h2)
theorem nj_43_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_25 (fun _ h1 h2 => treeBlockF_at nb_43_26 h1 h2)
theorem nj_43_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_26 (fun _ h1 h2 => treeBlockF_at nb_43_27 h1 h2)
theorem nj_43_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_27 (fun _ h1 h2 => treeBlockF_at nb_43_28 h1 h2)
theorem nj_43_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_28 (fun _ h1 h2 => treeBlockF_at nb_43_29 h1 h2)
theorem nj_43_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_29 (fun _ h1 h2 => treeBlockF_at nb_43_30 h1 h2)
theorem nj_43_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_30 (fun _ h1 h2 => treeBlockF_at nb_43_31 h1 h2)
theorem nj_43_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_31 (fun _ h1 h2 => treeBlockF_at nb_43_32 h1 h2)
theorem nj_43_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_32 (fun _ h1 h2 => treeBlockF_at nb_43_33 h1 h2)
theorem nj_43_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_33 (fun _ h1 h2 => treeBlockF_at nb_43_34 h1 h2)
theorem nj_43_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_34 (fun _ h1 h2 => treeBlockF_at nb_43_35 h1 h2)
theorem nj_43_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_35 (fun _ h1 h2 => treeBlockF_at nb_43_36 h1 h2)
theorem nj_43_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_36 (fun _ h1 h2 => treeBlockF_at nb_43_37 h1 h2)
theorem nj_43_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_37 (fun _ h1 h2 => treeBlockF_at nb_43_38 h1 h2)
theorem nj_43_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := block_join nj_43_38 (fun _ h1 h2 => treeBlockF_at nb_43_39 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 1273 (dagTraceF m_43 s_43 7 f_43) cur_43) i = true := nj_43_39
theorem lb_43 : LowerBin m_43 s_43 g_43 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def g_44 : Nat := 0x1115155f15371f7f
def ep_44 : Nat := 0x4220a200000044a00000a480004004a002200600004040a04040e0811101000103210201115155015041040
theorem epk_44 : ep_44 = edgePack fullMask g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 8, g_32), (m_36, s_36, 8, g_36), (m_31, s_31, 8, g_31), (m_38, s_38, 8, g_38), (m_39, s_39, 8, g_39), (m_34, s_34, 7, g_34), (m_40, s_40, 9, g_40), (m_37, s_37, 7, g_37), (m_35, s_35, 7, g_35), (m_30, s_30, 6, g_30), (m_20, s_20, 6, g_20), (m_29, s_29, 6, g_29), (m_9, s_9, 5, g_9), (m_42, s_42, 8, g_42), (m_41, s_41, 8, g_41), (m_43, s_43, 8, g_43), (m_33, s_33, 6, g_33), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_18, s_18, 5, g_18), (m_5, s_5, 4, g_5)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_32
  · exact lb_36
  · exact lb_31
  · exact lb_38
  · exact lb_39
  · exact lb_34
  · exact lb_40
  · exact lb_37
  · exact lb_35
  · exact lb_30
  · exact lb_20
  · exact lb_29
  · exact lb_9
  · exact lb_42
  · exact lb_41
  · exact lb_43
  · exact lb_33
  · exact lb_16
  · exact lb_10
  · exact lb_0
  · exact lb_17
  · exact lb_2
  · exact lb_1
  · exact lb_18
  · exact lb_5
theorem sub_44 : ∀ b ∈ bds_44, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_44_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x873030e406158e3fb607c95aeef49c86b368d06bf24ca1bd8f0a2dffd544f6a546949822841e4ee349a471259e211f33df886e9acc27594d6f235ca3e708613788bed0a4e607b9c005e00001 0x58d8331b046b687d690faca1f584f2370cc6d198d80b1a466329d462058c20b18005b680b69016ca02d842d3685a690b4ca1698404b680969032ca025841c3684869070ca121842f3f08e7d0bafc1b5f436be02d790baea175c816b882d70018fc031f4063e00c79018ea171c8063890c70018dc47188ae2d00c560b6fc16df42db705b69236c416d849dad05b56034fc069f40d3e01a79034ea169c80d3887a70034dc1e9883d2d01a560349a02928052300a450347c168c82cbf0797d382f8165e82cbc859780b2ec165d42cba059720f2e21e5c04cb70796d2c2d81e5a85cb307965172c81e58814af0795d052b81e56864ab079551e2a80a54804a70194d0b27c1e4f4449e0593a0b26c164d42c9a059320125c024b41c3e84879070ea121c41c0e848190702a12044063709c62198b4031582db688b6a236cc16d942d3707a6a0f4cc16988152f0ca5a194ac0a948052700a4a0148c02908451f05a3a0b46c1e8c80cb7079620f2b4065580ca68094a0128c025140c9f079320325c064b4049480925012440248404900382d090520e094241080d7e13ae4335a806b305c7d118f4471d82e3a85b7e0b6fa0adb845b513b66056c402d7805ad00b56016a422d3845a681a7e0f4e41e9a80d3301a5d014b402958052a81a4e0f484068f80d1e81a3c03472068d43d1901a310f460265f83cbd0b9760f2e40a5b83cb68296c0f2d4325983cb28c964052c4025780cae8894e0b294165183ca10893e0f27a224f03c9d079390f270224d83c9a9a1340f2641e4c43c980092e0125a0e0f4441d0483909070220d81c1a83834090620e074240c83815090224f9f8173900d7e19ae40b5a806b308c7a278ec0b1b8163685c65058c446df835bd06b76116e40ad982db280b5e016b402d5805a902b4e0569a069f83d3902a6a034cc06974052d00a56014aa069383d2101a3e0347a068f00d1c81a350f464068c43d180c97e0f2f44a5d83cb90296e052da0a5b014b5029660f2ca3259014b10095e032ba225382ca5059460f284224f83c9e8893c0f2741e4e43c9c089360f26a624d03c99079310f260024b804968383d11074120e4241c088360706a0e0d024188381d090320e054240885e7e0dcf4179d88f3905d6e05ada031f8663900c6d018d203194063082c5a018ac4ede82dbb02b6e056da0ad782dac82b52056a2069f83d3901a6e034da069b00d3481a650b4c4069843d3002a5a034ac06934052500a460148a068f82d190c97e0f2f44a5d83cb90596e0f2da5a5b02cb5059690b2d0165982cb2859640b2c41e5843cb00295e052ba0a57014ad029560f2aa3255014a90094e0329a164f82c9d059360b264024b804968386d090d20e19424308381d090320e054240885d6e13ada171b82e3100b69016c2169b82d3685a5e0b4b2269482d288ca4a0b48c065a40cb08386d070ca1f5bc3eb707d6d138de0b1ac363382c63138be27174162d82c59138ae33154162982c51016de02dac05b480b67016c602d8405af80b5d016b602d6405ab80b55016a602d4405a780b4b0168e02d0c4d3789a6d134d62699cb13289a63134be169744d2d88a59134ae169544d2988a510549e3292c652382a430147e028ec051b80a33012de065ac0cb481967032c60658404af8095d012b6025640cab81955012a6025440ca78194b0328e0650c049f8093b0126e024cc0c978192b0324e0648c1c378386d090d60e19c1c3284863070be0e174242d84859070ae0e1542429848510509e1212c1c23828430107e020ec041b808330705e120ac1c13848230303e0606c0c0b8181317adc175b405b701b62016b202d4465a500b460b4d2169842d2b05a55032dc025880cac819510f294065181c2e838550fade1f5b83eb68bc6f0d8da0b1ac163486c670d8ca0b18c16308bc5f058b61b15c162980b6f016dc02db405b580b69016ce02d9405b181b62016c206d8005af80b5e016b602d6405ab80b53176a402d4405a780b4b2569402d1c05a300b43174de169b45d3588a69174ce169945d3188a61174be509745d2d8ba57174aa2e94c152792a4b2548e0a90c051f80a3b0146e028cc0cb78196e032da025ac04b480967012ca0258c04b100961012c00657c0caf0195b032b20255c0ca987952032a20653c0ca58794a0328e065180ca18093f01276024dc04998192f032560649c0c918386f070da121ac243483867070ca1218c24308385f070ba1216c1c2b83855090a60a13c24258384705086020fc041d80837010660e0bc241583827090460607c0c0d8181703026335bc4eb70cd6b0dad41b59c36b30cd6313ac40b1bc663702c6b058d40b19c363302c63058c40b17c3e2f02c5d016de02dac05b380b63016be02d7405ad80b59016ae02d5405a980b510169e02d3405a580b490168e02d1405a180b41194de329ac65338ca63194be16974652d88a59194ae16954652988a510549e0a93415258ca490548e32914152182a410147e028ec051b80a33032de065ac0cb381963032be0657404ad80959012ae0255404a9809510329e065340ca5819490128e025140ca1819410127e024ec049b809330325e064ac0c9381923070de121ac1c3384863070be0e174242d84859070ae0e1542429848510509e0a1341425848490508e0e1141421828410107e020ec041b808330705e120ac1c13848230303e0606c0c0b81813196dc16db42db288b62116b432d582d3305a65194bc1a968652b08a520149c02928052300a421147c228f40c96819290324a064841c16848290704a120842d2f0ca5219494169182eb708d6d0b8dc331b4663605c690b8ca17188663090460016da02da405b280b610b4dc169b42d2f05a59194a416944652505a46032da065a40cb281961070da121a41c3284861198dc171a8663305c62118bc1717405a680b490168a02d042d370ca62194b4169642d2b05a510b48c169140ca6819490328a065041c26848490708a1210466b70cd62196dc22d882dae88b5a196ac16d54653708a6a194cc229882d2f05a5d0149c02928052300a421147c228f40c96819290324a064841c16848290704a12084662f8cc5b0d8ae3314c05af80b5b016ae02d4c05a780b4b0168e02d0c652f9125b1e4ae3294c71278ca4b1948e3490c051f80a3b0146e028cc0caf8195b032ae0654c0ca78094b0128e0250c049f8093b0126e024cc0c978192b0324e0648c1c2f8485b070ae1214c1c278484b0708e1210c041f8083b0106e020cc1c178482b0704e1208c0c0f8181b0302e0604d2ab782d6b0dace0b58c063780c6e018d60319c0631a4462018be0316d1a2d00c57018ac0314d09b79f36b366ce64d8c15af9835b2e6ae0ad4c05a780b4b0168e02d0c0d3781a6e034d60699c0d3187a62034be0696c3d2d01a57034ac0694c052781a4d0149602928052380a460148a068fc0d1f01a3b0346e068cc3d190796f2a2dc1e5ac3cb507967262cc1e58c3cb10295f052bc1e57414ae0795b0f2b41e55c90ab07955182a80a54c14a90094f0129c065343c9f8893e0f276164e83c9b859360f2661e4c804978092e0125a0e1bc243583867090c60a17c242d83857050a60213c042580847010860e0fc241d8383709066060bc0c1581827030460e07c1c0e8481b090320e05c1c0a84813090220b9f8173e82d7a05af21b5d816b886d6605aca031b4563480c65158c216db42db485b650b6c216d6415a881a6d034d2069940d3081a3e0347a068d42d190997e0b2f42e5d82cb90996e0b2da265b02cb5059690b2d0465982cb2929640b2c4165842cb00295e052ba0a57014ad029560b2aa3255014a90a94e01294025182ca1019360326a064b82c968386d090d20e194243084859050a20e074240c8381509022175bc2eb705d6d138de0b1ac363382c63138be27174162d82c59138ae33154162982c51016de26dac05b389b63016be02d744dad8ab59016ae02d544da989b510169e2ad2c05a382b430b4de169b42d3585a670b4ca0698c0d2f81a5d0b4b6169640d2b81a55034a606944152785a4b0b48e0a90c2d1f80a3b0146e168cc0cb78196b032d20659c0cb181961032be065740cad81959032ae065540ca9819510329e0652c0ca3819430327e024ec049b819330325e064ac0c9381923070de121ac1c3384863070be0e174242d84859070ae0e1542429848510509e1212c1c23828430707e020ec041b848330705e120ac1c13848230303e0606c0c0b818130bade175b82eb68bc6f0d8da0b1ac163486c670d8ca0b18c16308bc5f058b61b15c162980b6f016da2adac55b480b67016ca2ad8c55b080b5f156b602d5c55a980b4f1569602d1c15a181a6f034da069ac0d3481a67034ca1698c2d3085a5f0b4ba0696c2d2b85a550b4a60a93c2d2585a4705486168fc051d80a370b466065bc0cb68196b032d20659c0cb281963032c20657c0cad81959032ae0654c0ca88194f032960651c0ca18193f01276024dc0c998192f032560649c0c918386f070da121ac243483867070ca1218c24308385f090b60e15c24298284f090960e11c14218383f01076020dc24198382f090560e09c24118181f030360605c0c098cd6f13adc335ac36b506d670dacc3358c4eb102c6f198dc0b1ac163382c63058c40b17c2e2f02c5d016de2adac05b38ab63016be02d7455ad8ab59016ae02d5455a98ab510169e02d3415a580b470168a0ad0c2d3785a6b0b4ce1698c0d2f81a5d034b6069640d2b81a55054a60a944152782a4d034960a91c2d2282a430b47e028ec051b85a33032de065ac0cb381963032be065740cad81959032ae065540ca9819510329e0652c0ca48194703286065040c9f8093b0126e064cc0c978192b0324e0648c1c378486b070ce1218c1c2f8385d090b6121641c2b83855090a61214414278284b0508e0a10c1c1f8083b0106e120cc1c178482b0704e1208c0c0f8181b0302e0604c52b782d6b0dace0b58c06378ac6b018ce2b18c062f8ac5b018ae0b14c2db785b6b0b6ce16d8c15af85b5b0b6ae0ad4c2da780b4b0168e16d0c0d3781a6b034ce0698c0d2f81a5b034ae0694c0d2780a4b0148e0690c0d1f81a3e0347a068dc0d1a81a330b464165bc48b70596b0b2d41659c40b3059630b2c40a57c14af0595b0b2b41655c38ab02953052a41653c54a70094b012940251c04a3059430b284064dc0c9b019350325e064b82c968386f090d60e19c24318285f090b60e15c14298384f010960211c24218383f090760e0dc24198182f030560609c0c118381f0703a1206c240c838170702a1204c240882e7e05cfa0b5e816bc86d7605ae21b59816b280c6d158d203194563085b6d116d216d9445b088b59056a2069b40d3481a65034c2069383d2101a3d0b474068d80d1a8997e0f2f42e5d83cb90996e0f2da265b03cb5079690f2d0465983cb2929640f2c41e5843cb00295e052b40a55814a90a94e01294025183ca10193e0327a064b82c968386d090d20e194243084859050a20e074240c83815090221f5bc3eb707d6d138de0b1ac363382c63138be27174162d82c59138ae33154162982c51016de02db44db580b67016ca26d8c05af80b5d136b62ad6405ab80b55136a626d4405a78ab4b0168e0ad0c0d3788a6b114d21699c453188a61034be069740d2d81a590b4ae169540d2981a510549e2292c2d2382a430b47e028ec051b88a33032de065ac0cb481967032c6065840caf8195d032b6065640cab81955032a6065440ca78194b0328e0650c0c9f8193e01276024dc0c99879320325e064ac0c9381923070de121ac1c3384863070be0e174242d84859070ae0e1542429848510509e1212c1c23828430707e020ec041b848330705e120ac1c13848230303e0606c0c0b818130fade1f5b83eb68bc6f0d8da0b1ac163486c670d8ca0b18c16308bc5f058b61b15c162980b6f016da2adac55b480b67016ca2ad8c55b080b5f016ba2ad6c05ab80b55156a602d3c55a580b4705686169bc2d3681a6b034d20699c0d3281a63034c21697c452d88a59034ae2294c452882a4f114961691c152185a3f01476028dc45198196f032da065ac0cb481967032ca0658c0cb08195f032b6065640cab81953032a20653c0ca58194703286064fc049d8093703266064bc0c9581927032460e1bc1c368486b090d20e19c1c3284863090c20e17c242d83857090a60a13c242583847050860e0fc041d80837090660e0bc241583827090460607c0c0d8181703026335bc4eb70cd6b0dad41b59c36b30cd6313ac40b1bc163582c6a058ce1b198163182c5f0f8bc0b17405b78ab6b016ce2ad8c05af80b5d156b62ad6405ab80b55156a62ad4405a780b4d0569602d1c05a282b430b4de229ac2d3388a63054be0a9740d2d81a59034ae069540d2981a510549e0a92c452481a47054860a9042d1f80a3b0146e228cc0cb78196b032ce0658c0caf8195d032b6065640cab81955032a6065440ca78194b032920651c0ca1819410327e064f8049d80937032661e4c80c978192b0324e0648c1c378486b070ce1218c1c2f8385d090b6121641c2b83855090a61214414278284b090920a11c1421828410707e020ec041b848330705e120ac1c13848230303e0606c0c0b818130aade0b5ac36b382d63018de2b1ac06338ac63018be2b16c062b82c530b6de22dac2db388b63056be22d6c2dab82b530b69e02d2c05a388b43034de069ac0d3381a63034be0696c0d2b81a530349e06938052580a47034861e9080d1f81a3d03476168e80d1b81a360346a1e5bc20b70796b0f2d41e59c18b3079630f2c40a57c14af0795b0f2b41e55c10ab02953052a41e53c54a70094b012940251c04a3079430f284064fc0c9f0193d0325e064b82c968386f090d60e19c24318285f090b60e15c14298384f010960211c24218383f090760e0dc24198182f030560609c0c118381f0703a1206c240c838170702a1204c2408dd45f058b61b15c162980b5fb86b602d5eb9a980b4fa869602d1c15a1d125f984b72095e192982a4f7c496e891c1521b523f01476028dd81198195f5e2b60655d50a98194f4c2960651c14a18193f01276024dc58998192f0c2560649c08918385f090b60e15c24298284f090960e11c14218383f01076020dc24198382f090560e09c24118381f030360605c24098003f 19 524287 7 127 11 2047 19 524287
def cc_44_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xad9db4c3e27db5cd0d593acf1ed1221f7c0e6b7a7eae8595c0a034aed628dab6fc554b2a75e74b07692081145f9ef73373d666308bae313cf2210d2375585474874690c6440e948160e00058 0x16b7c256e05ad60b59c16b182d62018de4f1ac06338cc63018be0b16c062b82c530b6de22dac45b505b67826cc22d8c15af82b5e056ba0ad5c2daa82b53056a416d3c05a580b4711686229be013706a6b0d4d42299c353308a63114c40a95c152b05a551149efc938052580a4a0148e02918452188a420547e0a8f8151e8196f2b2d60659c64b18195f052b60655c14a98194f012960251cc0a18193f0b276064dc44998192f0325a224ac3c94819270324a2248c3c908386f090d60e19c24318285f050b60a15c14298384f010960211c24218383f090760e0dc24198382f0705a120ac441504829090500e09c441303825070481208c24108381f030360605c240982d6f05ada0b5ac16b382d6505ac6171bc2e3705c6d058be0b178162d82c5a058ae0b158162982c52016de26dac9db480b67136c626d8405af82b5b016ae0ad4c05a780b4d1369642d2405a380b451368626d042d3785a6d0b4d6269a82d3385a660b4ca0a98c152f82a5b0b4b20a95c152982a510549e0a9342d2589a4a0b4920a91c152302a45054880a90c152085a3f01476028dc2d198196f132d60659c4cb18195f052b60655c14a98194f0329a2652c3ca4819470328a2650c3ca08193f01276024dc8c998192f0b2560649c2c918386f090d60e19c24318285f050b60a15c14298384f0709a1212c4c2504849090900e11c4c2303845070881210c24208383f01076020dc24198382f090560e09c24118381f030360605c240982d6f05ad60b59c16b180c6f018d60319c063180c5f018b60b168062b80c56018a632dbc4db710b6b176d442d9c5db30cb63136c402d7c05af02b5b056b402d5c05ab00b53016a402d3c05a705b4d0b4de169ac2d3385a63054be0a96c052b82a530149e16934052580a470148a0290c151f82a3d01476028e4051b80a3501466028c40cb78a96b032ce2a58c0caf8295b032ae0a54c04a78094b0128e0250c0c9f8193d152761e4e40c9b81935152661e4c40c978592b0324e1648c1c378486b070ce1218c142f8285b050ae0a14c04278084b0108e0210c1c1f8383d09076120e41c1b8383509066120c41c178482b0704e1208c1c0f8181b0302e1204c2eb785d6e05ad61759c2eb189d62058de0b1ac163382c63058be17178162e80b6f176d602d9c65b180b5f0b6b602d5c2da980b4f0569602d1c15a185a670b4cc169942d2f85a5e114ba0a93c152702a4b0548e0a90c152108a3f01476028dc45198196f172d60659c64b18195f0b2b60655c2ca98194f052960651c14a18193f01276024dc9c998192f112560649c44918386f090d60e19c24318385f090b60e15c24298284f050960a11c14218383f01076020dc24198382f090560e09c24118381f030360605c240985d6f0badc175ac36b505d670bacc1758deab102c6f058d60b19c163182c5f0b8bc0b17405b793b6b016ce32d8c05af80b5d0b6b616d6405ab80b550b6a6f0d4405a782b4b0168e0ad0c2d3785a6b764d41699c2d3305a63054be0a978152e82a4f0549c0a92c2d2482a43054840a9042d1f80a3b0146e168cc0cb79596b032ce3258c0caf8195d0b2b6165640cab819550b2a61e5440ca78294b0328e0a50c0c9f8093b0126e5c4cc0c978592b0324e1648c1c378486b070ce1218c1c2f8385d090b6121641c2b83855090a61214414278284b0508e0a10c1c1f8083b0106e120cc1c178482b0704e1208c1c0f8181b0302e1204c173f02e7d05af40b5e436bb02d710dacc0b594063680c69018ca031844dbf05b7a176ec16dc84db705b6d136d816da82db485b68256cc16d9495b205b620b6c216d8015af02b5d056b80ad6815ab05b55196a80ad4805a705b4d0b4da169a42d3285a610b4b20a944052500a490148c16904051b00a35032da1e5a40cb2879610327a1e4e40c9a85931070da121a41c3284861090b20a1441c1e848390706a120c42eb785d6e0bada271bc163586c67058c62717c4e2e82c5b058b22715c662a82c53058a202dbc05b580b69016ce02d8c05b080b5f016ba02d6c05ac80b57016aa02d4c05a880b4f0169602d1c05a185a6f0b4da169ac2d3385a65014c60297c052e85a5b0b4b20295c052a80a53014a20a93c2d2585a4705486028fc051d80a3701466065bc4cb581967132c60657c0cae8995b0f2b20655c0caa899530f2a20653c54a58194705286024fc049d8093701266064bc2c95819270b2460e1bc243583867090c60e17c1c2e8485b130b412164242c03857130ac0e1541c2a04853090a20a13c24258384705086020fc041d80837010660e0bc241583827090460e07c0c0d8181709026175bc2eb705d6d178de1b1b4163582c690d8ce1b194163182c61178be0b16c362b82c53016de02db405b580b69016ce02d9405b180b61016be02d6c05ac80b57016a602d4405a780b4b0168e02d0c053780a6d014d6029a4053380a650b4c6169842d2f85a5d014b61695c2d2a85a530549e1692c2d2382a430147e028ec051b80a33032de065b454b587969032ce0659454b187961032be2a56c0cab8a9530329e2a52c0ca3829430127e024ec049b809330325e164ac0c9385923070de0e1b4243584869070ce0e194243184861070be1216c1c2b848530509e1212c1c23828430107e020ec041b808330705e120ac1c13848230703e0606c0c0b8481319ade275b866b586d6a0dace1b59866b189d62058de331b8163582c67058c60b188162f85c5e058ba02dbc05b580b67016c602d7c05ae80b5b016b202d5c05aa80b53016a202d3c05a580b490168e02d0c05a085a6f0b4d61699c2d3180a5f014ba0296c052c80a57014aa0a94c152882a4f0549a0292c152385a4505486028fc051d80a3701466065bc54b581967152c60657c0cae8a95b0f2b20655c0caa8a9530f2a20653c0ca68294b0328e0651414a18093f01276024dc04998192f0b2560649c2c918386f090d60e19c24318385f190bc0e1741c2e0485b090b20e15c1c2a84853190a41214424280284f0509a0a12c14238384505086020fc041d80837010660e0bc241583827090460e07c0c0d8181709026e55bc16b586d6705ac6031bc063580c67018c60317c062d80c57018a616dbdc1b705b6b0b6d416d9db9b305b630b6c40ad7c15af05b5b0b6b416d5db1ab02b53056a402d3c05a705b4d0b4de169ac2d3385a63054be1696c2d2b82a530149602928052480a470148c0290c2d2080a370146c028d40cb78a96b032ce2a58c0caf8a95b032ae0a54c04a78094b0128e0250c0c9f8193d0b2761e4e40c9b819350b266164c40c978592b0324e1648c1c378486b070ce1218c142f8485b070ae0a14c04278084b0108e0210c1c1f8383d09076120e41c1b8383509066120c41c178482b0704e1208c1c0f8181b0302e1204c173f02e7d05af40b5e436bb02d710dacc0b594063680c69018ca031842db688b690b6ca22d8445ac82b510b69a02d2805a300b45134fc229e85d3b08a72134dc229b44d3608a6a114d2229a0953308a65254c822988453088a60054bc0a968152b02a520149c16934051f00a3d032da1e5a40cb2879610325a1e4a40c9287921070da121a41c3284861090b20a1441c16848290704a1208446b788d6e11ada271bc163586c67058c62717c4e2e82c5b058b22715c662a82c53058a202dbc05b580b69016ce02d8c05b080b5f016ba02d6c05ac80b57016aa02d4c05a880b4f0169602d1c05a180a6f114d6229a42d3388a63114c20297c052e80a5b014b21695c2d2a80a53014a20a93c452585a4705486028fc051d80a3701466065bc0cb68996b032ce065944cb18195f032ba2656c3cac81957032aa2654c3ca88194f152960651c14a18093f01276024dc04998192f0b2560649c44918386f090d60e19c24318385f070ba1216c242c83857070aa1214c24288284f090960e11c14218083f01076020dc04198382f090560e09c24118381f030360605c240988d6f11adc235b45e3786c6d058d60b1a4363386c65058c60b1845e2f82c5b0d8ae0b14c05b780b6d016d602da405b380b65016c602d8405af80b5b016b202d5c05a980b510169e02d2c05a380b430b4de169b4053580a69014ce02994053180a610b4be2296c452c80a57114a622944152788a4b0b48e0a90c051f80a3b0146e028cc0cb78196d152d61e5a40cb381965152c61e5840caf8195d152b60655c0caa8a9530329e2a52c0ca3829430127e024ec049b809330325e164ac0c9388923070de0e1b4243584869070ce0e194243184861070be1216c1c2b848530509e1212c1c23828430107e020ec041b808330705e120ac1c13848230703e0606c0c0b8481319ade275b866b586d6a0dace1b59866b189d62058de0b1ac163502c670d8cc0b18c162f88c5e058ba02dbc05b580b67016c602d7c05ae80b5b016b202d5c05aa80b53016a202d3c05a580b490168e02d0c05a085a6f114d61699c453182a5f054ba0296c052c80a57014aa0294c052882a4f0549622924052382a4305482028fc051d80a3701466065bc54b581967152c60657c0cae8a95b0f2b20655c0caa8a9530f2a20653c0ca68294b0328e0651414a18093f01276024dc04998192f0b2560649c44918386f090d60e19c24318385f070ba1216c242c83857070aa1214c24288284f050961212414238284305082020fc041d80837010660e0bc241583827090460e07c0c0d8181709026d15bc16b586d6705ac6031bc063580c67018c60317c062d80c57018a616dbc45b585b67116c60ad7c45ad85b57056a602d3c2da680b4b0169402d1c05a300b45114decc9b8453588a6a114cec8998453188a62054be0a978452d88a5a114aec4958152982a520149e029382d2680a3f0147c028f40cb78a96b032ce2a58c0caf8a95b032ae0a54c04a78094b0128e0250c0c9f8593b0326e224cc0c978192d112561e4a40c9381925112461e4841c378486b070ce1218c142f8485b070ae0a14c04278084b0108e0210c1c1f8483b0706e120cc1c178382d09056120a41c138382509046120841c0f8181b0302e1204c8eb782d6b0dace0b58c06378ac6b018ce2b18c062f8ac5b018ae0b14c8db78bb6b176ce46d8c15af95b5b2b6ae0ad4c55a780b4b0168e2ad0c0d3781a6e034da0699c0d3281a630f4c40697c0d2d87a5a034ae069580d2981a4f014960291c0d2181a3f03476068dc0d1981967032cc0659414af8295e0d2b61a5683cab86956052a60a5483ca78a94e012960252804a3809460f2861e5083c9f8893e0f276164e83c9b859360f2661e4c80c978192e0f25a0e1bc243583867090c60a17c242d83857050a60e13c042580847090860e0fc241d8383709066060bc0c1581827030460e07c1c0e8481b090320e05c1c0a8481309022271f82e3e85c75118e4231a8663305b760b6ea0adb835b506b66056c42ad7805ad00b56116a422d3845a681a7d0f4f4069d80d3a81a5e0f4a4068f40d1c81a3503462065f80cbe8296e0f2d43259814b10a95e012b4025583ca90194e0b294165183ca1089360f26a3e4d00c970792d0707a120e41c1a848310703a1e068240c848180f02c0e0541c0a0481103ada075a40eb281d61198da0b1a4663282c61016da2ada405b28ab61034da169a40d3281a610b4bc26948652505a46032da065a40cb2819610f2b4065580c9f07932070da121a41c32848610bcfc239f42ebf06d7d0daf80b5e42eba85d7205ae20b5c0063e85c79018ea2b1c42dbf05b7d0b6dc16da44db105b61196b416d580d3e81a79034ea069c40d3687a6a034cc069940d2707a420b2fc1e5f568be0196e032da0a5783cad0c956052a42a53804a5009460f284164f82c9d019360b264064b83c968387d090f20e1d424388381d0f03412064240c078160702a0e050240881d6f03adc0b5ac16b501d6703acc0758c0eb102c6f138dc0b1ac0e3382c63058c40b17c3e2f02c5d016de2adac05b389b63016be02d7455ad8ab59016ae02d5455a98ab510169e02d3415a580b470168a0ad0c4d378ca6b194ce2698c652f85a5d194b622964652b85a55194a622944152782a4d054960a91c652282a431547e028ec051b8aa33032de065ac3cb501967032cc0658c0caf8195d032b6065640cab81955032a6065440ca78194b032920651c0ca1819410327e064f8049d80937032661e4c80c978192b0324e0648c1c378486b070ce1218c1c2f8385d090b6121641c2b83855090a61214414278284b0508e0a10c1c1f8083b0106e120cc1c178482b0704e1208c0c0f8181b0302e0604c4eb782d6b0dace0b58c06378ac6b018ce2718c062f8ac5b018ae0b14c4db7ae36b586ce26d8c15af8cb5b196ae0ad4c55a780b4b0168e2ad0c0d3781a6d034d61e9a80d3381a66034ca0697c0d2d81a57034a60693c0d2700a4b0148e0690c3d2101a3f03476068dc0d198196f032dc065b414af8295e0f2b61e5683cabab156052a60a5483ca78a94e012960252804a3809460f2861e5083c9f8893e0f276164e83c9b859360f2661e4c80c978192e0f25a0e1bc243583867090c60a17c242d83857050a60e13c042580847090860e0fc241d8383709066060bc0c1581827030460e07c1c0e8481b0f03412064240c038170f02c0e0541c0a0481309022331f82e3e85c75118e40b1a8163305b760b6ea0adb815b502b66056c42ad7805ad00b56116a422d3845a687a7a034ec069b80d3681a65054c4069783d2901a3d03472068d40d188997e0d2f41a5d83cb901966032ca2a57804ad009560f2a4225382ca5059460f284224f83c9e8893c0f2741e4e43c9c089360f26a5e4d03499069310d260064b814968383d090720e0d424188381d090320e054240885e7e11cfa175f816be86d7c05af20b5d416b902d7105ae0031f42e3c80c75158e216df82dbe85b6e0b6d232d882db082b5a056ac069f40d3c81a75034e21e9a80d3301a5e034ba06954152901a4e0f484165f83cbe9797c0b2f4165e42cbc059760b2ea165d02cb9079710f2e0265b834b5069660f2c4065580caa8a94e01294025183ca10593e0b274164d82c990192e0525a0e1f4243c83875090e20e074240c83815090221f5bc3eb707d6d058de0b1b4163582c67058ca0718c0e2f81c5d058b60b1640e2b81c55038a60714405b789b6b016ce26d8c05af80b5d136b62ad6405ab80b55136a626d4405a782b4b0168e0ad0c4d3789a6b134ce2698c4d2f85a5d134b6229644d2b85a55134a622944152782a4b0548e0a90c551f80a3b0146e2a8cc0cb78196b0f2d4065a40cb381966032c6065840caf8195d032b60a5680cac82958032ae065580caa81953032a20653c0ca58194703286064fc0c9f0093b0126e064cc3c990192f032560649c0c918386f090d60e19c24318385f070ba1216c242c83857070aa1214c24288284f050960a11c14218383f01076020dc24198382f090560e09c24118181f030360605c0c0982d6f05ad60b59c16b180c6f158d60319c563180c5f058b60315c16298cb6f526d6a0d9c65b182b5f056b60ad5c15a98ab4f0169602d1c55a181a6f034d61e9a80d3381a66034c60697c0d2f01a5d034ae069540d2982a520349e06938052580a47034861e9080d1f81a3b0346e068cc3cb7a716e0d2d61a5a83cb3869660f2c61e5880cab81956032aa1e53c54a70094b012940251c04a3079430f2841e4fc449f0793b0b2741e4dc2c9b079330f264064bc0c970292d070de121ac1c3384863050be0a16c142b828530709e0212c0423848430707e120ec1c1b848330305e060ac0c13818230703e0e074240d848190702e0e05424098481105cfc0b9f416bd02d790daec0b5c436b302d65018fc271c8063700c6d018d8031a4063289c62018c23b180162d00c560b6da22da42db288b61276b20ad440d3f07a72034dc069b40d3601a69034ca1e9880d3087a60054b4069580d2680a4a0148c029140d1f07a32132fc1e5e85cbb07972132dc1e5b44cb60796a0f2d21e5a08cb307965252c81e5883cb087960052bc0a57414ae0295a052ac1e55464aa029520129c06534449f0593a0b26c1e4c804970092d070da121a41c3284861090b20a1441c0e848190702a120444eb782d6b0dace0b58c063780c6e018da0b17c4e2d8ec5a198ae53158162989b6f236d646d9c4db182b5f196b632d5c15a989b4f2169642d1c4da181a6f034dc069ac0d3381a630f4c40697c0d2d87a5a034ae069580d2981a4f0349a0692c3d2501a470348c069140d2181a3f0347c068ec0d1b81a330f4641e5bc3cb68796b0f2d41e59c5cb307965032c60a57c3cae8795b0f2ae1e55414a98194f0329a1e52c3ca5019470328c065140ca2019430f27e1e4ec3c9b879330125e024b804968386f090d60e19c24318285f090b60e15c14298384f090960e11c24218383f090760e0dc24198182f030560609c0c118381f090360e05c240982d6f05ad60b59c16b18cc6f238dc1b1ac66338cc631d8c40315c062b00c55196de56dacadb38cb63056be0ad6c15ab82b531969e3ad2c75a38cb43034de069b80d3581a67034c61e9880d2f81a5b054b40695c0d2b01a530349e069340d2587a4a0348e069180d2281a430347e068f80d1d81a37034661e8c83cb78796b0f2d41e59c94b307963052be0a57814ae8195b052ae1e55414a9829520329e0653414a58294a0328e065180ca281944032861e4fc3c9d879370f266024bc04970092d070de121ac1c3384863050be0a16c142b828530709e1212c1c23848430707e120ec1c1b848330305e060ac0c13818230703e1206c1c0b8481311adc1f5a83eb307d62198ba0b164662a82c51016dc26d8805ae80b59016aa02d4465a500b46234d4169982d2e85a590b4aa169440cb707962032ba0256404aa809510f294065181c2e84859070aa12144473f05e7d0bada0b5a49eb282d61018fc271c8063680c69018ca03184662d00c56236f416de42dbb05b710b6cc16d940d3f07a72034da169a80d3487a68034cc069940d3201a610f4b4069580d2680a4a0148c029140d1f05a32132fc1e5f44cbe0797a172ec1e5d4a0ba079720b2dc165b42cb60596a0f2d21e5a02cb307965442c8165882cb085960052bc1e57414ae0795a192ac1e55464aa029520129c065342c9f0593a0b26c164c804970092d070da121a41c32848610703a120641c0a848110b6da16d943d3705a6a0b4cc1e988152f0ca5a194ac0a948052700a4a0148c02908451f05a3a0b46c1e8c80c9f079320325a024a40492809210705a120a41c128482101afc475c8aeb500d66238fc171f42e3a88c72118d44f1982dbb05b75056dc1ada835b302b62016bc22d7485ae00b5a016ac02d5405aa00b521169c22d340d3f07a720f4d4069980d2e80a5a014ac029540d2707a420347a1e8e80d1c87a380346c068d40d1a01a31132fc1e5e85cbb07972052dc1e5b414b60796a192cc1e59488b202962012bc0657444a70794d11298165282ca3079450b2881e508449f0793d112781e4e83c9c879381126c1e4d5009a079320f2621e4c004970092d0707a120e41c1a848310703a120641c0a84811 19 524287 7 127 11 2047 19 524287
def cc_44_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb57d75dda6a1f3d09759bcad2f9024f2046ae7874c2ffdd9e574b946d6bbdacad958d902feb95a9a8a79b53573a336f42b767cb18deb599f3c2e6b04ebc481b78cee9137cc1b7701af80006b 0x6b782d6b05ace0b58c063780c6e018d60319c063189c62018be0316c162d00c57018ac0314c05b780b6e016d602da805b380b66056c60ad8805af80b5e056b60ad6805ab80b56016a602d4805a780b4e1369a269bc953592a67134c60a97c152d82a57054a60293c052580a4701486428fc2d1e90a3b11472428dc2d1a90a3311462065bc54b581967132c60657c14ad81957052a60253c04a58094701286064fc0c9e8a93b0f272064dc0c9a8a9330f262064bc549581927152460e1bc243583867090c60a17c142d82857050a60213c042580847010860e0fc1c1e8483b090720e0dc1c1a84833090620e0bc241583827090460e07c0c0d81817090260b5bc16b702d6d058d60b1a8163482c670d8cc0b18c163082c570d8ac0b15405b792b6b016ce26d8c05af80b5d256b778d6405ab80b55136a63ad4405a782b4b0168e0ad0c4d3792a6b254ce2698c4d2f85a5d254b622964952b85a55134a622944152782a4b844920a91c152182a417247e028ec051bb4233032de465ac0cb389963032be065748cad87959032ae065544ca9879510329e0a52c0ca3829430327e024ec049ba51330325e284ac0c9385123070de121ac1c3384863070be0e174242d84859070ae0e1542429848510509e0a12c242482847050860a1041c1f8083b0106e120cc1c178482b0704e1208c1c0f8181b0302e1204c96b782d6b0dace0b58c063780c6e018da0319c063280c63b48c40317c062dd645a018ae03158062980b67016cc02d9415af82b5e0d6b61ad6895ab86b56056a60ad4805a780b4eb469a4e9bc5d358ba67274c60a97c9d2d93a57054a60293c052580a47014862e8fc2d1e93a3b114724e8dc2d1a8ba3311462065bc54b581967152c60657c54ad81957052a60253c04a58094701286064fc0c9e8a93b0f272064dc0c9a8a9330f262064bc549581927152460e1bc243583867090c60a17c242d83857050a60213c042580847010860e0fc1c1e8483b090720e0dc1c1a84833090620e0bc241583827090460e07c0c0d8181709026035bc06b702d6b05ad40359c06b300d6301ac40b1bc4e3702c6b018ce0b18c163102c5f138bc0b17405b780b6b196d402d9c05b300b63016be02d7405ad80b59016ae02d5405a980b510169e02d2c05a480b470168602d044d378ca6b194ce2698c652f85a5d194b622964652b85a55194a622944152782a4d054960a91c652282a430147e028ec051b80a33032de2a5ac0cb389963032be0657454ad87959032ae0655454a9879510329e0653414a5819470328a0a50c049f8093b01272024dc0499949310325e2a4ac0c938a923070de121ac1c3384863070be0e174242d84859070ae0e1542429848510509e0a1341425828470708a0a10c041f8083b0106e020cc1c178482b0704e1208c1c0f8181b0302e1204c4eb782d6b0dace0b58c063380c66018ca0b17c362d8bc57058a602dbc05b700b6d056be26d6c4dad09b57196ac0ad4c05a380b460168a02d104d3789a6b134ce2698c152f8ca5b194ae0a94c5d278ba4b1748e2e90c4d1f89a3b1346e268cc0cb78996b032ce2658c0caf8a95b032ae0a54c0ca78a94b0f2920651c54a1879410327e264ec0c9b899330325e2a4ac0c938a923070de121ac1c3384863050be1216c1c2b828530709e1212c1c23848430707e120ec1c1b848330705e120ac1c13848230703e0606c0c0b8481301afa275e806bb00d75018fc031f4163709c6a198cc0b188062f09c5d136fc22dc845b50cb66016bc02d484da705b4d1369816d1445a108b4111680029f8053d05a76014e40a9b845350ca66054c402978052d00a56014a4169182d2285a441147c228f404ac909510329a2a5240ca2899410327a064d40c96879290324a1e4841c26848490708a121041c1e838350705a120a41c128482101afa275e806bb00d75018fc231e8063b00c72058dc331a82e3302c62018bc03168062b00c52016fc02df415b709b6a196cc0ad8805af09b5d0b69c22d3445a605a7e134e4329a82d3300a5e014a4169382d2685a3e0b47a168f02d1c89a320b462268c004ac909510329a165240ca2879410327a2a4e40c9a899310325a064941c26848490708a121041c1e848390706a120c41c168382513ade0b5ac36b382d63018de031b40635da46a018ce03198063280c5f018b60315c062980b6f016dc02db415af82b5e136b63ad6865abdb356056a60ad4805a780b4eb469a269be7935ca267134c60a97c652d8ca57054a60293c052580a4701486268fc2d1ed923b11473608dc2d1a89a3311462065bc54b581967132c60657c54ad81957052a60253c04a5809490128e0250d20a08193f0327a2a4ec3c9c819370326a264cc3c988192f152560649c54918386f090d60e19c24318285f090b60e15c14298084f010960211c04218383f0707a120ec241c838370706a120cc24188382f090560e09c24118381f030360605c240982d6f05ad60b59c16b18cc6f138dc331b416358bc67198ca3318c4e3100c57018ac0315405b380b66016ca0ad7c15af02b5d056b60ad5c65aa82b53056a432d3c4da682b4b056940ad1c15a302b45056880ad0c65378ba6b174ce3298c152f82a5b054ae0a94c65278ca4b1948e3290c5d1f90a3b2146e2e8cc0cb78a96b032ce2a58c0caf8295b032ae0a54c0ca78a94b0328e2a50c0c9f8a93b0f272064dc5499879310325e2a4ac0c938a923070de121ac1c3384863050be0a16c142b828530709e1212c1c23848430707e120ec1c1b848330705e120ac1c13848230703e0606c0c0b8481313ade275b84eb682c6f058da0b1ac163382c65018c60317c062e82c5b058b20315c062a80c53018a202dbc05b589b6a016d202d9c05b300b63016c202d7c05ae80b5b056b402d6415ac00b57016ac02d5405a980b510169e02d2c05a380b43134de269ac4d3389a63134be169744d2d88a59134ae169544d2988a510549e0a92c152382a430147e028ec051b80a33032de265ac0cb389963032be065744cad87959032ae065544ca9879510329e0a52c0ca3829430127e024ec049c8093701266464c40c978a92b0324e2a48c1c378486b070ce1218c1c2f8385d090b626168242c84858070ae261581c2a83854090a61214414278284b0508e0a10c041f8083b0106e020cc1c178482b0704e1208c1c0f8181b0302e1204c16b782d6b05ace0b58c063780c6bac8d40319c063300c63018be03178062e80c57018aa0314c16290cb6faa6dc1adac35b50cb670d6cc32d8c75b100b57016ac02d5405a780b4e0569a329bcb535c9267194c60a97c152d82a57054a60293c052580a4701486328fc2d1e8ea3b114723a8dc2d1a8ca3311462065bc54b581967152c60657c14ad81957052a60253c04a5809490128e0250d18a08193f0327a2a4ec3c9c819370326a2a4cc3c988192f152560649c54918386f090d60e19c24318285f050b60a15c14298084f010960211c04218383f0707a120ec241c838370706a120cc24188382f090560e09c24118381f030360605c240982d6f05ada235ac46b482d6705aca0b58c16b082c6f0b8dc0b1b4162f89c5e058b60b15c162982c52016de02db465b58cb69016ce02d9465b18eb61016be32d6c05ab89b530169e0ad2c05a382b43054de0a9b4153582a690b4ce16994153182a61054be1696c652d05a570b4ac1694c152782a4d054960a91c2d2282a430b47e028ec051b85a33032de065b464b587969032ce0659464b187961032be3256c0cab899530329e0a52c0ca3829430327e024ec049b939330325e164ac0c9385923070de0e1b4243584869070ce0e194243184861070be1216c1c2b848530509e0a12c1423828430707e020ec041b848330705e120ac1c13848230703e0606c0c0b8481313ade0b5ac36b382d63018de031b8063580c67018c627188062f80c5b198b40315c062b00c53016de02db805b580b6a016ce02d9845b188b62056be0ad7865ad8cb5a196ae32d5815a982b520169e02d382da680a6f0b4d61699c2d3182a5f0b4b61695c152980a4f0b49a0292c052380a4501486168fc2d1e80a3b01472028dc051a80a3301462065bc54b581967132c60657c54ad81957052a60253c04a58094701286064fc0c9e8a93b0f272064dc0c9a8a9330f262064bc2c95819270b2460e1bc243583867090c60a17c242d83857050a60213c042580847010860e0fc1c1e8483b090720e0dc1c1a84833090620e0bc241583827090460e07c0c0d8181709026175bc46b705d6d138de0b1ac363382c630b8be17174162d82c590b8af4d154162982c51016de4edac05b389b63016be02d742dadd2359016ae02d542da985b510169e32d2c05a382b430b4d7389a82d3485a670b4cc1698c2d3085a570b4ac16954152785a4b0b48e0a90c2d1f80a3b0146e168cc0cb79196b032ce2658c0caf8195d0b2b61e5640cab819550b2a6165440ca78c94b0328e0a50c0c9f8093b0126e844cc0c978592b0324e1648c1c378486b070ce1218c1c2f8385d090b6121641c2b83855090a61214414278484b0708e0a10c1c1f8083b0106e120cc1c178482b0704e1208c1c0f8181b0302e1204c4e3500c66016dc02da805b300b62056bc32d6865ab02b520169c02d2805a300b42134dc22988452d0ca560b47a028e4051a80a3101292465040c9e879390326a1e4c41c1e848390706a120c4173c82e7101afa275e806bb00d75018fc031f4163709c6a198cc0b188062f09c5d136fc16df42dba88b72116d432d982da680b490b68a22d042d3b05a75054dc1a9a8353302a62014bc02968052b00a521348c22916812208a3e1147a025648ca88194d0f292065143ca08192d0f252064943c908384d090920e11424208382d090520e094241085d6f11adc175b44e3782c6b0d8ce0b18c2e2f85c5d058b61715c662a82c53016de26dac05b389b63016be16d6c05ab85b530169e32d2c05a382b430b4ce169982d3285a570b4ac22956392a02a4f0d4962291c152188a3f01476028dc45198196f132d60659c4cb18195f0b2b60655c2ca98194f192960651c14a18193f01276024dc8c998192f112560649c44918386f090d60e19c24318385f090b60e15c24298284f090960e11c14218383f01076020dc24198382f090560e09c24118381f030360605c240992d6f05ad61b59c16b180c6f018d62f1a8063380c66018c60317c062d80c57018a602dbc05b705b6b0b6d402d9c05b300b63016c40ad7c15af10b5b196b442d5c65ab02b53056a402d3c05a708b4d0b4de029ac2d3388a63054be2296c2d2b82a530149e0292c052480a470148622904051f80a3d01476028e4051b80a3511466228c40cb78a96b032ce2a58c0caf8a95b032ae0a54c04a78094b012920251c04a1909410327e064f4549d879390326e064d45499879310325e164ac0c9388923070de121ac1c3384863050be1216c1c2b828530109e0212c0423808430707e0e0f4241d848390706e0e0d42419848310705e120ac1c13848230703e0606c0c0b8481325ade0b5ac36b382d63018de2f1ac0633cf463018be5b16c062b82c530b6df38db82db685b670b6ca22d8c45b102b5f116b622d682dabbb356056a616d3c05a580b47116861699c2d3305a65054be0a978352d86a5a114ae1a958152982a521149f34938052580a4a0148e02918452188a421147e228f8451e8196f172d60659d70b18195f522b60655c14a98194f012960251cf8a18193f0b276064dc44998192f0325a224ac3c94819270324a2248c3c908386f090d60e19c24318285f090b60e15c14298384f010960211c24218383f090760e0dc24198382f0705a120ac2414838270704a1208c24108381f030360605c240992d6f05ad61b59c16b180c6f018d62f1a8063380c66018c60317c062d80c57018a602dbc05b708b6b116d402d9c05b300b63016c40ad7c15af10b5b196b442d5c65ab02b53056a402d3c05a705b4d0b4de169ac053385a63054be1696c2d2b82a530149e16934052580a470148a0290c2d1f85a3d01476028e4051b80a3501466028c40cb78a96b032ce2a58c0caf8a95b032ae0a54c04a78094b012920251c04a1909410327e064f4549d879390326e064d45499879310325e164ac0c9385923070de121ac1c3384863050be1216c1c2b828530109e0212c04248084701086121041c1f8383d09076120e41c1b8383509066120c41c178482b0704e1208c1c0f8181b0302e1204c2f3f08e7d0bafc1b5f436be02d790baea175c816b882d70018fa031e4063a80c71018da271a8063300c650b6fc26df46dbe00b6e016da0ad784dad0cb56056a402d384da685a7e0b4fa169b82d3489a620b4c2329682d2b05a3d0b472028d42d188197d0b2f2065d43cb88094923282064f43c9c819350f2620e1f4243c83875090e20e0f4241c8383509062179f8473e85d7e05afa1b5f016bc82d7505ae40b5c416b800c7d018f2031d406388bc6a018cc03178062e80c55058a416df865be96b7c0b6f416de42dbc05b760b6ea16dd02db90cb71196e026db835b506b66136c402d5805aa80b4e0569a169f82d3e85a6e0b4d2329882d3082a5a054ac168f42d1c85a350b462065f42cbc819750f2e202524aca08193d0f272064d43c988387d090f20e1d424388383d090720e0d4241885d6f0badc235b42e3785c6e0d8da1b1b0163582c690b8ce17194163185c62058c20b180962f82c5b0d8ae0b14c05b780b6d0b6d616da405b380b650b6c72cd8405af8bb5b016af28d4c05a7c934b0168e0ad0c2d3785a6e0b4da1697c2d2f05a5b0b4b21694e312905a510549e1692e092505a470b48c0a90c2d1f80a3b0146e168cc0cb78196d0b2d6165a40cb3819650b2c61e5840caf8b95b032aeb054c0ca7a814b0328e0a50c0c9f8093b0126e6c4cc0c978592b0324e1648c1c378386d090d6121a41c3383865090c6121841c2f8485b070ae1214c14278484b0708e0a10c1c1f8083b0106e120cc1c178482b0704e1208c1c0f8181b0302e1204c2e2f85c5b0b8ae1714c65af82b5b196ae0ad4c4da782b4b0d68e0ad0c052f93a5b014ae4e94c052789a4b0148e2690c051f8ca3b0146e0a8cc0caf9195b032ae4654c0ca78994b0328e2650c0c9f8c93b0326e0a4cc0c978092b0124e4648c1c2f8485b070ae1214c1c278484b0708e1210c141f8483b0706e0a0cc1c178082b0104e1208c1c0f8181b0302e1204c2eb785d6e11ada171bc2e3702c6b0b8ce0b18c2e3109c5f058b61b15c162980b6f0b6d602d9c2db180b5f136b602d5c4da980b4f1969602d1c15a185a6f0b4dc229b6393605a5f0b4bc16974152788a4b114942291c652302a431147e028ec051b88a33032de165ac0cb385963032be2656c0cab899530329e3252c0ca3829430327e024ec049b919330325e224ac0c9388923070de121ac1c3384863070be1216c1c2b848530509e1212c1c23828430707e020ec041b848330705e120ac4415038271104c1208c1c0f8181b0302e1204c2eb785d6e05ad60b5a816b382d6605ac60b588163789c6e058d60b19c163182c62058be23178162e80b6f196d602d9c4db180b5f016ba32d6c65ac80b57016aa32d4c75a880b4f0169a0ad2c05a380b4505686169bc453588a6a0b4ce32998153182a5f054ba1a96c352c82a57054aa0a94c152882a4f0549622924152382a4305482168fc051d80a3711466065bc64b581967132c60657c0cae8c95b0f2b20655c0caa8c9530f2a20653c0ca68294b0328e0651414a18193f01276024dc9c998192f0b2560649c44918386f090d60e19c24318385f070ba1216c242c83857070aa1214c24288284f050960a11c14218383f01076020dc24198382f090560e09c24118381f030360605c240989d6f05ad61b59c16b180c6f018dc031ac063380c63138c40317c062d8cc5a018ae03158062980b6f016dc02dac05b500b67016cc16d8c2db102b5f056bc32d6c65ad0cb57196ac0ad4c15a900b4f0169c22d342d3788a6b0b4ce0298c152f88a5b0b4ae0a94c052780a4b014920291c052188a410147e028f4051d80a390146e028d4451988a31032de2a5ac0cb389963032be2a56c0cab829530129e0653404a5809470128a0250c0c9f8193d152761e4e40c9b81935152661e4c40c978592b0324e2248c1c378486b070ce1218c142f8485b070ae0a14c04278084b0108e0210c1c1f8383d09076120e41c1b8383509066120c41c178482b0704e1208c1c0f8181b0302e1204c4eb782d6b0dace0b58c063793c6b018ce2718c062f8cc5b018ae0b14c2db785b6d116d622da82db3c63660b6ca0ad7c45ad85b57056a616d3c05a580b4711686169bc2d3705a6d054be0a978452d88a5a114af14958152982a521149f10938052580a4a0148e02918452188a421147e228f8451e8196f232d60659c4cb18195f192b60655c14a98194f012960251cc8a18193f0b276064dc44998192f0325a224ac3c94819270324a2248c3c908386f090d60e19c24318285f090b60e15c14298384f010960211c24218383f090760e0dc24198382f0705a120ac441504829090500e09c441303825070481208c24108381f030360605c240982d6f05adc0b5b406378cc6b018ce2718c062f8cc5b018ae2714c2db788b6b116d416d9c65b306b630b6be16d7445ad88b5a0b6ae32d582daa86b530b69e02d2c05a388b43114de229b4353586a6a0d4ce1a998353286a630b4be16974352d86a5a0d4ae1a9582d2a85a540d4a62293c052580a47114860a8fc151f02a3d032de325ac0cb389963032be3256c0cab899530329e0252c04a3939430327e164ec0c9b889330325e224ac0c9388923070de121ac1c3384863070be1216c1c2b848530709e0212c0423848430707e120ec1c1b848330705e120ac441504829090500e09c441304823090420e07c0c0d8181709026175bc2eb708d6d058de171b8163582c69058ce0b18c163102c61058c00b17c662f02c5b058ae0b14c162900b6f0b6d602d9c2db180b5f176b602d5c65a980b4f0569602d1c15a185a6f0b4dc229b4452f89a5e0d4b60a95c452988a520548e0a9182d2288a3f01476028dc45198196f0b2d60659c2cb18195f172b60655c64a98194f052960651c14a18193f01276024dc9c998192f112560649c44918386f090d60e19c24318385f090b60e15c24298284f050960a11c14218383f01076020dc24198382f09056220a81c1388826090460e07c0c0d8181709026235bc46b708d6d058de0b1b4163582c67058ca0b18c162f82c5d058b60b164162b82c55058a60b14405b789b6b016ce26d8c05af80b5d136b642d6405ab80b55136a626d4405a782b4b0168e0ad0c153788a6b114d4229a42d3389a66114c622984152f82a5d054b60a968152c82a580b4ae269582d2a82a53054a20a93c152582a4705486168fc051d80a3711466065bc4cb581967132c60657c0cae8995b0f2b20655c0caa899530f2a20653c14a58194705286064fc049d8093723266064bc2c9581927112460e1bc243583867090c60e17c1c2e8485b090b20e15c1c2a84853090a20a13c142582847050860e0fc041d80837090660e0bc241583827090460e07c0c0d81817090260b5bc16b582d6705ac6031bc063580c67018c60317c062d82c5a018ae0315806298cb6f136dc42dac5db510b67176cc32d8c4db100b5f016bc0ad6c15ad00b57016ac02d4c05a900b4f0169c22d342d3788a6b0b4ce2298c152f80a5b054ae0a94c052780a4b014920291c052188a410147e028f4051d80a390146e028d4151982a31032de2a5ac0cb38a963032be0a56c0cab829530129e0252c04a3809430327e064f4549d879390326e064d45499879310325e164ac0c9388923070de121ac1c3384863050be0a16c142b828530109e0212c0423808430707e0e0f4241d848390706e0e0d42419848310705e120ac1c13848230703e0606c0c0b84813 19 524287 7 127 11 2047 19 524287
def cur_44 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_44_2 (Nat.sub p 64)) (cc_44_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_44_0 p) (Nat.blt p 32)
def f_44 : Nat → Nat × Nat := unpackForestF 0x2f3590317c0b5bb0d5ac34db08eec23702d4eac6aaadb80b4ba515693590297e82449b18e6b6e9a9380a5b92d864b5392d2c0a578e9b223668895a224e0294dfd6e7ed99fa6e7e9380a4b77589db51769a80a476d5bdb36e6cd99b356028fd8d6f629b98a66629580a330256d5b6b5a5f15b675655809534edad3b674e5b8094b195bc646219169116418dbd013418dacec6e3b188e17c18d9cd13418d8c635b18d5cb265185b8a25d1859861561a96c84601a95c6a4f1a90c6154024cc3d6f0e5b839660e558092b055bc116e0459811560248c003f 7 11
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 fullMask g_44 ep_44 95 bds_44 (dagTraceF fullMask rootStock 10 f_44) (cur_44 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_2 : treeBlockF 64 95 (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) = true := by decide +kernel
theorem nj_44_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_44_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_44_1 h1 h2)
theorem nj_44_2 : ∀ i, 0 ≤ i → i < 95 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := block_join nj_44_1 (fun _ h1 h2 => treeBlockF_at nb_44_2 h1 h2)
theorem nc_44 : ∀ i, 0 ≤ i → i < 95 → (dagCheckNodeV4 fullMask g_44 ep_44 bds_44 95 (dagTraceF fullMask rootStock 10 f_44) cur_44) i = true := nj_44_2
theorem lb_44 : LowerBin fullMask rootStock g_44 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def wg : List Gate := [⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008372896 * 2 ^ 32 + 3939033216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008372896 * 2 ^ 32 + 3939033216)) (12 - 1) := by
  rw [show canon fullMask (4008372896 * 2 ^ 32 + 3939033216) = g_44 by decide]
  exact lb_44

end PEqualNP.Outside.L_meta_86313

theorem PEqualNP.Outside.L_meta_86313 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372896 * 2 ^ 32 + 3939033216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372896 * 2 ^ 32 + 3939033216) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86313.table2_from_lowerBin (4008372896 * 2 ^ 32 + 3939033216) 12 PEqualNP.Outside.L_meta_86313.root_lb PEqualNP.Outside.L_meta_86313.wg 17 rfl PEqualNP.Outside.L_meta_86313.wfits PEqualNP.Outside.L_meta_86313.weval
