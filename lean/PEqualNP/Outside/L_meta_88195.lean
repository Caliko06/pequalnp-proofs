import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88195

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

def m_0 : Nat := 0xc000c000c000c00
def s_0 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_0 : Nat := 0x40004000c00
def ep_0 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_0 : ep_0 = edgePack 0xc000c000c000c00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a0a0a00000000
def s_1 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_1 : Nat := 0x2020a00000000
def ep_1 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a0a0a00000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_4 : Nat := 0xf0f000000000000
def s_4 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_4 : Nat := 0x107000000000000
def ep_4 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_4 : ep_4 = edgePack 0xf0f000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_7 : Nat := 0xa0a0a0a0a0a0a0a
def s_7 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_7 : Nat := 0x2020a00020a0a
def ep_7 : Nat := 0x8000000020800000a080002000800020000000000000000000000020200000200000000000000000000
theorem epk_7 : ep_7 = edgePack 0xa0a0a0a0a0a0a0a g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_8 : Nat := 0x4040c04040c0c
def ep_8 : Nat := 0x400080000000408000008080004000800000000000000000000000000000000000000000004040004040000
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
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

def m_9 : Nat := 0xcc00cc00cc00cc00
def s_9 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_9 : Nat := 0x40004000c00
def ep_9 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_9 : ep_9 = edgePack 0xcc00cc00cc00cc00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf000f000f000f00
def s_10 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_10 : Nat := 0x100070005000f00
def ep_10 : Nat := 0x40008000000060000000a000000000000000000000000000000000001000200000000000100040005000000
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x20a00000a2a
def ep_11 : Nat := 0x820000000000000000000000008000000200000020a00000a0800000200000000200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xf0f00000f0f0000
def s_12 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_12 : Nat := 0x107000005070000
def ep_12 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff00
def s_13 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_13 : Nat := 0x170000001f00
def ep_13 : Nat := 0x800000000000000000000000000000000000000060000000e0000001200000010000000140000001000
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

def m_14 : Nat := 0xff000000ff0000
def s_14 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_14 : Nat := 0x17000000370000
def ep_14 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_14 : ep_14 = edgePack 0xff000000ff0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaaaaaa00000000
def s_15 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_15 : Nat := 0x2020a00000000
def ep_15 : Nat := 0x2080000000000020008000000000002020a0000000000020200000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaaaaaa00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_16 : Nat := 0x4040c00000000
def ep_16 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_16 : ep_16 = edgePack 0xcccccccc00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f00000000
def s_17 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_17 : Nat := 0x107070f00000000
def ep_17 : Nat := 0x608000000000006000800000000000000000000000001020200000000000104040000000000
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_3
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 43 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_1
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff00000000
def s_18 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_18 : Nat := 0x17001f00000000
def ep_18 : Nat := 0x80000000000000000000000000006000e0000000000120010000000000014001000000000
theorem epk_18 : ep_18 = edgePack 0xff00ff00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff0000000000
def s_19 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_19 : Nat := 0x1100170000000000
def ep_19 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_19 : ep_19 = edgePack 0xff00ff0000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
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

def m_20 : Nat := 0xffff00000000
def s_20 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_20 : Nat := 0x171f00000000
def ep_20 : Nat := 0x8000000000000060e0000000000001210000000000000141000000000
theorem epk_20 : ep_20 = edgePack 0xffff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff000000000000
def s_21 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_21 : Nat := 0x1117000000000000
def ep_21 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_21 : ep_21 = edgePack 0xffff000000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaaaaaaaaaaaaaa
def s_22 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_22 : Nat := 0x2020a00220a2a
def ep_22 : Nat := 0x2008200000020800000a0800020008002200200002020a00000a0800020200002200200000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaaaaaaaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_7, s_7, 5, g_7), (m_15, s_15, 5, g_15)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_7
  · exact lb_15
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 6 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccccccccccc
def s_23 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_23 : Nat := 0x4040c04040c0c
def ep_23 : Nat := 0x4000800000004080000080800040008000000000004040c04040c0c00000000000000000004040004040000
theorem epk_23 : ep_23 = edgePack 0xcccccccccccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_16, s_16, 5, g_16)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_16
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f
def s_24 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_24 : Nat := 0x107070f05070f0f
def ep_24 : Nat := 0x40008000000060800000a080006000800020000000000000000000001020200000200000104040005040000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_8
  · exact lb_10
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 7 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff
def s_25 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_25 : Nat := 0x17001f0037003f
def ep_25 : Nat := 0x200020000000080000000800000000000000000006000e0004000c00120010003200300014001000040000
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_18
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00ff00ff00
def s_26 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_26 : Nat := 0x1100170015001f00
def ep_26 : Nat := 0x40008000000060000000a0000000000000000000000060004000e0011001200100010001100140015001000
theorem epk_26 : ep_26 = edgePack 0xff00ff00ff00ff00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_13
  · exact lb_19
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_26 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff
def s_27 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_27 : Nat := 0x171f00001f3f
def ep_27 : Nat := 0x820000000000000000000000008000000200000060e00000e0c00001210000010300000141000001000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_13, s_13, 5, g_13), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_20
  · exact lb_5
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3c3f03c0f031bc4310c4310b8ee0b82b3a861984201802008020074dc1701c0701b16c0ed07401 0x1f2541e124040242024d17249082451d2411c23d1b2350394d039451a04e1a03e03026164581514c0904c132541212404024091341824e1724a14246112420392d039251004e02036020260e1340b4580a14c0904c04024042400d34e0c34a08346073420613e0393d0513c0393503932030460203e0202e038169e23f9323b7a237532334a13f421373812f2a1272103f190370f02f01027038170001f 10 1023 4 15 11 2047 20 1048575
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc343d0340c4f019e670986609826098233886208461084210535314852044510441103c80f00000 0xfd16198a63e04c784a8bc491d812331348249d00929e9233a2427229cb44d968930382d0704adc0d1a22c3314c64098bc49179203634e6a694c4d1981a12e1465a27cb44b9601f0383d560780e0d41c1903815482888c4d048262412d4624aa493541228d23d4e472988d489188393d07274944d81c9aa21343408c680d8801703816 10 1023 4 15 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007847807807807047007007006c24544214014003e13e03e03e03a21cf1c01c01c016316016016000b000000000 0xbc9501d28ba4902024b6552b14cb4062c814ac8f6aa35d4d373b4af0d1bb345ea9576a54d893b524dd28fb3a3d744b7292ac649b1125be490882db80aac026ae096a0249a112603466532693d984d6924da2915b23da08e67a35748c61946864d9c92e070f41c3a9c0d81c35960d01c159095179248e0924a4d809258a458c9062a3d888d6194e864f97126071341c45 12 4095 5 31 10 1023 18 262143
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008007844984804424403c43063003003002e12e02e02c11c81c01c01631601601411400c40c0044040040040002 0x7d4587c14c039400904c924598c4588a34e6934d8b24e6c24d8b23e8a23978232762318814e8714d8614c31145841425113d441358004e7f04d7e04c080457b0422803d1b035742547924c732547724c60124550246b24c6823c66128641245e0285b0246f0346f0346b23d6823a74236732357214a711467004a6e0466b254611245602468254662542f124038285a024641546114c5d018590146123d60235 12 4095 5 31 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa148680d0094728221c4084308200a8c408784f01e0382700a2140280500718e01c0380320600c018001800 0x9834e6a34d9d24a9c2498b2466a2418b2369a2355214d451453613da01352904d1c0450d03d9f03579234772449b4583314c0904c992542f124040249702c9512c9d34e9c34d8a345673429a2468a2459823e6723d4012d961251702d940258915c851508305c7d0508f03c8f03c9113e901328e03e8d032894588204c7c040854583314c8104c03840834588204c81040 11 2047 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_5 (Nat.sub p 160)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x4f9359f06a028fe51a74a34d9b8b12891a652a4a23e970592849654964a02501476f7166349f469328f0791a0fa34193dc587b47cf68e6262c3d94e7b29af6532162c3d942818b10213204203d84e7b09af6131f22c3e14c7b084028dde5262a34677498a8d15512ab72366e46adc529b8a33704a6f068dc119512a2a24e6b4a8a8935511f342545447acc9515095321545424ca8495811eb023554248ba95174922a02a592a8b2061640a2a0265404aaa8f5551aaa02401466969352d22a5a394b46a960d9309ea61354b068024fd0d26a3a5447048869050d1ea1a354327c024dce5271ca4a3e8b07c130e5231da543b04872908e4a70092f3706856d38ada5194583229864130ada315b422f48056518ac971583e2b0780249c89269124522472448d4889b1192d2324a444d0041f8d24d1e4a83c49069208d23d1a46a340f8041b8824e104942b16054a608246124a82449041210804e0105e1c4d009a70134a098b01253024260134602684044f8089e022400208c040b804138001f 8 11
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

def m_28 : Nat := 0xffff0000ffff0000
def s_28 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_28 : Nat := 0x1117000015370000
def ep_28 : Nat := 0x420000000000000000000000006000000220000000600000404000011120000103200001114000015040000
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff0000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_21, s_21, 5, g_21), (m_6, s_6, 4, g_6), (m_4, s_4, 4, g_4)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_21
  · exact lb_6
  · exact lb_4
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_7 (Nat.sub p 224)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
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

def m_29 : Nat := 0xffffffff00000000
def s_29 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_29 : Nat := 0x1117171f00000000
def ep_29 : Nat := 0x6080000000000060008000000000006060e0000000011121210000000001114141000000000
theorem epk_29 : ep_29 = edgePack 0xffffffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17), (m_16, s_16, 5, g_16), (m_15, s_15, 5, g_15)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_16
  · exact lb_15
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 7 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def g_30 : Nat := 0x1117171f15371f3f
def ep_30 : Nat := 0x42008200000060800000a0800060008002200200006060e04040e0c11121210103210301114141015041000
theorem epk_30 : ep_30 = edgePack fullMask g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 8, g_24), (m_29, s_29, 8, g_29), (m_26, s_26, 7, g_26), (m_28, s_28, 8, g_28), (m_27, s_27, 8, g_27), (m_22, s_22, 7, g_22), (m_17, s_17, 7, g_17), (m_23, s_23, 6, g_23), (m_25, s_25, 6, g_25), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_15, s_15, 5, g_15), (m_7, s_7, 5, g_7), (m_11, s_11, 6, g_11), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1), (m_12, s_12, 5, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_29
  · exact lb_26
  · exact lb_28
  · exact lb_27
  · exact lb_22
  · exact lb_17
  · exact lb_23
  · exact lb_25
  · exact lb_8
  · exact lb_9
  · exact lb_0
  · exact lb_16
  · exact lb_18
  · exact lb_19
  · exact lb_15
  · exact lb_7
  · exact lb_11
  · exact lb_10
  · exact lb_14
  · exact lb_2
  · exact lb_3
  · exact lb_1
  · exact lb_12
theorem sub_30 : ∀ b ∈ bds_30, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9400c823e097104807dc939aa9cc02e2877002b7615b50ccf17610d304097122b7825b80aa8695400a093504026e29281e6e4c36c099248c80258971a64058f401560001 0xcc6c00fadc01f5b403e2c807c510114d202298406525008a4600d47c01a8c80349f00693203c0cc03015803c2700cd6f00fad603359c03eb1808c6f00f8d60231a80463381d46600f8c601adac035b1806b5b00d6a601ad2c035a1808a6f0114d602299c04531808a5b0194b40229640452b808a5600f4a602294404523808a4600d47e01a8f803519806a320092de00e5ac024b38039630092be00e56c024ab80395300929e00e52c024a380394300927e01a4f801c9980693200925e00e4ac024938039230160cc01e17804423007c6900f8c201f16403e2880ea6901d4c203a9640752880ca4a01948c01a8f80351900693e00d26406c1b80502b00905400f09c0335bc03eb580cd6700fac601b1ac03631806c5b00d8a6022dbc075b5808b6701d6c601ed7c065ad80cb5a0116ae032d58035a7806b4e00d68601ad080d133008a5e01d47c0125bc01cb58049670072c601257c01cad8049570072a601253c034a700394300d2840124fc01c9d80493700726602019803c2f007c5000fae006119002d38008a4401f2f802a5c0044a2007e7c019af80229f002d3000897c00fae001698007524008a4401129801f9f005630008a7c01d4e00225f0078aa007c6900f8c203a9680712b00ca4e01149a0229140652100f96e01d2da03a594074b100595e00b2a4022518044a280693e00d2640324b40341f00683200903a01205402e37008c6900b8c402318402e30005c5e0118b201714804628805c5000f6d201ed84045a700eb4d00d49201a904088ad00895601129c0225340449f00c93200909a0121140341700682200b8c00171400563480ac6100b4dc01697802d29005a5101d4940449180351f006a3200b2ac0325380749700683e00d0640120b40241280ab4001d2c0016500045b480cb610156b202ad4402da680f34500d49201690402cb700595e00b2a4016538044a480594200b2820165000709d00893600d25c01a4880242680484500d05c01a0880240e80481500f8d201f18407db7008b6d0116ca022d88045ad00c3560112b2022544064a500894901128c0225040449b00692e00d24401a0b803411007b4900f68203a564074a880c93a01926c01a4b80349100682e00d04401f1a403e3080ea5901d4a203292806523006a3e00d46403e5b8050ab00915401129c03a4b80341f00683201f8de05d1ac0563481646701f8c602b18402e2f81545b0288ae01714c035b5806b6300d6b6016d4c035a5806b4300b4de0169b80453380ea6300b4c401697c02d2f00ea5b01d4b202295c02d29805a5201d4a202293c0752581324a01148e04891807521806a3f00d47c01a8cc0351900896f01f2dc02259c07cb100595f0202b402255c068ab00894f01629c02251c040a100693f0090de00e1ac024338038630090be00e16c0242b80385300909e00e12c0242380384300907e01a0f801c1980683200905e0120b401c1580482700904a00e08c01c0d8048170158d801f5b803eb6807c5900f8a203a9a40753080aa4a01548c01a8f80351900a96a00c2cc02a568020ab00794e00f28401a0f803419007b500118dc01f1a404631007c6100f8c0022db8055b6808b650116c402ad68021ab0089590112a202a528044a480894601128202a4e80449b00692e00d24401a0b80341100ad6f00fad602b59c03eb180ac6f00f8d602b1a80563380546600f8c601adac035b1806b5b00d6a601ad2c035a1808a6f01d4d602299c07531807a5f0154b602a9680752c808a570154ac01e94c05528807a4f01549602a9280452380aa4600d47e01a8f803519806a320112de02a5a8044b380316600f2be01e578044ab80795200f29e02a528044a380a94600d27e0121bc01c358048670070c601217c01c2d8048570070a601213c01c258048470070860120fc0341f00383300d0640120bc01c1580482700704600e06c0240b86756f0c8ad613959c25ab1806c6b00d8c601b16c03629808b6f00b6dc03adac221b5008b6707a6cc03ad8c02db1008b5f0746bc03ad6c191ad008b570546ac03ad4c141a9006b4f00d69c01ad0c035a1008a6f0484d402299c0f933008a5f0384bc02295c0c929006a4f0092de00e5ac024b38039630092be00e56c024ab80395300929e01a53801ca180694200927e0124f401c9d80393900926e0124d401c9980393100725601249c0383300205e8508bf07116dea22bbc64537546b6e84d4dc29a5b693436aa4bed0496d7612bae525357649e99092d1f123a1f24340447e6f88cc024af80395b0092ae00e54c024a780394b00928e00e50c0249f9a413e0072665944c80249780392b00924e00e48ca102f9020571de09e20011c0341f86902f00204e00e07c0240b80003f 17 131071 7 127 11 2047 23 8388607
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x940886f581d478a56b366b006908690066c966c066c06156527c4c584c404c0149c949c049c047c8393b349227b427802645225016ee1546150113860f12003c 0xfcf83b9e0473a07e70808d81f180453e3f07c11ade235b876b688c6f868da231ac3e3488c67118ca2318c3e3085c5f828b6f915c2e2986b6b0d6d21ad8c35b086b5b0b6a61ad2c35a188a6f114dc229b42d2f88a4f1148e1a8fc24b78496d072d60e5a424b384965072c60e58424af8395b092ae0e54c24a78394b0928e0e50c249f8693e072661a4c81c9584927110dc1f5b83eb685c6d0f8d2171943e3087c590f8a21ada435b088a6d114ca22974452a8496d072d2125941cb08693e0d2641f17c3e2d87c570f8a632d7c65ad8cb57196a61a96c352986a4b0d4861a8ec35198895f112ae1e51c449b8692f090be0e16c242b838530909e0e12c2423838430907e0e0ec241b838330905e1a0b81c1186822070361205c3eb787d6b0face1f58c3e3785c6e0f8d61f1a83e33bc4660f8c6171883e2f87c5e0f8ba1adac35b186b5b0d6a61ad2c35a486b430d682229bc453387a570f48e1e918452286a3f092de0e5ac24b383963092be0e56c24ab839530929e125341ca5839490928e125141ca1839410927e1a4f81c9986932072561249c3c233b044116c8169f1a93a05a6c1d4d0229902d303906415ac022df02d3e0ea78114e8169c02d36342646e0f83b5b876b688c6d0b8d2231942e30b545d688aa1ada435b086b590d6a2229b445328496d072d2125941cb08495d092aa1a4f834993856f15ad6d959c56b186c6b0d8c61b16c362988b6f1d6d422d9d01b308b5f196bc22d7445ab88b55196a41ad3c753785a6e1d4d63a9a87533b32661d4c616988452b88a56114aa1a93c352706a430d484328f424b78396b092ce0e58c24af8395b092ae0e54c24a78694e072861a5081c9d849370925e124b41c95839290924e124941c9183921260cc2a17874133056d5aaca23198463285c5e1d8b43b1582e2906b690d6c21ad2435a088a6d114ca22934452283969072c2125341ca484945072821a4f8349905c6060af0175c02eb60ed6811ac81758045320ca405e0c8175f076bc08d740bae0b55a02eb008a7c580f8235bc2eb708d6b62ad42359c46b308d630bac4b91bc5635ab467158c62317c462f0ec5d0d6d61ad8c35ad86b590d6a61ad4435a586b43114de949a8453388a66114be22978452e88a4f1149c32908351f8496f072d61259c1cb18495f092ba0e56c1cac84957092aa0e54c1ca88494f072961251c1ca18493f0d27c0e4cc34990392b0924e48198442f0a84e0fadc1f5b42e3687c690b8ca1f1843e2c87c510d6d21ad84453688a65092da0e5a424b2839610d27c1a4c83eb787d6b0face1f58c363586c630d8b61b14c45b788b670f6be1ed743dab88b550d69e1e9bc2d3707a6b0f4d41e99d493307a630b4c41e97c3d2f07a5d0d49e1a938352186a42092de0e5ac24b383963092be0e56c24ab839530929e1a5381ca18694207276124dc24978492d072560e4a4249384925072460e48445be0eb70114f832971383e05d6e0bac423178562e86b590d6a222998452f07a4e092ba12554349f06932220cc22178542705d6f15ad69959c2eb186c6b0b8c61b16c362985b6f0b6dc22d9c2db185b62116be3ad6c75ad08b574a6ac2ad4c35a786b4e0d6861ad0845330ca5e1d47c125bc1cb584967072c61257c1cad84957072a61253c34a7039430d284124fc249e8393b0926e124d41c9990066150bc1f5c03e3c05a601d4902291054260cb500fcf833180453e0ea70440f83c1503e3487c61114dc3a9b42d2f05a521148c22914351f06a320d27c1a4c8249684925110dc3815854270e826118de231ac463488c67118c6331842e2fa345b428ae1714c35b586b630d6b616d4c35a586b430b4de169b82d2f85a5e114b6229642d2985a52114a22293c4525a024a1148e22918452186a3f0d47c1a8cc35190496f072d61259c1cb18495f072b61255c1ca98494f072961251c1ca18493f0d27c0e4cc34990492f0925a0e4ac24938492507246221b8682b0304e 16 65535 6 63 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0819f039f009f009d839b849b019b009b009904990099009802980098008e9373376699599a39c03686368032093200320029120f3403180300000600000000 0x2d9325e278114e95c1f2e1b05b26c072c03ade2d1ba08a7cac0f836592c13c52274ae2f9585c29930038600fadb509aa91334925a7e4acdc929612306a3e0d465445aa80b32715a442ac3253864a10683e0d0640e0a41c108ae7e15cfa175f82ebe85d6e15ad21758856b086c790d8e38cdf845be88b7cc46f43ade475bc60376116ea22dd2f9b90eb711d6e016dba41b53e3660b6c41ed79b1ad2b3560f6a41ad3835a15d27e114fa229f0453ad92724c4d484998652f0ca52092fa0e5e424ba839710d29c1a508249e839390926a0e4c6a83f4f07c280cc2a1782db705b6a0b6cc16d883daf0ab5a156ac1ed485da709b4a1368c2ed082d3505a660f4bc1e9485ca70b9420927a0e4e4249a839310b0cc1e1784c2307c5e0b4dc169a82d3305a620f4bc2a968552b07a520b49c169182d2106a3e0d464165a82cb30795e0f2a43253854a10683e0d064120b41c148482507042179f42f3d05e7615cea175f82ebe8ad6e0bada1b1e42e3885c5a0d8b3351602e2b05c510b6fc16de82dbb05b720f6dc2ada855b307b620b6bc16d742dae05b5a1d6b23ad602dab08b55116a816d482da885b500d69c1ad082d3d05a760f4dc1e9882d2e85a5a0b4ac22954452a0495d0b2b40e5641cac05956092aa125501ca88694e0d284124f41c9c8493507262161d83c3705856980a81e9b2393207a5c1d4b0229503d2805d60116f81e9f0753c08a740f4e01e972312a4907c0badc235a846b305d628e8d519198762f0ec5d0d6b21ad44452e88a55092ba0e56424aa839510d27c1a4c82eb7ca56b90ace1758c363585c630d8b61b14c2db788b6d116ce22d9445af88b570d69e2299c453308a651d4be1e978752d8ea5a1d4af14958752987a520d49e1a938352186a42092de0e5ac24b383963092be0e56c24ab839530929e1a5381ca18694207276124dc24978492d072560e4a4249384925072460e4842eb70ed6a1dacc1758a123540466118ac2315435ac86b510d6921ad04452e88a551149a2291424ae83959092aa0e5441ca4839410d27c1a4ca12be07d701d8f81f1e0463a07c70 16 65535 7 127 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x87c187c087037ee17e03746771ca6866650d650063c5596a558f4aac3feb3fc03ec43d853a8c38882ee7271f229214f714c01346053904c10346028300490001 0x1b4e82b5f3aa3e0da6c15cfc2b9f42ebf05d7d0badc2b5a42eb10ad610d8f21b1c7f1bf0db7cf46cc2ad7be93f0da7cf84ec369d02d37742660f4bc2a95835270497d072f2125d41cb88694e0d2840e4a424928a8560d09c1f9f056300da7c1b8de231ac563488c67158c62b1842e2f8ac5bf48ae1714c35b586b630d6b616d4c35a586b431b4dc169786d2306a3e092de0e5ac24b383963092be0e56c24ab839530929e0e52c24a3839430927e1a4f81c99869320924bb0118341f07d6e0fada1f1643e288aa460d47c1a4f834990a8460d07c2b5bc3eb58ad670fac62b1bc3e358ac6a158cfe11983e3186b6b0d6c61ad6c35a986b4b0d6862a958552306a3e092de0e5ac24b383963092be0e56c24ab839530929e0e52c24a3839430927e1a4f81c9986932150ac2a118341f05d6e158d5d51986e2b0ac550d6b21ad4424ae83959092aa0e544349f069320fcf9d51b03e3005c501b4f8371bfb2368ac6b0f8d23719c6e328ac630f8c21717c562df44570b8a61adac35b486b630d6c21ad6c2da986b4b0d686125bc24b68396b072d21259c24b283963072c21257c1cad84957072a61253c1ca58494707286124fc349f039330d265ac118341f07d6e0fada171b43e2c87c510d6d21ad8424b683969092ca0e584349f069320f08c1a0f83eb787d6b0face1f58c3e3785c6e0f8d61f1a83e33f24660f8c61718835b586b630d6b61ad4c35a586b490d6861ad0424b78396b092ce0e58c24af8395b092ae0e54c24a78494d072960e52424a384945072860e504249f8693e072661a4c83c2b07846760881a0f856b785d6e15ad62b5a856b38dd6615ac61758856378ac6b158ce2b18c35b586b630d6b61ad6435a986b510d6961ad0c6d330aa5e1549c125bc1cb584967072c61257c24ae8395b072b21255c24aa83953072a21253c1ca58494707286124fc349f039330d265bd1906d320d964192b8335807e3e0da7c1b2f83257066348cc611b6dc1eda455b107b61156c01a92435208d96e0d05c1a08866348cc610f6d21ed84352486a410d05c1a08b72b78cd6bdaace3358c56378ac6b158ce2b18c35b586b630d6b61ad6435a986b510d6961ad0f61330ca5e1549dac59864af3b15c0f29c121bc1c3584867070c61217c1c2d84857070a61213c1c258484707086120fc341f038330d065fd5bc56b5fb56715ac61b1ac363186c5b0d8a7e4d9bb9af05a6ee64cdc497b812b06a4e092de0e5ac24b383963092be0e56c24ab839530929e1a5381ca1869420725212497502b0684e0b4dc169882d2f05a5272494bc918351f06a320b2d4165987caf0f9521929c32508341f068320905a120942f3f05e7d0baf42b5e42ebb05d710bacd95594363485c610b6fc16de82dbb05b720b6dc16db42db605b6a1d6d23ada02db308b65116c816d882db085b600f6bce0d6971ab07b520d69c1ad082d3d05a760b4da169a82d3308a65114c83297865290496d072d2125941cb08694e0d284124f41c9c8493507262161d82c3368064150bc22df075bc08b741d6e0229f3303e05e7e15cfa2b9d42f396557615aea175b82eb686c790d8e21b164362885b7e946f504dd82db907b6e156d42ad983db107b5e116ba1ed7055ad0eb591d6b02ad5845aa88b540f6a42ad443da806b4e0d6842a9e9193b07a6e0f4c41e978452e88a5c114aa1e94824ae83959092aa0e54434a7069420927a0e4e4249a839312a0ec1e1b83c2f0a85c1dcf978df075b808a74684c918952c03e08a6cb84c14c1b0773e2d57c808f984dc045365a260092f80e5c2903608a7c 16 65535 6 63 11 2047 19 524287
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf05dc06db81da03d112c21ec083ae25ab85a905a900a508a500a206a1819f059e819e809b86919491808d888d80888a88018506830458d5528c30c410c00021 0x8d780cd7007c7008a549b0240dd7c0cd7808d740cd700dc7c8607408a6c08c680cc6007b6005d6e0cd6a9c56605d6206b5906b519b2660ca5e0ca5c07a4e0e96a861660485d0385904855038510683e0683205e7e0ce7aa067605e729f57e0ad7206c6906c619e3760cb6e0cb6c07b5e05a7e9d2760ca6608a640aa5606a4e0496d0396904965039610694e069420392904925850760786e0785e9a02408d7c08d7408a7c05e7e0ae7a0de7605e7205d7e0cd7a9857605d7206b6906b6106b5906b510aa7a0da7607a6e07a6d0ca5e08a5d08a5c0aa5207a4e07a420496d0396904965039610495d0395904955039510693e06932840760a86e0a86c0785e0784e07e7c0cd7c05c7c05c600fb7c07e7c05c7c05c6005c5007b6005d700fc7c0ac700d9640c95c901540c94c941440ed7c8e47c0cc7005c609237c0cb7005c6005d7005d60112540c95c9015405c6c8e47c0cc7005c608d37c0cb700894407c6907c610fb6e08b6d08b6508b6205b5e05b5206a3906a310c94a0894608936089350692e069220483d048350682e068220ad700cd600597c861740596c8a164089540d9440ad7805d708856805d6007c780ac700cc680eb5c0894c0c94005c6005d7007c700ca5c0f97c86174089540ad780ad7005c700894c05c6f05c6e0cc6b07c69964670cc6305c620cc6105c6005c5f05c5e0cc5b0cc599645705c5305c520cc510fb6f0fb6e0cb6b07b69963670cb630fb6207b6105b5f0cb5b9535705b5306a6b06a6306a5b05a5306a4b06a4906a4306a4106a3b06a330f96f9316b911670f9630595f8f15b8c157059530c94f8b14d8914b87147121450c9430c93f8513b841370c9330692f069230486f0386b04867038630485f0385b04857038530484f0484d0384b0484704845038430483f0383b04837038330482f0682e03823068220481f0381b048170381307d6e07d6d0cc590cc5107b5907b5106a4906a410a94d0a9450682e068220cd6f0cd6b0cd670cd6307c6f07c6b07c6707c6307b6f07b6b07b6a07b678236607b6306a6b06a6306a5b06a5906a5306a5106a4b06a4306a3b06a330a96f0a96b0a9670a9630a95f0a95d0a95b0a9570a9550a9530794f0794b07947079430793f0793b07937079330692f069230486f0386b04867038630485f0385b04857038530484f0384b04847038430483f0383b04837038330482f0682e03823068220481f0381b0481703813ec56f05d6e0cd6beb56ae9567d85660cd6305d62d446f0cc6bd14670cc6306b6b06b6306b5b06b5906b5306b5106b4b06b43ca26fc526bb6267b22630ca5fb025da825ba12572a2550ca530ca4f9924b972470ca4306a3f06a330496f0396b04967039630495f0495d0395b03959049570495503953039510494f0394b04947039430493f0693e03933069320492f0392b0492703923830668105e8104e6a02e05e7e05e7d05d7a0ad7905d7605d7105d660ad6506c6905c6105b7605b660db640ab5e05a7e05a7605a6e05a6c05a660da6407a5e0aa5606a4e0496d0396904965039610694e0694203929049250a8560684e 16 65535 7 127 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7876f02de05bc0b09d6102c00d35389770f0dfa93a9366bab95101c9fc13c8c7318da31b403680652090e904720803a1c7400cc7178805a80220001 0x8d64bf0640a84cbd46abc46608c5606b4906b4108a4d08a4503949039410693e069328d066bb0560a84e07d6c08c6a07c6907c6808c6607c61b945ab84560db6a07b690db6607b6106a4906a410894d0894503849038410682e068220dd7ec457dc257c08d7a0cd7908d7808d760dd7508d740dd720cd710cd7005d6ec156ac056605d620dc7ebe47dba47c07c790dc750dc7207c710cc7006b7906b7106b5906b5105a7e05a7d05a6e05a6208a5dac25a0da5608a5508a549e24a0da4606a3e06a320497d0397904975039710495d0395904955039510693e069320492d049250d87eb707c8c0660a85e0a84e6c02c0ec6c0a86c0a85c05d6e05d6a05d6605d620ec5e0ac5d06b5906b5105a660495d0395904955039510693e06932058660a85e0a84e05d6e05d6a05d6605d6206b5906b5105a660795e0a95d0794e0e949079420a9410485d0385904855038510683e0683205e7e05e7a05e7605e7206c6906c6105b7605a7e0ca6e0ca6cb5266b426407a5e0aa5606a4e0496d0396904965039610694e0694203929039280492504924058760a86e0a85eb302408d6e08d6d0cc6d0cc6506b6906b6108a6d08a6508a5d08a550ca4a08a4606a3e06a320496d0396904965039610693e069320cd6f0ad6b0cd670ad6308c6f05c6e08c6b08c6a08c67b146608c6305c6206b6b06b6306b5b06b5306b4b06b4906b4306b4108a6f08a670ca5a08a5708a5608a4708a4608a4506a3f06a3e06a320496f0396b04967039630495f0395b04957039530494f0494d0394b03949049470494503943039410493f0693e03933069320392b049278b0660a85e088463b0440da540db6405a7cab27405a6c0da64af0240db7c0da7c08a7405a6caa2649c0240cd780cd700ac7008a540da449b0240dd7c0cd7808d7405d70ab56caa564860748a064ae67e0ce7aad6760ce7206c6906c61ac3760cb6e0cb6c0ab5e05a7ea92760ca6608a640aa560da5406a4e0496d0396904965039610694e069420392904925890760a86e0a85e9a024a667ca467405c6c0ac640cc60880740a84ca657805d7005d6c0ad6808d6408a642f06405d7c08d740ad70a456805d6008a7c2c07c0ec6c0ca5c0a86c0a85c05e7ea767a0de7605e72a557e0cd7aa35760cd720dc6e0cc6d0ec6c06b6906b6106b5906b51a227a0da760ca6e0ca6d0ca5e08a5d08a5c0ca520ca500ca4e0ca420496d0396904965039610495d0395904955039510693e06932870760a86e0a86c0a85e0a85c0a84e08b7c08a7c08a749c0240da64 15 32767 6 63 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb817702e81dc82b901663259d4b008f9b142dd1639c16d98b1a95c1ab804ea29d0136121952cda560ca6194031fa2207c3a1874006a0061c0030000 0xde360dd26c03960dc37408a7c0cc6e0cc6d0fb6e0fb6d06a6906a61da16d5216503869038610682e068220cd6f0cd6e0cd6d0fc6f0fc6e0fc6d05c5f0cc5b05c5306b6b06b6906b6306b6106b5b05b5306b4b06b43e826f08a6de326bdf26708a65db26305a5fc825bc025705a530ca4fa024b982470ca4306a3f06a330496f0496d0396b03969049670496503963039610495f0395b04957039530494f0394b04947039430493f0693e03933069320492f0392b0492703923d906e0cd6e05d6d06b6906b6108a6d08a650496d0396904965039610693e06932d706e0cc6905c6205c6106a4906a410c94d2f1450484d048450682e0682205e7e05e7d05d7a0cd790cd7805d7605d7205d7105d7005d660cd65d656405c7a07c7905c7605c7105c660cc6506b6905b6106b5906b5105a6d0da650ca5d2e2559f2490ca410496d0396904965039610495d0395904955039510693e069320587605866d50640785e0784e0a82e0cc5807d6d0cc5a0cc590cc5106a4906a410c94d2c14503849038410682e0682207e7e07e7d05d7e05d7d05d7c05d6e0cd6a0cd690cd6805d620cd6105d6005c7e05c7d05c6e07c6905c6207c6106b7906b7106b5906b510da7d0da750ca5d2b2550497d0397904975039710495d0395904955039510693e06932d307ed207c950660785e0784e0a82e05d7c0dc7ccd07c05d6d05d650dc6e0dc6d06b6906b6108a6d08a6505a5a05a560496d0396904965039610693e06932cf06e05d7ccd07c05c6e05c6205c5e07c5905c5205c5105c500db5e07b590db5207b5106a4906a410596a059660894d089450484d048450682e0682205d7e05d7a05d7605d7205d6e05d6d05d6c05d6a0cd690cd6805d66d0565ce56405d6205d6105d6005c6d07c69cc46505c6106b6905b6106b5906b5105a7a05a7605a660da6508a5d08a550496d0396904965039610495d0395904955039510693e069320587605866cb0640a85e0a84e08b5408a5c08a5408b7c08a7c08a740ec6c0a86c0a85c05d6e08d6a08d6605d620ec5e0ac5d06b5906b510495d0395904955039510693e06932900660a85e0a84e05e7ec967ac867605e7206c6906c6105b7ea2366253640ab5606b4e0da760ca6e0ca6cc7266c626407a5e0aa5606a4e0496d0396904965039610694e069420493503929049258f0760a86e0a85e08d640dc64bf06405d6e05d620dc560dc5506b5906b5105a5d05a550495d0395904955039510693e069328e066c3056bd57c0cd7008c7808c7405a6008a44b907c08e7c08e74bc46c0cc6008a7cb806c 15 32767 6 63 11 2047 20 1048575
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa153cec3e397b08a883c141415cd7add9263d63003d6c28b6005983258e8f37259c02cc0152288052223c100202ea4140609020480024001102060503000120c09000009 0x2f3f0179f40faf205d7103eb28171e80f8f207c7802e3b0171c80b8e205c7002e3301f195fa8c806b6902db081ad240d68205a6d0553281e934154920aa4503d208125b4072d20496501cb0812534072920494501ca081a4f80d2640785603c2301a0f81504c05c6d02e2881ada40d6c208a6d045328125b4072d20496501cb081a4f80d264078460341f02a0980bade07d6702eb181f19dfa8cc07c6503e2f81f1780f8ba06b6b02db181ad6c0d6a606b4b035a481ad0c0d68205a6f0553582a99c0b4c607a5f03d2d81e95c0f4a607a4f03d2681e92c0f48e08a4503d2181a8fc0d4660496f01cb581259c072c60495f01cad81255c072a60494f024a680e52c0729204947024a280e50c072820493f0349f00e4cc0d2640492f01c9581249c072460785603c2301a0f81504c07e7e03f3e8175f40fad207d6102e3f0171f40b8f805c6e03e3501f1a40f8d005c6203e3081f1800d6f206b71035a481ad04154fa0aa7503d2682a9241548a07a41024be80e5e4092ea03971024a680e5240928a039410349f01a4c80f0ac078464102201a0f81504c0aa780453a02b5f1e68f808a6c055300180900fade07d6e03eb68171bc0b8da05c5f03e2d81f1640b8a607c51035b581ada40d6c606b61035ad816d4c0d69606b437d1378229b4154d6f92670453282a98c0b4be0aa5b7912b81694c0f49e0aa4b0552381e90c0d47e06a33024b78125b4072d603969024b3812594072c603961024af80e56c092ae03953024a780e52c0928e039430249f81a4f807266069320249780e4ac0924e039234102301a0f80a04c05d6d02eb28171b40d6d206b61045368229940b4b405a56024b680e5a4092ca039610349f01a4c81508c0683e044130175b40fad20ad6502eb08171f80b8f405c7602e390171b80b8da05c6c02e3501f1a40f8d005c6605632bdd1900b8c405c6102e3001ada40b6c206b49035a08169e80b4ec05a66055328229341148a0496d01cb4812594072c20494d01ca4812514072820693e0349902a1581508c0683e0441302b1a9e68cc0dc560562a81ad240d68208a4d0452280e524072820693e0349902a1180d07c0882602eb7017588118aa06b59035a88169740b4aa06a3e03519012574072b20495501ca881a4f80d2640492d0249282a1180d07c0882603f3e0239d1e68d807c600453e0100901bafc0ad7d7aabe01f5e415aea0ad7203eb881f5c01b8fc0ac7d7a23e0231e80f8f207c780463b02b1d4118e80ac7203e3881f1c00b8dc0ac6a792330171880d6f206b71035a481ad040b4fc05a7d02d37016988154b40aa560452682a9281548c08a450452201a8f80d4640497d01cbc8125d4072e20494d01ca4812514072820693e034990124b40924a0a8560542301a0f81104c03024046b78175b811ad60ad6a046b382359811ac605d620563781f1ac158ce07c63035b581ad8c0d6b606b59035a981ad440d69606b430453782a9a8114ce08a6603d2f81e9780f4ba07a4f03d2701e9080d47e06a3e035190125bc072d60496701cb181257c092ba0395b01cac81255c092aa0395301ca881253c072960494701ca18124fc0d27c03933034990124b4072560492702492c015bc0fad6ff56703eb1bf91bc0b8dc07c6b7e2353ed19df08cc07c6302e3101adac0d6c606b5b035a981ad2c0d69206b43035a0bd89bc154d6f12670553181e97c154b60aa5703d2981e93c7449a0aa4b05523bc09140f48606a3f035198125bc072d60496701cb181257c072b60495701ca981253c0929a0394b01ca481251c0928a0394301ca08124fc0d27c03933034990124bc072560492701c91a041590208c0683e010130331640b8a405c5102e2801a4f80d264ee06e02c2b032138de05c05e7e02f3e8175e819af20cd7802ebb0175c80bae205d7002eb3033595acac805c6606632bb51900d6d205b61035ac81ad440b4da0da650652eab89654a4aa0ca51024b680e5a4092ca03961024ae80e564092aa039510349f01a4c80b0ec058666a8320321781909c6e02e02eb78335b419ace0cd6502eb183319dac8cc0cc6502e2f8171780d6d606b6902db181ad840d6b606b53035a581ad240d68606b4102d37b249ad824ce05a630652f83296c194ae0ca5306527822934194960ca470452283290c0d47e06a33024b780e5ac092ce03963024af80e56c092ae03953024a78125340729603949024a381251407286039410249f81a4f807266069320249780e4ac0924e03923066be033160198a00fb7c0673f0339f40bafc05d7d02ebe0175b819ad40cd69066b401758819ac20cd6007e3f0331f41f8f806b79035b881ad640d6a20da7d06d3a8329755a4b2a3255065288125f4072f20497501cb8812574072b20495501ca881a4f80d264ea07e6903e258198190bc0c84e3681739c9e0114e8da07c6e932394091ca4d8e737c0453a2a8991cc4a8e402404536378980a60d8a457c7123e384dc0114d8dc260024be00e5c1c00f85206c 17 131071 7 127 11 2047 21 2097151
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd99ec033be04bd02bb83bb80b213b200b181b101b081a419951e93839380928290848f037632750275006d8f6d806c036c00660c5f8d4e232d42251012260024 0xcc6d03e348331940f8c205b6e02db681eda4196ca05b6203db0816d800b6bc0cb5902da9032d440d4d206a610351c81a8c4112da089650449a8121b4070d20486501c308120f40906a0682e034110335f40faf20cd7503eb883f1f8198fa0fc7c0663d01f1e40f8f1234760663ac851d0198e407c7103e380171b8198d51f46602e3101ade40d6e206b49035a08229f4114ea0ca5a0652b0329181b48a06a3e035190125f4072f20497501cb8812534072920494501ca081a4f80d2640587e02c370321581908d1e0440341f0220981604804816045b20229b0114c91502407d364500901daf91707c02c3603b5b81dada08c6d03e348231940f8c206b69035b08125b4072d20496501cb081a4f80d2651906e02c2f2181180d07c048168b83e0229500b2811546d03e34a711940f8c206b69035b0c509581949c0596e02cb68165781d2b205952074a88225180d27c069320243680e1a4090ca038610341f01a0c80903a048158e2be81f5e540aea07d710363c81b1c6366cc0cb5e07d3f03e9f2344ed1827402d374589981b4ac06a4e024be80e5e4092ea03971034a701a508072520492502c3f0161b90a0ac0684e89812012058118e80dc64880220231d22008808d6c046b20229901948008d7c056b80441501bafc08d7d046be4455e815af20ad7806ebb0235d411ae80fd72056b882b5c00badd0f56a06eb301758a1c8fa07c794c23a81f1c40d6f206b71035ac81ad44114fa08a7586935036998194bc0ca5d06527032908092fa03979024ba80e5c4092ba03959024aa80e5440d27c0693202c3f0161b8110ac120544202301a0f81104c04816066be4201f019adc0cd6d0663681f1a4198ca07c61035b481ad84092da03969024b280e5840d27c06932850374201f00b0b80a02403e2c81f1441948c06a3e0349f01a4ca0c0dc0585e0642301a0f8120480481603e3481f1840b2dc0595e064ac816548192a20693e0349901a0f80d0640481d0240a8335f40faf20cd7503eb881b1e40d8e20cb56035a703e9f81f4f90b2768493a0169b80b4d907266829320329780d49c0497d01cbc8125d4072e20694e034a100e4a40725004925024920161f80b0dc0c856034270200d2080480481607e37d051b67c8d6fc4699e233b611941f8c73b46102e2fce516e6c8ae05c53035b581ada40d6c606b61035ad816d4c0d69606b4307d37ccc9b6604d72b2671e93283e98c0b4bf2825b9212b81694e3a49f1224b86123c0c90c0d47e06a33024b78125b4072d603969024b3812594072c603961024af80e56c092ae03953024a780e52c0928e039430249f81a4f807266069320249780e4ac0924e0392302c370161790608c0683e038130120580bada07c5902e2881ada40d6c208a6d045328125b4072d20496501cb081a4f80d264078460341f02a0980bcfc05e7d02ebd01f5e40baec05d7102eb301f5940b8f405c7602e390171980f8cb01464035b4816d840d69206b4102d3682a994154b207a5103d2682a914092da03969024b280e5840929a03949024a280e5040d27c0693203c2b01e1180d07c0a82603f3f01f9f40bafc05d7d02eb701f5a40bac407d6107e3f01f1f41f8f805c6e03e350171880d6f206b71035a481ad04154fa0aa7503d2682a914092fa03979024ba80e5c40929a03949024a280e5040d27c0693203c2b01e1180d07c0a826 16 65535 7 127 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8dd5c66120856e3c16f05b18c18b02bc9252d729601362a80b53f029e820d73a6807340019418c2104d2825429142c69423107180109c481b660b8405c00065003000003 0x1fafc0cd7d07ebe0335d419ae407d7103eb803f1d8198ead647407e330331967e8c80cc5e0662e81ade40d6e206b49035a083e9f4154f32d275055388329341b48a0497d01cbc8125d4072e20494d01ca4812514072820693e034990161f80b0dc0c856064234e81100d07c170260240b0331f01f6f80fb5c07da80339f819cfa07e7c066bf0335f419af80fc7e07e3e83f1b81f8da0fc6c0663483f188198c20fc60035bc81adc40d6d206b6106d3e8369d41f4db322699613283e984092fa03979024ba80e5c4092da03969024b280e5840d27c069329e83f4dc1f00b0dc0585e4b02301a0f82c04c0481602eb781f5ac0fad407d6707eb30171bc0b8dc07c5f03e2f01f1740d6d605b63035ad81ad640d6a606b51035a581ad240d68606b4102d3782a9ac154ce05a6303d2f81e96c0f4ae07a5303d2781e9340f49607a470452281e90c0d47e06a33024b780e5ac092ce03963024af80e56c092ae03953024a78125340729603949024a381251407286039410249f81a4f807266069320249780e4ac0924e0392303c2b01e1180b0880683e0541303f1b8198c407c610351c81a8c41127a089350241e8120d40d05c0682207ebf0335f41faf80cd75066b901f5c40fae005d6e02eb68335940bac40fc760663ab591d00b8cc0cc6502e2f0171740d6f206b71035b4816d840d69206b4107d3e9049d41949a0da45024be80e5e4092ea03971024b68125940929a03949024a280e5040d27c0693202c3f0161b8190ac0c8469d02201a0f82a04c0481607dae016db41f6bc0fb5d07da901a9a40d4c206a59035288225b4112ca0f95d1f8aa8121b4090ca0385901c2881a0b80d04407e7e0673e81f9f019afc05d7d02e3f0171f41f8dc0fc6d07e3601f1a41f8c407c6107e30017178198b205c5202e2881ade40d6e206b69035b08369f41b4ea0fa6d1f1328169764c4aa0497d01cbc8125d4072e20496d01cb4812594072c20693e034994e01fa6e0f80586e02c2f2541180d07c140260240b0335b419aca08c6e046368171780b8a406b69035b08229b4114ca0fa5a0452b0229341148a0496d01cb4812594072c20693e034994d41b80b8de0fc6b07e3381718c118be08c5d0462d81f164118af344550462981f1440d6d605b63035ad81ad640d6a606b51035a581ad0c1f4d408a670453302295c114ac08a550452782291c0d47e06a3e035190125bc072d60496701cb181257c092ba0395b01cac81255c092aa0395301ca881253c072960494701ca18124fc0d27c039330349900e4ac0924e0db7c0653e0229d0194b8e6254066be02b5e011ae807d700563c3991d1200a89404407ebe82b5e664aea0ad710363c81b1c41f6fc0fb7c06d3b0229d01b4cc0da640652f4c49580d49c0497d01cbc8125d4072e20694e034a100e4a40924a0587e02c3724c1580d09d290240240b01f5f01dae80cd709723c3891d11c0b892044972be01f5c01d8f807c780463a0229100fcf808e74067383891b0198c008a7c1f83e2e01b01bafc0ed7d076be4bd1f4198f20dc750663883f1b65a8d32c46507e3081ade40d6e206b69035b08369f81b4fa0da6e045368229b01f4c40fa60024be80e5e4092ea03971024b680e5a4092ca039610349f01a4c81b0fd2507c02c370161792208c0683e0441301205819af80ad78046ba02b5c1200a80ac690563083e9b81d294901460349f01a4c80d07c068320240e8120541fafa0ad79642ba82b5c40d8f206c7107dbf03edf00b6dd0d356035a70369d8114e805a660652f4a89580d49c0497d01cbc8125d4072e20694e034a10124d4072520492502c3f0161b91e0ac0684e0801a4a40900902c0cd7c076ba02b5c0158f0bc4744702e234110158a00f024471b6836d941f6bab83550353481a9840d4b206a5102cb6836578112ba0f95202436812194070b2038510341701a08a4e8fa0cc7906e3a8331c41f8da0ac696023282b1840b8bb26455035bc81adc40d6d206b61035ac816d440b4fc05a7d06d370229b4114d80fa6202d2f01694a364940da460351f01a8c8092fa03979024ba80e5c4092da03969024b280e584092ba049550349f01a4c80925a0492506c3f4941f00b0dc0585e4602301a0f81104c0d0240240b01f9f019af92007c02c360335b819ada0cc6d0663281ada40d6c208a6d045328125b4072d20496501cb081a4f80d2652206e02c2f0321180d07c088260240b01f9f2400f80c024 17 131071 7 127 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c018b048b008a438a408a0189047a7b7a4075d2677a674062935c5950ee4fc44d0b4d00498e4941484442d63b9d3ac32f2f2cc9290f219e123e033c0300000c 0x15f26cb09be0229d2c04a95e024ae23e0229b2b24c15a26cac9ba0229f0072500492402eb78175b40b8de05c6e02e3681717c0b8bc05c5b02e298171480d6d606b69035b181ad840b6b605b53035a581ad0ec44de08a6dae935d6c99c114cb5826302d2f81696c0b4ae05a5306527d3c92e8e48e0ca430351f81a8cc092de0496d01cb580e5a4092ce0496501cb180e584092be0395b024ab80e54c0929e0394b024a380e50c0927e0693e01c9981a4c80925e0392b0249380e48c0b0ac05d6e02eb1023158118aa06b59035a88169740b4aa08a4d04522812574072b20495501ca881a4f80d26405866ab02b0231beaa8da08c6b03e3482319c118ca08c6303e3081717c0b8b605c5702e2981adac0d6d206b63035b0816d6c0b6a606b4b035a18169bc0b4dc05a6d02d2f8169780b4a408a4fa712502291c1148c06a3f0351f01a8c8092de0496d01cb580e5a4092ce0496501cb180e584092be0395b024ab80e54c0929e0394b024a380e50c0927e0693e01c9981a4c80925a0392b024938124940b0ac05d6d02e368171940d6d206b6102d36822994194940ca460351f01a8c8092da03969024b280e5840d27c06932a98330161580b8ba07c590662a8171440b6d40cb6902db3016d840b6ba05b5a03dac81ed600b6ac0cb5502da881a9640b4a20595d044aa812174070b20485501c2881a0b80d04405d6d03eb48335940bac205c7e02e3d0171d80b8e405c6e02e368171b00b8d407c6903e34017198198cb5246402e310171840b8c006b6902db081ad240d68205a6d04532832968194ac0ca4606d2281a8f80d4640496d01cb4812594072c20494d01ca4812514072820693e034990161d80b0cc0c846a8822022df00b4f808a74a581201f1a40f8c208a6e02d2f0229180d47c0693e034990124940b0ad4a02402e368171a4118ca05c61035b481ad84092da03969024b280e5840d27c06932a6833016158114d807b5903da881a0b80d04405c5d03e2cd2d1540b8a206b5902da88169980b4ad4a254065270165a81d2d20596602cb08165581d2aa0485d01c2c812154070a20683e034190175b40fad34f56502eb081b1a40b8c205b7602db3538d90196bc05a7e02d3b0169b80b4d805a66a61320369580d49c0496d01cb4812594072c20694e034a100e4a40924a0587602c335240900baf805d740453e0175f80baf405d7602eb90175b80bada05d6c02eb502b5a415ad005d66046b28235900bac405d6102eb00171b40f8d34746502e3081ada40b6c206b59035a88169e80b4ec05a6d02d35016998114ca08a640652f0329741949c0ca42024b680e5a4092ca03961024ae80e564092aa039510349f01a4c80b0ec05866066b70175b40f8b205c510652301a8f80d27c0693202c2b0171b40f8d205c6502e3081ada40d6c20ca460351f0125b4072d20496501cb081a4f80d2640585602eb681f5a419aca05d6103634817184196ac06b4e02d3f0169f00b4ed4527402d370169b00b4cd442640652f01a938092da03969024b280e5840d29c0694201c9480e4a00924a0492402c3b0161980b8de05c6b02e3381718c0b8be05c5d02e2dd911640b8af5745502e298171440b6d605b6302dad81ad640b6a605b51035a581ad0c0b4de05a6b02d3381698c0b4be05a5d02d2d81695ea84aa05a53a8127d2092e8c48f432430351f81a8cc092de0396b024b380e58c092be0495d01cad80e564092ae0495501ca980e5440929e0394b024a380e50c0927e0693e01c9981a4c80925e0392b0249380e48c0b0cc0585602eb78175b8198d60fc6a07e3383f1980b8c60fc5707e2b3591540d6d605b63035ad81ad640d6a606b51035a581ad240d68606b4102d3783e9ac1f4ce05a6307d2f8229741f4b60fa570452a83e94c1949f1c24b8712383290c0d47e06a33024b780e5ac092ce03963024af812574072b603959024ab812554072a603951024a780e52c0928e039430249f81a4f807266069320249780e4ac0924e0392307e2f0331480f8a207c500349f01a4ca800dc0585e0642301a0f83004c04816 16 65535 6 63 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe933ab9f170543ba11d324254443db793abae17402d064faa9f013e027c04f809919300a6004c0097052231f54303a3f840bd0140010600080000000 0x1f5b80fada05c6d02e3281f1640f8a208a6d04532822974114aa09a4a04d2300e5b4072d20396501cb080e574072aa0394d01ca280e4f40d0da068650341681a094138be07c5b04e2b81f14c136be09b5b04dab826d4c114be08a57045238228fc072be0395b01cab80e54c0729e0394d01ca580e51c0728a0394301c9f80e4f4072760393701c9a80e4cc07256039270342f81a15c0d09e068470341f81a0dc0d04e0381f01c0b82717c0f8b609c5703e29852d7c196b614b57065a981ad1c0d6860895f044ab82251c0d27e0893701c2f80e16c070ae0385301c2780e134070960384701c2280e10c0707e0383b01c1b80e0cc0705a0381b01c0b8275bc0fad609d6703eb18271bc0b8dc07c6b04e3502719efc8cc07c6302e31026d2afa69008a6f04533826968114ae09a56045238269181748a0396f01cb580e59c072c60395f01cae80e56c072ae0395501ca980e53c0729a0394b01ca480e51c0728a0394301ca080e4f407256039270343781a19c0d0be068570342781a1340d0940684704c2301a116f80880682d0341381a0940703e0381703e3481f184276c413a6e02d2f022918072da0396501cae80e5540727a0392503412de0090178da05c6904632817184178ba0bc5501cb680e5a4072ca0396101cae80e5540727a039250343681a1940f6b207b5109d2900e174070aa0384d01c2280e0b4178be09c5b05e2b82714ef04ac09a4e0acaf83a56c2b2ae0e953034a781a52c1728e0385f01c2d80e15c070a60384f01c2580e11c070860383d01c1280e07c070360381701c0982f5bc13ad60bd6704eb1de8d98136bc05a6ebc93302e958072de0396b01cb380e58c072be0395b01cab80e54c0729a0393501c9480e4940d0de068670342f81a15c0d04b7702401c0f80e05c11ade05d6e056b582f5a811ace13d66056b1817588178de09c6b05e3382718c114de0ba6a0453384e998114be09a5e04d2e82293c1349c09a4201cb780e5ac072ce0396301caf80e574072b60395901cab80e554072a60395101ca780e534072960394701ca280e50c0727a0392d01c9580e49c0724a0686f0343381a17c0d0ba068570342a81a13c0d08e0682701c0f80e05c0f8b207c5101cae80e5540727a0393502e3681f1a40b8ca07c6103e2c81f146e86c57336004d2300e5b4072d20396501cb080e574072aa0393d0343681a1940d0ba0685503412dbd1b00f8c004b6009d365b0542dc0d96a014b50aa5b09900f2b803954b58a600e4d2d202809c5f03e2d82715c0f8a609a46b88afdc056eda2af6815303ca780e52c0728e039430342f81a15c0d09e068470341281a07c0d02e09d6f03eb582759c0fac609b5602d375c8998134bc0396f01cb580e59c072c60395f01cad80e55c072a60394d01c9480e4a00724b671240343781a19c0d0be068570341a81a0940703e03817d1a2fe7d16f2a8af8f453c692fe3096f044af7f253bd927dd892eea48f6624301caf80e56c072ae0395301ca780e52c0728e0394301c9e80e4bc072560392701c9181a17c0d0ae0684f0342381a0bc0d04e0381f01c0b8175bc0badc05d6702eb18175880b8ce05c6602e2f8171780b8ba05b6b02db181ad6c0d6a606b4b035a481ad0c0d68205a6f02d3581699c0b4c607a5f03d2d81e95c0f4a607a4f03d2681e92c0f48e08a4503d2181a8fc0d4660496f01cb581259c072c60495f01cad81255c072a60494f024a680e52c0729204947024a280e50c072820493f0349f00e4cc0d2640492f01c9581249c07247612780453a58c192b44c95f024 15 32767 6 63 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xadccd6e02b7014233a1005020e7f053e039d834690a055ef99274d035e91894ca0494a4b9ead0d83a5f992f8097c00ba0859872c0196000ae0442a9125e06c4c1d32001d 0x4eb70275b413ad805c6e02e36817178138b205c5204e28e689b4174d39726505d3080e5b4072d20396501cb080e574072aa0394d01ca280e4f40726a0686d0343281717c138b609c5902e29827144136b605b4b02d2f82e96f104ae05a5304d2782e92c1748e09a43ce91f82e8ef3846e0ba3301caf80e574072b60395701caa80e54c0729e0394d01ca580e51c0728a0394301c9f80e4f4072760393701c9a80e4cc0725e0392b01c9380e48c0b0be068570342781a11c0d07e068370341781a09c0703e03817cd1b802e9e0114e808a6c05d3002b5b3128d80bb6c056be6291f3306e1973600453602e98013ade09d6e04eb68171bc0b8dc05c6d02e2f817178138b609c5902e29817148138a39e362cd9b06649bc274da0ba6bcb13384e994174c605a5f05d2de1c95c0b4a609a4f05d2582e91c134860396f01cb680e5ac072d20396701cb280e58c072c20395f01cae80e56c072ae0395501ca980e53c0729a0394b01ca380e514072860393d01c9780e4ac0724e039230343781a1b40d0ce0686502c2f81a15c0d09e068470341781a09c0703e0381702e2f81716c0b8ae05b5303da181697c0b4b605a5702d2981e93c1349609a4703d218268fc1347609a3704d1980e57c072b60395701ca980e53c072960394701ca180e4fc0927c0393d01c9d80e4dc0726a0393301c9900e4bc072560392701c9181617c0b0ae0684f0342381a0fc0d06e0682f0341380e07c0702e05c5f02e2d81715c072be0395b01cab80e54c0729e0394b01ca380e50c0727a0585f02c2b81a13c0d08e0381f01c0b81717c0b8b605c5702daf816d6c0b6ae05b5303da7826d2c1168e07b4301caf80e56c072ae0395301ca780e52c0728e0394301c9f80e4ec0726e0393301c9681617c0b0ae0684f0342381a0fc0d06e0381f01c0b81717c0b8ba05c5b02e2d01715c0b8ac09c5502daf80ed6c076ae03b5303da780ed2c0768e03b430251d01657c0b2b60595702ca981e53c132960994703ca182e4fc152760b9370549981617c0b0ae0684f0342381a0fc0d06e0681f0340b81717c0b8b605c5702daf816d5c0b6a607b4f035a381ad0c0b2be0595b02cab81654c0f29e0994b04ca381e50c1727e0a93b05c9b82a4cc070be0385b01c2b80e14c0709e0384b01c2380e10c0707e0383b01c1b80e0cc0705a0381f01c0d80e05c0702605d6f02eb68175ac0bad405d6702eb30275940b8de05c6e02e3681717c138bc05c5d02da5650d200b4de05a6b02d3381698c0f4be09a5b04d2b81e94c0b49e05a4d02d2581692b2649005a4702d2302e9172448805a4301cb780e5ac072ce0396301caf80e56c072ae0395301ca780e534072960394a01ca480e5200728e0594601ca2e44510072860394101c9e80e4bc072560392701c918161bc0b0ce0685f0342b81613c0b09a0584a02c238161180d08b900440341781a09c0703e0381702eb68175940b8dc05c6d02e2f017148114da08a6502d2d0169581149a08a4501cb680e5a4072ca0396101cae80e5540729a0394501c9e81a1b40d0ca05c6f02e3581719c0b8c605c5f02e2e81716c138b205c57c722a81714c0b8a205a6a02d338169980b4ae05a5609d2a82293c1148e0396f01cb680e5ac072ce0396501cb180e57c072ba0395b01cac80e55c072aa0395301ca880e53c072960394701ca180e4f4072560392702c3781619c0b0be0585d02c2b81a1540d09e068470341380e07c0702e05d6f056b582f59c0bac605b6e05dab04e998134bc0ba5601cb780e5ac072ce0396301caf80e56c072ae0395301ca680e4d4072520392502c3781a19c0d0be068570341a81a0940703e0381702eb7017588178d58a4660462b0231540b4ba05a5504526822914072da0396501cae80e564072aa0395101ca480e5040727a0392d01c9281a1740d0aa0684d03422e24d83128d809c6005db6026d800fcf808e74c5236027183106e1863600453e026db0136c008a6c056b40229700b8be0bc5bc322b81714c1769f8534bc21a382ed0c0b4be08a4f045238168fc072be0395d01cad80e55c072aa0395301ca780e52c0728e0394301c9f80e4f4072760393701c9a80e4cc0725a0392b01c9380e4940b0be068570342781a11c0d07e068370341380e07c0702e13c6fc5a368231ac138d208c6709e3282f18c138c205c5f05e2de1d15c0b8a613b62c19b00169bc0b4dc05a6d02d2f8169780b4a408a4fbd12502291c2748c0396f01cb680e5ac072d20396701cb280e58c072c20395f01cae80e56c072ae0395501ca980e53c072960394701ca180e4f40725a0392b01c9380e4940d0de0686d0343381a1940b0be068570342781a11c0d05a068270341280e07c0702e05c5f02e2d81715c0b8a605a5602caf80e56c072ae03953054a782e52c1728e0a94302c2f81615c0d09e068470340f81a05c0b8be05c5b02e2b81714c0b4ac0595f02cab81654c1529e0b94b05ca382a50c070be0385b01c2b80e14c0709e0384b01c2380e10c0707a0381f01c0d80e05c0702605d6f02eb581759c0bac605b6602d37026978174ac0396f01cb580e59c072c60395f01cad80e55c072a60394d01c9480e4a00724b8112402c3781619c0d0be0685703412e000900703e03817 17 131071 7 127 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2dcb3fcb342ae15ae00ad049e3c96dd9585905582787d15759e67f767c0658961cf61035a9a539c504d4b933eb439d335522e1d25e1167e164014870f94003e 0x7fd5bc15ad7f9567056b1fd4d9be66bc05a6ef413379097bb64ac0496f01cb581259c072c60495f01cad81255c072a6039290249281a1bc0d0ce0685f0342b81a0977e0480381f0240b8175bc0badc09d6d04eb38275940bac605d6204e33847198138ca05c5f02e2f017174094de04a6b0253381298c094be04a5b0252b81294c0949e04a4d025258129240948e04a45025218129040747a0596f054b582e59c0b2c60795f04cad82655c0f2a60794f04ca682652c1328e0b94503ca18124bc0925604927024918161bc0d0ce0685f0342b81a13c0d09a06847034228120bc0904e0681f0340b82e5e0112e807d6d04eb28171b40b8ca04a6d02534812994094c203a3d044b3022594172b40895605ca502251809254049260343681a1940d03a06815056be6e91f0112d80b96004eb78275b813ada05c6f02e370171b40b8be05c5e04e2d8271640b8a605c5204e288129bc094da04a6b0253481299c094ca04a630253081297c094b604a570252981293c0949604a470252180e8f7782dfbb16d05cb5ee459f542ca0b96302caf82e56c232ae0595304ca782e52c1728e09943024978124ac0924e049230343781a1b40d0ce0686502c2f81a15c0d09e068470241781209c0d03e0681702eb782b5ac17ace05d63025b7812dac096ce04b63025af812d6c096ae04b5301da68169b8174ac04a3e08cb3026578172ac0493e0249b0161bc0d0ce0685f0342b8120fc0906e068250340a81f5f0118f008c7402cae0225100badc05d6205e35047198118ac08c550252e812964094aa04a51025268129140747a0595d02caa8225341128a0685d0342a81a1340d08bb646fdaa368231ac138d208c67d523282f18c138c205c5f05e2d84715c0b8a604a6f025368129ac094d204a670253281298c094c204a5f0252d81295c094a604a4f0252581291c0948603a3d02cb78165b80b2da0595f02caf0165481129faf14a044a3ea45180925e0492e024938124880d0de0686d0343381a1940b0be068570342781a11c0905e048270340e81a05c0d02a07d6e03eb68171b40b8ca07c5903e288129b4094d204a650253080e8f4112da08965044ae82255413294099460343681a1940d03a0681504e2f81f16c138ae07c5308daf832d6c296ae0cb53035a381ad0c092be0495b024ab81254c0929e0494b024a381250c0927e0493b0249b8124cc0725a0885f0442b82211c0d07e088370240f81205c13ade07d6b04eb381f58c138de05c6e03e358271a8138cfb346603e31817188094de04a6b0253381298c094be04a5b0252b81294c0949e04a4d025258129240948e04a45025218129040747a0896f044b3826568112ae09956044a38265181728a0492f0249381a1bc0d0ce0685f0342b81a13c0d09a0684a034238261180d08bb20440241781209c0d03a068170340a81f1a40f8c203a3dd80b70165781128c0492e0340aeb4050178da05c6904632817184178ba0bc55025368129a4094ca04a610252c8129440747a0686d0343281ed640f6a20392d05e2f82716c178ae09c530252f81296c094ae04a530252781292c0948e04a4301d1eeb45581329c1185f0742d85615c1d0a60684f0342582e11c0905e0482b0241381208c17ade09d6b05eb382758c096de04b6b025b3812d8c096be04b5b025ab812d4c0769baf26604d2f0165bb5c2cc0b9560249f0124d80d0de068670342f81a15c0907e048370340aeb005011adc0ad6d0463702f1b4094da04a69025328129840747a0896e044b681a1b40d0ca05c6e03e34817188118c205c6002e2f0231640b8a408c51045b701eda4116c407b6104db0012524092820392d0342681a11411ade05d6e056b582f5a811acfaa566056b1817588178de09c6b05e3382718c094de04a6b0253381298c094be04a5d0252d812964094ae04a55025298129440949e04a4b0252381290c0747a0896f05cb502259f522cc0895f04caf0265741129e0994e04ca10124bc0924e0686f0343381a17c0d0ba068570342a81a13c0d08e0482f0241381a05c0b8da07c6902e3281f1840f8b207c51025368129a4094ca04a610252e8129540747a099460343681a1940d0ba068550340a82717c0f8b609c5703e29846d7c2f6b617b5708da981ed3c0969604b47025a181a17c0d0ae0684f0342381a0fc0d06e09d6f03eb582759c0fac604b6f025b5812d9c096c604b5f025ad812d5c096a603b4d04d2b0165bb4e2cc0995e0249f0124f00926da61340343781a19c0d0be068570241f8120dc0d04a0681508e2fef516f708ae11c530252f81296c094ae04a530252781292c0948e04a4301d1e84657f6e2b7b415708ca9ec453f56297a8147d28a18124bc09256049270249181a17c0d0ae0684f034238120bc0904e0681f0340b8175bc0badc05d6d02e358171a8138d205c6702e3301718c0b8c205c5702e2b6811540b4de05a6b02d3381698c0b4be05a5d02d2d81695c274aa05a5304d2782e92c1748e09a4301cb780e5b4072d60396701cb280e58c072be0395d01cad80e564072ae0395501ca980e5440729e0394b01ca380e50c0727a0392f01c9580e49c072460586f02c3381617c0b0ba058570342a81a13c0d08e0682f0341380e07c0702e05c5101cae80e5540729a0394501c9e80e4d40b8dc05c6d02e2f0171480b8a3a2362d09b00229b4114ca0396d01cb480e594072c20395d01caa80e5340728a0393d0343681a1940bade05d6e04eb682759c13aca05d6302eb102719f408cc09c6502e2f8171780b8ba05a6f0553582e99c0b4c607a5f04d2d82695c0f4a607a4f04d2682692c1348e0ba4503d2180e5bc072d60396701cb180e57c072ba0395b01cab80e554072a60394f01ca680e52c072920394701ca280e50c072820393d01c9780e4ac0724e0392302c3781a19c0d0be068570342781a1340d08e068450341781a09c0703e03817 16 65535 6 63 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa103410656b3fad7e82fc05d0a3a007304e505a2a34016704a8994431e693c027608ea09c832f285c08b8015c51fb03d087220e40198c300c34b001a 0x1f1b0136a010c6e03e3482b188138c209c6002e2f02b1640b8a40ac51ef1b701eda4156c407b6104db002ad6bba6ac0494d024a28124f40926a0684d0342282b5bc0badc0ad6b056b502b59fc2acc0ad6302eb102b1bc138d60ac6a05633f7d198138c7dc26604d2f026938092de0396b024b380e58c092be0495d01cad80e564092ae0495501ca980e5440929e0494d01ca581251c0928a039430343781a19c0d0be0685d0342b81a1540d09e0684701c0f81205c0d28208a5c02eb70175b40b8d409c6902e330171840b8ac0ac5502d3301695bb44a809a4e02cae83a567b22aa059510242e80e164090aa0385103e2e81a564114c809d6e04eb68171b80b8da05c5e04e2c817148138a3d726eeb1367489581349dd516d074b4f105941d2c20486d01c34812194070c207c6c03eb6026d43a66be08b5b04dac822d5c156a609b5102da782ad2fa468e05b43084af81a55c0d2a60695102ca783a52c0d28e059430549f83a4ef8426e0a9330242f80e16c090ae038530242780e12c0908e038430241f80e0ec0906e038330240f80e06c0902e0381303e2f01f1740f69207b41074ac83a544138be07c5b04e2b81f14c136be07b5b04dad026d5fa06ac07b53e58af83a56f8e2ae0e953034a782652c1328e079430349f81a4ec0d274069390349c0264dc1326c0485f01c2d81215c070a60484f01c2581211c070860483f01c1d8120dc070660481f01c0d81205c0702608a6c03dac81ed440d2b007b58e61aa01a4e00badc05d6d02e2e8271679c8aa05c5102d3301695b9a4a9cb24e02cb503a5a40b2cc0596102cab03a554090ba038590242a80e144114a9c824ce423601f1802d6d807b600349c03b5b81dadbc946d04e34f11194138c216a6e0b53601a95b8e49c0596e02cb68165781d2b205952074a883a52b8228c0486d01c34812194070c20481d0240af0c9901149808b60045360121b0070c008c680863070d1600b8a009b60034b002b1800b8a009b6002eb77155ab88acc05d620762f02b177844cc14a5e0a52e0269381d2d5c116604caf0265741329c0e94904ca102a504090ba038590242a80e147b08be0ac5bea22b82b14fa24adcf24ee50af83a56f8c2ae0e953054a783a52f8028e0a9430242f80e16c090ae038530242780e12c0908e038430240f80e06c0902e03813 15 32767 6 63 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e09351e6614a899387058a02240407d8cd791a03ab2454089d2d302a40848009001143228045008028ad515802614412c2f505c00b800c2c180000c 0xf113a7a8953c0489d702403eb682299bda4ac0aa4601c9481a097ac04807d6c02e3601f5b40b8dbf7256024b680e5a4092ca039610343681a19415af9ee47cf11360279f813cfa05d7e02ebe8175b813ad205d6204eb0ff8dfbfa6f9f636604daf7f09fbf64f9fa276f093a0169b80b4d9ec266f493201e97bcc4b80aa56ef92a0125f4072f20497501cb880e4a40924a0687d0343a81a097a804807d7c0852e778913a604807e7c04e307dc9f00b4b9dd244e90127e11bc118d609c690463382b18c138c205c5f0562dfd915c0b8a610a6e02d2f770918092de0396b024b380e58c092be0395b024ab80e54c0929e0394b024a380e50c0924a0686f0343381617c0d0ae0684f0342381a097a20480381f0240b81f5b80fada07c5903e288269180d04bd002404eb781f5ac13ace07d6304e3781f1ac138d409c67fa23301f18c134ac09a46024b780e5ac092ce03963024af80e56c092ae03953024a780e52c0928e039430343781a19c0d0be068570342781a1280d08e0984603412f3c0900703e0481703ebe02b1e3c68e9eb46402eb702b1abdc8cde34560562a812574072b20495501ca881a1740d0aa07e7c056be78d1b0158c1ed27c056b70175b40f8d207c6102e2b02b154092ba0495503f3e7b91b00f8c005c5c02e287b49f00fadc05c6e02e36fad1780f8b20ac5203e28fa89b8092da04965f9237fc51b4158d607c69f8233f85194158c607c6102e2ffbd174158b7ec457f4a2a81714c092de0496d01cb580e5a4092ce0496501cb180e584092be0495d01cad81255c092aa03953024a780e52c0928e039430343781a1b40d0ce0686502c2f81a15c0d09e0684701c0f81205c0fadc07d6df3a3701f1b40b8bc07c5902e2901f144092da0496503eb701f5b40b8da07c5903e288125b4072d20496501cb081a1b40d0ca07d6f03eb581f5a80facfe656603eb181f1bc0b8dc07c6b03e3501f19fca8cc07c6302e310125bc072d60496701cb181257c092ba0395b024ab812554072a60494f024a680e52c0729204947024a280e50c072820686f0343381a17c0d0ae0684f0342681a11c0d08a0381f0240b82b5b815adbe346e05636f889b8092da03969024b280e5840d0da0686504eb70275b40b8dc05c5e0562c817148158a3e026eee92b026938092da04965 15 32767 6 63 11 2047 21 2097151
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xdab1d945d901d882cc71ca87ca80c516b873abf2a7d099f88c3787927ee36ffc6ad4635e55f64b6a4a0549824551377834ca277623ce1a660c390a86080a0020 0x5e7e0179f405d7a0275e405d760175c405d6602f59405b7e016de805b76016dc805b6e016db405b6c016da808b69022da005b6602ed940bb64016d8805b61016d8007b5e02ed680bb5601ed4805a7a0169d805a6d0169a805a6602299408a6402697809a520125b403969012594039610124f4039390124d4039310161b40686501a0f40683502edd00bb64860d5008a7c02e9c00bb7c0229e00ba740279f809e7d0175f805d7d0175b809d6901758809d6102edf80bb7d02edf21d37a022de408b7802edd80bb7502edd21c372022dc408b70016dba1936a02ed9805b6201ed780bb5a02ed5807b5286c9f808a7d0229f008a7502e9c80ba6a82899809a5e0269480497d00e5e40497500e5c40493d00e4e40493500e4c40687d01a1d40683d01a0d407b7c022de00bb7401edc007b5c860d5008a7c0175b80bd6a02f59805d6202f1aa1846602317808c5d02297408a5502293408a45012574039590125540395100e5240394101a1740685501a134068450175bc0bd6b86559c05d63022d9c0bb66022d9408b5f01ed7808b5b022d6808b5785cd5808b5301ed4808b4d0169bc08a5f02295c08a370228d808a350125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc0393100e4ac049270161bc0686701a17c0685701a0fc0683d01a0dc0683501a09c0381f01205c08d6f0235b808d6d02f1bc0bc6d02f1ac07c6902f19c0bc6502f18c07c6101717c0bc5b02f15c05c5301697c08a5d02295c08a5502293c08a470125bc0496d00e5ac0396901259c0496500e58c0396101257c0395b01255c0395301253c0394b01251c0394300e4ac0492701a1bc0686d01a19c0686501617c0685701a13c0684701a09c0381f01205c07d6e01f5b405c6d01f1a405c6501f18407c5901f14408a6d0229940496d00e5a40496500e5840686d01a19407d6f01f5ac07d6701f58c07c6f0171b807c6b01f1a807c6785119807c6301718807c5f01f17807c5d0229bc08a6701e97c07a5d01e95c08a550125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0794a00e5240394801251c079460125140494400e50c0394100e4ac0492701a1bc0686701a17c0685d01a15c0685501a13c0684d01a11c0684501a09c0381f01205c0bd6f0275ac0bd6702758c08b6f016db808b6b022da808b6702ed9808b63016d8808b5702ed5808b55022d3408a6f02e9a808a6702299808a5f02297809a520228dc08a360228d40496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40392b01249c0686f01a19c0685f01a15c0683f01a0f40683701a0d40682700e07c0481702f5b40bd6502f1980bc6501717808c5a02315805c5202293408a450125b404965012534039490125140394101a1340684505717c15c5b05715c15c5302ed7c09b5b02ed5c09b53022d3c06b4701ad0c0895f02e568089578245580694f01a51c0893f0264f8089370264c80485f00e16c0485700e14c0484f00e12c0484700e10c0483f00e0ec0483700e0cc0381b01205c0bd6f0175b80bd6b8455a80bd6702f5980bd630175880bc6f0271ac0bc6702718c08c5f02317808c5d0229bc0ba6a02299e0826602694808a4f02693808a4d02291c08a450269080496f00e5ac0496700e58c0495f0125740395b00e564049570125540395300e5440494f00e52c0494700e50c0392b01249c0686f01a19c0685f02e1780685d8401700685701a1540685201a13c0684d01a11c0684501a09c0381f01205c07d6e01f5b405c6d01f1a405c6501f18407c5901f14408a6d02299408a5d0229540496d00e5a40496500e5840495d0125540686d01a19407c5f01f16c07c5701f14c0ca5f03296c0ca5703294c07a4f01a91c06a4302257c0895701e51c0692f02249c0485f00e16c0485700e14c0484f00e12c0484700e10c0482f00e0ac0482700e08c0381b01205c07d6f01f5ac07d6701f58c07b6f016db807b6b01eda807b67838d9807b63016d8807b5f01ed7807b5d01ed3408a6f02299c07a5701e8dc07a360228d40496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40392b01249c0686f01a19c0685f01a15c0683f01a0f40683a01a0dc0783601a0d60d03401a09c0381f01205c05d6f02b5ac0bd6701758c05b6f016db808b6b016d8c05b6202ad7c08b5b02ed680bb5702ed5808b5302299809a5e02e8d80496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b0124dc0493500e4cc0586f01a19c0685f01a15c0683f01a0f40683701a0d40381f01205c07e7c0271800ba7c0229c005a5c01e96407a510231880bc6101717805c5201eda407b61022d3808b4d0125340494502e1380684d8241300684501a1080683d01a0d408c6f0231ac08c6902319c08c6302718405c5f02f16e0a45701714c08b6201698c05a6201697c05a5e02297408a5702295405a5301694808a4f02292c08a4a02291e0824602290c0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0492f0124b40392b01249c0492500e48c0686f01a19c0585f01a15c0684f01a11c0682f01a0b40682701a0940381f01205c07d6e01f5b407c5901f14408a6d02299408a4a0269180682d01a09409d6f01f5ac09d6701f58c08c6f01f1ac08c6a02319e0646601f18c08b4a0229bc08a6b02299c08a6301e97c08a5d02296c08a5a02295c09a5602295408a4b0229280496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0492f00e4ac0492700e48c0686f01a19c0685f01a15c0684f01a128068470221180682f01a0b40682701a0940381f01205c07c6901f18407c5901f1440ba6d02e9940ba5d02e95409a4a0269180685d01a1540682d01a09409d6f01f5ac09d6701f58c0bb6f022dac0bb67022d8c08b5b026d6809b57026d5807b5381099808a5e02e8d80496f00e5ac0496700e58c0495f00e56c0495700e54c0493f00e4ec0493700e4cc0686f01a19c0685f01a15c0683f01a0f40683701a0d40381f01205e1e56f02f5ae1a56702f58c0bb6f016db808b6b858da80bb67854d9808b63016d880bb5f84cd7808b5b848d680bb5783cd5808b53830d4808a6f82c9a808a6781c99808a5f81497808a5780c9480496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40392b01249c0686f01a19c0685f01a15c0683f01a0f40683701a0d40682700e07c048170169b808a5e02a9180492501a095da0240175b805c6a0171980ac55012574039590125540395101a174068550179f805e7d0175e809d790175d805d710175980ad65016dd805b66804d9009b5e0169f805a7c0169d9ef2740169b805a6c01699a0026401e9780aa560125b4039690125940396100e4a4049250161b40686501a095d8024 16 65535 6 63 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa160ce8464d4f25828e88c34821804fd1e7ac7b9e71c21acca95a18ac8116204b00254082a0014f029d154dc1a4c452404753a360913ce8911a488020878a6bc27580027 0x235bc05d6e02b5ae6256a02359e5f56602b58c05d629751bc0ac6b96119c0ac63950dae51363022d6e1235902ad4e4935102ed2c0ab430229be4826a02299e4226602297e4025e89497408a4f90093a322420228fc0496f00e5ac0496700e58c0495f0125740395b00e564049570125540395300e5440494f00e52c0494700e50c0493f6a04f8039335d44c80392b01249d4606f43019c0a85f8fc174088570a81540a84f25c11c0683f02209c0381f01205c05d6e01f1a405c6101715409b59026d4407a460268f80495d00e5640495500e5440993e0264c80c85d0321540c8250179f805e7d0175e807d790175d805d7101759807d650271a405c6102716407c5101ed5a34354026d3805a7e0169d805a668f499007a5e0269380496d00e5a40496500e5840395900e5440994e0265080392900e4a0049250124900586d0321940785d0321540c83503209407d7c0171b007d6d0171b407c5901f14409b69026d8407a460268f80496d00e5a40496500e5840993e0264c80c86d0321940c82501f9f807e7d0175f805d7d0175b807d6901758807d610271e409c7101ed5809b4e8ec9fa3a27c0169ba3126601e97809a4e0125f4039790125d4039710265380994200e4a403928012494049240321f40c8750320d40c825026dd22d35c01f9e407e710175c809d6a01f1b809c6a02719807c6201717409b660169fa2c2760269ba2425c8e093a2224c04291810a44012534039490125140394100e4a4039280124940492401a1340684501a0d40682501f5a405d610171a807b5e016d6805b56016d4809a560124f4039390124d40393101a0f40683501a09407e790179c405d7a01f1b805c6a02719805c6201717409b660169f805a760269b805a4e01693005a468d89100494d00e5240494500e5040392900e4a0049250124900584d01a1140683501a09405d6e0175b40ac6901718409b49026d0405a660169580aa4e0264f80993202a1340c84502b17c0ac5b02b15c0ac5301ed7c07b5b01ed5c07b5302696c09a5302692c09a4301e8ec07a3301257c0395b01255c0395301253c0394b01251c039430124fc0393b0124dc039330124bc0992e00e48c0992203217c0c85702a13c0a84a02a11c0a84601e0fc0783701a0bc0381f01205c08d6f02b5ac08d6702b58c07c6f8d11b807c6b01f19c07c6301f18809b6b026d8c08b5b026d6409b53026d4407b4b01ed0e2b26602a97a3325c01e9380496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f0264f8039330264c80c86f03219c0a85f02a174088570321540784f01e11c0683f00e07c0481701f9f007d7c0171b005c6088d1c009b6488d1e17414001f5a407d618b51a807b5e016d6805b5601ed4a2334d00e505731400124f4039390124d40393101a0f4068358b51c00ac6902b1840ac5902b14405b6e01eda407b6201ed8407b60016d7807b59016d4807b5102692409a410264b8099220321740c85502a1340c8454281d10605406c09005c6d01f1a405c6501f18406b6901ad840496d00e5a40496500e5840693e01a4c90a0664201580c84601a0f80381e0335f10a06c0171bc05c6d01f1ac07c698c519c05c6501f18c07c6101717c07c5b01f1663145701714c07c518c0dae223698bcd8e2e3618b0d6c05b53026d2c07b438ac91a0423e0125bc0496d00e5ac0396901259c0496500e58c0396101257c0395b01255c0395301253c0394b01251c039430124fda713e00e4cd721328a81be2906d8a019d0906501617d4505d41c15d0505501e13c0c84701a0fc1a02500e07c0481701f5b807d6d0171b407c5901f14409b69026d8407a460228f80496d00e5a40496500e5840993e0264c80c86d0321940882501f5bc07d6b01f59c07d6301f1bc05c6e01f1ac07c6a01f19e2646601f18c05c62026dac09b6301ed6c07b5301ed2c09b4901ed0c07b4101e95807a460228f80496f00e5ac0496700e58c0495f00e56c0495700e54c0494f0125340394b00e524049470125140394300e5040493f0264f8039330264c80c86f03219c0785f01e15c0784f01e1340784a01e11c078460321143b04401a0fc0882500e07c0481701f5a407d610171b809c6d02719405c6201ed7807b52016d340994e0265080683d01a0d407d6901f58409b66026d9407b5e026d6809b5601ed4a2334d0124f4039390124d40393101a0f4068350275bc07d6b02759c07d638911a807c52026dbc05b6e026dae2236a026d9c09b66026d8c05b6201ed4c07b520125bc0396b01259c0396301257c0395b01255c039530124fc0993e0124f40493c00e4ec039390124dc0493500e4cc0993200e4c40393001a1bc0686701a17c0685701a1340683f01a0f40683701a0d40381f01205c0cd6f01f5ac0cd6701f58c06c6b01b18c06c5b01b14c0ca6f0169b80ca6b0329a80ca674249980ca6301698807a5f01e97806a4f01a93806a4301a9080496f00e5ac0496700e58c0495f00e56c0495700e54c0494f01a5380394301a5080492f0124b40392b00e4a4049270124940392300e4850406601e17a3c56f01f5ae3956701f58e3746b8d518c09c5b01f14e3235680cd3805a6e89c99a2525e8849380496f00e5ac0496700e58c0495f00e56c0495700e54c0494f694538039435985080392900e4a0049250124914306f40c19c0785f03215c0684f0640d62002500e07c04817 17 131071 7 127 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xac02cf6d67b013c039d814e2163d691d038e8046e0e066303007d0937addb01ad7816b80b5c01a90ad303619029ce11c6476af3a029c614dc0e65121fe58e63038760038 0x8d6c02b5a008d6402b5802f0540179f805e7d0175f805d7a02b5e40ad780175d805d720175c405d700175b805d6d0175b005d6a01759808d6502359005c7a01f1e405c760171c405c6602b1940bb69016d840bb5902ad4405a7a0169d805a6d0169a805a6602299408a6401e97807a5d01e93807a428d09000496d00e5a40496500e5840495d00e5640495500e5440b93e02e4c80586d9781940a85d0b81540ad7c9711f008a6c0231d00ac580175f00ad780235d00ad700b015007e7e01f9f405d7e0175f405d7c96d5d808d750235d005d720175b80ad6a02b5a40ad6896d59805d6202b58405d600171f805c7d0171b807c6901718807c6102ede40bb7102ed640ab519689f808a7d0229f008a7502a9c80aa6a91899807a5e01e97407a4e01e9080497d00e5e40497500e5c40495d00e5640495500e5440b93e02e4ca5907d2601d40a85d0ac1540ae7c9591c00ab7002edd25635c02ad3005e7e02f9e80ae7902f9e2576760179c80ae710179c009d790275c405c7202f1680ab6e02edb40ab6c022daa55369022da008b66042d9408b6402ad880bb6102ad8007b5e02ed680bb5601ed4805b4d02e9ea452760269b809a6d02697809a520228f408a350125b403969012594039610124f4039390124d40393101a1b40686501a0f4068350275a405c6e02b1a405c6201718405c5e01714805b6a0169a805a6694c9780ba5202693809a4d0125340494501a134068450179f805e7a02b9e40be780179d805e720179c405e700275e405d710171e80ab6e016db40ab6c016da805b69016da008b66016d9408b64016d8805b61016d8007b5e016d740ab5c016d680bb56016d5652354016d4805b4d0169e805a760269b809a6d02697809a520168f405a3a0168d808a350228d00496d00e5a40496500e5840493d00e4e40493500e4c40686d01a1940583d01a0d40ad6e02b5b40ac6d02ad2808a6d0125b403969012594039610125740495501a1b4068650225500892c9351b008b600225b00486c00e1800892400e0a00482402b17c09c5b02b15c09c5393c97e4e25b93095e4b25302a92c0895f02a568089579105580894f026538099420224bc1492e01217c0385b01215c0385301213c0384b01211c038430120bc0382b01209c0382300e06c0481702b5bc09d6b02b59c09d6302b1680ab6f016db80ab6b02ada80ab67940d980ab63016d8808b4d0229bc0aa6a02299e4326602297c09a5e02694808a4d0228fc07a3d0125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc0393100e4ac0492701a1bc0686701a17c0685701a0fc0683d01a0e80683702a0d8068359280d00682700e07c048170175bc05d6e02b5ac08d6701758c05d620171bc0ac6b02b19c05c6302edac05b63022d6c0bb5902ad4c0ab5102ad2c0ab430229980aa5e01e9380496f00e5ac0496700e58c0495f0125740395b01255c0495500e54c0494f00e52c0494700e50c0493f02e4f80393302e4c80586f43419c0a85f02a174088570941540a84f02a11c0683f00e07c0481701717c08c5b02315c05c53016d7c07b57016d4c07b4f022d3807b4d02696c05a5302292c08a4902290c09a4101e8ec07a3301257c0395b01255c0395301253c0394b01251c039430124fc0393b01e4e80493701e4d8039330124bc0992e00e48c0992201617c0c85702213c0a84d02211c0884501e0fc0783701a0bc0381f01205c07e7c0171f005c6001714007b600175c005d600271c00aa5c02295008b5e01ed6408b5201ed4409b50022564149510231b807c6902318807c610271800ab4a0229b808a6201697805a520228f40492d0124940682d01a0a80a82601a096440240171bc05c6e0231ac07c6902319c08c6301718808c6101718005c5f01717808c5b02316408c5701714c05c5202314408b6f022db808b6b01eda408b67022d8c08b6201ed8647360016d7c0ab5b918d5c05b530229ac08a6391496c05a5302292c08a4902290e4324102e8ec0aa330125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c04947012514039430124fc0393b0124dc039330124bda912e00e48c139220221bc0886701617c0d85702213c0d84d02211c0884502a0fc0d83701a0bc0381f01205c07d6e01f5b408c5902314407b5901ed4408a490269040992e0264880a84d02211408d6f0235ac08d6702358c07c6f01f1ac07c6701f18c07b6f01edac07b6a01ed9e4136601ed8c09a6b02698c08a5b02296408a5302694407a4b01e90c07a3b01e8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f00e4ec0493700e4cc0492f0264b8039230264880c86f03219c0885f02a174088570221540784f01e11c0783f01e0e80783701e0d80682f00e07c0481702b5bc05d6e02b5ac0ad6a02b59c0dd6602b58c05d6202b1bc0ac6b02b19c0ac6301adac06b6301ad6c06b5901ad4c06b5101ad2c06b430229bc0aa6a02299c0da6602297c07a5d02293c0aa4e02a90806a3f0125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b01251c039430124fc0693e00e4cc0693200e4ac049270221580a84601a0f808826 17 131071 7 127 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8141c0a01ed30ed13760138851c302e0827000b8001c000c83062832b0c95702ab80554127a613c029d814ec023e711d048d82410b9c28cbc4a55121962896683c1e003c 0x1f1740b82e02e08807d6e01f5b405c6e0171b405c5e01f16405c5201f1440bb6902ed867f26e9f89b27725601e93a7d16d03a5a40896503a5840486d00e1a40486500e1840b83e02e0c809d6902758405c6202f16807b5e02ed680bb5601ed4805b4d9d499809a5e0564f40e9390564d40e9310120f4038390120d40383101e93807a420275a405d610171a807b5e016d680bb56016d4805b4d01699809a5e0168da7a2340164f40e9390564d4059310120f4038390120d40383101f1b007d6c01ed40138309e0d7c08b5b01ed6408b5702ad4c07b51016d3c0ab4b9dcd1c05b4302296e762539d492c05a4302e8ec0aa339d057c0895703a54c0594f03a52e6b14701650c0a93f03a4ec089370564bc0e92301217c0385b01215c0385301213c0384b01211c038430120fc0383b0120dc038330120bdad02e00e08d7802201207c0381b01205c0381301f17807c5d01ed2407b410260b80982201f17c07c5b01f15c07c5301ed7c07b5b01ed6807b579c8d5807b5302696c09a5301e92c07a4301e8ec07a339b857c0e95b9a855c0e95301e53c0794b01e51c0793f01e4ec0793a01e4dc079360264bc0992301217c0385b01215c0385301213c0384b01211c038430120fc0383b0120dc038330120bc0982e00e08c0982201207c0381b01205c038130229b007b589bcd5005d6e0175b405c5d01f1667045501714415b59016d4405a660169594a2549b89380596a03a5a4059660165840595603a5540485d00e1640485500e1441183e0560c808a540165000ed6e03b5b66c46d01f1a408c6501f18415b69056d866b2569a89380596e0165b40595e03a5640595203a5440e94a99c5181593e03a4c80486d00e1a40486500e1841583e0560c80481d01205408a640229300ac6001714005d6e9a15a808d6601758808c5e02b17408b5902ed4408a660229780ca5c01e9380e96a99c5980795e01e53808949012174038590121540385102e0f80b832a0117c0ac5b9f115c0ac539ecd6e7935302ed2c0ab439cc95a7124e9b457c0e95b9a455c0e95302a53c0e94b99851c1593f03a4cc0485f00e16c0485700e14c0484f00e12c0484700e10c0483f6b00f8038335dc0c80481f00e06c0481700e04eb856f02b5aeb456702b58eb246babd18c0bc5b02b14ea6366a90d7805a6ea4099a8f256a249380496f00e5ac0496700e58c0495f00e56c0495700e54c0494f6ac538039435d8508039290124954806f44819c0a85f26415c0684fa0c0966502400e07c0481702319805c5e02b1680ac5601714806b4901ad0408a4d0229140494d00e5240494500e5040693e01a4c91006602a1780a84e0175bc0ad6d02b5ac0ad6702b59405d6302319c08c6602319405c5f0171780ac5702b14c05c5202edac0bb69016d8c0bb6102ad6c0ab5302ad2c0bb4902ad0c0ab410169bc08a6d02299c08a6502297c08a5702293c07a4d02291c08a450228fc0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f0125340394b00e524049470125140394300e5040493f02e4f80393302e4c80392b01249c0586f43c19c0a85f02a15c0a84f02a1340a84798c1140683f02209c0381f01205c05d6e0175880ac6a97119808c560231540bb5902ed440bb4902ad0405a5d01695408a4d0229140495d00e5640495500e5440394900e5040b93e02e4c80d85d0361540a84d0361165646a02f1680ab6a02ed6808b4d02293408a3d00e504139400124f4039390124d40393101a0f4068350235bc08d6e02b5b408c6f0231ba6146d01717c0ac5b96d15c05c53022dac08b69022d8e6036195cd6c05b5302ed2c0ab430229bc08a6e0229b405a5f02295c08a4f02291c08a3f0125bc0496d00e5ac0396901259c0496500e58c0396101257c0395b01255c0395301253c0394b01251c039430124fdaa13e00e4cc1393200e4ac049270221bc0d86d02219c0886501617c0d85702a13c0d84701a0fc0882700e07c04817 17 131071 7 127 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4816902b675642ab854b329605242a48140266e4cd81941d2609dbcadf65b80a9395202a404d9c70ace001a473480621c9aa86b30c04180000c0000 0x5d6e0171b805c6da7917805c5901714805c5102eda40bb61a749b80496d0125940b93e02e4ca8e47002ed928e478a591a29846a016d780bb5a02ed5805b52a38d340493d00e4e40493500e4c40683d01a0d69847001718005d690175869646202f1680bb5a02ed5805b4d0124f4049350175a405d6102edb805b6d016d680bb56016d340493d0124d5190740371b405c6903719405c6101ada406b610125b4039690125940396101a4f8069324641991705603b5f11906ca8d1be6146d02b1ac05c69a8919c08c6501718c05c6101717ea145d02b16e9f457a7115405c53a6cdae8d369a68d8e99361a5cd6e95359016d4e9435102ed2c0ab430125bc0496d00e5ac0396901259c0496500e58c0396101257c0495d00e56c049570125540395301253c0394b01251c039430124fdae13e00e4cd79132a4c1be9206da4419d1806501617d1605702a13c9d04701a0fc0381f01205c08d6f0175b808d6b02b5a808d6702359808d630175880ac6f01f1ac0ac6701f18c0bb6b02ed8c08b5b022d6408b5302ad4409b4b01ed0c08a6601e97807a4e0125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b01251c039430124fc0b93e00e4cc0b9320361bc0d86702217c0a85d02215c0885501e13c0a84701a0fc0381f01205c0bc5a02ed980bb6501ed7808b5a022d5807b52a38d340493d00e4e40493500e4c40683d01a0d407c6901f1868c36202ed2a8b2620169780ba5d02e95405a520229280492d0124940682d01a0940bd6f0275ac0bd6702758c0bc5a02edbc05b6e02edae8d36a02ed9c0bb6602ed8c05b6202ed6c08b5aa2899809a5e0125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc0393101a1bc0686701a17c0685701a0fc0683d01a0dc0683500e07c04817036d9005a6c03a9a00da640169800586ca201900db7c0369f00ea780229d00ea70a181f09c07401f1a407c610369b805a5e01694808a4601a8f806a3201a4f8069320124b4049250361b8088660161791405602a1389b04601a0f80381e01205a8756f02b5ae8556702b58c06c6b01b18c06c5b01b14e84366032d780ea6f0169b80ea6b03a9a80ea674609980ea630169880da5702295806a4f01a93806a4301a9080496f00e5ac0496700e58c0495f00e56c0495700e54c0494f01a5380394301a5080492f0124b40392b00e4a4049270124940392300e4854906e44c1980a85e2681580684e00e0780481602e0b80b8220175b805d6d0171a807c6901719805c610171580ac5502ed6405b5101699805a56a0895007a4e0165740e959a0455405951012174038590121540385102e0f80b832 15 32767 6 63 11 2047 22 4194303
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf502ea16d5a9b2c6ae09ac8397aa9603910a8f837da47c826d9e6988648a551f528550054d854c034c004b814b8042922ab0258a0d310b040904030c03000006 0x1f16405a5a01f5a405d61016da807a5e01697407a5c01696809a56016956be2540169480ca4e01692814a4601690805a3d0164b4089250120b40382901209403821b0d17c07c5bb0915c07c53b04d7c0cb5bb00d5c0cb53032d1c07b43afc96ebd25302692c07a430528ec0ca3302257c0895701e53c089470224fc089370224bc0485f00e16c0485700e14c0484f00e12c0484700e10c0483f00e0ec0483700e0cc0482f6c80b8038235f00880381b01205ee456f01f5aee256701f58ee146f0171b807c6bb7d1aade467b5919807c6301718ad236bb38d8c09b5b01ed4c09b4bb28d2407b43830d0408a6f02299ea425a02295e4025602291e40246a3c91408a3f8148f9f32320125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0394901251c0494500e50c039410124fdb113e00e4cd7b13200e4ac049275401bd1d06701e17c0c85701e13c3a04db201280c847b1411ac4045af01100683f1dc0b4088270700940381f01205c05a6e02297808a4602e8f80b93e02e4c804925036096820240369b00da64a2009005e7e0179f405d7a01f5e405d760175c405d6602b5940bc690171840bc5902b14405b76016d9aba36401ed7805a7e0169f005a76a849d005a6e0169b005a669849900aa5602e9380496d00e5a40496500e5840395900e5440b94e02e508039290124940586dae41940a85d27c15687025a0009008a74a749527f02401f5b408a66a8095808a4602e8f80b93e02e4c8039290360967e0240369f00da74a1809007e7e01f9f405d7e0175f405d6e01f5a405d6201f5840bc7902f1c6b737ead8df2ad36601ed7805a7e0169f25b2760229d005a6e0169b29f266a709900aa5602e9380497d00e5e40497500e5c40b94e02e50803929012496b507d2801d6850259f00900bb74a60d7009e790279c405d7202f5a807c6e02f1a80bc6601f18805c5daacdd809b6e0169f805a7ca5c9da9527402e99ab324ea3493010a460429100494d00e5240494500e504039290124940684d01a114068259ec09007b5e01ed4805a6e02295808a3e012494068259e809005b5e016d6808b56016d480493d00e4e40493500e4c40683d01a0d409e790179c405d7a01f1b805c6a02f19805c6201717405b76026db805b46ac4d1005a7e0169f005a76a509d00ba6601693805a4c01691ab0244012534039490125140394100e4a4049250161340684501a0967902401f5f2aa27c01697008a449e009007e7c01f18005a7c01697277024aa49f28c24ca2c8f0139409d809005a6c0428d27502404e4c2aa36d022d9405b4d016d1408a69aa4986a8249a2c9040396900e5840494d012515b012e04e4880d86d0221940d84d036116ae46f0231ac07c6902319c0ac6301f18405c5f02b16ead45701714c08b6bab0d8eab35b016d4c0bb4b02ad0ea726e01697808a46a288f80496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f6bc4f8039335e84c8049250361bc0886701617d1b05702a13c9e04701a0fe840259cc0900381f01205c07d6e01f5b407c5901f14407a460268f80993e0264c80c8259c809007d6f01f5ac07d6701f58c07c6f01f1ac07c6a01f19ea546601f18c09b6b026d8c07b5b01ed4c07b4b01ed0c07a5601e91a332440268f80496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f0264f8039330264c80c86f03219c0785f01e15c0784f01e1280784701e1180683f0320967102400e07c048170175f005c780231d29e4640179f00ad7c0231b2a027c02b5b805d6d0171a405c610171580ac5502ed6405b510125740495502e4f80b9320179f005c6c01718005c5c017142a027c 16 65535 7 127 11 2047 22 4194303
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb019d7c0abc055d81aa88d520698234a839324c940a4a012383855942a020422f9126fd9b5c45ae00cf8f5ada2aa591e6e83973a8e94b146c722b95108a85c5013360013 0x7e7e01f9f405d7d01f5d407d6901f58405c7e0171f405c7c0171b807c6a01f1a407c6801718807c6101f18009b79026dc409b4901ed0408a7d0229d408a6d02299407a5a01e95807a46022916412440228f809a320125f4039790125d40397101253403949012514039410264f8099320321f40c87501e1340784ab2412007846032116c604402a0b40882501f5f005c6cb311c009b64b311e007d6901f586d446a01eda807b5e016d6805b5601ed4acc34d0228f408a350124f4039390124d40393101a0f4068354881d007d6d0171b407c6901719407c6101ada406b610229b408a650125b4039690125940396101a4f806932488199200560335f12206c07809007d6f01f5b807d6d0171bc05c6db7519c05c6501f18c05c5f01f16c07c59b7515c05c5301f146dc36bb2cda6db363b68d86d535b016d4c09b4b01ed0c08a6f0229b408a6702299405a5f02297408a5702295407a4fa9492808a4790491808a3f8188f9f42320125bc0496d00e5ac0396901259c0496500e58c0396101257c0395b01255c0395301253c0394b01251c039430124fdb313e00e4cd7e13200e4ac04927b641bed806db5c19d2106501617d1f05701e13c0c84701a0fc7802d02209c1d02500e07c04817b511c007b70026dd2d435c01ed3007e7901f9c405d7e0275ead55760175c805c720271a809c5ab3516007b6e026da809b6601ed8807b5e026d7407b5c026d6ad3359b2cd6009b56042d5410b5401ed4809b5101ed4005b4d0269a809a660269580ba550228f408a3501257403959012554039510124f4039390124d40393101a1740685a02615806855afc1500683d01a0d40682d01a09407d690171b805c62b4517809c5d016da809a4602e9140494d0125140684d01a1280984601a116be04401a0b4068250175a807c6901718405c5d01715405b6a01697408a5502692809a46012574039590125540395101a1740685501a0b40682501f9e405e710175f805d7a0175d805d720171e807b6e016db407b6c016da809b66016d96d0364016d8807b5e016d7407b5c016d6805b59016d6009b56016d56cf354016d4805b51016d4005b4d0269a809a660269580ba550168f408a3501257403959012554039510124f4039390124d40393101a1740685a02615806855af41500583d01a0d40682d01a09407d6901f58405c6e0271b409c6501718807b5e01ed4805b4d01ed2807b46016d1405b440228f408a3500e4e40393101f5a407d61026d9809b65026d6809b56b30d3408a3d0228d40493d00e4e40493500e4c40683d01a0d409d6f01f5ac09d6701f58ecd46a01f14809b6f016db809b6bb2cda809b67026d9809b63016d8807b4d0229bc08a6702295c08a4d0228fc08a3d0125bc0396b01259c0396301257c0395b01255c0395300e5057d1400124fc0493d00e4ec039390124dc0493500e4cc0393100e4ac0492701a1bc0686701a17c0685701a0fc0683d01a0dc0683501a09c0381f01205c07d6e01f5b405c6d01f19407c5901f14406b6901ad8408a6d02299408a5d02295407a4a01e91806a3e01a8c80496d00e5a40496500e5840693e01a4c807d6f01f5ac07d6701f58c07c6f03f1b807c6b01f1a807c67b2519807c6301f18806b6b01ad8c06b5b01ad4c06b4b01ad2406b4301ad0408a6f02299c07a5a01e95c07a5601e91c07a4602291406a3f01a8f806a320125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0394901251c0494500e50c039410124fc0693e00e4cc0693200e4ac0492701e1183b0440175b805d6d01f1a405c6101717407c55032da405b61016d740cb59032d5409a590169440596d0225940595d0225540485d00e1640485500e1440982e02608807d6e01f5b405c6d01f19407c5901f14405b6d032d940cb61032d640cb510269a409a610225b4089650225740895501e5280794602a4e8089360224b8099220121b403869012194038610260b80982201f5bc07d6b01f59c07d630331bc0cc6b03319c0cc6301f15c07c5301edbec736e01edac07b6a01ed9ec636601ed8c07b620269ac09a6301e96c07a5302692c09a4301e8ec09a3901e8cc07a310225bc0896701e5680795701e5580894f02a528089470225180793701e4d8089350224bc0892e0264880486f00e1ac0486700e18c0485f00e16c0485700e14c0484f00e12c0484700e10c0483f0120f40383b00e0e4048370120d40383300e0c40482f0260b8038230260880381b01205c0cd6f01f5ac0cd6701f58c0cc6f0171b80cc6b0331a80cc674851980cc6301718806b6b01ad8c06b5b01ad4c06b4b01ad2406b4301ad0408a6f02299c08a5702291c08a4501a8fc0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f0125340394b00e524049470125140394300e5040493f01a4f80393301a4c80392b01249d5106e4781980785e0321580784e01a0f80882600e078048160175b805d6d0171a807c6901719805c6101715807c55016d740cb59032d5409a590169440595d0225540485d00e1640485500e1440982e02608807d6e01f5b405c6e0171b405c5e01f16405c5201f1440cb6d032d940cb610269a409a610225b4089650121b403869012194038610260b8098220175b805d6d0171740cc55016da80cb69016d9805b61016d580cb5505296405a510165740895501217403859012154038510460b8148220335b80cd6d0331b40cc65016db805b6d016d780cb59016d480cb51032d1814a6905298414a390328c40896d0225940893d0224d40486d00e1a40486500e1840483d0120d41482e05208807d6901f58405b62026d6807a5e02696809a5601e9480ca4e05292814a4603290805a3d0224b4089250120b40382901209403821 17 131071 7 127 11 2047 22 4194303
def cc_30_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9c06401f20019000c349e18070c018600c3006180308098283bacd55ef2ae035504a942cdeda288ef9b56f5b31cbd5c64a31649111fc98d05c670228170dcc845520045 0x7e7c0239d2fe46c01f18008a7c01697005a5001f5b807d62bf117807c5902b14807c5102ad2afb26e02a98805a5e0169740aa4a02a9180495d0125540492d0124940682d01a09407c6cbd91b2f53600121b00386001f18005a60032582f946e02b1b6f846c01f1a40ac6502b18807c6101f182f726d0329a6f42650329840596e0165b40595e0165480a94a02a5180a92abcc4980486d00e1a40486500e1840481d0120570357e02b5f70157c01f5e40ad7502b5c807d7101f5c00ac5ac00df80ab7dbfcdf008b7a01ede407b78022dd80ab75022dd00ab7201edc407b70016db80ab6d016db00ab6abf4d980ab65be8d9005b6202ad3405a7e0169f405a6e0169880aa5a02a95808a3d02a8e80aa360228d408a340125f4039790125d4039710124f4039390124d4039310124b40492501a1f40687501a0f40683a02a0d806835bc80d00682d01a09407b6803b1f007c780371d2f00440339f00ae740339c008a7c2e01d00dc6f3091b40dc6b01f1a40dc670371940dc6301f18405c5fbbd16eee45701714c06b6b01ada406b6301ad8406b5b016d4c06b4b01ad0c05a6f0169b405a5f02293c08a4701a8fc0496f0125b40396b00e5a4049670125940396300e5840495f00e56c0495700e54c0494f00e52c0494700e50c0493f01a4f80393301a4c80392b01249c08866494158b704601a0f80882600e07b3f46fce11b408c6bb7d1a408c6797d19737463cd918405c5fcc116f2145701714c08b6b858da71d363c58d871135b016d4f0434bbc4d0c05a6f0169b805a6d01697c05a5e01694808a4fa9892808a4790891808a3f81c8f9f52320125bc0496d00e5ac0396901259c0496500e58c0396101257c0395b01255c0395301253c0394b01251c039430124fdb413e00e4cd821320124b40392b01249c049250361beed06d02219c3d06501617d240573c413cb604701a0fc7902d02209c1f02500e07c048170175bc05d6e0175ac05d6701758c05d620171bc05c6e0171ac05c6a01719c05c6601718c05c62016dac05b6301ed6c07b5301ed2c09b4901ed0c07b410125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0394901251c0494500e50c039410124fc0993e00e4cc099320161bc0586701e17c0785701e13c0784d01e11c0c84501a0fc0381f01205c05d6f0175b805d6b0175a805d6701759805d6301758805c6f0171b805c6b01719c05c6301718805b6b016d8c0ab5b02ed640ab5302ad440ab4b02ad0c05a660125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b01251c039430124fc0b93e00e4cc0b9320161bc0586702a17c0a85d02a15cb405502a13c0a84701a0fc0381f01205c05d6f0175ac05d6701758c05c6202f16805b63016d880ab5f01ed780bb5b02ed680bb5702ed580ab5301ed4805a660125bc0396b01259c0396301257c0395b01255c039530124fc0b93e0124f40493c00e4ec039390124dc0493500e4cc0b93200e4c4039300161bc0586701a17c0685701a0fc0683d01a0dc0683500e07c048170175bc05d6b01759c05d630171ac05c6301b16c06c53016d9805a6f0169b80aa5f01e9780ea5b03a9680ea572d09580aa5301e94806a4f01a93806a4301a9080496f00e5ac0496700e58c0495f00e56c0495700e54c0494f01a5380394301a5080492f0124b40392b00e4a4049270124940392300e4840586e0161980a85e2cc1580684e00e078048160175b805d6a01759805d6203b1780ac5d02ed640bb510169980596602a5780a95d02a5380e94902a5080a941012174038590121540385102e0f80b83201717c05c5b01715c05c53016d6c05b5302ed2c0ab430169580595f01655c0595302a53c0e94bb9c51c0a9430564fc0e93301217c0385b01215c0385301213c0384b01211c038430120fc1183e00e0cd8003201207c0381b01205c038130175bc05d6b01759c05d630171ac05c6302f16c0ac53016d9805a6ebac97aea256ba49380496f00e5ac0496700e58c0495f00e56c0495700e54c0494f046538039435fc5080392900e4a0049250124900586f01619c0a85f2c815c0684fba0096e602400e07c048170179f805e7d0175e807d790175d805d7101759807d650171f805c7a0171d805c7201719807c658e919009b69016d8409b4901ed0405a6d02299407a5a01e95807a4602a91409a3e0268c80496d00e5a40496500e5840494d00e5240494500e5040993e0264c80586d0321940784d01e12807846032116c304402a0b40c82501f9f005c5c01f9f807e7d0175f805d7d0175b807d6901758807d61b8d1f807c7d8f51f005c6e01f1aadd46601718809b79026dc409b4901ed0408a7d0229d407a5a01e95807a4602a91409a3e0268c80497d00e5e40497500e5c40494d00e5240494500e5040993e0264c80c87d0321d40784d01e12807846032116c204402a0b40c8250179f805e7d01f5e405d710175b407d650171e807c7901f1e005c760171c805c710171c005c6601f19626464026da405b61026d2407b410169f408a750169b408a6501e96807a5601e91808a450228f809a320125b4039690125940396101253403949012514039410264f8099320161b40c86501e1340784a03e12007846032116c704402a0b40882501717c07c5b01f15c05c53016d7c0cb5b032d5c07b4f01ed1c07b4302696c05a5301e92c07a430268ec09a3301657c0895701e53c079470224fc089370224bc0485f00e16c0485700e14c0484f00e12c0484700e10c0483f00e0ec0483700e0cc0482f0260b8038230260880381b01205c05d6f01f5ac07d6701758c07c6789919807c6501f17c07c5e01f17409b6b016d8c07b5b01ed4c07b4b026d2407b4301ed0405a6f02299c07a5f01e96807a5701e95807a4701e91808a450228fc08a3e0268c80496f00e5ac0496700e58c0495f00e56c0495700e54c0494f0125340394b00e524049470125140394300e5040493f0264f8039330264c80392b01249c0586f03219c0785f01e15c0784f01e1340784a01e11c07846032116e004401a0fc0a82d02209c0882500e07c04817 17 131071 7 127 11 2047 22 4194303
def cc_30_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e8b14a61e2c3c0850b041a0803d4f6166ba21720ae40581285ad02220403a987500e029b8236826d00da017ce2f805a1449b07860f0010381a1800d 0x1f5e00ad68c7d1f00bc700229732057d0235e408d7502f5c408c7a0231e31446a02ad7b0b35ac78d580ab52022d3405a7e0169f405a6e01698aac25a02295808a4d02293005a3e0168f405a3c0125f4039790125d40397100e504139400124f4039390124d4039310124b40492501a1f40687501a0f40683501a0b406825026df00ab74026dc008a7c6185000bc6cc251931b35c01ed318515002b9e007b6cc24d600bb500229b18414002b5a80ad69c251780bc5dc4cdab1825e0229740495d00e5640495500e5440494d0125140685d01a15405d6f02f5af1c56701758f1246a02ed7c07b5ec68d6f0735ac64d5f1735602ed4c07b52022d3405a6f02297c08a5702293405a3f0168f40496f00e5ac0496700e58c0495f00e56c0495700e54c0394160c5000493f0124f40393b00e4e4049370124d40393300e4c40392b01249c0586f01a19c0685f01a15c0683f01a0f40683701a0d40682700e07c048170179f30a460c3516009b6c02eda009b64c18d600ab500229100bd690175870a35ac4cd5810a4a04291808a4500e52403941c555f409d7995d5d409d7102f5a405d61c511cb1247001718b0c45a02ad7b0535a042d580ab52016d3405a7e0169f405a6e01698aab25a91495810a3a0428d808a350228d00497d00e5e40497500e5c40493d00e4e40493500e4c40492d0124940687d01a1d40586d01a1940683d01a0d40682d01a09407d7c022de008b740228f30d46ac3d16b0636a02ed9808b5a02ad3408a3d0228d40393900e4c40683d01a0d70d57c0275c009c7cc291c005b44026df005a3c016d130a46a016db805b6202ed5b09355c20d3405a3d0168d40493d00e4e40493500e4c40683d01a0d70657c0275c008b78022dd008a34c415f80bd7dc395f007d7902f5d40bd7201f5c409d70c311a80ac5202edf809b7d026df008b7a02ede408b78022dd809b75022dd30b37202edc707370016dbb0536a02ed9805b6202ad3405a7e0169f405a6e0169880ba5a02e9580ba3e0228f408a3c0228d40ba320125f4039790125d4039710124f4039390124d4039310124b40492501a1f40687501a0f40683501a0b40682501f5f008b78022dd2fc3640228d2f903402adaafe366c08d580ab5502ad3408a3d0228d40393900e4c40683d01a0e80a83601a0d6f803401f5f005d6001697005d6e01758808c5501697405a5501257403959012554039510124b40492501a17406855 15 32767 6 63 11 2047 22 4194303
def cc_30_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc03f48ff382f282f103e695c249a24076d7748474806c906c806809493e470444063a14380438002c182b81278827802682268025032500208902bc00050000 0x308460c3d16008b5802f16805b6e02eda80bb66016d8808b5ac20d3408a3d0228d40493d00e4e40493500e4c40683d01a0d708468c7cd500dc5430c19008c6430c170bb0440175b80ed6a03b59805d6202315406b5901ad4408a5d0229540495d00e5640495500e5440693e01a4c80586e30c178bf04601a0f80882601205805d6f0175baa356701758c05d620171bc0ac6bccd1ab2e467cb519805c6302315c08c560231571536b016d8f3e35bcf4d673c353c1cd440bb4bc38d240ab43c04d0405a6f02299c05a5f01697408a5701695408a4f02293408a4702291408a3f0125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b00e5240494700e50c039410124fdb513e00e4cd8b13200e4ac049270161bd27067cec17cc205dce815f3905502a13cf504d2f811cba04501a0fc0882700e07c0481702b5f408d7a01f5e407d780235d808d750235d00ad6acb159808c7e02b1f66147c0171b805c6202317808c5d022de40bb7102ed640ab5102ed240ab410169f805a7d0169b805a620229740aa5a02295808a5502295005a4d02a92808a4601691405a440228f80aa320125f4039790125d40397100e564039510125340a94a00e5240394802a518049450125100394102e4f80b9320124b4049250361f40887502a1740d85502a1340d84502a0b4088250175bc07d6b01f5a807d67ca959805d630171bc05c6e01f19c05c6301718807c5f01f17807c5d026dac05b6301ed6c09b5901ed4c07b5101ed2c09b4901ed0c07b410169bc08a6701e97c07a5d01e96807a5701e95808a5591c95005a4f01693407a4a01e91c07a4601691405a440228fc09a3e0268c80496f00e5ac0496700e58c0495f00e56c0395901255c0395300e5440494f0125340394b01e5280394900e5200494701e518049450125100394300e5040493f0264f8039330264c80392b01249c0586f03219c0785f01e174078570321540784f01e134078470321140683f02a0b4088270320940381f01205c07d7c0231e008c7402291005d6e01758805c6602b1973445602b1540bb4902ad0408a4d0229140394900e5040b93e02e4c80a84dcc81173257c01f5c00ec7c0231e008c740331c008a44bc01f00a82ccd55f80ad7dccd5f007d7902b5d40ad7201f5c407d700175b805d6d02b59405d6202b1f408c7a01f1e407c780231d80ac750231d005c6602b19405c5e0171740bb7902edc40bb69016d840bb4902ad0405a7e0169f405a6e0169880aa5a02a95808a4d02a9280aa4602291408a4402e8f80aa320125f4039790125d4039710125b404965012534039490125140394102e4f80b9320124b404925bbc1f44107502a1373104502a0b4230250239f008e7401f1b008a7c0235d005d700175b00ac6801718008a7c02b5b805d6d02319405c6201717805c5da7915405c52c18da729361c9c9b808a6d0229972526200e5a4039610464f98a132c8c1b4bc06501f9f008e749711b008a7c01f5b805d6dcad1b807c6d01717805c52026da409b610229b408a6501e92805a460268f809a3200e5a40396101e528079460264f8099320321b40c86502a0b40c8256245032957c0275c00bb7c01ede008b74026dc008a3c62050008d74c9cd732546c0229f00492401f9f00ee780239d00ce70c8d1b00cc600229f03f06408809007e7e0239f407e7c96d9d808e750239d23167202b5f805d7d0171f805c7dcbd1bb2e46dcb51b007c6996d1972c46201f1872a4600171780ac5901714805c51c14de728371864da71c361c989f808a7d0229f008a75c909c805a6e0169b405a5e01694aad24a91891a0a23e7d88c80497d00e5e40497500e5c40496d00e5a40496500e5841193e61c4c80492d0124972207d3001d6ee06d0f81940585d4981547a02d0840971b46801eda00ab5cc7cd5013940 16 65535 7 127 11 2047 22 4194303
def cc_30_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc580c1cfb72bb4c9b14eb140ad50a1af93b883ff83427f8f7e4574e66d5e69ce5bb95b80584d50de41fc41c03f4a323530c526a9268025061a2c10670f05003c 0x16da805b6602ed5810b55d78d3405a6a01699808a3d0228d40493d00e4e40493500e4c40683d01a0d405d6d01f5a40bd6501758405c7a0171ab5f46802b14805b7e016de805b76016dc805b6e016db405b6c016da80bb69d74da005b66026d9409b64016d8805b61016d800ab4d0169e805a760169980ba650228f408a350125b403969012594039610124f4039390124d4039310161b40686501a0f40683502b5b805d6d01f16405c5102ad2805a5602a9540495d01255405d6d01759405c6d02ad2808a6d02299405a5a0169580496d00e5a40496500e5840686d01a19405c5d01f1640ac5501714405a5d032967592550169440596a0165980595602a5540485d00e1640485500e14405d6d01f5a40ad650175840ac5a016df805b7d016df005b7a016dd80ab75d6cdd005b72016db805b6d016db005b6a01eda407b68016d980ab65d68d9005b62016d8405b6002ad3405a7a0169d805a6602a99408a3d0228d40496d00e5a40496500e5840493d00e4e40493500e4c40586d01a1940683d01a0e80a83601a0d7580340171bc05c6b01719c05c6303717c0dc5d03716c07c5903715cce45503714c07c51016dac05b6301ad6c06b5901ad4c06b5101ad2c06b430169a805a6701699808a5702295408a4f02291c06a3f0125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b01251c039430124fc0693e00e4cc0693200e4ac049270161b80585e32c1180683e022098048160171bc05c6b01719c05c6301717c05c5d01716f6845901715f6145501714c05c51016dac05b63016d6f60359016d4c05b51d70d2f573430169a805a6701699805a5701695b4e25502293c08a470228fc0496f00e5ac0496700e58c0495f0125740395b00e564049570125540395300e5440494f00e52c0494700e50c0493f0464f8039336344c80392b01249c0586f01619c0585f01617405857d58154f604f32811c0683f02209c0381f01205c08a74d2491005c6d02eda408b6102299805a5602a9180ba3e0125b40496502e4f80b93200e4a40886d0361940d825022df00ca7c0369d027034d100900ae7e0179f405d7e0175f405d6e02b5a405d620175840bc7902f1c75437ed4cdf005b6e02ad580bb4eb749fa2627c96c9d808a7401699807a5ed309700aa56d209500ba4e0125f4039790125d40397102e5380b9420124d4039290124975207d3201d426035d0c0940ae790179c405d7202f5a80ac6e02f1a80bc6602b18805c5d016df80bb66042d1810b440169d809a6e02e99b4625c04293808a4c01253403949012514039410124d4039290124940684d01a1140683501a09405c6a01ed780bb5a02ed5807b52022d340394104e5000493d00e4e40493500e4c40683d01a0d408c6f9851b408c6b01f1a408c6702319408c6301f18405c5f01716c05c5701714c08b6b022da408b63d3cd8405b5b016d4c0bb4b02ad0c05a6e01697808a460228f80496f0125b40396b00e5a4049670125940396300e5840495f00e56c0495700e54c0494f00e52c0494700e50c0493f0464f80393304e4c8049250221bc0d86d02219c0886501617c0585702a13c0d84701a0fc0882500e07c0481701f5b805d6dd351b807c6d01717805c5201e91809a3e0264f80993201e1280784603209405c5f01f16c07c5701714c05b5f032d6c0cb57016d4c09a5b01694c07a4b01e90c09a3b0268cc0485f00e16c0485700e14c0484f00e12c0484700e10c0483f00e0ec0483700e0cc0482f0260b80382302608805d6f01f5ac07d6a01f59f4c56601758c05c6f0171b807c6b01f1a807c6789919805c6301718809b6b016d8c07b5b01ed4c07b4b026d2407b4301ed0407a5601e91809a3e0125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0394901251c0494500e50c039410124fc0993e00e4cc099320161bc0c86701e17c0785701e13c0784d01e1280784701e1180c845d2c1100683f0320940381f01205c0ad6e0175b405c6e0171780ac5901714805c51d249b80b93e02e4c805d6f0175b80ad6b02b5a80ad6702359805d6301758805c6f02b1ac0ac6a02b19f4846601718c0bb6b016d8c0ab5b02ed640ab5302ad440ab4b02ad0c0496f00e5ac0496700e58c0495f0125740395b00e564049570125540395300e5440494f00e52c0494700e50c0493f02e4f80393302e4c80586f4a819c0a85f02a1740a8573181540a84f02a11c0683f00e07c0481702b5a405d6102f1680bc560428d805d6f02b5ac0bd6701758f4646a02edac08b6a02ad7c07b5e02ed6c0bb5a02ed5c0bb5602ad4c07b520125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc039310161bc0686701a17c0685701a0fc0683d01a0dc0683500e07c04817036df00ca7c03a9e008a740329c34407c0175bc0ad6bd0d59c05d6301b1ac05c6301b16c06c5303699c08a6602a97c07a5e03a96c0ea5a03a95cc625602a94c07a5201a93c06a4e01a90c06a420125bc0396b01259c0396301257c0395b01255c0395301253c0694e00e50c069420124bc0492d00e4ac0392901249c0492500e48c039214a41980a85e0175bc0ad6bd4559c05d63d411ac05c6302f16c0ac53016dba4835682cd3b4e266d2897b47256d149380496f00e5ac0496700e58c0495f00e56c0495700e54c0494f6dc538039436305080493500e4a4049250161bd2806702a17cc505701a13c24035d080940381f01205f1b47001edc005b6c02ed9008a340235f80ad7d01f5f005d6e01758808c7a0231e408c780231d808c750231d00ac71cd51ab2f46602315808c55022de720371d00d670b351c40d27033410169f805a7d0169b805a6201697805a5d01697005a55ab894808a4dab892808a4602291408a440228f9f82320125f4039790125d403971012574039590125540395100e524039416d84f8139320124b4049250361f4088750361740d8550361340d8450360b408825 16 65535 6 63 11 2047 22 4194303
def cc_30_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc45e5cab2e00b6e04a7ded2a2a55811035830a3ee55b97cd3136548b2a01861ec3005c4aae2017002ae144e121f2fcb6865a022cc094444a10245172201087140f68000f 0x5d6f01f59c05d6301f16807b67e00d9807b6501ed7c07b5e01ed7407b4d0169bc0aa6b02a99c05a6301e97c07a5b01e95c07a5301e8fc07a3d01e8ec07a370228d407a330125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc039310124bc0392b01249c039230161bc0686701a17c0685701a0fc0683d01a0e80683701e0d806835dfc0d00682f01a09c0381f01205c07e7e01f9f405d7d01f5a407d6101f16805b7e016df405b7c016db807b6a01eda407b68016d8807b6101ed8007b4dde4d300aa7d02a9d40aa6d02a99407a3d02a8e40aa3501e8c40497d00e5e40497500e5c40496d0125940493d00e4e40493500e4c40687d01a1d40683d01a0e80683801e0d806835dd40d007d6c0175800aa780229d2fb25402b5f2fe47c0229b00aa6001f5bc07d6e01f5b405c6f0171b405c5f01f16c07c5901714c07c51de4d2b7c26f0229b40aa6bdec99c08a6502a98c05a5fd6c9740aa5bbf495efa25501694c07a4f02a92c0aa4701e90c0496f0125b40396b00e5a4049670125940396300e5840495f0125740395b01255c0495500e54c0494f00e52c0494700e50c0492f00e4ac0492700e48c0686f01a1b40686701a1940585f01a15c0684f01a11c0682f01a09c0381f01205c07d6e01f5b407c5901f14409b5d026d540aa5d02a9540495d01255407d6f01f5ac07d6701f58c09c6f0271ac09c6702718c07b6f01edac07b6a01ed9f7936601ed8c0aa6f02a9ac0aa6702a98c07a5f01e96c07a5701e94c09a4f02692c09a4702690c07a3f01e8ec07a3701e8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f00e4ec0493700e4cc0492f00e4ac0492700e48c0686f01a19c0685f01a15c0684f01a11c0683f01a0e80683701e0d80682f01a09c0381f01205c0ad6f01f5ac0ad6701f58c08b6f016db808b6b02ada808b67022d9808b63016d8808a6f02a9a808a6702299807a5f01e97807a5201e8fc07a3e01e8f40496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40492d00e4ac049270124940686f01a19c0685f01a15c0683f01a0f40683701a0d40682700e07c048170175b805d6d01f1a405c6101f1540ca6901698405a5d01a9640ca550165b40a9650165740a9550121b404865012174038590121540385101f5b807d6d0171b407c5901f14407b4a0169b406a6501a9840ca590329440a96d02a5940a95d02a5540486d00e1a40486500e1840485d01215407d6f01f5ac07d6701f58c07c5a032dbc0cb6b032d9c0cb6301e9bf7626e01e9ac07a6a01e99f7526601e98c07a6201e9340a96f02a5ac0a96702a58c0795f01e56c0795701e54c0a93f02a4ec0a93702a4cc0792f01e4b40792b02a4a40792702a4940792301e4840486f00e1ac0486700e18c0485f00e16c0485700e14c0483f00e0ec0483700e0cc0482f0120b40382b00e0a4048270120940382300e0840481f00e06c0481700e04c05d6e0175b405c6a01f1a405c6601718405c5601f15405a5d01a9640ca550165740a95502a52407941012174038590121540385101f5b807d6d0171b805c6d01717807c5901714807c510329b406a6501a9840a96d02a5940486d00e1a40486500e18405d6e0175b40cc550169a80ca6901699805a610169580ca550165777115501217403859012154038510335b80cd6d05b1b80cc6d05b1b005a6e0169b405a5e03296405a520329476f16dbd05940c92ddb04940486d00e1a40486500e1840482d0120940aa60016dbb6d36abd0d9805b6202ad680ca6adb09980a96abcc5980795e01e5480c93e02a4f40c92e02a4880a9200120f4038390120d403831dcd17c07c5bdc915c07c53dc097c0ca5bdb895c0ca53d6057c0a95bbc855c0a95301e53c0a94b02a51c079430324bc0a92bdac49c0a92301217c0385b01215c0385301213c0384b01211c038430120bc0382b01209c0382301207c0381b01205c03813e0d5bc07d6be0959c07d63de116b8136f016db807b6bdf8dab7d367de8d9807b63016d8b7834dd5c9bc0aa6bbc499c0aa6301e97c0aa5b02a95c07a5301e8fe0c23d02a8ec0aa37ddc8d407a330125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc039310124bc0392b01249c0392301a1bc0686701a17c0685701a0fc0683d01a0e806837dd00d806835da80d00682f01a09c0381f01205c05d6f0175b805d6b01759c05d6301758805c6f0171ac05c6a01719c05c6601717c05c5e01717405b6b016d8c07b5b01ed4c07b4b026d2407b4301ed0405a6f01699c07a5f01e97407a5702295407a4f01e93407a4702291408a3f0125bc0396b01259c0396301257c0395b01255c0395301253c0494d00e52c0394901251c0494500e50c039410124fc0993e00e4cc0993200e4ac049270161bc0586701e17c0785701e13c0784d01e11c0c84501a0fc0882700e07c04817d791c010b54d791e00bc5a016db805b6a016d9805b62016d6b5e34d0169a805a660228f408a350124f4039390124d40393101a0f40683533c1d005d6d0175a405d6501758405c6d01ada406b610229b408a6501696805a560125b4039690125940396101a4f80693233c198058563341180683e0220980381e0371f0cf06c0175bc05d6d01759c05d6501758c05c6f0171b805c6d01717c05c5e01716c05c5701714c05c52d9cdaf5d369d98d8f65361016d6c05b5302ed2c0ab430229bc08a6d02299c08a6501697c05a5a01695c05a5602293c08a4d02291c08a450228fc0496f0125b40396b00e5a4049670125940396300e5840495f00e56c0495700e54c0494f00e52c0494700e50c0493f0464f8039336384c80392b01249f6406fd8c1b7620673381940585f01615c0a84f33011c0683f02209c0381f01205c05d6f0175ac05d6701758c05c62d7d1680bb5f01ed7810b5bd74d6810b57042d580bb5301ed4805b4d0169a805a6701699808a5f02295c08a4d0228fc08a3d0125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc0393100e4ac049270161bc0586701a17c0685701a0fc0683d01a0dc0683501a09c0381f01205c05c6e01718807b5e02ed7410b5501ed4805b4d01ed2805b46016d1405b440169a805a6602293408a45 17 131071 7 127 11 2047 22 4194303
def cc_30_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xad13d5c1aae0154069667ca8165009240888144302218010c0084c2c2209d774cfb867c0324358d0ac6806006ab0a14428931e3c1b166f4a718412517d1868ac251e0025 0x7e7e01f9f405d7e0175f405d6e01f5a405d6201f5879f472e5d1c39d46a01f14805b72016dc405b70016db809b6d016db009b66026d9409b64016d8807b4d02e9f40ba7502e8f409a350125f4039790125d4039710124f4039390124d40393101a1f40687501a0f40683501f9f005c700171b007b7001ed7005b440171500bb74026db39c364c28d7009b540175bc09d6b0275a79d56701758c09d610171bc05c6e0271b79946b02719c09c6501718c05c62026d7c07b5e042d779935b042d5c10b55026d4c07b52016d3c05b4d026d2c07b4a026d1c09b46016d1405b44e64d0c05a6f02e9af0c26701698c09a5f02e96c0ba5702694c0ba4f02692c09a4702e90f9b23f02e8ec10a3702e8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0494f00e52c0494700e50c0493f00e4ec0493700e4cc0492f00e4ac0492700e48c0586f01a19c0685f01a15c0684f01a11c0683f01a0dc0682f01a09c0381f01205c05c54026dd010b64016d7007b4c0275f009d740271d010c640275a409d610271b409c6602719407b6a00e524039410279e409e71e655e809d620171f809c7d0271f009c760271d409c740171c809c5d026dd809b75026d9810b65042d939835de5cd7005b4e016d3405b4c02e93409a490269140ba4102e8f40ba3501253403949012514039410124f4039390124d40393101a1340684501a0f4068350275a409d6102719809c6504315810c5500e5240394102edd394364e4cd700ba4802291008a3c02e8c005d6f0275ac09d6901758c09d61026d9c09b66026d9410b57042d5810b55e54d3405a6f02e9af0526701698c09a5f02e96c0ba5702694f9223f0228f40ba3be448dc08a3502e8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40492f00e4ac0492700e48c0586f01a19c0685f01a15c0683f01a0f40683701a0d40682f01a09c0381f01205c09d6f0275bb8a56d01718c05c6101717c09c5d02715c09c5501714c09a6f0229b409a6b02699c08a6502698c05a5f02e96c0ba5701694c09a4f02692c09a4702690c0496f0125b40396b00e5a4049670125940396300e5840495f00e56c0495700e54c0494f00e52c0494700e50c0492f00e4ac0492700e48c0686f01a1b40686701a1940585f01a15c0684f01a11c0682f01a09c0381f01205c09d690171ab8e452016db805b6d026d9409b4d02e8f409a350124f40493501a0f4068350275a405d610171b805c6d02719409d6901758405b66026d978b34d0228f408a350124f4039390124d40393101a0f4068350279e405e710175e809d620171f805c7d0171f005c7a0171d809c750271d009c5d016df805b7d026d9805b65e34d9005b5de30d7009b4e016d378a34c02e93409a490269140ba410168f40ba3501253403949012514039410124f4039390124d40393101a134068450160f4068350275a409d61022d9808b65026d6809b560229b408a6502696808a560228f408a350124f4039390124d40393101a0f40683501a0b40682502717c09c5b02715c09c5303697c0da5b03695c0da5301a93c06a4b01a91c0895f02255c089470224bc0692701217c0385b01215c0385301213c0384b01211c038430120bc0382b01209c0382300e06c048170275bc09d6b02759c09d63022dbc05b6e022daf8836a022d9c08b66022d8c05b620229bc08a6702696808a5702295808a3f0228f808a3d0125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc0393100e4ac0492701a1bc0686701a17c0685701a0fc0883e01a0f78703c01a0dc0683501a0c80682d01a09c0682500e07c04817e815bc09d6be7959c09d63e691ab78452026dbc05b6ee58daf9036a026d9f8f366e24d8c05b62de0d375c26f02e9af0426702e98c09a5f02e96c0ba5702694c0ba3f8488f409a3b0268df8623502e8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40492f00e4ac0492700e48c0686f01a19c0685f01a15c0683f01a0f40683701a0d40682f01a09c0381f01205c05d6a01f1a405c6101ed2808a5d0229540495d00e5640495500e5440685d01a15405e7e0179f405d7a01f5e405d760175c405d6601f59407c5a016de805b76016dc805b6601ed978436401ed3405a6d02a9940aa5901e94407a3d02a8d40496d00e5a40496500e5840493d00e4e40493500e4c40586d01a1940683d01a0e80783601a0d77303401f9f807e7d0175f805d7d0175b807d6901758807d6101f16810b7e01edf410b7c016db807b6a016d8807b4d02a9f40aa7501e8f40aa350125f4039790125d4039710124f4039390124d40393101a1f40687501a0f40683a01e0d806835dc80d005e7e0179f407d790175c407d6501f16805b7a01ede407b78016dd805b72016dc405b70016d9807b65e00d9007b4d0169f40aa750169b40aa6501e8f40aa3902a8d407a310125f4049750125b403969012594039610124f4039390124d4039310161b40686501a0f40683a01a0e00783601a0d7760340171b405c5101ed2808a6d02299405a5d02a9540496d00e5a40496500e5840495d0125540686d01a19405c5f01f15c05c5301697c06a5b03295c07a4f01a91c06a4301657c0a95b02a55c0595301e53c0794b01e51c0794302a4bc0a92b02a49c0a92301217c0385b01215c0385301213c0384b01211c038430120bc0382b01209c0382301207c0381b01205c03813 17 131071 7 127 11 2047 22 4194303
def cc_30_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc50261823070b6fa8a91dd48029a154b04a1094b4aa540d250a9182442960f24ef3177803a829c420d41c5a5fa6ec8f97c7a053d001e010ae84500e1a5b856f802520002 0x435b010d640271d010c640275a409d6104317410c5604315405b5a00e5240394101ed3008b44026d0008a4c02e90009e790279c405d72e655a809c6e0431b410c6c04319810c6504319009c6201717409b76026dd409b74042d9810b65ef8d77bd35c026d3809b4d01ed33b424d02e92410a4502e9065523def08d40494d00e5240494500e5040493d00e4e40493500e4c40684d01a1140683d01a0d405d6301758809d610271ac10c6a0271a410c6704319805c6302718410c5f04317b8a45d0169bc0ba6b04299c05a6304297c08a5d02e96c10a570229540ba5302693c0ba4b02e91c09a430125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0394b01251c039430124bc0392b01249c039230161bc0686701a17c0685d01a15c0685501a13c0684701a0bc0682700e07c04817ee518809c5a01ed7809b5d042d5405b4d02e8f40ba350124f40493501f58407b5e026d7410b5501f58405c6202716807b5e026d6809b56016d3414a3d01a8d406a3102e4f40a93902e4d40a9310120f4038390120d40383101f9c405d720275a807c6e0271b407c6c0271a809c6604319410c6401717410b76026dd7b8374026db809b6d026d77b735c042d3809b4de28d300ba4d02a9240ba4502a90409a3d02e8d40494d00e5240494500e5040493d00e4e40493500e4c40684d01a1140683d01a0e80983601a0d7b60340271b39446401ed3009b44022d0008a3402f9e005e7002f5e30a468e7116007b6c026d900bb60e50d600bb5002f1d010a5802295010a4402f9e40be710175cb9b56a02f1bbb446a0431980bc620171740bb7602edd40bb74026dba5536aeccd9809b62ec8d771235c04292810a4804291808a4502291010a360428d40494d00e5240494500e5040493d00e4e40493500e4c40684d01a1140683d01a0d405d6e01758809b6a026d9808b56022d540ba6a02299808a5d02295408a3d0228d40493d00e4e40493500e4c40683d01a0d405d6f02f5ac10d6701758c08b5f01ed7808b5bec0d6808b57022d5808b5301ed4810a6a02299c08a6602297c08a570228fc08a3e0228f40496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40392b01249c0586f01a19c0685f01a15c0683f01a0f40683701a0d40682700e07c0481701f5a407d61eb91880bc5a02ed680bb56016d3410a360124f40493502b5a40ad610171880bc5a02ad780bb5a02ed580ab52016d341593d01a4d4069310120f4038390120d40383102b9e40ae710175c80bd6a02b1b80bc6a02f1980ac6201717410b46042d1010a76eb49d009a6e02e99b4625c04293808a4c012534039490125140394100e4a40492501a1340684501a097ac0240175bfc556bf115a7c156701758fc056101718b9a45a042d7fbf35eeecd6f9035a042d5fba356ed4d4f7e352016d3405a6fd409af1126701698ed225fac896e542578dc94fb123f8588f410a3b0428dfaf235eac8cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40492f00e4ac0492700e48c0586f01a19c0685f01a15c0683f01a0f40683701a0d40682f01a09c0381f01205c05d6f0175b805d6d016dac05b6a016d9c09b66016d8c05b57026d5805b55016d3407a6f0269ac09a6701e98c07a5f02696c09a5701e94c05a3f0168ec05a370168cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0493f00e4ec0493700e4cc0492f00e4ac0492700e48c0686f01a19c0685f01a15c0583f0160dc0682f01a09c0381f01205c05d6f0175b805d6701758c05d6201719c05c6601717c05c5e01717405a6f0169ac05a6701698c07a5f01e97407a5b01e95c0aa5501e94c07a4f01e93407a4b01e91c08a4501e90c0496f00e5ac0496700e58c0495f0125740395b01255c0495500e54c0494f0125340394b00e524049470125140394300e5040492f00e4ac0492700e48c0586f01619c0685f01a1740685701a1540684f01a1340684701a1140682f01a09c0381f01205c05c5c0171400ba680229925324402b9e3a646c0229700ba500175ac05d6a0275a405c6f0171b805c6b0271a405c6301718805c6101717c05c5e01717405b6a0169bc05a6b01699c05a63e9c97c08a5d02e96fa52570229540ba5302693ed024d02e92c0ba4794891409a430125bc0396b01259c0396301257c0495d00e56c0395901255c0495500e54c0395101253c0494d00e52c04947012514039430124bc0392b01249c039230161bc0586701a17c0685d01a15c0685501a13c0684d01a11c0684501a0bc0682700e07c04817016db805b62022d5808b5502297408a550168f405a350124f4039390124d40393101a0f4068350175bc05d6b01759c05d63022d7c07b5e022d6fa335a022d5c08b56022d4c07b520169bc05a6e01698808a5fac496808a5702295805a3f0168f805a3d0125bc0396b01259c0396301257c0395b01255c039530124fc0493d00e4ec039390124dc0493500e4cc039310124b40392b01249c049250161bc0586701a17c0685701a0fc0683d01a0dc0683501a0b40682701a0940381f01205c05d6f0175afa956901759c05d6301758405c6a016d7fa835e016d6c05b5a016d5fa4356016d4c05b52016d3405a6f0169ac05a6701698ece25fabc96e512578d494c05a3f0168f405a3b0168dfa22350168cc0496f00e5ac0496700e58c0495f00e56c0495700e54c0493f0124f40393b00e4e4049370124d40393300e4c40492f00e4ac0492700e48c0586f01619c0685f01a15c0583f0160f40583701a0d40682f01a09c0381f01205c05e7e0179f405d7a01f5e405d760175c405d6602759405c7a0171ab8c46801f14805b7e016df405b7c016de805b76026dd409b74016da809b69e28da007b4d0169b40ba6502e96409a5102e8f409a350125b403969012594039610124f4039390124d4039310161b40686501a0f40683501f9f009c64 17 131071 7 127 11 2047 22 4194303
def cc_30_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9901645bd9100e43029080a40838fc0e3d048f00a29a581329f996790adc0c766b317845582bd47b24e86d12503f2acdc4133a6cb5b2223686eb4150d45302142143ca807ee8003f 0x3e03740114f800e4a0024923df024019ade01f5b402e37805c6d00b8be03316c02e29806b6b00d6d201ad8c035b0806b5b00b6a601ad2c035a1be526f0114daf8c9adf1133808a657bc4c601697da912db2225700b4a603293d5a925a5924701948601a8fc0351980496f0092da00e5ac01cb48049670092ca00e58c01cb080495f0072b601255c01ca980494f00729601251c01ca180493f00d27c00e4cc0349900492f00725601249c01c918d906626e0ac3481180341f04f02600703cf689e00453a0da07c01dcf80229d02d9320e50247b46f80229d0720120bc47c0114d83801f02d1ba00da7c0072500124900663e00fb7c019afc0335f4066be00cd6e019ada03f1f807e3e80fc7c00b8dc0171b402e2f00cc5900b8a4033144035bc806b7100d6d201ad85ee13e8602757b64daf649a5ec132bd72610092fa00e5e4024ba8039710092da00e5a4024b280396100d27c01a4c9eb03f3d606e1b20d906d5be0d2b73d056d00b8de0171b802e36805c5f00b8bd06d16e0d22c805c5300b8a4f451460c1b5b9036982a6c7048d85e09ad805b5373c696e08d0e06137c0a26d7fe4d6fe099d2f932bee26300b4bed4496d9092b805a535c449ead092d2c123a3924343447e7e48cc024b780496d0072d600e5a4024b38049650072c600e584024af80395b0092ae00e54c024a780394b00928e00e50c0249f9b813e0072666544c80249780392b00924e00e48df3837bdd06d7aa0ce36019402c2f9360571fe09e34411c0341f87b02f09c04e00e07c0240b805d6e00bada0171b802e36805c5e00b8b201714802e28809b690136c202a9b40553480aa650154c20125b401cb48049650072c20264f804c9900c86d0190ca01717c02e2d805c5700b8a6026d6c04da9807b4b00f68602a97c0552d80aa570154a601e93c03d25807a4700f4860268fc04d1980495f0072b601255c01ca980494f00729601251c01ca180493f01327c00e4cc04c9900492f00725601249c01c9180c85f0190ae01e13c03c2380683f01505e02a09c01c0f80481700bade0175b802eb6805c6f7a68dc0171b5e9236005c5f00f8bc01717404db5809b690136c6026d8403dad807b5300b696016d2802da3005b430154de02a9ac0553380aa6300f4be01e96c03d2b807a5300b49e01692c02d25005a4700b48c01690c04d1f809a330092de00e5ac024b38039630092be00e56c024ab80395300929e00e52c02ca500494700b28c00e50c0249f80993e0072660264c80249780392b00924e00e48c0643780c86700f0be01e15c02c2780584a00b08e0161180341f80a82f01504e00e07c0240b805d6f00badc0175b402eb3807d6500bac601758802e33805c6600f8ca01717c02e2f005c5d00b6d6026da402db1805b6100f6b601ed4c03da5809b4900f68601ed0402d37805a6b00b4ce01698c03d2f807a5b00f4ae01e94c03d27807a4d00f49601e91c04522807a4301347e0268cc024b780396b0092ce00e58c024af80395b0092ae00e54c024a780494d00729600e524024a380494500728600e5040249f80993e0072660264c80249780392b00924e00e48c02c3780586700f0be01e15c03c2780784d00f08e0321140341f80a82f01504e00e07c0240b805d6f00bad601759c02e35005c620138b401f14802db1805b6200f6a601ed4802da6805a6f00b4d601699c02d31807a5f0134b602695c03d2980ba4d0154820268fc0451e809a3b01346e0228d404d1980496f0072d601259c01cb180495f0072b601255c01ca980494d02329800e504ca0a000493f01327c0124f40249e00393b0072720124dc0249a80393301326400e4c401c9800492f00725601249c01c9180586f00b0ce01a17c0342b80684d00d07e01a0f40341b80683500d05e01a09c01c0f80481700b8be01716c02e2b803c5300b6be016d6c02da9807b4f01369601ed0c02d2f805a5b00b4ae01694c03d27809a4b01348e01e90c04d1f809a3b01346e0268cc01caf80395b0072ae00e54c01ca780394b00728e00e50c01c9f80493e00727a00e4bc01c9580392700724601617c02c2b80784f01308e0260fc04c1b80a82f01704e00e07c01c0b805c5f00b8b601715c02e29805b5f00b6b6016d4c03da7809b4b00f68601697c02d2d805a5700b4a601e93c0552580aa4700f48602e8fc04d1d809a3701546601257c01cad8049570072a601253c01ca58049470072860124fc08c9f00393b00926e00e4cde709900492f00725601249c01c9180585f00b0ae01e13c0642381483f01306e02a0bc2681380381f00902e01717c02e2d805c5700b8a6016d6c02da9809b4b00f68601257c01cad8049570072a601253c01ca58049470072860124fc08c9f00393332626401617c02c2b80784f01908e01a0fc01c0f80481700bade0175ac02eb3805d6300b8de0171b802e33805c6300b8c401f17c03e2f008c5700f8a601f14802db5805b630136b601ed4c045a5808b4901168602ad0402d37805a6e00b4d401699c02d33005a6200f4be01e9780552d008a570114ac01e94802d27805a4e00b49a0228fc0451f00aa320092de00e5ac024b38039630092be00e56c024ab80395300929e01253401ca580394900928e01251401ca180394100927e02e4f801c9980b93200925a00e4ac01c9480492700924a00e48402c3780586700f0be02a15c0442780a84d01108e0221140341f80a82d01104e02209401c0f80481700b8be01716c02e2b805c5300b6be016d6c02dab805b5300f69e02ad2c045a3807b4300b4b601694c04d25807a4301147602a8cc024af80395b0092ae00e54c024a780394b00928e00e50c0249f80393b00926e00e4cc0249781192e00724664848802c2f80585700f09e03211c0541f80883700d05e00e07c0240b805d6f00bad601759c02e37805c6e00f8be01f17802db5805b6300d6b601ad4c035a5806b4900d68601ad0402d37805a6b00b4ce01698c03d2f80aa5b0154ae01e94c06527808a4d01549603291c0452280aa4300d47e01a8cc024b780396b0092ce00e58c024af80395b0092ae00e54c024a780494d00729600e524024a380494500728600e5040249f80693e00726601a4c80249780392b00924e00e48c02c3700586600f0bc03215802c2700683e01505c13009801c0f00481600b8dc0171a802e33005c6200f8bc02b1680562b007c5200b6cc01ed7803da900ba490174820165a802cb300795e00f2a4032538054a680c93e01526401213401c2480484500708202e0b805c11005c5f00b8b601715c02e29805b5f00b6ae016d4c03da780cb4700f68601696c02d29809a4b00f4860528ec0651980595f00b2b601655c02ca980794f01529602a51c03ca180c93f015276f204dc0549980b92f01524601217c01c2d8048570070a601213c01c258048470070860120fc01c1d8048370070660120bc08c1700382332004401207c01c0d8048170070260175bc02eb6805d6b00bad401759c02eb33d156500b8de0171b802e36805c5f7a08bc01717402db5bc036900b6c6016d8404dad807b5300b696016d29e79a4bcd34800b68c016d0c02da0805a6f00b4d601699c02d31807a5f0154b602a95c03d29805a4f00b49a01692c02d253cc24800b48e016919e5922bca24400b48602e8fc0551980496f0072d601259c01cb180495f0072b601255c01ca980494f00929a00e52c02ca500394900729001251c02ca300494500928800e50c01ca080493f02327c00e4ccc789900492f00725601249c01c9180586f00b0ce01e17c0642b80584f00b09a01612802c2380584679208af1c1100341f80a82f09604e00e07c0240b805e7e00bcfa0279d402f39005e7100bce00175d804eba805d6e00bada0171c802e38009c6a0138b4edd16003db7009b6d00f6d8026da804db3010b650216c8026d68085acb8a35800b69a0169f40553c80ba7500b4e202697405d2a80ba3d01746a0125f401cbc8049750072e201257401cac8049550072a20124f401c9c8049350072620161f40343a80685d00d0aa01a0f40341a805d6f00badc0175b404e35009c5a00f6de026db404db5809b6a0136ce026d98085b2809b5b0136b4016d3403d37809a6b0134ce01e98c03d2f809a5b0134ae01e94c05d1f80aa3b01746e02a8cc024b780396b0092ce00e58c024af80395b0092ae00e54c0249f80393b00926e00e4cc0249780392b00924e00e48c0343780686700d0be01a15c0341f80683700d05e01a09c01c0f804817013cf8043150045be009b780176e801edc00451e009e7e00bcfa0279f002ebf005d7d00badc0275a402eb1005d617868e4ef51c002e3139d45a00f6e4026dc403db8007b5e0216ba042d70085ab010b550216a801ed4802da6bc227d4ae4ea8648f40851a80497d0072f20125d401cb880493d0072720124d401c9880687d00d0ea01a0f40341a805d6f013adc0175b404e35005c5a0136d6026da804db3809b6600f6c6016d5c02dab010b5500b69a01e9bc04d35809a6700f4c601697c02d2d805a5a00b4ae01695802d2980ba3f01547602e8dc0551980496f0072d601259c01cb180495f0072b6016568024ab8059560072a60124fc01c9d8049370072660124bc01c9580492700724601a1bc0343380585f00b0b401615c02c2b00683f00d06e01a0bc0341380381f00902e0175bc03eb5807d6a00face04359802e37805c6e00f8be01f17803e2e807b5a00f694016d2002d3780aa6b0154ce01698c03d2f807a5b00f4ae01e94c03d27807a4d00f49601e91c04522807a430092de00e5ac024b38039630092be00e56c024ab80395300929e01253401ca580794a00729200e520024a380794600928a01251001ca180394100925e00e4ac0249380392300b0de01a19c0342f80685700d09e01a1340342380684500d05e01a09c01c0f804817 18 262143 7 127 11 2047 23 8388607
def cc_30_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc12e04b412c04ae0aac3849e1007f15fc07f01f427d01b506c05a8245950834008f433718d8134083a60e002c30a0418402100800008000 0x2b5f32727c0229b3f5260e4d1e008a7c02e9c19814002b9f30657ce4d1c008a3402b9f32957c02edf19714002b1f32737c0229b3f22603801900ad7e02b5f40ad7c02b5b80ad6dff91fb2e47dcb51f005c6e0171b405c5e02b16405c5202b1461d379ff4dc7fc369fecd87fa27efc09f7fa26e0229b408a6cfd898bf12600125f4039790125d4039710125b403969012594039616e44f996132fe41f460075fac1b7d806502b5f32547c0171b3f727c0229b00b92e02e4880ad6e02b5b7f546e02b1b405c5e0171480bb6902ed87f426efcc9b00396900e5840b93e02e4cbf206d16819408a740229f3df07c02b9f80ae7d0175f805d7d0175b80ad690175880ad6102f1e40bc71fd8ddbf1374c90d980ab5602ed3bf027e0229f005a6e8c499807a5e0169580ba4e0125f4039790125d40397102e5380b94200e4e40392900e4a004925012493ea07df5c1d459035fbc09408a74f98190570240369d05402403b9f32347c1481d3e93740229f00392801249056034f7c090049240229b3e92600335f80cd7d01f5b405c7e0171f405c6d0171780cc590171480cc5101ade406b7101ada406b61fb49f7ec279fac9d7ea27118c9b7e82650125f4039790125d4039710125b4039690125940396101a4f806932f581d8d9074f581993805634c1180683e1540980381ef909e008a74f98193e1264f90df008a741440d0540240229b3e02601481d050024f849b004924 14 16383 6 63 11 2047 22 4194303
def cc_30_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x98e2450eddc98d72e5c9e2e0094c48a48351c1246911f088e03381e1bc08db066d8036019ae04a6624b8f13650901448001f0a0f80074103a001c020e00068101f2a001f 0x175bc03eb580ad6700bac60171bc0463580ac6a0118ce02319802e2f805c5e0118ae01f14c02e2900bb6b00b6c6026d6c03da9808b4b011692022d0c055a0805a6f0154d402299c04533007a5f00f4bc02295c03d29007a4f00f49c01e9340451f80496f0072d601259c01cb180495f0072b601255c01ca980494f00929a00e52c01ca480494700928a00e50c01ca080493f01727c00e4cc05c9900392b00924e0161bc06c3380785f0150ae02213c0542680884701108a01a0fc0441380381f00902e0175bc066b3805d630198ce35919802e2f805c5e00d6d6016d8c035ad806b5300d69601ad24035a1806b4100b4de02a9ad98933805a6300f4be02a96c0552b807a5301949e0229340552580ca4701148a02a90c0351f806a330092de00e5ac024b38039630092be00e56c024ab80395300929e01253401ca580394900928e01251401ca180394100927e01a4f801c9980693200925e00e4ac024938039232740cc01e17803c2700a82e00bade0175ba13ab6c1b567834aca01758c02eb141b4678408cd06919402e2f805c5e00b8baf14dade21b4805b637526c2026d6c03da9809b4b83e69201ed0dbf1a0805a6f0154d6cc099c02d31807a5f0154b602a95c03d29807a4f5be49a02a92c05523c1e24500f48602e8fc0551980496f0072d601259c01cb180495f0072b601255c01ca980494f00929a00e52c01ca480494700928a00e50c01ca080493f37a27c00e4cccf89900492f00725601249c01c9180586f2720ce01e17c0642b80784f1f809a03211e0e82280683f01505e19009c01c0f80481700bafc0175f402ebe005d6e00bada0175b002eb1005d6100bac001717802e2e805c5c0136f2026dc404db4805b6101369201ed040553e80aa7500b4da02a9a405532805a6100f49a02a914024be8039790092ea00e5c4024b68039690092ca00e584024a680394900928a00e50404c9f0099320190fa0321d402c3680c86500f09a03211402eb7805d6e00bada0171bc02e2f805c5e00b8ba026dac04db4809b630136c201ed6c03da9807b4b00f68602a9bc0553580aa670154c601e97c03d2d807a5700f4a601e93c03d25807a4700f4860268fc04d1980496f0072d601259c01cb180495f0072b601255c01ca980494f00729601251c01ca180493f01327c00e4cc04c9900492f00725601249c01c9180c86f0190ce01e17c03c2b80784f00f08e01a0fc0541780a82700703e01205c05d3c008a74013cfc0279f404f3e005d7e00bafa0175b804eb4805d62013ac305d1c9caa38009b660136ca026d90085ab010b550216a905cd360893e80ba797f84ea02e9c50e91ec192350092fa00e5e4024ba80397100927a00e4e40249a80393100d0fa01a1d40341e806835013cf80271900862a008a7c0174e00279f804f3e809e7c00bafc0175f402eb7009d6900bac40275860ba3d3954787868d4e7d16803db5005b5a82e69b0409f405d3cbfb2750174e28708f60b11a80497d0072f20125d401cb880394133c2800124f401c9c80493500726201a1f40343a80683d00d06b03cd7005d24008a4433a2a00228f005d1819c15000bade0275ac04eb4805d63013ac2ef51a9cba2d009b6b00f6d4016d6c02dad39534d00b4de02e9ad94133805a630134be02e96c05d2b809a5382847e0228f405d1dc1323701146a02e8cc024b780396b0092ce00e58c024af80395b0092ae00e54c01ca099b14000927e0124f401c9d80393900926e0124d401c9980393100925e00e4ac0249380392300b0de01a19c0342f80685700d07e01a0f40341b80683500d05e01a09c01c0f8048170176e80228f207a3c008a3433428103d1c004db2010b547cc0f802b5f8056be807d6d5baaca01758402e3f005c7d00b8da01719403e30805c5e0158b201714805628c113798206e3038da50e1b0c0927a80e4f0fe89d80453a808a747f44cc96c995aa12d32625656e4949689190d91f1fe2320092fa00e5e4024ba8039710092da00e5a4024b280396137827c6644c801c948039217da0faf6c1d431836c0d0650fc05a17409404db5009b660176b402ed58045a680ba6a0114cc0229340451e80493d0072720124d401c9880683d00d06a0235bc03eb6808d6744caca01758c02e37805c6d0118ce01719404631805c5f0158b6fc115c02e29808b6b8166d2022d8c045b0bc235b00b6a602ed2c055a1808a670114cc02299402d2fb5325a0114ae02295804527ab624a01148e0229180451f808a3e3fa4640125bc024b680396b0072d201259c024b28039630072c201257c01cad8049570072a601253c01ca58049470072860124fcdd89f00393302726400e4ac01c948049270072420221bc0443680886701b0ca01617c06c2b80a84f01b08e01a0fc06c1680882701104a00e07c0240b808a747ee4c8a74951a49224040248104ccfcc9915012b00aa4601747c02e4f805c9900392980c04b00c092031be008a740a80f83901d005c1700b8228046c03949b002436003860015adc02b5b402e37005c6d00b8bc02b16402e2900ac510176d202ed860213740326c0a82da03a5a6008b280486d0070d201219401c3080b83e01706402b9f80573e805d7e00bafa0175b8056b4805d62015ac202f1e405e38c0937e80e6f896c9d80453a29f2665384c802a959a412a00ba4e0092fa00e5e4024ba80397101729c02e50801c948049257d80faf641d602812c00024 17 131071 7 127 11 2047 23 8388607
def cc_30_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4badc90b7ca993d744a54bf538252824b0f4a81421141021c4a0038 0x175ac04eb4805d6700bac601758402e3138c45a00b6c6016d88085adb8a35a00b69a0169bc02d35805a6700b4c602697c05d2d80ba570134a60428fc0451e80ba3b02146e0228d405d1980496f0072d601259c01cb180495f0072b601255c01ca980493f00927a00e4ec01c9c80493700926a00e4cc01c9880492f00725601249c01c9180586f00b0ce01a17c0342b80683f00d07a01a0dc0341a80682f00d04e00e07c0240b805c6a00b6dc016d8805dad00bb5601169a02293402d1e8039410272800124f401c9c80493500726201a0f40341a805d6f00badc01759c02eb1805d6200b8de0171ac02e33805c630118be9851740462d808c570118aa016dac02db1808b5b0116b2022d4e159a880bb4b0156860169bc02d37005a6700b4c401697c02d2f005a5d01149eae892804523808a4601147e0228f90091900496f0072d601259c01cb180495f0092ba00e56c01cac8049570092aa00e54c01ca880494f00729601251c01ca180493f02327c00e4cc09c9900492d00725601249c0249280586f00b0ce02217c06c2e8088570110aa02a13c06c2380683f01b05a02209c0441280381f00902e0175bc02eb7005c6b00b8ce01718c07e2b8d645500b6d6016d8c035ad806b5900d6a601ad44035a5806b4300b4de0169ac02d33805a6301f4be02297407d2d80fa570114aa03e94c06527ab924b4bc48e03290c0351f806a330092de00e5ac024b38039630092be01257401cad8039590092ae01255401ca980395100929e00e52c024a380394300927e01a4f801c9980693200925e00e4ac0249380392300b0dc0161786a82300683e0d004c01205802eb7805d6e00bada0171ac02e3542746900b8ce01719802e31805c6100b8ae01715a1022a805b6b00b6c6016d6e161ac805b5300b6a2e80d2dc19a1805a6f00b4d601699c02d31805a5f00b4ba01696c02d2bc2a25500b4a6b9093d5c125a5d2474784868788fcff91980496f0072d601259c01cb180495f0092ba00e56c01cac8049570092aa00e54c01ca880494f00729601251c01ca180493f02327c00e4ccd189900492f00725601249c01c9180586f00b0ce01617c02c2e8058578520aa40013c6a02380683f0fe05e19c09c01c0f80481700bace01759803eb2805c6700b8cc01f195e9232005c5f00b8bc01717402db5809b6900b6c6016d8403dad807b5300f69601ed0c02d37805a6b00b4ce01698c03d2f807a5b00f4ae01e94c03d27807a4b00f48e01e90c04d1f809a330092de00e5ac024b38039630092be00e56c024ab80395300929e00e52c024a380394300927e0264f801c9980993200925e00e4ac0249380392300b0de01619c03c2f80785700f09e01e11c0341f80a82f01504e00e07c0240bb8b4700216a8e2d1e0d10a0005d6100b8d402716802dad38b34d01147a0228d401ca09a114000927a00e4e40249a80393100d07a01a0d46b83a005c6d00d6d201ad8404536808a650092da00e5a4024b280396100d27c01a4c86b83300585601908c01a0f83301300381e01f8f835c1b002eb7807d6e00bada0171bc02e37005c6d00b8be01717802e2d807c5900b8a601714802e28c2636b7146d3094d8e121b0805b5b00b6a6026d2c03da1bf026f0114da02a9ad2d933808a650154c601697c02d2d805a5700b4a601e93c0552580aa4700f48602e8fc0551980496f0092da00e5ac01cb48049670092ca00e58c01cb080495f0072b601255c01ca980494f00729601251c01ca180493f02327c00e4ccd009900492f00725601249c01c91c2306f8440db08419c6b03280585f00b0ae01e13c0642380683f01505e19409c01c0f80481700bade02759c02eb1bb746a00f8a4026dadc51b5005b5300b6a401ed3402d3780aa6b0174ce01698c03d2f809a5b0134ae01e94c04d1f808a3d0134760268dc0451a809a330092de00e5ac024b38039630092be00e56c024ab80395300927e0124f401c9d80393900926e0124d401c9980393100925e00e4ac0249380392300b0de01a19c0342f80685700d07e01a0f40341b80683500d05e01a09c01c0f804817 16 65535 7 127 11 2047 23 8388607
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_33 (Nat.sub p 1056)) (cc_30_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_30_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_30_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_30_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_30_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_30_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_30_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_30_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_30_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_30_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_30_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x214b59856d4614a5585215400c5f83b5b610b6b842d8e10b618421be1086d84219e0ec6683ad260ea4583a11400c5b7ab16deac598328d5eab6b82cd360b2357aad8e09a3f8268ddeab6181ade606b7181f1c206b6981a195eaa6f816da5eaa6d800dfa04266800df20337c80009600a6e8029b201360802596000247aa9adfcc7e7f2dc5fcb697f2d85fca6e7f21f5eaa677ee9f1f7b767e51b9f926e7e49b1f906d7dedd1f7a7e7de095eaa637d09f5f42797d09d5f42717d2981f42657aa1bdf30647bc9bdf237c7bc9adef2677c29b1efb747be091ef2637aa1b5eb27d7ac9b5ed37c7ac9a5eb2657ac985eb06e7aa19c00c577a51b9e946c78f595e3c5e78ed25e713278ed21e3a4878e915e3a4478e115e413778e11000c537575add5d697851c9e127d75759dd5d61756d79de35d778d71de235756d6dd5b56773189db37476cd71db034756d4dd946a764d99d935d7568fdd835a7568d5d74627589d1d60247568cc00b5b7455a5d135e74a97dd346c74a95dd1356746d69d1235002d4dc356f73f1c9c356773759dce3647368fdc346a72f5e9cbb5d72ed71c336b722d35c9b64726d71c8a3f7228ddc336a70cd99c7452714d91c535c716d35c534c70cd8dc3b6a70e0f1c3235002d2dc23646d55bdb55676d4dbdbfb666fe0d1b536a6d4d9dbda6f6f699db53666f2d99b534d6d48d5baa6e6ea999b50366d717db5c576e2555b5a5f6de5b5b5a576d8da9b62666d649db5034002d0dab4596c4dadb13636c4d85b106f6c41b5b10676ad155ab3596bb1a1af34d6bada1ab34b6b0dd1ac3646b2955ac0346acd0dab05500297da937e6a4df1a907d68559da146b69ed85a126669b1b9a5d66696111a125e6929b9a4466684959a346a684939a207c68759da102500296da03595db1bd9cb5b672d659cb5367217d9c85767215576c6d5db18d76c616635f99a4566635f19957c66211576c5b6451b99146d6451b1914626571b9914606535f19137164ed719127e64b1b1912726471b19107d5db15d8f57d63f1f18f3565dad8d8bd67636d718bb5b62ed5d8c25e62ed5976b616255f589472626d59894705dad6d82d7e61f16982d7c61b5f182c6a60adc98446a610d558434d60adc18357c60ada976b4b5e55f9813565e55f17937e5e4df17f46c5e4d997dc5e5f69b9793645e71b979c6c5e69b57ac6c5ead8179a655e6499790345dad0d780445dd16d774575da1b400a575cc979732565cc939730255ce51d7302400294d5e56f5c71f95e5675791bd700445791a95e4675af15d6bb6b5aed8d6bb615ae1bd6b86d5ae19d5e4665a75d96a35c5a6d655e36b5a317967b6459ed515e3635971a96634d596da95e3495931995e04a58cdb9633665781195e04557b17d5ec5757ad7d5eb5757a96d5f25457a94d5e04400293d5cb6457219532d6f56adf95ab7c56a1f532d6756693932c6b560d11582444cb18d53c6f54f15d53b6354ed6d5436d5509855424954e9b932b6654b19932b5e5231bd48c675231755027c52315d4ec5e53a9b948c55522dad48b63522d854c470522d6d4b462522d6548b515221bd4886d52219d32a664ca9594734d514da945b62516989452664ca939440645095bd4307c50959d423664ca09540a545025553345f4fa9b93ea6c4fa5b5334574ccd6d3d2344ccd4d3a35f4e8d1d3a2534e892d3a15f4cc959393564cc939374554ded513724e4cc57d3546d4d49593524e4cc55d33d6a4ce599331474ca09000a4b4c61151fd6a4c11b53036147f5992f06547f1bd2e47c4b35992ca7e4b21f51fc674ab9d92b35c4aada51fb6b4a69792935447ed8d2536649697d25a5b49b1b125a5749694d2503447ed451fa6a486d8121b5748696d220244869051fa66482d991fa4e47e17400a4747a9911056f4749f91d27c44159d1c24e4411ad1b24444118d19c6e4669711035645115d1436b450d8d1436145b1c11435b4509191406f4501b514067440999134664409791146a446d351136a4409391002500290d01d6f436de90db724369f901d6742f59d0c46642ed5901b6a406d990a466406d7901b5a4215a90805c406d5906b6641a0d101b524069a90445741213104246406999034664069790226640694800a3f400d910026437f5bcfd37e3f4df0fd27e3f49f0fd27637f59cfb46f3ee9f0fb45737ed98fa46637ed78f4c6f3d31b4f4c673d3174f6c6c3da9f0f4c573d5178f526e3d3154dfa663cf1b8f2d663cb198dfa5e3c51b8f126e3b9598f026e3b9198eeb6e3bad58ee26637e958eca543b2554e045f3aa9b8eaa6c3aa5b4e04573a4d7ce9347380958e8356380938e5c55396950e6354396938e015f38f1b4e446c38e938e01573835a8e0d66387160e0a66382598e014737e09000a3334b16cdc96f3725b4dd47c37259cd2c5734a56cdac6f36b1b4d2957365198d904434a53cd816e358998d616635a558d601434a52cd4d66352598d294734c598d313434a50c0093e2cd17cd0b62342d80d04662cd16ccb3623388fcce23732cd80cd37032c9bccbb7032ed80cb2672cd15cc8348320920c8244320510c80442cd14cc74552cc97cb325b3071b4c446c3131b0c437030715cc2457308d2cc2347306d80b3257300490c00242cc94cbe4662f8d20be0442cc93cbbb662ee998bc2562ee090b324b2cc91cb9b622e6d80b3a662d057cb415b2dd1b0b706c2d055cb4a642d2530b51542d2050b41532ce490b32430024c8a1c592c6190ac26f2bcdf0af2542be9b0af0242b09acae47c2b099cad26c2b2dd0ac263287154ab0562ab1b4a1a552a6198a8c642a2110a1a4f293594a4b6429a198a4a64295154a5254292090a1a4b28f194a1a472889d0a226428690c0085f2071b4a006e27f19081c6b27a1f881c672071849d04420716c9b87e26e1f081c5726a1b89a4552069b498d7526295881a6b2591f49757c2591a49646520699c94a5625209081a5b24b1f492c5524a1f081a5723d1d89106e23d1d09007c23d1988f04420693c89d7d226d9889a762321b889a7422e1f089a662291b48a25622609081a4b21b5e88804421b5a886c7d21a9a881a472089d88506e2089d08407c2089988306e2089908202420690c008572031907856f1e159c7846f1fb1987846a1e119c7ca6f1f299c784661ef1907826f1e55f07947c1e71b0794661e099c7824500213c7706e1db19040d6f1035a87507e10359c6ca6f1c8df0722541ca9b0720241b29ac7047c1c0dc07007c1b299c6eb601ba9b06e3741b298c6d16d1b21b840d661ae1b86ad641aa19040c6f1a41f86907c10319c65d6519e1b865d6419a1f065c6519619040a6f18d9e86367618c998632641029ac5bd7d1861585bd7c16f5a85bd6617e1905bc7d1771a85dc661761585bc7c1711685c45616e1f040a6716699859a6416609040a6316319840a5d15e09054e7e1539d854b761555b0555641529d840a5b1459e8535781455f8525681455d85127a10295c4d6761355f84d3761349d84dd661369984d02410292c4c57610291c42367108d5c4a1441085ac4937c10859c4815410856c46c7c11adf0421571085344516410852c4456810851c431741084ec4213710219841366102138008470d55bc3e37e0f89f83e2760d559c3d4570d4d983c4660d4d783a46d0eb1b03a4570d4998394660d4978352560df19035d6f0d759c35a660d6598350560020bc340640055bc3307c0cb5d80156b09edf827b7a0c2dc027b7609edc82f27809e9f82db600b69b02d37409e9c82b2780ac5f02b17009e1f82826a0a6980282660a05a82816609e1f0015670991602605400558c22d6b0921f022d6708d1a82346608a9580136a07d1b42157c07d16c1fc6c07e1f01f457004d981dc660761100135e07219019d6f06e1f019d670691741a4550669980135a0575a817d7805e19015c6f0595a01607c05719c013560529980135204e1f012d6704ad580126a04116c1107c04115c1024a0049980f06603b1980125e0361b80d2660049480c4640111ac0446701116c04457010928042460229180415a01cd140713a01055806356010538049560125500414200419803166007198023560065980105e00209c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 fullMask g_30 ep_30 1069 bds_30 (dagTraceF fullMask rootStock 10 f_30) (cur_30 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_33 : treeBlockF 1056 1069 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nj_30_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_22 (fun _ h1 h2 => treeBlockF_at nb_30_23 h1 h2)
theorem nj_30_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_23 (fun _ h1 h2 => treeBlockF_at nb_30_24 h1 h2)
theorem nj_30_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_24 (fun _ h1 h2 => treeBlockF_at nb_30_25 h1 h2)
theorem nj_30_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_25 (fun _ h1 h2 => treeBlockF_at nb_30_26 h1 h2)
theorem nj_30_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_26 (fun _ h1 h2 => treeBlockF_at nb_30_27 h1 h2)
theorem nj_30_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_27 (fun _ h1 h2 => treeBlockF_at nb_30_28 h1 h2)
theorem nj_30_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_28 (fun _ h1 h2 => treeBlockF_at nb_30_29 h1 h2)
theorem nj_30_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_29 (fun _ h1 h2 => treeBlockF_at nb_30_30 h1 h2)
theorem nj_30_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_30 (fun _ h1 h2 => treeBlockF_at nb_30_31 h1 h2)
theorem nj_30_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_31 (fun _ h1 h2 => treeBlockF_at nb_30_32 h1 h2)
theorem nj_30_33 : ∀ i, 0 ≤ i → i < 1069 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_32 (fun _ h1 h2 => treeBlockF_at nb_30_33 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 1069 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 1069 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := nj_30_33
theorem lb_30 : LowerBin fullMask rootStock g_30 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def wg : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [14, 0]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 3939033280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241376 * 2 ^ 32 + 3939033280)) (12 - 1) := by
  rw [show canon fullMask (4008241376 * 2 ^ 32 + 3939033280) = g_30 by decide]
  exact lb_30

end PEqualNP.Outside.L_meta_88195

theorem PEqualNP.Outside.L_meta_88195 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 3939033280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 3939033280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88195.table2_from_lowerBin (4008241376 * 2 ^ 32 + 3939033280) 12 PEqualNP.Outside.L_meta_88195.root_lb PEqualNP.Outside.L_meta_88195.wg 17 rfl PEqualNP.Outside.L_meta_88195.wfits PEqualNP.Outside.L_meta_88195.weval
