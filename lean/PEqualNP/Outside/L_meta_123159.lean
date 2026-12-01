import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123159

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

def m_0 : Nat := 0xf0000000f00000
def s_0 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_0 : Nat := 0x10000000700000
def ep_0 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_0 : ep_0 = edgePack 0xf0000000f00000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf0f00000
def s_1 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_1 : Nat := 0x10700000
def ep_1 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_1 : ep_1 = edgePack 0xf0f00000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0f00000f0f00000
def s_2 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_2 : Nat := 0x1010000010700000
def ep_2 : Nat := 0x60000000000000000000000000000000600000000000000000000010100000102000001010000010400000
theorem epk_2 : ep_2 = edgePack 0xf0f00000f0f00000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xf0f00f0ff0f00f0f
def s_3 : List Nat := [0x5050050550500505, 0x3030030330300303, 0xf0f00000f0f, 0xf0000f00f0000f, 0xf0f00f0f]
def g_3 : Nat := 0x1010050f1070070f
def ep_3 : Nat := 0x60020000000000000000000000000a00600008000000000000000010100000102002001010050010400400
theorem epk_3 : ep_3 = edgePack 0xf0f00f0ff0f00f0f g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_1
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xf0f00f0ff0f00f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_3_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe435c8039006f85df01bc0700f5f81bf017c06f40de80bc037802f005b06983d30026004c0096052c025804b00900d200240047027434532c0540001 0x18bc000c5d0121ae8088d5401a69a02134900f9a2803cd040054ba002a55001526800a92400548a002a410004ac800254400129a0009490004a280025040030b2001851000c26800612400308a0018410005aa00708e0005468008134000c1a00031400018bc000c5d00e9ae804cd640146aa01b35100d1a68064d140054ba002a5900152a800a94400549a002a450004ae80025640012aa0009510004a480025040030ba001859000c2a8006144003092001841000c17000a0880010340008160005a2005814000169000185c00891c000a8d000127000813400801c00060d002e8b401545600a1af004cd680246ac00f3520005a70002d3400549a002a4500151e800a8e400546a002a310004a4800250400127a00093900049a80024c4003092001841000c1e80060e400306a001831000c17000a088001034000816000c2e002c14000168800923800151a00204d000e0700018340005a8001014001a8bc00c45a00522b001914800a6b40033560005a70002d3400549a002a49001522800a90400547a002a350004a6800252400128a00094100049c80024c400309a001849000c228006104003072001831017a2f80b516c0548ae0254530015af800ad6c0056ae002b530015a7800ad2c00568e002b4300052f800296c0014ae000a53000527800292c00148e000a4300051f80028ec00146e000a33000caf800656c0032ae001953000ca7800652c00328e001943000c9f80064f8003276001937000c99800a4c800125e00092d00049580024a800124e000926000c92800217c03c0bc00085b00042d000215c0300ac000853000429000213c01c09c00084b000425000211c00408c00084300042100020fc00507c00083b00041d00020dc00506c00083300041900020bc00105c00082d00040f800607800103b11d34f8771a5c1dcd1dd96686e8f24f728925b8c491dba4486dba23f6a291db4108dd900466c3b14f6100a5af4851d704286b0313f56b09da79c4dd38426698d12f4b1895a3e449d0f224681b04f3d98259d3011cd5608667303f2c701d952c0dc78206636d02f19c8158c4409c2ea04613401f06c00d80c405c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_3_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90150069c0d203a40146068c05180a1053e0a6c24d8080365b4cb401386270042187420e011214240048008810f040a281008200030204040800002 0x3e230380103a140361203c0343a340381243702401a403623001b503b34039150351204d45e4b45201a5e4925201a4d4824a01a4601a4501a3e01a394623201a313f2300194d019450192e0192d3d05a340560184e0184d0283a028360182e3302d0081e00812d545fd345bd0457ca45302b5fc735b02b57c335302b4fc034b02b47bc34301a5f01a5e01a5bb425a01a5701a5601a53ae25201a4f01a4e01a4ba424a01a4701a4601a439724201a3f01a3e01a3b02a3a01a398e23801a3701a3601a337923201a31592300195f0095b01957009530194f0094b01947009430193f0093b01937009330192f0192e0192d0185f0185b4e05a0185701856018530184f0184e0184b0184701843320420183f0183b0283a0183701836018330082f0082e0082d0081f0081e0181b018190081300812018112406c1a0640d05c0085830054008501705c050541304c008482e044008402305c1604c040440b0140185c0196c2c1602b06c008680a064008602205c190541504c030441001408134018342934802b4400a482824427148019440f04c00848260440084000c542305000b5c0185c20050 15 32767 7 127 11 2047 20 1048575
def cc_3_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x820208082020807c193304b05281470d1c04700f4a3d00f01390ce4024548c121087051b046421804600141050013044810e103800e0000e 0x2f0ae5d15401279704d2d80c00814ee69fd8d2fa1a3ef3430349e0292c0d2380a430347e028ec0d1b80a33dc29fb052f58a3e3143c427f804eef89bda1330125e064ac0c93809230309e0612e9825018470308c0610c0c1f8183e03076060dc0c19bf0320105e020b80c15818270104602088040f8181b050340605c0c0b018130102948050141c028340502954536a0a2818460308b440f9f0190082e010440a068140b00928a427144480041c01a5eb04a55c9280d2301a3e03473588c80d18d32300325c064b40c2b01855a009cf4108141d028360305d3c0b4040f008128a46110481e0224a2508446130511d82a018447402929141c80a008148e2880a0e0141a0281470068dc0d2211a431346c088060d229a7423420347a068d6089ec01357c094d41180c1f0183d0105c02088140d02816 14 16383 6 63 11 2047 19 524287
def cc_3_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe1df02f817c0b622cbd600a434e1270128490148023051807073219900b844c422111008804012000f047802070a18500184003 0x7200144047060fa571f0aa3d9240082805d7a35ad017568c6a405d3a2da50174689684038f4031c80e3500c631057a1cad42956812a500539fca53f1467a284034f8069e8052e01a540349802912b05a018ac03139182100c3d02874030e40a1c00c360186a030d006188042e00844010740a0d00c190182c01054020a00c117809003111141800c3c3e06003171d4282203043060018e1cd1a391387126884101c01c00c34550b00512006223681800828d45000a2c00c5454090d04d198923414466288d4951a4a63394400a78ca4d1900c0041441080030f00a183081800828031300a2020030 13 8191 6 63 10 1023 19 524287
def cc_3_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60690b481a40d20631b1812d89604b0258124292049024810c6374180c98a4032000b1448420110006083001800c00210082001 0x1b509e0509c13c029340092c9b1249a01800814a345ea145201a4d01a45a015e9f15a9d156991520194e0194d9813e0293a029367a1320092e0192a01926009220184d018450081d0181900815018110185c9405000a3892234029389113490038018349634f9534b933478f34301a4f00a4b01a4700a4301a3f00a3b01a3700a330294f0294b02947029430293f0293b02937029330092f0192b01927009230184f0184b01847018430183f0183b01837018330082f0182b01827008230081f0181b0181701813019346d0380183400a388615401934640380183401934610380183400a388a234019345b0380183401a48028480081401a50862408414c83144821240081401a3800814 13 8191 6 63 11 2047 20 1048575
def cc_3_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf42f21deadc1dc0d82d80d04ce1ce09f89e09a29a096296059f5615605225204a446244142142005f040040002000000 0x8a1307b1205b23002a488924001a3cbf23801a347a23000938be134bd0380183401944ba24401844b823802a34009389a03801c58bb459b945101a5d01a550195601955b714ea814ab61469f142b513e0293a02936871320092e0192a01926009220185d018550081d018190081501811019444a05001c509e040b3459b245101a5d01a550195e0195db114ea614ab014699142af13e0293a02936811320092e0192a01926009220185d5805a01856018550184e490420081d5801a018190181600815008140181101944ac24401844aa24802a44009489a0489e0180081401b5c00814ad45eab45201a4d01a45a915ea815aa7156a61520194601945a513e0293a029367f1320092e0192a01926009225705a018560184e0184d01845480420081d4801a0181901816008150081401811a224401944 12 4095 5 31 11 2047 20 1048575
def cc_3_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd305a6034c06803ce056869967b2806402b22d600a70a4d0296090c4218041047a10d839a02232244048408c0917022c04540858a0a0212040440001 0x28406f818374171b80a87b02400c1e0020b1d46b402b560051c8028c5d22b40195600ca73a0508052740193600497002489ce0bce605a7282b388149c209ce004a6f02336c1080307c0183d00c133680940303c0281d98a2fcbd16e588af27453015afc90d6c056af21353015a7c78d2c0568f1b34300d2f80296c034ae00a5300d2780292c0348e00a4300d1f8028ec0346e00a3300caf80656e302b40195700cab00654c0329e0194e00ca580651c032870f14200c9f8064ec052740193700c9b0064cc0125e0092e00c9680649c0324a009230049100617c030bc0185b8482d00615c030ac018538082900613c0309c0184b7a82500611c0308c01843758210060fc0307c0183b0141d0060dc0306c018336c81900609c0304c018250040f8020780103a7823000d2e35c960034a8a62505692428c9012c470772306b02c0061509a080008145d9342cc98003498d424800d2227c9012a4707623000c260f41013c020942383a9180069b1504d001a646913024c8e0e84600186c6883033c8e0e4460029383909800248134020ba158560a42885013626092128398901301012047070230671a400ad11724d0b22605592c28494003498cd24800d222649011e4706f230004a4330510960a0cb04800c220064e0da46002a48469200068f19247001a344391800a121900700183400c9c208480c846002a48461200068f18c47001a34409180024e18a268c403800c1a0064e0c246002a48459200068f18447001a343f9183040e00306801938 15 32767 7 127 11 2047 21 2097151
def cc_3_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1c0f806a3d41a8350681cc30ca10420841081d23a0686d018114e242404518620c01803006000600000000 0x7f24801644038487e03c014340581c0042c004148015a00d5600d4e7f9427e85e7d85a7d0567c85200c4600c457c03e0143a014367003200c267b82500c1e7b01d7883c014344d8240801c00c4c0042c7681c76824004147a05e7985a790567805200c4e00c4d7783e0143a014366d83200c267702500c1e7601d00c3401414015346f8440141400e48014487204c7184441024 11 2047 5 31 10 1023 20 1048575
def cc_3_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xde6dc1dc0d06d00d009f99e09c19639419409218e28e055d54054054052150134e3213013002e12e02a2281052021001 0x12013800c9a0060f23e07001834700180020523a2700193400c1e4700e003068db03000caf006574032ab08152800a50065180327ce913200c93006494030ac018558d0274501080507402836004170060b63204a008228400e8020680102c018150040a44c1122c4891205400c220020522626801b50891a045d17a2a8a401a4d00d2280657a0e2a40194d7f8a50065180328a0193e740990064980324b1405a8882b0061380309a0283a0141b0020b80305b10025004113fc074010340081600c0a802050010580081400c2b0061561c09cfb04a868233cc10a1807c0283a0141b3980c80304d0b02500c0f4280740102820014100200061700105800814840ad0065580329d0714200c2f0061760c09cf904a828233c010a0807c0283a0141b3880c80304d0302500c0f4080740e02800814 12 4095 5 31 11 2047 21 2097151
def cc_3_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8016e06d01da00b3036602cc05980ac0f08a0d679a0134005a1cb40138626024c0080310001e043a04740090b110222002048381070002180008000 0x9d9a04e8d00030b93d0509d8204e91527247002a340049c4e04d26e070018349f9a7cf8d2e7868f363430152780a92c0548e02a430151f80a8ec0546e02a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e0092300c2780612c0308e0184300c1f8060ec0306e0183300c178060ac0304e018230040f80206c0102e00813b9a2fdc516edc8af69453015af80ad6c056ae02b53015a780ad2c0568e02b430052f80296c014ae00a530052780292c0148e00a430051f8028ec0146e00a33004afd98578012b60095a004abd8c558012a600952004a7d5c5380129b4c14c004a58025280128f40146004a2cd451001286009420049f80a4f8012760093a0049b80a4d80126600932004978024b80125a0185f00c2d80615c030a60184f00c2580611c030860183f00c1f0060ec0306e01833014190020ac01054018290041380209801046008210040b8020580302a00814998ac0065522e2800185c9902c006151f20a00194c8a0a0006132600900184479820002050032d92e16000c363ec1a0030c92d0608b0a00060f0010292b348015a20029225448915150948a4006510030992804800c223c010001028029489309c0064d005090ea04000c1e4940e003068e60300040a48c4e0032680183c9101c0060d1c406000814 15 32767 7 127 11 2047 21 2097151
def cc_3_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01e7c19f027819b0e6c09519be66f01bc06f01b036b05ac06b01a816a018c737b0dc03604d023400b472c04b002b04a0328008860088000 0x56d150016895f2380151a53c4d29c07001834005a45404d0016a15b3404f0285648e005468009380409a2680e0030696245eb0a2d58115abc8a55d35eae1ad568d5ab06a400b4e005a680a9340549202a450152080a8f40547202a35015188025340129200945004a08024f4012720093500498806134030920184500c208060f4030720183500c188060b8050440081a0040b548d00030b954050a809a540d12a48a9512380151a0024e29e2694e03800c1a558d3eaa69753347a69a180a93c0549602a470152180a8fc0547602a370151980253c0129600947004a18024fc0127600937004998024bc01256009270049180613c030960184700c218060fc030760183700c198060bc0305c0182b00c1380608c050440081f0040d8020680102e0081600409802d10030b89e050a222a002d129047002a340409a2680e00306800b489d820002d42886813d050a111c00a8d001271381349b81c0060d2968bd4a45aa4a2b51d14a8c6bd4535aa19ab504d480169c00b4d0152680a9240548a02a410151e80a8e40546a02a31004a68025240128a009410049e8024e40126a0093100c268061240308a0184100c1e8060e40306a01831 14 16383 6 63 11 2047 21 2097151
def cc_3_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf707ee03d01f902f201e207c00f506bd5ad54da40b1866202b8196812c0250109c09301248347047630ec01c82213042007c1019c030004040010000 0x5fc94002a442085417d2401ec501780300068c0019305e8d00028245e491001a305e05100193000a0d00081c638d6802b566349798c25a624959862526149398424a604919802420068f800a3a0028e400a360068c801a310068c00195a5f85580194a5f05180293e0024e4019320024c4019303684b80192d5ec168018560061397704200a0e8018360020b80082d0060a40082500a0880182100a0800081e006064008120060470c45fc2516f04457bf914c02b5fbf4d6ef935a00ad5ef7356bd4d4c02b4fbd0d2c02b47bccd0eee25f00696ee725700694ee224f00692edb24700690c02a3f0068ec01a3900a8dc01a330068c40195fb6856ed315a00655ec8156b1854c0194fb0453abf14b00651ebe143aa85080193f0064f40293b00a4e80193700a4d8019350064bc0292e0064ac0192700648c02922a9c17e8c05ea1c16e7e05a9ec15e6805697414e2405288813e1204e83412df604a7d011dc00466d410d910420060fc0183e0060f40182f0020b99002b3640a98f0275d8098018230020880281f00a0780281d002d214b15c002561741540025416214c51851000b4458457145154570530009485c851000940002d409e0505505313d1445c05b00096852459000960580531431440061b16f06057c5314214453c53138144002d10081342680e14e14c4dc5116d34800ad1000a485b09115e15c5045515814c0025216b1440025016a0480061100185c27814000c5e0031754b34d5a0d2567345560d0402a5d00a95402a4d00a92402a4500a904009590025440094d002524009450025040185d0061540184d00612401845006104081342680e000c5e0031756535d570d6549355590d4402a5d00a96402a5500a94402a4d00a9140095d00256400955002544009490025040185d006164018550061440184d0061140182e00a0880081a00205800b4400617154050 15 32767 7 127 11 2047 22 4194303
def cc_3_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9408e38e08e08e08e08e08268208208208207c351644630a2c22822802802802042002001651221011000e1045021001 0x33e0b99e0543d81266c173340a99904ccc01e0020b32603994054c9812002053680bdb305dd902e6bc16b5c0adad055d602a69814b4a09da304dd101f6800f40105d9d02d0041636c0ab3804d97025cb01200208b2a03d9201d00c9e3684d0052580184c014160020700169001b4000d200024f005260029200041e3680a0030400281c0049800a0800349002848c59ae628d40034a002850c40a661c51001268821240040a0068e00507000814bd02060d163048a001a40014205e40c0f624800a44 12 4095 5 31 11 2047 21 2097151
def cc_3_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ce709c2529064088a1184189601535415054123480c6300c0300c0300c019860180330c03000c00 0x3782a6fc4cdc849a4133782200234cc899b9110010a68d5cdf2a9bd1b376326e84c00c79b80d36e166d81cd88a99f0b336126c45400459b0093562e6904cd08799e0b334126501cd58b9aa133521e0022cd4049a7073482a00244cc849a1150011a66024 10 1023 4 15 9 511 19 524287
def cc_3_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a245021850c0860410a002f827c03e01d86ec0740ba01d00e416c1b601b00d026413201900c416203005704b805c02428048000 0xb40f012077c10005061dd04ce401876cd43b44a1d5030015267548f001099d603cea80e74c13398269cb244e789a71c0d398249c6024e59187140d38c269c6120e39207144d3a069dce342e692572891b9227b79135e402571011b8607dc203df9a2f7c916be28adef452f71ad7acd5bd469db634df492d7989580549a01a4901522806907c8473e3231f10a68025270228a00941f089ef784d7b80b5d9056eb8270061340509201845ec02100a10405081d703eea01cf480cba2063c1030 13 8191 6 63 11 2047 21 2097151
def cc_3_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608037c27c07827807807424d44c04063a33a03623222472212202201e21831421210e2083080042040021001000000 0x3da11000858ff02400a203aa0c1d608800434794220010520c6b505b56828ad40e55a0629d029428082f400169ff0acfe8527f0233d4115fb07cfd03d002171c00a9f904c004227e00f3ee07401ab8015507d4a034a171ea090df04000724005121d006000c5c00a283d0511cf060f6b4479d2a0058d000a70f8134738200030d1c8060f6b507b028001131d6078f281c00a2039a0c1cc040f412472c183ced0002860e5020003263ca0a1c908001440 12 4095 5 31 10 1023 21 2097151
def cc_3_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03b0f60d4da8340e61cc198330641634b85512623c851490920202400800c21421883006004408000800 0x1aa34800617001a3800a8d00093886c4d0028380060d000a44002d100084488516a1f456878d7a1d35a870d5a1a352838d39a334d8649261824100a8f401a3900a8d401a3185c536161456144f4009398544d400931850126130410060f4028390060d4028316fc111d60440020d1e5044002051ab05c6c41500082c1ec0921115c7a85521004c83c0b20e01c8100d203014824d420805c74c0d1d504400a0520424880c1220101c 11 2047 5 31 11 2047 22 4194303
def cc_3_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83c1f80f01c8f90720e41c8390666cc190720621c41806e15c0b8141a80500a0128c9e10108c08410001 0x47a110008691a0248ec26474110820491b85c8d82646a112340780042c8980e45a0d22e269171208bd2045a4d23249518a468c02545811a2b07d1503289c2244c090008292e35a969ab4b256a542ad2914e944a14a017a4f0bb2704e93426c98131fd0952484691c22c7e111a60851f03e8f01e8010ba3905a0042c3881547009a3304b148240021145007a2503aea84488ca800353002a810885868c283f8111aa68910050 11 2047 5 31 10 1023 21 2097151
def cc_3_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x820e25a9b50628b8d59a924c69810aa103c66ccc91632c04cc9813026040c800a6140244480810c418030006 0x12796c998b24ca172630a93104c0061e4c00d25f0592f01c918220030d2320492b14496c2e48a0d231049220448c01200505257488e38348bc0a38c0922e0292ba3090c1245a052586a12b2449542e4840d22c0292084494c1a4560524a0891502492c0a00392002890004549202246e091ed0891d82c8d81249610241079250309202e3541323d0791d02c8d41244e07243068e312071d204864d24649522a469102548411a4107d20032 11 2047 4 15 10 1023 21 2097151
def cc_3_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf5de83d0689c4788310585b01602a1540a0540280500a0140251ca08c51809d120186300600820c218011001 0x2860569e81568504e80012a840466bc10a8303ea080f40082e3980aa8102600208a8001e9fc07401b6800ad927d35800a5a0019649f05625006c9e8162660500021726b03c9cc071b135400a8d0009389e04d0018346c514275050002972730280031426e2509b41400085c9ac0f27a45e9791767935d874d65f13559dcd467634d9d0d1402a5d00696402a55006946722499c49067015d002565891550025466f14d9b05140185d00a1640185500a1466a0499a41066705c99011261024920172640540020d23705c98415000814 11 2047 5 31 11 2047 22 4194303
def cc_3_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x961490a403200900460a3011418a0430a102fc37e03d09e80f407a0381494c4411e10d0848810508004002001000410200100002 0x29604800611001b5c00a0e000c54006922550440021529624800a9100193800ad72942500064e2922440065229035c740d3001a48a3c1528e044a2117a4f45da98d76a43557ccd36a3349a88d161a341a8496aa0259a7495a9f25100a9369e24a00692401a48a7491802a450069069c15da6c5558d14d0025269a1450025069905aa6016693056a5c1440184da541280284900a1229304600611402841a440fa8d03299c1526b0540020d273054002051aa04c7b41100082c2080928b16c9e85928a04ca240b28801c9ac150008349cc15000814 13 8191 6 63 11 2047 22 4194303
def cc_3_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb45580ab83581a4252027092849404612108fc37e03f01e84f016c33505a80d0123191008802090c106002821010608108080001 0x697001a4c6e85300294484c171d105400a071b601800a0520e010a40171d004cac8512b1044af0912b0154006512bb044ae44d1cd0440060d00281400a552af1447280d00281400251002934ad81100281400a4d1790445e00900281400a4d1c804400a052b2134ac40d1c5024006d42b034000a952af244a3c131c403400a4d1d5144af517aba452ae0d6ab7356ad4936b42450068e401a31acc56aae1560065380194dab44f40293a00a4daac13500a4d00092e00248a8d05e94414a2304d814129d20467d4115c10440060f80183d3a00a97702600a0760501aaac0580281500a052a9368006d6002b54aa05a0029580065528b06893c182860546ad15290030a94141ab35c0061725b24400a12000a54 13 8191 6 63 11 2047 22 4194303
def cc_3_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f026891ad825c009fc2fe07f03f81fc0c5d5e22f01780bc050727853449814a12500bf65c125492048c246023006d828600a 0xb78172dd0540021107b02400ad72e1350006572e0150ad0502df05c38016181054b701421604c7781100082c5f009001a6400693001a44a2853002944a601b26a06400a0728801800a0525e0100060d00281400a052d935ab60d5801a390068c401956006556d714eacc50ad613d00a4e802936b544d40092e00248a9905eaa01767c05596414a0a04a7701180183e0060f4e902a5ec0980281d96406ad401600a0540281400a8d209048768111db034b3492acb246b448ead02360064a401921a5013a580428240eacf0360060b80182d00606801816006092cd35000609257030b2c9025603000717ac745d006d7801b59006d4ad2351b38d4002a5d00696801a56006956cc24ab2891800959002544019290064840185eb241769304e95010a0703a7640d80182e0060b40181a0060580281498853002944b1c4b29706c9a41900281c97806002814a200429205c00609001b5ab14d5ac034e006d36c425ab0c95801a3d00a8d4009390024c4019290064869105e94814a0604a75c11801836b080d40182e0060b40181a00605802934754110028140069121014c00a512c012c850171d405400a0720e01800a051b6010 13 8191 5 31 11 2047 22 4194303
def cc_3_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x965c5ae2c11608b03775b80a9a530a5250527283809b84d826c02b593909444a0250128084828d1308904442201055810c004000 0x30334800ad1001a48c08912ba150c045200194486813300048bfc111a604000b1900294800a512891380064d2a006c9c81900183ca200e0018349780c002b5600ad5400a390028c6d915ab3055ac414eae05080193dbf04eafb1360064d40292e00a48aa105eaa41767d05597014a0c04a7a41180183d9700eafa0360060d4018343a80a98e02600a0780281d00b17af645d00296400a5100a93402a450065740295a00a55801955b6052aca146b0c4fab713200a4b80292200a17af805da7413a5a04282c0e9e603600a0a80282600a0780281d0060d2f634c97c4e001934a7c1b2710640060f25e0380060d28803000a5120f1380064d21905c7901500183c8380e0018346d80c1b71380064d21805c78c1500183c6d80e0018348380c00183400a0500085c00ad92f235800ad52f11580065529c06c9bc1918d05cbc0162ef05438814000b549b8150018345fc0926d05400a05000854ba8132e904420809002b6cbb4d8002b540065b2ec160bac1b0e6068624192e8060a6c1726c0540020b17e0240060d002814002132b6040b98d2002b44ad4542e51480065121705c7841518504cb90122e304436c101e00440060d17d02477c11002814 13 8191 5 31 11 2047 22 4194303
def cc_3_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa355402a40d303a6014c029805281a20744028804e067e3c672cc809881300260009459201230236205430a01140020101850281040206040c00003 0xc9517b2345200ad3402b45c8897b2125ac8095b1f25200691801a4500a8f802a3a00a8d802a32006534019450064b40092900649400921006134018450060b40182900609401821c60513172540069131c144c604d001b50c5cd009e050c548f002a340024a3141242680a001824c7517b1b45200ad3402b45c6897b1925ac5895b1325200693801a4d00a8f802a3a00a8d802a32006534019450064b40092900649400921006134018450060f8028320060b4018290060940182100606801816cdd17f3545bcc915f2d453006d7c01b5e006d6f2935a006d5c01b56006d4f26352006d3c01b4e006d2f1e34a006d1c01b46006d0f1234200a97c02a5b00a95c02a5300a93c02a4b00a91c02a430068fc01a3e00a8f40195f00656c0195700654c0194f00652c0194700650c0193f0064f40193b0024e4019370064d4019330024c40192f0064ac0192700648c0185f00616c0185700614c0184f00612c0184700610c0183f0060f80183d0060bc0182e0060ac0182900608c028220060840181f00606c0181a00605c0181600604c0183400a051ab05cc40d6002b54c3c56001954af4502a606c9d8191f305cc381630d0547f4141aa04c00a0c00194cacc5022105c7b81521d04cc2c1230a0446bc10002934a9417275054880131ec04400a0500185c6c4151ed0440020b3060240065b308160c1c1b2000687c419305060a901727405487c131eb0440060d2bc14000a05002a34aec10001834 15 32767 7 127 11 2047 22 4194303
def cc_3_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xea01d207a406898b33cc93d9002f065e00b411640ac80530ca20944027824f0086310c01f843f0046708c010820b2c14042800383030802080008000 0x21334245ed0516b40456cfd14802b4e00ad373e25a00a95801a4d00a92401a4500a90402a3d00a8d40294d002524029450025040184d6d8124018457e01073d039cf00c6f635a00ad5801a390068c6c715a0065580194eb005080193d00a4e8019360064d40192e00648a5005e97816a86056a20149a504e6d8129fc0468381080183e0060f40082e0060a8018260020880181e00a0776a45fda116f65457d8114c02b5f00ad6f5e35a00ad5c02b5600ad4c02b4f00ad2c02b4700ad0c02a5f00696c02a5700694c02a4f00692c02a4700690c02a3f0068ec01a3900a8dc01a330068c40195fd7056c01957d6854c0194fd6052c01947d5850c0193f00a4f80193d0064dc0193500a4cc029320064bc0192b00a4a80192700a4980192300a17f5005e00a16c0285a00a15f4b05600a14c0285200a13f4304e00a12c0284a00a11f3b04600a10c028420060dc018360060d40182f0020b80282b00a0a80282700a098018230020880281fce80780281d006d7338358006d531f350c94d231d340006d3336348006d131934027808001b6cc84da001b64cd0d800186cccc1831523026808324248c7090323358c6cd4001b4ccc4d2001b44c4cd033024800a91001948cbc5132e048006113152380024e32c1342680e002b5d00ad5401a560069572b24ec8492b2a246c6490802a3e00a8e802a3600a8c80192d0024a4019250024840185d0061540183e0060e4028320060c40182d0060a4018250060840181a0060580184c27810002b5d00ad5401a5e0069772824ec7c92b27246c4c90802a3e00a8e802a3600a8c80192d0024a4019250024840185d0061540182d0060a40182500608401a4400ad13241440061131524800a9109a0480061109e02800609001b5c 15 32767 7 127 11 2047 22 4194303
def cc_3_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c946020d30607a4bd01c90e406853401984c8264031091b88c044121850c053a2901480a0250022311008040da05082800c4003 0xad5802b550028e400a310064f40193500a4a802926d4c1780285200a12b3e046d7c0d80283500a0a802826bd80780281dd485b34d164b1c4b35d04c00a1100281c9780622801400a04001a64d445b34c164d6c1300284400a07288018a0005002810d145733d154d641300284400a071b6018654050028100069534415ccf0552c012cd5c1300284400a0720e0187e0050028100061724b05000a95001a440021500283400b17802c5dd08d3755349d50d174634100a9775325a00a95802a5500a95001a4dd4c92802a4900a91801a4500691002a4100a5340094900a51400941d48167510510061362804900611688041c548e00183400217002c5e00b1774f35dd24d6740355d38d4401a5d00a96401a5500a94402a4d00a9140295d002564029550025440185d97816401855a001474d049d301040282e00a0880281a00a0580185cc548e001a340024e34713469c0e00183400211002834d28d7b4935ad20d5b4635200ad3802b4d00a93402a450068f402a390068d402a3100a4f40093900a4d400931d14127440410060f5950390060d60e03100a0b80282200a068028160069100185c8041431523880c0e001834 13 8191 5 31 11 2047 22 4194303
def cc_3_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d01360a5c24b019307200e3c0c7808e03180a30045818a03120614242806f2c413c80010001a0c34005820a8114021c1838007000d0216080450001 0x37b14cdd81137a25cdf45137505400611374034dec4d3730440060d37a350dc4153720440061337403cdcc53376034dd00937324000690001b50dd4d037215cdc45337e45edf114b7925e00694801a4ade091ac023e0068f40194d0065140192d0064977705adc01580184e0061340283a00a0d801826dbc0940081e00204bbe45fef116fb9457ed114c02b5fec8d6c02b57ec0d4c02b4feb8d2c02b47eb0d0c01a5fe9097801a5b00696801a57e6c95801a5300694801a4fe4093801a4b00692801a47e1491801a4300690801a3fce88f801a3d00657c0195b00655c0195300653c0194b00651c019430064fc0193b0064dc019330064bc0192d0064ac0092900649c0192500648c0092100617c0185bdfc168018570061580185300613c0184e00612c0184700610f6e0420060ec0283a0060e4018370060d8018330060c4018270060980182500607c0181e00606c0181700604c01812db0d6002b54d0817002858dac15002850d2413002848da4110028408040500185c0065b367160d981b002868d001900286069c053152380060d36434800ad1001a48d8c913621480065134604c00a1236104400a10002a54 15 32767 7 127 11 2047 22 4194303
def cc_3_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x880e1c18701adc6b01ac0680da0068019826601806600178244690c142050023d0cf013c00f00390ce0138005e1150850114004c11204012 0x3a0238e7c4d00183400297001c5e007177a335de58d678d355e88d47a1349e78d0402a5d97896402a55a0c9479d249e709040195d002564019550025440194d0065140185d006164018550061440184d0061140182900608401b44e644d001834006d409e0506a48e002a340024e3941342680e00183400291001824e6917b98452e5cd7b9635ae54d5b93352006d3801b4de489279124100a8f5a223900a8d60e231006534019450064f4009390064d400931006134018450060f4018390060d40183100611001b440061709e0508108e002a342680e001b48e288e3891340060d000a4ce3d17b8e45ae3515b8c452e2cd7b88352006d3801b4d00a935b624900a915fb241e1c8e78623100653400949006514009410064f401935e0c168018560061380184d00613001849006117780420061040183e0060f401835de00c8018540061138204ce084d001854e1097801a5200692b83246b1c8f801a3d0064b40192500615801855e0413b7704200a0e80283600609b8002500207800812 14 16383 6 63 11 2047 22 4194303
def cc_3_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf84fb07991c81e406c1b4879c2c42e20299f4c0944ca020930407243901812bc15c0aa11500a0250026082440c10210004000000 0x38f25c006963c02540069439a24ce2c913bf0580061537e0400060f3ab26ce849939624c006923bd2440069000184cddc1009e050eec9b001a68e3499001a600061b3ba060e80d538a3446a48d002a342680e3aa15ce7c5539914ce245137d040ee0d2002b44ea49b39e264e6097388254e4c93001a48edc91001a40006523b6144df0143b5048006113a636ce74d92f634c0068f25e2388f88d001a30ecc0a00182400b193a536ce70d9001a3ca208e2832340068c3b10280060939235ce1cd5001a3c6d88e1a22340068c3af02800609002c54e44d73863540068f20e2387ec8d001a30eb40a0018240060f37b030006d53aa134de8100018340071409e0500029500182400717801c5deacd67a9351e3cd37a8349e9cd1793341e98967a525100a9363e24900a916882410065740195500653400949006514009410061778405a006158018550061500184de101280184900611801845006110018410060fb7903200715002a342680e001b5c 13 8191 6 63 11 2047 22 4194303
def cc_3_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605386a6024b8197012a0a500c88390031e063c047017434e605cc038827100e005c0038006c08d605ac035806a02d205a4033035326014c0000000 0xf6260f7c0c1f692f3ec25a7d44acfa094800d27000a4a00148c006909f391f002a3a00546cf908c800cad3e11567c029c00650800c9d3de1361dc25c0064b40041680182900104a00608400c0c8018110034b800695000caa00185c003088f6891000ca209a01440849000a9104d02409e01c0036b8002051eda2f3d945200349a006915ec0ad00195600329c00653400ca2bd31427ae0bcf58169ea82b3d405200308c006114fd81f00283a00506c6d80c80041700182a00304c00208800c0f3d301d7982b8f4091000c223c71247986b8f2c921e202a00184413c028f1c5104d00a001b500030b8f10131e8a2f3cf45279c49af34915e50af3c915200328c006515e409f2051321fe254f18499e282d3c305600309c00613400c0b00181500102952517ea0a2f53f45ba7a8af4e514e9022951b35fa2a6b7438d5e859a9d0a34fa10697418d1e829a1d0225f0034b73ec95c00d29cfa24f9ec49a00692e7a923cee2450034873b48fc00d1dce623700346600657e698af4d015b0032af33854e5f0a900194f00329af7052de10a500194796428c00651400c9fb6e13e6ac2760064dd5f099aaa13200325e0064ac8789500192706424c00648e5702fca005e9360b722416a4182bc340568500a703414800c2780184e00309b0300fdff81f3fc03b005074fec0dc0141b3f20333220640060bc004173f002b1d6054fb809dee813001823001044f7007de900f3c201d 15 32767 7 127 11 2047 23 8388607
def cc_3_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x843009dab566a0c8d90320604c01712d1492888ea9d0292500a0140208400530a01402802a8500a008c01000 0x7f40d00286800414ff8a6005513440b9fe82c8380e003532ab28156130688260050e3f9061fb854fe81e7ea091a1079fb8346601e7ea0d000828d014cfe4a27f01b3f60c90985c0061e7e80d3f30580141c3b41200105001a78771340062e7e20b00083800f5c007aa7de970ff27000d34440940010f0ee05000c20007a8005973eb4a005850002a27d24f002a684d92401c0c001053e62b9f2954002a20f649000829f1b5026ca87c414000a7076838 11 2047 4 15 10 1023 21 2097151
def cc_3_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa06a009849809809809809808c68c08c08c08c08c08c08258205574864614604604413e33a23a03a038138036134101a 0x8401720f84c3520f00142c82e0920901c83a0f0014341360920881c8341720c84c8300f20b8340010b20801c8260f2090348220b2080240010521385e84c1761284e8481361183e8440f61083c0050e80143683c0d40143434c0c80042e8380b40042c1e00aa0d82682c0960a82400108a0a01e81e0760701c55a50000d3c40a4c1ff048340100014343528d0006343529210184800311000e4c4020a0006348040c000c3c816d6a05356812d3a0434280e97a0325a80a95a022520039380164a00591800e4241c8f8d023d8064f6009357ce4b400529800494005216ae0e4dd0310030b4fc029003094db021 12 4095 5 31 10 1023 22 4194303
def cc_3_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa615302885440a2051028814409e14b10f5a7803421904c806402e11700a8454026113005122800e187002061000020000000000 0x85c87e098006d421e82e43812486e0490e8d421c9a0001a5086c48120917a14a2ec7e35e9026ba006d66401aac7f3520036a2006d423f1a747c3498f26851d8d06311a0002a5d80c4b200a95630928c5f24d8ba48b170574004acbea1550012a316c5362c8a2c5713d8a626b10017800c2ebd60590030ab13c14a27028c4705088009d0f81261e02143b0417860750d40d9b80172ae0222220340d005a1982e42f03485a0490ac0700042242005c85e0a90681721682a42b0540010290985b2190b243105c8600990b811000c1e42c0348540590a40700042a4200348340480021120f81a4190240050690740b20c01241301c 13 8191 6 63 11 2047 23 8388607
def cc_3_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c48e411988bede2e26934192ac542a1428b44221108140200f25c289088040190880800 0x6c51422f1a82af0208b06811544d00062845a3508a82691544d22c1a044a0508aa2691241022a920001b508ac6811505122402845113489a6b9148d42281a044c134892681134d3a259a144a13d89026b10c0a22109c44602488824910c09000d2044223013c6b800694222920441138 9 511 3 7 11 2047 23 8388607
def cc_3_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc7b0741680c85712d0d81a09402804e194520640480808f09e03c0780e09632c0542a81502620a208410001 0x3d723eb4c89a1422a934001d723eb4c8981022303c8f6d723d1348961422284c8700d21b8348f08d23b93486c112158388e04d2379248ca0922a9348e04a2379248ce0a2320242260601e0148d68c23502088c0fa288328d80aa348266ec079590128ce4d2329248c80923ab4e8e8d3639a3a8e48da2c13d8e24ea371368da4d63413488a13a280428cc0ea318366ea0b9580222240681d81636295230048 11 2047 5 31 10 1023 22 4194303
def cc_3_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x9229018657a67817617036e16e06e06a26816806616035e15a25a05a05a058125a2402402212202200ea0a20a0062003 0x10fc1500042200081435207800a0d00041609b02413403927c5b2410b23c512c93c0b92740b24e00e47b0448aa0892649123e82a0018440010892549221e82209e014924098006d423e9a009e0501340710fc150004220008149348bd26114a4b926c962459282bd24c549e28a54911466ee27cacc4c88a09503d1269200ad2081564782748e04d91a07c00a0e80141b1af03200105c3cc0aa4601300082291603d2280764392248846c0038c121914000cb64851609082a109c1b24102c4320507860380021721f82600185c13c0a11f4d0000c2e452050 12 4095 5 31 11 2047 23 8388607
def cc_3_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f99839809619419218a48818808618608605d55a15625604494404404403e33c13c03a138138038038036136003a001 0x99a8bd32d14a65126cc82450032bc006576638a6bc914a98a28d3105166189f25113220e25530049a5782ec9305a8780ad21015400c2700184d79203b24c06a5f80b48501588e0292f11721c82a43a0349786a10e01121b8224ba2349722690d815000c1a1d52443aa68000717a5ea294bb35e9706a4006d39e99a6801a4996e4832d88f65a91a80194d00328a0064f400c9ac9105a86a0ac00613a5a026cb304c00307c0060f62a8224b12448fa0a92c11824422e001c5095e2c0006571e48a849f06884c0c1240150005aa4ac2349562686ad150d592e000c540010a927117a1322ecad3599546a3204d3400da4c803450036832a49765412a802a4d94e49200a91602120ca615d94a2aafb4534004a4ca414500128328c1665102880184d942092006115ea020c33054 12 4095 5 31 11 2047 23 8388607
def cc_3_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41a219a49a09a086a86086086084178649848046132a3201cb1a11811231010c2063060060041040040040021001000 0x11100d22181a4de2349ba26910811000c1a4df34e9b868536c8f66d11a80193d00326b25412a2082300183e00307b3580926b9274d524200347c0068c800c168018259a28bc007176729af4e335200369c006d36711a2801b420034953809266c924001a4600348200653400ca280193d00326b25016a2002b0018469b008b35011000c1f00183d13c029278572690aa4d112c9460d90f8191ec0163d601c93803128405214808001a6c0034b8006952188ae4cf1549440d90ec191ea00e42901889c0292700422680a44c0149984880061122580a44a01498424912405264a284c1124890029318132611a04c1144 12 4095 5 31 11 2047 23 8388607
def cc_3_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e04702288fad725b901bc6de052ea619300904470a28914086229d10a08403661a08d006802c40c505081c60450108080002000 0x42a4fd03c00506826c09280a365004609e24880065b27f8b04fe06c1e60d0fa81927e0304a505c8b20a80020b1f08124f025479c2b0006551f88a400194400309800212000422001840001058f80092791224580540030893e517a7c2294f024600348a00657a650a900194d9ee29400651800ca280193e56a2640064a800c9349705a8ae0ac0061340042500084600308a0021100141d00283600105c0060b5f781280082200303cf38076781260ff1580032a8f3452000ca200185c9e44893245422b02a0018448aa0893c8d422a0223c71240010293d117a79a29001a5a9e24ad3c093800d2680195e9902a4006536778a500194600328a0064f95a09900192a00324d25816a2982b00184e00309a00a0e80141b00082e001044006079e680e80193c1d026100c130014223e703c00507000a0d06d81840213c0052680024b1ef8924ec0440050280060f27482e4e80540010681ec09000ca64eb1409d409800a120014224e704080207800a0d0004163de0249be49135c1126e89c4460449ac0693709227209a4450549aa0880060d000c2e4e1244 13 8191 5 31 11 2047 23 8388607
def cc_3_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6788708d98b03602b8d61aa32ae504738a51422841469ad0198ad64928c5019f13684e0909020d418012002 0x28f8a24600540050286ac17000c2251e1580032a92a41b22f83200285ca3a0b1470150014280018444020286a40f15c81851a35ca326a8ae05028c09c00193481609800a1120301e517038a2c0686bc0c22f02a00184400506800a0d00140a1b10540050680020b28801251446ca268c00065b2890b02b7130a220d800a1a00143250f0609500b91741520501e0028344960400064f12889840403ca1a0714300d0d30184b61547fa29000651000c2620e04800308800a1020481e0028340050400064f102898509034003098006571558a84b5144a0e0b8fcc4e000c9a40804c0050880060f00141c00183441c06000217000da00200409e88b93e114000cae10715094c0d916c191f682e504058a060a83c01427912245a054003088f8c091f101200b014 11 2047 4 15 11 2047 23 8388607
def cc_3_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xea1e24e20dc3d44b6fb60b41ae3a64a039e19c18e78838618418217c362d6015a35815614e44e04e04c14c03e701f000 0xc2e48846c0032d92145829f0364ba1449580b91e0151e80a44b91449560b91dc1529bab653c348a766880069229d1223cf1589702a90a852000ca24aa06c8ec0c8006132148240018449380814e015299922473054a4a0894c88d29409a472054a480693c89123882a0018448e00891bc1129991c532234a5427149c4d23702a499038a460684584a02609246d0548d80891ac0923501a52e340a5a2611a4112720a74cc142a5e2754b04d9be8972bc12296209b26412a3d0234870458d0088f68079e800ec67044a54489198152910224650448c80894a08d29389a4630540030691549123ea2a525238a484680064e29189a52203800306922117a9ba2ed3634aa6a68d3e09369a125531246a6048b4ac912718af4cb15200329b4a452a930a30019456f827cae84c88a89504b1269600bb26016a3c82b4860558c40a80061364c02552104600308a006111ec80f3cf01d 12 4095 5 31 11 2047 23 8388607
def cc_3_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xc209487a9005102a10340066044b8197011a2a34046808b05140628045008a011205e8797cb2d044e189c013802700480c8811002200018502418009 0xf6922000928abe248006092b21ad563356ab469555cd1ab112f56125aac04ad578948015271b624a3f848c00a90800d1f001a3d0032720064c400c9680092900324a002486a802d00185600309d2dc10800c1e80183500305a0060a400c12801821ab86b92d81000051a1d304c0056b9568d400152e001a580034a86d8942ac8140018240030980071700162c001c543f88a000a932ab9205542300030b95581425a818554344aa64b80060d04d126001c5eaa28a4006d39ec1a6801a49aa048200653400ca28018560030aa00613aa7826d4e04ca9a07d2440c800e2f801c5e0038b763116800e2b801c560038a762114ac19afd8135baf86af5d4d4c00da7801b4e7a469b5c097eb712dd6a257aca4a600693c01526801a4b00349200691c00d22801a43aba48356c8feac11dd55237aa446600657c00cad8019570032a600653c00ca680194b00129200651c00ca28019430012820064fc00c9d8019370032660064bc00c9580192700324600617c00c2dd4c05a0030ae00615800c2980184f00309c00613400c1f80183e0030760060e400c19cb20320030620060bc00c1580182700304600607c00c0d8018170030274e0d404f0205374600032b8f24541e88a44bb144a940a92f0d72a391c5460347982b91340529c1ae44d040a808bd4dd1767a126d482459ca2bd33454aa28a700194d00328b510509bf09f2bd13222e25413449a4d02d47e056a8608d508115ed80f3d101d9e44891f415000c2254045c93a2900065125683647c06400309927012000c22429040 15 32767 7 127 11 2047 23 8388607
def cc_3_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87e0d6750d0740cc712c427a9865190640721c05996054550360d0340c12c438084200080000000 0x617000e363d64680038c9601182bfa2c57e450af66a00061b2be83009a030974060f68d325c81857b4647b28b95e8d72bc91c5782340032715dc4d25c02057603800306800615000daa002830ae88d15cd18000e2e5724580038a800b142b882c0018540056b9590d42b792e001a580034a958494000dae001c6c0058d0007192b6a3056c458ad68a000a932b19201ed3404a60995a497000d2c001a54abc4a15a0932b39225660280030480068d000d24002848 10 1023 4 15 11 2047 23 8388607
def cc_3_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xf90df007c837802e90fd203981f300e503c60b8c07082df05be0314d539e589eae04f4d1e80370c6c044d1898011042200400830a0502040c0408001 0x7e8532d00a220512c3a80a967c0b00140e0008140032783dc4d07f896001854b3a058002070004163c701c0036b8006d52cd92a00083c1ee050006081e300e59924800548804012000dae00094c0010280025300040a00094078e06166097acb92d596256b2a4a400293800d25001a460014856508f80151d002a36b2646400652ac90a30f712e00325b64416800c2b00184e78c0840020b400c1480082500304200606400c08c8845ea808a400693400d2280195e9a22a4006535e98a500194600328a0064f96009900192a00324d09c17a1482d4900569380a400613800c269a203e00507400a0d90701900082e0030540060980041100181e7a603b9c917f36a2f66c45bcd68af99d14f2922964e35fc926b7910d5f201a9e3f34fc7c6978f4d1f1e1a1e3825f0034b78cc95c00d29e3224fc5e49a00692f17123e272450034878988fc00d1de2223700346600657f100ade1515a0032af83055b050a980194fc0e29c00653400ca38019457b8286f0850800c9fb5813b00326eafc4cc00c9780192b00324e00648f0082fdea05ebca0b776416aeb02bdc7056b840a76d814800c2380184600308b6d40fed381f5a303b0050756880dc0141b59e0333ec0640060bc0041759c02b1ea05566809ec8013001823001044f7007ec780f3c201d0034a961d176bfa2a801b560036ab628d39eb1a5585346b166855d0976b612a802a3db1a47200a8d6b09188019590032a20064f40049c80193500126200617400c2a80183d0030720060d400c18b152380054680024e00409a09a038003068006972c322ed7e4550036bc006d76c59a73d434ab0068d628d0ab992ed6b25500547b6248e40151ad5e2310032b200654400c9e80093900326a0024c400c2ed5105a0030ac00615400c2700184997a08400610400c1ed5103a0030720060d800c1a801834003062002d525e0204c604cb0e8d161918000e2e5854580038a8f51141ed9a65840580030a92ec0c000c1a58235c0030792440c04f020000b5c 15 32767 7 127 11 2047 23 8388607
def cc_3_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xa029e19a29a09629609609417126846616416025e15e05a25815805615605415025001da1821801420a5043040021001 0xb80d42df85c98c0d000454b76112dd85c00113000414b8256adf156b7a539e49427ae17ade05db0011add045b720f80143a0050d8fe8320010b87c82ab700980042294207adb81db4c120fd0400050d1e401c0018d2d2840b5415000c440039110223c34e0a000c3cb56532d5a40b58d42d514cb68d2ad9b46b6497ad8a5ab6095ad7a5200593800e4a0039180164236c8f8fd23db284b400529b5c49400521b5a16ad4856b50139e40426b20e5080310030b4ca82900309507021b420d2d281cb4a4f000414b4c5300154467a152d202c36c070fd84c0050e2d0030b420f000414 12 4095 5 31 10 1023 22 4194303
def cc_3_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c29c09c09c09827337207206095e15e05e05c15c05a15a056256056054152150150017d1601411020e1026001000000 0x109976c072ed8a2000814bc88bd78914af0926ddf2457aa0ad754156c28235de045bba07c00a0e80141b20003200105c3ec0aaee01300082289c03d7680762380e001c6c7b28c1761171e28b4001964bae2b0f5c1b2ea82c5c50500010b974cd7000628001b5cb9e268006d70004ac00085cbaa8bcf59176ea1af001b5d0036b962cd6400daadce352b146a3748d3ae89a6dd0345b9c68400a976d892c802a55b9a4a3730574004acd961550012a372c4f6e509a80185d8520b200615645828dc9049b90083718172dd82e00084c0010296f05b2e28b23c912cb880a970c0b1eb00e09a014 12 4095 5 31 11 2047 23 8388607
def cc_3_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x961cb023891428a045021850c08214102080fc27c0be01e82e837403a01d00dc32d094089824c02210c145042410c18504202004 0x15225f5048be00897e412af80235ec03e796064810d72fa01c5f9248b7e088002152dd8225f5248be84897c44e2f892009a35cbe44a17c04e2f712a5ed244bd8290f5117ade22ee0035dbfe6aa006d36c59a4801b45b1468200a936ff1255fd249bf84917ec91801522802a44b5e483660534004a4dfa1450012837e016afb82cdef056bec0a2006136f982541404981c0917bc11800c22c9c041bd607cf280cae302a5e701c00109979c5700040a5e916cbaa2c97a0152f30163d401c0030891340722600e5e3244ba608912c0722500e44901cbc08a00021300041644801c 13 8191 6 63 11 2047 23 8388607
def cc_3_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20de2de0de0dc1da1da0da0da0a99a429489409029008e188384259658044a40240022f2011e11e01e01e006c022001 0x61e244c2408986d1424901a61f45ec3a8a58709370d122df815ec062bb75c556e08a900194600328b6b44f90509910012ab2224c00615800c2ae1904ec3009b85c115e28215c101d78a03580805b0b00ac0e0140030880060d2f90275c004200306c0060d6d601720902200303400605b091ae4d705c9ac099840d730789a4d505c0036800060d000e2f3d845d0036bc006d6400da9614351c266a1844d3b071a100193d00326a00617b0682ecd405cbde09d6f810800c1b001835b5205c81c08800c0d001816bec2d97205926889660b05cb880a8f600b1eb00e49c018916028f50042f682e5ee04c0036b5824d59e99a7001b4dbd60bd6f414800c2300184500306d8200d65981a5a802e40c04400606800c0b3cc01c7960398191b000e2e3d9450c0a6b1810d53018b46021580032a97a41a2de0303d5054794038003151e60185e7050 12 4095 5 31 11 2047 23 8388607
def cc_3_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xf68e68e41e21e01de1ce8cc1ca1c81c80ba7b43b21ae28b276a7416c46c06826616602fc26424122122016616002a001 0x167c4e000c9a5b404c0050880060f00141c00183436c060006572d20a800185c0050b0006150db0285b303c0050695700d00800a02001c0036998b51731822863b1580032a96601731d02c6390541f20a0006111ed12262b134c6e8d98d91831512263506c1f60d16581931a03062925479c2a000611000c223da2440032898c517b1822962924600348b87056800cab00194d00328b78416ae582b00184600308a00a0e80141b00082e001044006079e700ee2924c0032b9674541e68a000085c0030b00061500042800082cb24048006111ed12261b158003289780161ed1a862b05c0030698b517b16229001a5ac544ad8a493800d26e1a15a0032ac00653800ca6801945c5028577c16ae502b00084e00309a00213000c2280084200507400a0d80041700182d00105966c0940041100181e79a03b6500f00141c0028341c006000a05000c1e00194cc4a28189013001424002844c4608000699000d2a5f716cb922c9884172f402a3d401c852031050051eb008610044 12 4095 5 31 11 2047 23 8388607
def cc_3_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c68c08638608608607e47e07e07e07837614b64814804613a63a03813803612682412402212201281010e10e0026001 0xc3c29583c51af18255cf0469e403cf400772e922001944caa08996c8e32d11a001938cb226995c8d32b09a655038003288f6d17b3322ee6534acc868d8c093731925660246cbe48b9789130e8ad60e15600329b97052b2c0a300194500328978816ae702b654046ca608b500079e780e80281400308994456000caa00285cca00b193c1500142800184c408461934d73261aa0028484180816c40f32581c64a0344000600061100152a64846cc8e8c19181b001434002864c8a0c000a0e1058181a701449603990c4e000c9a5af03cc840719040d0fe818553044 12 4095 5 31 11 2047 23 8388607
def cc_3_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2057e0ef80df00bd03466a880d081a1014202487a1cf39147200e401c01380046547c20b0916002c0054086090c0014081c1828205000a000028000 0x146800609000d24002848003088006090d512668135ad006ad9fcd3b3f1a167d25ecf84b59ec95b3d1291a524e00549400a91907121001a3e00347a0064e400c9880192d0012520064940049080183d00306a0060b400c148018250030420061704f126001b5acf06ad344d3800da680185e0030bb6f412b3b823001836cec06b5380d33a81725202200303400605b5522fea845bd4c8afa8114c00dafe9c35e0036b6006d6800dabe983560036a6006d4800da7d8f34e00369ba5497f4912de8f257d144a7a2093f43925e85247d044860068fc00d1e801a3bcf24720068dc0151a801a3300346200657c00cad8019570032a600653c00ca58019470032860064fc00c9e80193b0012720064dc00c9a8019330012620064bc00c9580192700324600617c00c2f00185b0030ae00614f3a02900184bc0e09400612400c2380184600308600610400c1b80183600306a0060bc00c1700182b00304e00608d6081100181f00303600606800c0b801816003027999182e18ac0019547a22818001b2e883200185c7ac0b0006151ea02854604c7b28bd99917716926e71245c3e2b584455800ca6e7014acde28c0065170302ede405aba40ad76015400c26de404acdc08c00611400c2248801e7a203af6517000ca63c5140af4088f6d1b000cb65e61600030d8f581a000c323d4060bfe0b9740151e80a066656ccd46919a4d1000d2466824479e2a180852000ca2582044cc448996c5133091a65a134cae068f6891000ca2662238cc24699744e32c89a656034 15 32767 7 127 11 2047 23 8388607
def cc_3_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xf20f9030b1801be0df01f42f417a03719b80dc05c4ae01700949480a4011828813441a009103c31e00b105802c00448008000000 0x5aa001c5e0038bba7cd674f1a8c8134d84a693200d164e1a0802a4dd3a49200a9173d12080194d001292006514004a080185d0030aa00613400c248018450030820060e400c18800b5c00306800717800e2ec8135d8526b3200d56479a8e9b349d3468200a9773e12c802a55d324a2006574004ac8019550012a200617800c2e80185c0030b20061573c02900185100309c00613400c22e78042c120740060d800c172c50220030340060580142c002b5c0036b1a5cd5000da86960580030a9a04d20015a2001a4ccf8491a5091000d202c4030d26050006093489b6001b680056c8006d834011c002a340030d9a40181618101aa344d1a0800061334712e68c2540034999e892345922001a4000305894808000da6002b4834a688006d033f924002a44d120700060d28392200182c40c041424d734212000185cd0c0a1a10d533f1a4002b4400349883892001522001a40d0605000609000d1a001824 13 8191 6 63 11 2047 23 8388607
def cc_3_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7038e031c06380c20b8207000de83bc033c7a6824c817f34fa09f403d827b00f601b0790cb1d0838045040a0010081e043c007800e021c000070000 0x1362480025535e0a66bb144104248002050004a44c2040d708a026c502608180821300034bc0029680052b001a52d8449db0492b5f9236be242d7a47c00a8e80151b6ba232d722bc00654800ca56b7146003275ad84d88189700192dd5a0b400615800c274c004200105a0060a40041280182100303200604400d36001a640032c80061b00040a00195e0032ba006557598a93d814a00328c0064f96389900192a00324c00615800c2ac8f04e7ac09561411a1482128303e00507400a0d92f01900082e0030540060980041100181ed6603bac011000c1a00184cd6007800655800caaeb114e92628400617800c2edc104ad5e08dab80f92c81910802ad5a04c00605800c0a800814e968bfd2516fa3a2bf43453e846bfd00d6f9f1abf3d353e7469fcd0d2f979a3f2c343e564be00696f9512b801a53e4e49e00692f90123801a43e3e47e0068ef8c91b801a330032be0065775a0adeac15a0032afc3c55800caa80194fce829d82852c00ca3cce14397c2840064fdad09d80193758c2660064bc00c9580192700324600617c00c2f00185de1c09fc0813b7f825db604adfc08fbbc11b72821c0d042dc807fb500fb6801d80283ad9e06e00a0db63019a2403200305e0020bb6201590102ad8604fad409800c11800822d6803fac807b5600ed3e354910698006172de828492034d3e8d9a6d19000da642934884a688006d035481c001834d4a8a1528db000c366a7060a708b93c8d3352ab269e46cd348c950117000da649c34891e688006d035211c6a3234003271a884d35081c001834 15 32767 7 127 11 2047 23 8388607
def cc_3_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01ac2aa1aa0a81a80a61a41a219e263e5e25e05834e54834804234204203c33c036334120a1e11260a40a0081080004 0x1a92380034b88040a000c26000a34db20600060f000ca66d6350003299b8cd7b711a96e134adbe68c0069780152d002a560034a5b7893b6e9256dc246db6484a208f91e11eeda13ddb026baf44b400494ed7125001243ab816b6a82b67504e986084d6c0e53101880182d5000520060952f010ece034da4039b480f00141a000814da629800a511a88366d102c5100388f81300141c6cd030d96089b380f36481223d03cd960689100711a01e6c90344600380020511e0a66cd1444b2258a5c1b36602e6ca054003079b200d36381600281c0010280064f08189a10812c0030d9b140b00040e00083c2060500060835680e0008140038a000a9336012000b040 12 4095 5 31 11 2047 23 8388607
def cc_3_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a3cb0a5812818c245062811018804306102fc37e03d09e807213801810c006002c11600a0450024109242880c20408104080001 0x32b92fc542620a042505cb74091bb41035780e000b4889a0611300c37e11a6fb134896081b9c0e0f69221ed3408940811241037a228000b408900610e8d4379128001c5eb168b520115800e296fd35edf46a56e8d39ea1a6802a4ddba49200a9177c920ef823ddee46bbd8534004a4ebf145001283bd44f77989aeaf05ade20ad9dc13800c26bd604900308bbc010a27020c47040cee07d7100e6628194cf031ddc099bac0d3748126e701c83e099bac1120c8266e9044dce088002052120ae6ed1549440d9bb01337502200183cdd0069b980b1ea00e6d304847808000a0d35700e25b244da40900028d0d491a6e0040 13 8191 6 63 11 2047 23 8388607
def cc_3_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xca4c81c80c80c04acaa63a6092a9018c28a18628608605f45265205205204c34a14a048146144144044011a0e10c1006 0x6d913c0052680024b00140a00183ce38099c6c1100041a082024003299c785038e826002848005089c681036c01e002834001059ad8092e00246f2044874069c549378992280184e00309b7000eb8b81b6d602e4b004400606800c0b001844e2a6a00061112b8107133404ac04000717b59a2e801b5e0036b2006d4b8c1a8f16350e2849bc4891400c2f71105de200b800613800c26dbe03ade206db540b92a01100181a00302d31c54000ca6493140e020b1090142c0022000b44e18469c2c4d0d51a2708040354498002d1386a2f70a4520036bd62cd6a401ab001b5293869d090d3784926f0724500547bc188e40151aedb231e0a29bc105176109e800939e0626a0024c705824c3104100307b22c0e400c1ac29031ddc088002053808ae5ba154b822597d81b38001649c01c 12 4095 5 31 11 2047 23 8388607
def cc_3_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xc496a2c8d90a6d486905119e53c22d414803001e232a640c81722684a2905201d73a0650c09803004d436806 0x3890aa73f06c0050709680c36389c001934dc409800a11000c1e002838003068a200c0d502670905cdf00a800a1339e02473b0440050800061510080a1a903c406039ce4db39c1b2737138003269b84130014226dd03ce6c071cd40d0fe81870814cdc027800a4d00140a00184c3da08800a0d0004167310240032b9ccc5439902e0028580050a9cc0143838266f7044dbe07800a0d36d81e72e038e5a0686980c3628ac0019540030b80021600042a001850001059ae409000c3600084c9942a1c141737a82a6c204ce52091ca0110780204c9150de80a80061135c01200b014001089c880f00141a09b02400e039c995a392ab000195ce482a13205039182e0f9058d7e0a9c84143820266f3044001059adc0936d026002844d7a07800a0e00141a0e2030 11 2047 4 15 11 2047 23 8388607
def cc_3_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8054c0a9805300a40538227004b8596032c024824900910322023c147808e030828c6994092702480c8c0900320003c086c1870d051208040418001 0xda475c030003099d6c103ae1ae75b3500058d80071a000e3275f460ebc6d9d74d8000c2675a040ea64b9d4495000d2274f028003048006d30d892a000928eaa248006093a99a81b1450ea2681d3cd43ac236757460eac4d80069a000d32754260ea44b9d40953a70140018240038be00717b5922e801b5f0036bdec4d77d59ae001b5b0036b2006d5c00daa801b530036a5ea4d47d09a879e34ff32697e50d1fc39a1801a5f0054ba00696c00d2c801a570034aa00694fc2128f7d24feee497dc491fb5921f6523fec0477d648dfa691980195f0032ba00656c004ac8019570032aa00654c004a880194f00329600651c00ca180193f0032760064dc00c9980192f00325600649c00c9180185f0030bc00617400c2780184e00309600612400c21f0f0420030820060fc00c1de0c03a00306e0060d800c1980182f00305c0060ac00c1380182359004400607c00c0d80181a00302e00605800c09f001580032a933450000c2e49c0580030a8f50143868266fd04413c060006532498a074a0440030b80065b25f8b074806ce18099bf0112660a070b04cdf6089d18d23a29a2001a48e8848932c543730a4001944e140b9be815000c263d40480030892701038a0b26d11580032a80061714402c0018540050a1b8c0f00141a001a30005090970103a081a001a54 15 32767 7 127 11 2047 23 8388607
def cc_3_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4531a6049390320238bcb780dd5b83706c2a75482634a28c9109c638064cc09802e23e0708c214428014002 0xf006b9dfcd43c1a3678236cf026c1c50143bf02400184459a061de40a000c12000a34ef26a1df11b3bda30002b6cef46c000a9b000d34001a644bc4c0b300c3bc014001824edc480006173b9828713040596041dccd4000eb6002d68003ac8a19583bb1ae7753500054b9dd0943b692000186cee40c1c481016501076e3540030589600812b81076e3404ac040006113b823676f460eda6a9db09b000c16254020003689d9c12000c22001b4cece6a1da91b3b4a3076836c0036d0006d90015b076603800306800691000c16209020003680006113b2236763460ec44d80069a000d3276126000305881c08000da0002830 11 2047 4 15 11 2047 23 8388607
def cc_3_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xba6ba0b43b40b02a089c29829809428297667226c36c06826806426406215a45a056240b4003c20d80a1062003000000 0x1e811b3371b679f3600030996f81030881c000b44f36090006113cd9a843d05cf3a8d9e71181ea9b6001b680036c90a4d83cd01c0018340016b9e5814000c2e452050f2c6b9148d4000eb63d6568003ac9241583cc1ae797350f246800061b3ca830790238f1c4680064e3c609a7890380030691f5143c589a001b4c1340818400e3c81ae525350f1c6b9490d422a9a078c35ca466a1e2cd130781c78935ca446a1e4d1b290a30792454f226d9e3c8e3c691a001938f14269838123c401c00183400309800a103bd1ad7743560054bc9789694312b002a52f0c49dd8492bc292375424200347c0068f400c9c80193100325a0024a400c9280092100307a0060d400c1680182900304a00608401410780048003089c54143bf824001844 12 4095 5 31 11 2047 23 8388607
def cc_3_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xa306a300a183a082a001a000a0009f029e8193968896614f60814fa24f014e024e004e004e003a283981222f218120821f031d831d801d801a8602b001030002 0x10813800193411912800083c10b0280018207bd238002a34010038020018000814001c5800095c000814000950000a5e001a5a001a56000a527bc24e7bb24a7ba2467b92427b823e002a3a002a367b723200195a7b615610b12e00192d00082d00182900082500182100181900181100195d6b315a00195600195500194e4d114200185e00185d42504e3d404a58004649c04223e03e00283a00283628803200082e00182a00182600082200181e6b301d81a45f81945b81845781445381335f81235b81135781035380c34f80734b8033477ff3437fe25f001a5b7fd257001a537f924f001a4b7f4247001a437f323f001a3b7ef237001a3300195f7ea15e00195d0019570019556b41536ac15200194f62014b61514a00194754c1464d014300193f37f13e35c13b0019372da1332d313200192f00192b11812a00192704e1260019230018570018560018557e904f7e004e7dc04b5d904a7db0477d60467d20434890427d103f7c903e7c603b00283a7c50370028367c103327e03200182f00082e7bf02b10902a7be0277b50260018230008226b401f7b401e6ac01d001a4458a45e3d645a3d545648145266e35e79d35a798356793352001b46001b45002a4d7b2249002a4576124176a23d76423975e23575823100194d00094900194500094100193d00193900193500193100184d00184900184500184100183d00183900183500183179601c75c03800183479334f7b034b5d434766e34378224f77c24b7762477702437af23f7ae23b7ad2377ac23300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813001a4c79f45e79c45a79745652145248135e42935a49035658a352001b4e001b4d76924d76324975d245757241002a3d7aa239002a3575423100194d00194900194500194100193d00093900193500093100185e71805200184d61404a00184961304800184600184500184400184100183d61403a00183900183600183500183400183100182e2d202200181a00181679b01c7670380018342d103000182c20902000184c75b0402d002075325c7a42540019287a312474f02800182479f34f7a834b47f34752134378124f77b24b77524776f2437a723f7a623b7a52377a223300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184e00184b00184700184371604200183f00183b61303a00183700183600183300182f00182e00182b0018270018232ce02200181f00181b00181a001817001816001813001b4061204800183400184c5c0040 16 65535 7 127 11 2047 24 16777215
def cc_3_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d03c65ba6b81b42b40b408968808618417866c66a16a06a06816426216013563213012651a61a01811610c50a1005 0x1f78532ed8a2000814fbe2b9778552e48327dd02c85203970456000caa61714891e0b9778123ea0205d334c0016a176c14240a2f001c5a0038ad62914bed1ad7d9356bbc69cf58d3401526fcd24900548bf60907eb8a6800949f7428a00250400c26bd404900308b284106f401ccd2031faa098002052470ae7d41549262590f8193e98163d601c5ac2800064f12c8987c804850408000a0d00051a001a5400309892c100d381400183cfa06b5f3cd580152f001a5a0034ac00a94be71277cd24af9848df2c9092f11f28223df7025a0024a7e50928009216ba072a280c400c16a2802900304aa20087e201a000814f9029800a511a68327c702c4bc0380065316a0a02d513050609800a0e3e18187c403c001028a08533e18a226a064f8405800a0700040a00193c216268006193e001600081c 12 4095 5 31 11 2047 23 8388607
def cc_3_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41f223883c40e00e7273038c3c216102b174069e0ce067012068c14602109080609291d4029824c02601300980461a300142002 0x195c2102a000615000cb67c01600010d80061a000c32000860001059ed80900800a000b40c382b1ff052000ca25e105892e0a1ef0133fd8247fa0441e60800061130d8ac001944bc00b0002d10038247f8568feeac040056000caa61a148fec0b83ec163dd02a7f5050bbe09125810000c9e0e9130f7007800a0e00141a0e60300050280060f000ca67f2140fe209800a120014227f0040bda0b9f900f000c23001845fc607d2540cb59a2f001c5d00369bfb8d1400d257ed249fd849000691800d2080194d00328a00615800c2a801846fd608bc40113f101f494032c302b185852000ca27df05891c0a16141135880e000b448f66b9f78143f21a25ed244fc6291fa116bf3a2b48135e0036b4006d5ac51a942934e91c69a00a8f7f311c802a35f96463ef04f40049cfe5135001263f8817b5882961904ac4209353411a4f02080183dfc20750500e60701c54d03600306b2700c5c08172d702223403414005bea8227de01c 13 8191 6 63 11 2047 23 8388607
def cc_3_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4036606ac42e4f560c9c2118423004600860ce451b032d1248248419001200040006830c81180230005c087880e021a04340038606020c001800006 0x1ab25c001a54822358002b5482126c81f264001a5c81e25881d254001a50001c5f7b445e001c5d87735f87635b874357869353001b4f001b4d001b4b864349001b4785f345001b43001b4185d25f85c25b85b257858253001a4f001a4d001a4b001a4a85324983e248001a47001a46002a45831244001a43001a4182e23f82823b82323781c23300195f00195b00195700195300194f00194d00194b00094900194700194500194300094100193f00193b00193700193300192f00192b00192700192300185b7ea05a00185900185700185600185300185100184700184600184500183f00183e00183b0018370018334d303200182f00182b00182700182300181f00181b00181700181300195c5c115061f1487910545e404849a0407d31480019447e805c7da05400184c3d604800184442904000196c7dd16000186c3d60680018644290607e704c7d904461e1485e3048499040817348816344001a4881524461d1586161480019445e20584980507a00442d415800195476c0542d91407c21380019347d004c00284400183c00283800183425e03000196c7c71602d813000186c00286800186425e0607cf03c00283400193c25913078303400281480f14800194400284c80e04880d04400284000195400185c20302080b36c80a36400193c20a1307cd03c80903880803420003000281400184c00195c80615080505c0028580028548040501a70148021380019347cb03c8010388000341af030 15 32767 7 127 11 2047 24 16777215
def cc_3_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1660030017c1b81db06c85640b205806b835c0a03a8a13829c04231e0ce827013801a089104021c10e006041080410104080001 0x85134f85034b84e34784a34329e24f2fa24b84924784424384323f84223b84123783f23300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184b7ec04a00184700184600184300183f00183e00183b0018370018334d903200182f00182b00182700182300181f00181b00181700181383923083823000185c83b05083612483512483904083603083523483834483725c002a54001928834124833028001824002b4f002b4b002b47002b43002a4f002a4b002a47002a4383d23f83c23b83a23783223300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813001a58001b5c002b58830354001b5082f258002a54001a3482a038001834001824001a5482a24820804482d358002b54001a5c82c25882b254001a50829028001824001a3000283000184c825040825248002a44001c5c827458002c54001c50826258002a5400184c824040820254001a341ab454820248 13 8191 6 63 11 2047 24 16777215
def cc_3_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xce15f22e07604ae0d50a6132828e1c6061867663a01a0cc046002c11504a025001a38d006803401a00d0040a1c10a1020c100002 0x296248002a44001c5c002c58250454001c50857258002a5485e0480018442fa358002b5473f25474146c85a250849248002a44002a4484524825504485a364856358002b54001a5c288258002a54001a50859028001824296048001844000a34845028001824001a38001a400028404e103085735e2fa35a84935685635282f34e82d34a82634682234225025e002a5a002a5628825285524e82c24a85424681e242001a3e001a3d00193d00193900193500193100192d0009290019250009217ed05a00185600184e4e004200183d00183900183500183100182d0018290018250018218520480018444df03000183c49503000185c84f0504de0304dd03020423884d23400193884c1344dc04084b03800183484804c84704400182c84602484501c4db04082a02800182400184c8250404da03084025c820254 13 8191 6 63 11 2047 24 16777215
def cc_3_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x8100810081007e06692a3dd73c82370b3485330330062f022d832d802c822c802b822b012a02270626021e101e001e001d021d001118108110800f820f80001f 0x87e238002a3400093887d13487c03800183488234f88134b87f34787b343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182900182700182300182100081f00081b0008170008138f745f8f545b8ef4578e9453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f000a3d000a3b000a3a000a37002a36000a3500095f8df15e00095d8d615c00095b00095a0009578ca1560009558bf15400095300095200094f8b014e00094d8a714c00094b00094a00094789714600094588c14400094300094200093f00293e00093d00092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183900183700183300183100082f00082b00082700082300081f00081d00081b00081a00181988301800081700081600181587a0140008130008118522485bf044001c5c3d4458427454001c5086835886335485125883d2548780480018444e503074835485025883c25400183c49403087335084f24883b24474a46c87235084e24883a24400186c87506083924486d13483824486c13487305020424887124486f248002a4483613483513486d04086c35486734886234484c1488341444e403084b248833244872464866458861454001b5c49c3583d7354001b5084a25883225487023886e23400193886b1344e304086a038001834000b4486713486845e86645242735e58b35a48035649c352001b4e001b4d002a3d865239002a3581e23100194d00194500193d00093900193500093100184d00184500183d001839001835001831000b5c86213400183458b45d3d44594804553d7451001b5e001b5d86334e861342002a5d82c259002a5586025100195d00095900195500095100193d00193500185e00185d00185c0018590018554e20520018517ee04a00184600183e00183d0018354e2032 16 65535 7 127 11 2047 24 16777215
def cc_3_68 : Nat → List (Nat × Nat) := unpackCursorV4 0x93064c093023858e0238088199a26601980660198066018066001800600168632a0c803200c803008c003000c002a180a802000800200002 0xb48000b50002a5c89315c00185c89c05089a238002a3400093888f1348990380018348a645e8a545a8a245689f45289e35e89d35a89b356898352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100094d00094900094500094100093d00093900093500093100184d00184900184500184100183d001839001835001831002a5c89425089315c00095000185c892050890238002a3400093888f13488e03800183489634f89534b89134788d343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b00081700081300185c889050887238002a3400093888613488503800183488b34f88a34b888347884343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b00081700081300185c880050 14 16383 6 63 11 2047 24 16777215
def cc_3_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xe006f07781b42da06d0338d981cc066031878c0c605d19dc4ec07603b01c84e40720390198c2e81600a045002800c20600300006 0xb4400185c8bc050000b448ba238002a348aa1348b9038001834000b48000b5000185c8b50508b3238002a340009380081348b20380018348be45e8bd45a8bb4568b84528b735e8b635a8b43568b1352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100094d00094900094500094100093d00093900093500093100184d00184900184500184100183d00183900183500183100185c8ad0508ab238002a340009388aa1348a90380018348af34f8ae34b8ac3478a8343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813000b448a425000095000185c8a3050000b448a1238002a340081348a0038001834 13 8191 6 63 11 2047 24 16777215
def cc_3_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xa102840a1027c29f027c09f0264671a1c017001ac56b01a816a01a80641990064017863898e003800e003800e003218c803200c802c1802c 0x185c8dc0508da238002a340009388d91348d80380018348de34f8dd34b8db3478d7343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813000c54000b54002a340081348d4038001834000b5c000c50002a5c8d02508c615c00185c8cf0508cd238002a340009388c21348cc038001834000c5e000c5d8d535d8b63598a23558d33518d234d8d13498ce3458cb341002a5d002a59002a55002a51002a4d002a49002a45002a4100095d00095900095500095100094d00094900094500094100092d00092500185d00185900185500185100184d001849001845001841001829001821002a5c8c72508c615c00095000185c8c50508c3238002a340009388c21348c10380018348c934f8c834b8c43478c0343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092d00092b00092700092500092300184f00184b00184700184300183f00183b00183700183300182f00182b00182900182700182300182100081f00081b000817000813 14 16383 6 63 11 2047 24 16777215
def cc_3_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x87808701870083876dac464f4502400a3f023a0a390238023604360033062b1028062506220622001f0617101681168016801582158013051281128011030022 0x8fe0349001448ff05c8fd05440203c00083400082c8fc02491734f91634b91334790e343002a4f002a4b90d24a002a47002a46002a43002a3f002a3b002a37002a3300294f00094b00294700094300293f00093b00293700093300292f00092b00092900292700092300092190c04f90b04b90804790404390303f90203b9010378fb03300182f00082b00282700282300081f00281b00281700081396045f95e45b95a457954453002b5f002b5e002b5b94c35a002b57002b56002b53945352002b4f002b4e002b4b93a34a002b47002b46002b4392e342002a5f002a5b92a25a002a57002a56002a53002a4f002a4b002a47002a43000a3f000a3e000a3d00295f00095b00295700095300294f00094b00294700094300293f00293e00293d00292f00292e00092b00092900092300292200092100185f7ef05b00185771905300184f62204b0018474e604300183f00283e00183d92103c00283b0028390018370018350028330028329190318fa03000182f00282b00182700282300081f00181b001817000813000c54000b488e816c8d21648a615c0009588f81540009508be14c89e14488b018882014000b5c000b448e716c8d11648bd15c89d1548b614c0009488f614400094088a0188810148d01548a41348c6144893134000c50000b5000185c8890508e615c8cf1548bc14c89c1448890188f1014002b6c8f43608f326c000a608f216c0009688a21640009608e515c8ce1548bb14c89b14400186c8f006088801887f0148cd1548ba14c89a1448b313488701887e0148d915c8c21548aa14c88f14488601887d014000b54000b44002a340081348850380018348e415c8cc1548b914c8991448850188eb0148ee348002b44000a488ed2448e316c8cb1648b815c8981548b114c0009488ec1440009408ea04800184488401887b014000c5400185c8e6050000b54002a348d91348e4038001834000b5c000c5000185c8e1050000c5e000c5d8e835d8e73598e53558e33518a634d8e23498e03458b1341002a5d002a59002a55002a51002a4d002a49002a45002a4100095d00095900095500095100094d00094900094500094100185d00185900185500185100184d001849001845001841 16 65535 7 127 11 2047 24 16777215
def cc_3_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046021870818011a98d006023001800c005822c01600b005802030c105042801400a00404200100080010c0800400104002000 0x2479ae48eb500028a00050e000a202760309206b4005d580031c800631001abcfe4568006ab38f152001a9cc4a528006a3275942001a7c0054e80069b001532000a5c0034a80069300052291f0bcfe016a4702b38d05291b09cc4612a4682327384200187c0010e80021b000c3200085c0030a80061300042200183c005076461240016449150b92281424491c001634000a712224d24401c487834002c8c00591400294800521001c90005912429ae484b5090709920c111b641e00043400085920a0924001847f044 13 8191 6 63 10 1023 23 8388607
def cc_3_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x830a081810604067699c067019426501940650188362018805c1970044610c143010c03244c803200c803008c003000c002a180a80200002 0x93f028001824002b5c000a3494445e94245292c35a002b56002b4d002b4594025e93e25a93d25693c252002a46002a45002a3e000a3a000a36002a3200294d00294500292d00092900292500092100182d93b029001825623021002a44938144002b5000185c93405031523c000a3400092893212493102800182493945e937452002b4d002b4593625e93525a933256930252002a4e002a4d002a3e000a3a000a36002a3200294d00294500292d00092900292500092100182d92f0290018254e7021000a34002b5e92d35292c34a002b46002a56002a55002a3e92b23d00293e00293d00092900092100283e00283900283292003190d03092725c001a50001a3892523492413800293400083892303492934f92834b926347922343001a4f001a4b001a47001a43001a3f001a3b001a37001a3300294f00294b00294700294300293f00293b00293700293300092f00192b00192700192300184f00084b00184700084300183f00083b00183700083300182f00082b00182700082300181f00081b001817000813001a48002848 14 16383 6 63 11 2047 24 16777215
def cc_3_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xe48e02e00dc2cc8c44c02b46b40b029108e18e08a28a08248018005185004e14e04e04834800fd0c10c0082080004000 0x95336894b360002b4c95f348002b4493534092803c91603000182c91402095c03c914030002b6c93e368002b6495d36000186c95b06092603c91303031523000092000182c91002092403c91203095225894324893824093223092302c91102095603c91003095136894a360942358937350002b4c959348002b44930340958248002a4400094895714495504800184492203c90e030002a44002b44952144315238000938950038001834002c58953459951451002b5d002b55002a56002a5594f24e93e24a94e246935242002a3e000a3a000a36002a3200295d00295500292d00092900292500092100182d94d0290018257f0021002a44002c5000184c94804094b45994a451002b5d92d35a002b56002b55002a5e002a5d94924e93c24a947246930242002a3e92d23d000a3a000a36002a35000a34002a3200295d00295500292d00092900292500092100182d94602900182571a021002a44002b44943144315248000948941048001844 12 4095 5 31 11 2047 24 16777215
def cc_3_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd601a80af8b5f00bc05446a840d080a0033e067c04f809f013219fcd3f807f00fe01f01be00750eea01d00ba007302e00d58d05cb0b0014040050000 0x185c97e050000c5e000c5d96f34d97f34997d345971341002a5d002a55002a4d002a49002a45002a4100095900095100094d00094900094500094100184d001849001845001841315238008134000c5e000c5d97b35d97435996c35597a351002a5d002a59002a55002a51002a4d002a4500095d00095900095500095100094900094100092d00092500185d001859001855001851001829001821000b44977050000b48315238002a3400093800813497203800183497845a97645697535e97435a973356971352000b4e000b4d002a4d002a45002a3d002a39002a35002a3100094900094100093d00093900093500093100184900184100183d001839001835001831002a5c00185c96d050968454000b44315238002a3400813496b038001834967040967340000b5096834096605096f45e96e45a96c45696a45296935a965356000b4e000b4d002a4d002a49002a45002a41002a3d002a3500094d00094900094500094100093900093100184d00184900184500184100183900183198b45f98945b985457980453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5f000a5b000a57000a53000a4f000a4b000a47000a43000a3f002a3e000a3d000a37000a35000a33000a3200095f97c15e00095b00095a00095797915600095300095200094f97014e00094b00094a00094796414600094300094200093700293600093500092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183900183700183300183100082f00082b00082700082300081f00081d00081b001819000817001815000813000811918030002b5c962358002b5493c350944348939340961258002a5492903c917030 15 32767 7 127 11 2047 24 16777215
def cc_3_76 : Nat → List (Nat × Nat) := unpackCursorV4 0x990732026404c0197032e02149428085010a0214040847f04fe01f413e806d20452c8800f041e0030186000c001604182830006000a0414000050000 0x8a423c99f028001824000a3400092c9a235a002b56002b4d002b459a025e99e25a99d25699c252002a46002a45002a3e99b23d99a12600292500182d9990290018250e00218b323c932124994028001824000a3499112499113c00092c002b4d002b4599725e99625a995256993252002a4e002a4d002a3e99223d99012600292500182d98f0290018250db0219bf45f9bd45b9b94579b4453002b5f002b5b9b235a002b57002b56002b53002b4f002b4b002b47002b43002a5f002a5e002a5b9ab25a002a57002a56002a539a3252002a4f002a4e002a4b99824a002a47002a46002a4398e242000a3f000a3e000a3d00295f00095b00295700095300294f00094b00294700094300093b00293a00093900293700293600093300093100292700292600292500185f7f305b00185771f05300184f62604b0018474ed04300183f00283b00183700283300182f00182d00282b0028290018270018250028230d902100081f00181b00181700081396f15c00095898c15400095097815c96915497414c00094898a14400094097714c966144002b6c98836098716c00096896c16400096097614c96514400186c986060315238008134984348002b44000a4898324497114c000948982144000940981048001844 15 32767 7 127 11 2047 24 16777215
def cc_3_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0b44b40b21b20a28a01a009e19e08aa8815f55e05e05a25a05625603703413403403022e12c12c0092061060003000 0xb264df248002c8932c90000aaa00166c99e4d00059926f1304dd96c000ac00031b26e830000634002a79370d2000ba200164c9b749000591264d200005489b628936a12000622001554002ebc005d7400baacd53529a2694005d1800b2b0016559aa47a0018e80031b001635000c680054d800a9a80152a000a53366498002908014390ea0620018d26b89a4d713c000a58005d7400baa801656002cab36293a679254d82469964840058fa6bd1ecd6926002a4a0030b66b014800c250e60420018d0006264d4040000c680014b000baecd535a002eac005d5400b2f00165d9a949d33892a69d234c9a42002c7d34c8f66949300152500185b3480a4006128710218a146914292268424000c44 12 4095 5 31 10 1023 23 8388607
def cc_3_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xd301a6034c06980c61b8a07100e200c4016a3ed405903b201306a5c0ca8292072402440b99e7202e205c00b8007000d615a80a81a07920c041800006 0x9de5649dd348002b44000a489dc2449d316c9ce1649c514c0009489d01440009409db0480018449cd15400185c9d935a9d8356000b4e000b4d002a39002a3100095a9cc1569d714e00094d9d614c9c413e00093d00183d001835000b54002a34001834000c5e000c5d9d43599d335148134d9d23494803459c5341002a5d002a55002a4d002a49002a45002a4100095900095100094d00094900094500094100185d00185500184d001849001845001841008134000b5c9cd144002a340009380018349cd248000c5e000c5d48135d9c73594803559d03519cf3499ce341002a5d002a59002a55002a51002a4d002a4500095d00095900095500095100094900094100093d00093a9cc13600093500185d00185900185500185100184d001845000b4444a050000b488b3238002a34008134010038001834000a4c9ca45a9c94569c835e9c735a9c63569c5352000b4e000b4d002a4d002a45002a3d002a39002a35002a3100094a0009499c41460009419c413600093500184900184100183d0018390018350018319e545f9e245b9df4579da453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5f000a5b000a57000a53000a4f000a4d000a4b000a4a000a479d5246000a45000a3f000a3b000a37000a3300095f9d115e00095b00095a0009579cb15600095300095200094f9c314e00094d00093f00293e00093b00093a00093700293600093300093200092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300081f00081d00081b001819000817001815000813000811000a349c1358002b54002a5c9c0258002a5499c250 15 32767 7 127 11 2047 24 16777215
def cc_3_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3018603080e100c1038006fc0de03a3333e12780cf009d0338067004d818c1f0c1a00340007e04fc0190d09d113002404480088107140e001808006 0x9e424c9fb35044c04044c240000a509f92409f8050000c5e000c5da0335e9f1359a06352a05351a04350a0334ea02349a003429ff3419fe25e9f12599fd2529fc2519fa24a9f7246000a3e000a3d00294d00294500292d00292562a0294f1021000c5c000b4c0009480009409f03549f305000824c9f02489f435a9f2356000b4e000b4d9f125a9ef256000a4e000a4d000a4c000a3e000a3d00293d0029356290394f003100195c0f61504ef1400018540018445920240f615800195462814800185c000848001840001b5000b05000195e72415259d14a00194600193e2e013200192a0019269eb05e7f505a9ea05672105200184e00084a0008460018429e903e00283a0028362dc03200082e00182a00182600082200181e0f601dad545facd45eaca45bac745aac4457aad456aa5453a8e452a8a35fa8735ba7c35aa75357a49356a44353000b4f000b4e000b4d002a5fa3d25b002a57a31253002a4f002a4da3024b998249002a47002a45a2f243a27241002a3f002a3da2423b002a37002a35a23233a1a15f00095ba0f15aa071579f61560009539f514f9ee14e9c314d9f513f9ee13e00093b0009390009339d513200093100292f00092b00292700092300185f7f405b00185772005300184f00184d9ed04b0f50490018470018459ec0439e804100183f62e03b6270390018374f50334ee03100182f00282b0018272db02300081f00181b0018170008139e61549e413c9d9254000a489e32449d416c9cf1649ca15c9c714c0009489d214400094044a14c9de4509d82449e116c9c914c00186c9e0060 15 32767 7 127 11 2047 24 16777215
def cc_3_80 : Nat → List (Nat × Nat) := unpackCursorV4 0x8818808618036e96c16636606416406215c35a15a05813523402c42c02a128126126010b100100084061060060022001 0xa1d040a1d340000b50a1e340a1c050a22468a21460a0e45ca20458a0d4549c5450a1f358a1b354a12154a01144a16454000b44008134a15040a15340000b50a16340a14050008350000a4ca1945ea18452a1735aa13356000b4e000b4d002a3d002a35a12156000955a1114e00094da1013e000939000932000931001839001831002a5c8a425000185c00b050000b5c002a34000b48a0e46c9c7468a0d464a0c460a0b458a0a450a0936ca083600009580009380009309fb34a9f93463da0394f203100835ca0125c000a34002924 12 4095 5 31 11 2047 24 16777215
def cc_3_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xce2b8bb80b42b40b40ac4ac0aa1aa0a81a23a0188c7e57267017006e16c16c062562025f2212010ca063060003000000 0xb40000940a43568a425609a2358002b54002b44a4125c99e258a40254a2c250a3f24ca3e244a36254002a44002c508a424000184ca39040a35040a35340a36350000b40a34040932140a3c568a3b560002b5ca2e350a3a25c99c258a38254a29250a3724ca33244000928a32124002b5c99b350002a54002a44a2512499b358002b54002b44002a5c002a4c000a448a4234000a448a4250000a448a123c932124a2a028001824002b5ea2e352002b4da2634a002b46002b45a2d25ea2c25aa2b256a29252002a4e002a4d000a4a000a46002a45000a44002a42002a3e99b23d00293d00293500292d0009290029250009210028392e103100182da280290018252dc021000a34000940002b5ca26350000a5c002a58002a54000a50002a44002940000928a25124002a5c002a4c002940a1e454000b54002a34 12 4095 5 31 11 2047 24 16777215
def cc_3_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x9618e48c18c08c08448408218017e17a27a07a07627607227207206e26265091bb181180180180088061041021001000 0x44934c44845c001a50a5e230001850449340a5635ca5c350a5b340a5a15ca5845044934c44934ca1514844c134a50124a4d024a5012446b024a4d12446b024a5223aa51236a1513aa4f136a4e03aa4c036a5634ea55349a54342a53341a4b340a1414a9f81469f313e44a13da7345ea4745da7135e000b59a72352000b51000b50a7134ea6f349a6d342a6c341a61340002a5d002a55a6015e000959a5f152000951a1314a9f71469f213e9c913da5d05e5df059a59052a57051a4a050000930a4835ca4734ca46238002a34000938a05134a45038001834002a44002b448a1238002c58 12 4095 5 31 11 2047 24 16777215
def cc_3_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a618327e27c17a17a07a07435ad5a05815234c34a14624603e43c13c03a13813233012a32812612411e304d021001 0x9cd154a7f14c00082ca8645ea85452a84356a73355a8234ea8134d002a3d002a35a1715a9fa1569f414e9ca14da8013e000939a7e132000931a7d039496031000b5ca78050a77050000b58a78458a774509f313ca0e46c000c68a0d464000c60a7b458a7a450a73358a7916c0009609f213c9d813000186ca76060a7434ca7034000185ca5c050000b5ca7034ca56050449040a7034ca55050a6e35ca161489f9134a54050a53050a4e040a52040a67124a51040a64024a50030a67124a4f040a63024a4e040a4d13046b130a4c340a64124a63024a6b34ea6a34da6923aa68236a1613aa66136a5e04e5e0049a5b042a58041a4b040a6503aa62036a5a05000185c 12 4095 5 31 11 2047 24 16777215
def cc_3_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xce36703381981be3df02f817c0be0591ac81640b205806b83446457a2010047c12c49600908306160880c2861400808208004000 0xa68454002a448a123ca9b124a97028a91024a67344a664549fb24ca9d244a9c128a9b124a96028a90024a65454a99344a98238a97234a96134001834a64344a63344a62454001a4400723ca92128a91124a90024a8c45da8545aa6d456a7a455a61454a0e35eaa435d58b34ea8534d000b4a000b46aa3345000b4458a342a42259a3b251002a3daa123aaa0239a9f238a9e236002a35002a34a29231a2115da1815aa00156a0a1559c513da1813a000939a9a136a0c135a041340009317f705972505162c0494f304100183da9503aa94039a93038a8f036001835001834721031a70454000b54000b40a8d468a8c460a0e45c000c58a0d454000c50a84354000958a8b154a74454008134a89038001834a73464a8835c9f414c9d91409f113c000930a6e344a70454000b449fb134000b50a70340448050a83038a744549fb1349f02549fb24c 13 8191 6 63 11 2047 24 16777215
def cc_3_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a07e67e07e07e07a27a07a07a07437407407407406a56a06a03f63e03e03e03833803803801ed1a20c70c0006000000 0xabf45cabe35c002a5caba15cab605cab1050000c5caba15000b45cab715cab6150ab445cab335cab225cab125000185cac345eaa845dac235eac135dac025e002a5d002a5c99e259002a55abd252abc251abb250ab915eab815dab505e00185d00185c0fb059001855ab0052aaf051aae050aac35caab250aaa050aa456caa9564a6c464aa835ca4734c000b44aa7238002a349ff164000938a05134aa6038001834a1e454000b54a70454aa2238002a34000938a9d134a99038001834a69454aa2344002a34a9c134a98038a92034 12 4095 5 31 11 2047 24 16777215
def cc_3_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xe303c00f8006f81df01be03603d828619eb8156c0ac035604ac01540aa80550082510009c8730126000c000b1a140424082448303030606000018000 0xadc340adb34000185cade050adc040adb454ada238002a34000938ad9134052038001834ae034fadf34badd347ad8343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813b0145fb0045bafc457af7453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5f000a5b000a5a000a57af4256000a53000a4faf024e000a4d000a47000a45000a43000a42000a3f000a3b000a37000a3300095faec15e00095b00095a000957ae9156000953000952000947ae814600094500093f00293e00093b00093a00093700293600093300093200092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300081f00081d00081b00081a001819ae1018000817000816001815ad7014000813000811acc468aa4460a0d454a1b354a8b154a1d34c000b5ca1e34cad405000185c020050000b4cacb45eaa445da8635aa71356ad3346ad2345002a4dad1249002a4599c241a1915aa03156ad0146acf14500184dace0490018450f904162d0394f4031aac354a70454000b448a1238002a34008134007038001834acc56cac3564a6f464acb35c000b48a47340a021649f113c000930a8d45da7b455a0d356ac335558a34e000b4a000b4658b342a43259a3c251002a3dac9239002a35a2c231a2215da0b1559c713d000939a201350009317f805972605100183dac80390018357f5031abf458aab450ab4458aaa450a0e46cac3458aa9450a0936c002a6cac6260a7916c00186cac5060000b5cabf250ab4050000b5cabe250ab30508a445cab705cab2050 15 32767 7 127 11 2047 24 16777215
def cc_3_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6030c3b53acc2b10abc2ad0a8caa206880943a4c193024c0882e1c187021816975a40680539a3270c803200c023000c002a1802a0000000 0x448144020018afe014afb450aff26c000a60ad216c000968a0d164000960aee15caea154a8414400186cafd060ae5018add014a74144adb014ae4018ada014ae3018ad9014a89018052014afb564afa348002b44000a48af9244a88144af8048001844ae2018ad8014008134000c5e000c5daf3359af6351002a4d002a45af515e00095daed14e000942a1213600093500081a0008169e4134af335aaf2356000b4e000b4d9c4146000945af11360009359d613400081a000816000c54000b5c000c5e000c5daef35daee355a0e34d58b349ad234558a341002a5d002a55002a4d002a49002a45002a4100095a000959aed15600095100094d00094a000949000948aed14600094500094100184d001849001845001841000c50000c5e000c5dac135d58b359a0d35558a351aeb34daea345002a5d002a59002a55002a51002a4d002a4500095d00095900095500095100094900094100093d00093500185d001859001855001851a0e45eaa845aa0d456acb452a4735aa84356000b4e000b4d002a4d002a49002a45002a41002a3d002a3500095aa121569c414e00094d9c413e00093900093200093100184d00184900184500184100183900183100185c020050ae4238002a34000938ae3134a89038001834ae734fae634bae5347ae2343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093d00093b00093700093500093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813 14 16383 6 63 11 2047 24 16777215
def cc_3_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xca018e0f1c06301c6014e7e94150059f033e02780ce819d012a225404982930126024414409820d0401fc1bf017e00c8697c2884f10000c280030000 0xa4cb1e028001824000a4cb2235a002b56002b4e002b4d002b45b21342b1f25eb1d25ab1c256b1b252000a4e002a4d000a4c002a4a002a46002a45000a42002a3e99223d00293d00293500292d0009290029250009210028392e603100182db1a0290018252e4021991238000938992348002b44002a5c002a4cb18124000b44b15050000c54b16458b14454b1336cb12364a0e35c9c7358ab83549c5350b0d454000b44000c50b0d340b1046cb0f460acf36c9c7368a0d3649c5360b0e35cb0c354a121344f715000194c0ec140001858000850001844b09248002a44010048001b5c7fc15a00195600194e3f114200193e2e513200192a001926b0805e7fb05ab0705672905200084e00184a001846000842b0603e00283a0028362e403200082e00182a00182600082200181e0ec01d0ec14800194400185c00184c3e0024b8145fb8045bb7b45ab79457b70456b6d453b6b35fb6235eb5f35bb5a35ab58357b52356b4b353b32352000b4f000b4e000b4d002a5fb2c25b002a57b26253002a4f002a4db2524b002a47002a45b24243002a3f002a3db2323bb19239002a37002a35b1723398e231b1115f00095bb0b15700095300094baf014a0009499f51479ee1460009430009419f51379ee136ae813500292f00092b00292700092300185f7f905b00185772705300184f63204b62f0490018474fa0434f604100183f00183db0a03bb05039001837001835b040330eb03100182f00282b0018272e202300081f00181b001817000813000a58b02254aef16caeb164a0e15c000958ac1154000950ae7018ae0014af324c000a40a47154a48144ae6018adf014 15 32767 7 127 11 2047 24 16777215
def cc_3_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa09e69e09e09e09649609609609609608e459b5615605605035003e93c13c03a13a03a02e62a21890c60a1062060003 0xb4024c000a3cb3f128b3e124b3a028b34024b3c238b3b234b3a13400183401023cb36128b35124b34024b4a45ab474569c835eb4635d9d234eb4534d002a3db4423ab43239b42238b41236002a35002a34993231b3d136a0c135a041346300494f804100183db3903ab38039b37038b330360018350018340f0031000b448b3238b2f038001834002b54b22348002b44b3125cb30254b2e24cb1d248b2d244996240000b44b2a040b2b25cb29254b2824cb1b248b27244993240002a54002a44b21348002b44002a5c002a4c000a48000a44002a40000928b18124002b5c002b4c992340000a5c002a54002a448b3234000a349911248b3248b20048001844 12 4095 5 31 11 2047 24 16777215
def cc_3_90 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a80a61a608708417677226e26c16c06c03d83c03823803803423402291e21e01c1163141102084080080004000000 0xb0d454000b44000a3c9c6356b573559d034eb5e34d002a3db5d239002a35996231af314a9f1146b5c136a2013500183db5b0390018350f30319f0144000c689c9464b594589c836cb57358b503509ef134000b5cb0d34c000b5c9f0144b4e134b5745e9c745d48135d000b59480355000b51b56349b55341002a5db1d259002a55b54251ab815d000959a0d155000951b1214db0c145af213a9ef13600185d7fb059001855b53051b5135cb4e134b4e354000a38b4646cb50464b1635c9c734cb4f238002a34b4d134b4c038001834000b449fb13444c134b4935c9f9134b48050000b54000b44b40134002a34b3f134b3c038b360348b323cb3e124b3b028b35024 12 4095 5 31 11 2047 24 16777215
def cc_3_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1de0de0b55b21a85a80a61a60a41a40a21a209a47917807805ed5e05265015004e14e04e04a24a04a011d0e10c1006 0xa7f144b6a45eb6c45db59455b4a4529c9356b78355b4a34d000b4a000b46b7f345000b44002a3d002a359f4146a47145b7e13a000939b7d136000931b7c0394970319f3144b784589e636c9f214400186cb7a060b7405044a45cb7435cb6634eb483429f3136448135b7845e9ca45db7735eb7635db6534eb47342002a5d002a550009590009519f2136a84135b7505e5e1059b73052b72051b71050b6846cb554649ca35c9c734c000b48000b449c5340b6f238002a34000938b4d134b6e038001834b6c468000c589c9454b61368b463609c6354b49344000b54000b5cb660509c545eb4645db6a35ab69359b65356b6835148134db6734a000b49000b48b65346480345000b41002a4db64249002a45b1b241b1315db0e155a0e14d000949acf14500094100184db630490018457290416310394f9031b51354000a38b6146cb57464b0f35c9c534c9f1144b60134 12 4095 5 31 11 2047 24 16777215
def cc_3_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa01f403e40fb03f601ea07d407a80f501dc1f1156200c40188030816100c201781a5144a009401220e400c80090012002243b0a80caa14080050000 0xb9a340b9934000185cb9c050b9a040b99454b98238002a34000938b97134b96038001834b9e34fb9d34bb9b347b95343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094d00094b00094700094500094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b00081700081300185cb91050b8f238002a34000938b8e134007038001834b9334fb9234bb90347b8d343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813b8834000185c03905003a040b88454b87238002a34000938b86134b85038001834b8b34fb8a34bb89347b84343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813bd045fbce45bbcb457bc3453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5f000a5d000a5b000a5a000a57bc0256000a55000a4f000a4b000a47000a43000a3f000a3b000a37000a3300095fbbe15e00095d00094fbb914e00094dbb214c00094b00094a000947bac146000945ba714400094300094200093f00293e00093db9f13c00093b00093a000937002936000935b9413400093300093200092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300081f00081d00081b00081a001819b8c018000817000816001815b830140008130008119c94549e1354b78564b6946cb564649c534c000b48000b449c73409f4154000938b60134 15 32767 7 127 11 2047 24 16777215
def cc_3_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xe35b8c0e3038c0dd1aee2bb02e42b902e40b902d058ca22438902240831a0c05f917c05e057805a10c2a3000c003000b822e00b802818028 0xc5e000c5da0e34d9d2349ad23459c5341002a5d002a55002a4d002a49002a45002a4100095a000959bbf156000951bbf14600094500184d001849001845001841000b44bbc238002a34bb5134bbb038001834bbd45eb7f45abb7456bba4529c835e58b35a4803569c5352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100094d00094900094500094100093d00093900093500093100184d00184900184500184100183d00183900183500183100185cbb8050bb6238002a34bb5134bb4038001834b6734fb7f34bbb7347bb3343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813000b48000948bab144bb0238002a34000938a9d134baf038001834a0e45e58b45a480456acb452bb135eba935aa72356bae352000b4e000b4d002a4d002a49002a45002a41002a3d002a39002a35002a3100095abad15600094d00094900094500094100093d00093900093500093100184d00184900184500184100183d001839001835001831bab144000b4e000b4d00183d001835baa34fba934ba72347aa3343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094a000947ba814600094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b00081700081300185cba40508a1238002a34000938ba2134ba1038001834ba634fba534bba3347ba0343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300081f00081b000817000813 14 16383 6 63 11 2047 24 16777215
def cc_3_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xf401e40b9867104e201ae2f482e783cf019c073805a1a679aca096462c01510e9c0d1c39e8a3a066c10d8018062a0c54009030991130026000490001 0xbde250932150be946cbe8460002b6cbe7360be626c996268be4264be2260be125cbdf254000928bdd124000d6c000c5c000958000950000c5e000c5d000b5e000b5d000b5c000b4e000b4da0323dbda23500294d00294500196c10a1600018640018547b602410a16800196400186c00b0407c015a00195600194e4ff14200193e2ec13200192a00192600185e00085a000856001852bd604e63404abd50464fc042bd403e00283a0028362e803200082e00182a00182600082200181e10a01d000c5f000c5e000c5dc1f35fc1c35dc1a35bb5a359c17357aad355c12353c0e351c0c34fc0834bc01347bfd343002a5f002a5dbfc25b9ab259002a57002a55bfb253bf6251002a4f002a4dbf324b002a47002a45bf2243002a3fbea23b002a37bdc233bdb15fbd915ebbe15dbdb14fbd914e00094b000949000943bc0142000941b0b13f00093baf413aa071379f613600093300292f00092b00292700092300185f00185dbd805b109059001857001855bd7053bd305100184f7fd04b00184772a04300183f63303b0018374fb03300182f00282b0018272e702300081f00181b001817000813a0114cbab134000a58bd1254a0e15c0009589c8154000950bbd14cbb1144ba613cb9e134b93018b8b014000b44b7f15cba9154bcf144ba513cb9d134b92018b8a014000b5000185cb91050bca450bb814ca5c144ba413cb9c134b91018039014bc9450bcd16cbb714ca72144ba313cb9b13400186cbcc060b90018b89014449144b9a13403a014a70144b99134bca050b88014bbc14cbb01448a113cbc8134b8f018b87014bb514ca9d144ba212cb97124b8e018b86014bbb14cbaf144ba113cb96134007018bc5014bc9564bc7348002b44000a48bc6244bba15cbae1549c514c000948acb144000940ba013cb95134bc4048001844b8d018b84014000c5e000c5dbc215e00095dbc115cbbf14e00094d00093d00093abad136000935ba813400092d00092500184d00184500081a000816000b5c 15 32767 7 127 11 2047 24 16777215
def cc_3_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0b07a659a69a09a094394057f5224e23c93633413403403213013002e11c91c01821421401400c40c0044040040002 0xc0036cbff238002a34000938a06134bfe038001834002b6c9af360002a64002a54bf41249af368002b64002b54002a6c002a5c000a548a424000184cbf9040002b5dbf535a002b56002b55002b4ebe7342002a5e002a5d000a5a000a56002a55000a54002a52bfa24ebed24abf8246be2242002a3e9af23d00293d00293500292d0009290029250009210028392ed03100182dbf70290018252e8021000a349ae1349ae250000950002b6cbf5360000a6c002a68002a64000a60002a54000928bf4124002b54002a6c002a5c002a44002b5c000a54000c50bf146cbf0460002b54bef26c99e268bee264bed260bec25cbeb254be0254002a448a4234bde124002b508a425000185cbe5050000a54932124be3028001824000c50be0340 12 4095 5 31 11 2047 24 16777215
def cc_3_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40f40c1abe1b45b02ac29a99a09a09a09438868808808804bf4814234203e23c12a92622222012001e118302b001000 0x58a45e000c5a000c56481452c0b35ac07356ac2346a0d345002a4dc1e249002a45bed241bf1239be9231a0e14d000949acf145000941b1013da0913500184dc1d049001845634041637039501031c16344c1b46cb5e460a0d364b0c354c09134abe35cc15350ab335cc143509c756ca0b46cac235cc13350002a6cc19260c0516c00186cc18060c1635cc15250c14050b5e468c13464ac136c9fd144000938a06134c0a45ac0645648135e000b5a000b5658a3529c734eb5e34dbf0249be8241002a3dc11239002a35be2231b0f14daf614a9fc146a081459c513daf613a000939c10136a0c135a0413400093163604950004100183dc0f0390018354fc031008134c0d46ca0314c000940000b449fb134000a50c0b46cc0a460000b6c9c7368a0d364000b609fa144000938c09134000b5cc040509f9134c03050000c5844c134c0435cc033509f81349c756c000d68a0d564000d60c0735cc06350c0516c0009609f713400186cc02060000940 12 4095 5 31 11 2047 24 16777215
def cc_3_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xa100941a91856c4b6a836a806609660064045e0c5d815c825c805c805c015b815b8057885780578053094718468146804601369f368036803582289a034b0006 0x195e6c515263b14a00194600193e2f113200192a00192600085e00185a001856000852c4004e63a04ac3f046504042c3e03e00283a0028362f003200082e00182a00182600082200181e10201d10215800195400186c00185c6b9024000c5f000c5e000c5dc7f35fc7e35bc7c357c79353c7734facd34dc7534bc70349c6e347c64345c5b343b32341002a5f002a5dc5a25b002a57002a55c59253002a4f002a4dc5824bc53249002a47002a45c512439a3241002a3fc4823b002a37c4223300095bc2a15a000959bdb157bd9156000953000951bdb147bd9146c29145b1113f00093ba1a13700093300292f00092b00292700092300185f7fe05b00185772b05300184f00184dc4104bc3d049001847001845c3c04310104100183f63803b00183750203300182f00282b0018272ee02300081f00181b001817000813a1925c000a50c00154a17254000a48c39244c2815cc241549c714c000948aa8144000940c34450a14244c2714cc23144c33450c3726c000a60a132449c616c000968a0d164000960c2614cc2214400186cc36060c31244c30244c34050c31040c30454c33564c32348002b44000a48c2f244c0d144c2e048001844000c5e000c5da1934dc2c345bbf156000955c2b146000945bc1144000c5e000c5dac135d9c7359a0d3559d0351002a5d002a59002a55002a51002a4d002a45bbf15e00095dbbf14e00094900094200094100093aa1213600185d001859001855001851000b44c27050c2845ac2645648135e9c735a9c635658a352000b4e000b4d002a4d002a45002a3d002a39002a35002a3100094a000949a1014600094100093d00093a000939000938a1013600093500093100184900184100183d001839001835001831000b50c2305048145eaa845aa0d45658a452c2435ac22356000b4e000b4d002a4d002a49002a45002a41002a3d002a3500094d00094900094500094100093900093100184d001849001845001841001839001831c3a45fc3845bc35457c2d453002b5f002b5b002b57002b53002b4f002b4b002b47002b43000a5fc2a25e000a5d000a57000a55000a53000a52000a4f000a4b000a4a000a47a0f246000a43000a3f000a3b000a37000a33000957c2915600095500094fc2514e00094b00094a000947c2114600094300094200093f00293e00093b00093a00093700293600093300093200092f00092e00092d00185f00185b00185700185300184f00184b00184700184300183f00183b00183700183300082f00082b00082700082300081f00081d00081b0018190008170018150008130008119d046cc1b368ac2364a0314c0009409fe134 16 65535 7 127 11 2047 24 16777215
def cc_3_98 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1c63c60b49ac498a8c68a18818808804bf4623a63813613603603033002a32a0189161160160141140086023001000 0xc5f040b40348c5e344000a48b45458c61454b1336ca0e35cc60238002a34c5d134c5c038001834002b5c9aa350002a64002a54002b64c57358002b54002a6c002a5c000a58000a54002a50000928c52124002b6c002b5c9a6350000a6c002a64002a54000a348b3238002b5e002b5d002b55c57352c5034a002b46000a5e002a5d000a5c002a5a002a56002a55000a52c5624ec4a24ac55246c44242002a3e9a623d00293d00293500292d0009290029250009210028392f203100182dc540290018252f0021002a54000948002b649a6358002b54002a6c002a5cc521248b3234000c548b3248c4d048001844000a5cc4b028001824002b64c50358002b54c4f26cc4e264c4c25cc4a258c4925499c250000c54000a5cc4726cc46264c4525cc44258c4325499325000195c102150001854010038 12 4095 5 31 11 2047 24 16777215
def cc_3_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83d42ca5ca0ca0b2cb01a46a219c39a19629609606b66625a65625035004e14a24a04a048140409c080061003000000 0xa8645cb4a450bcd354a5634cb48340bcf46ca7134cb4734000186cc7d060c73458c6c454a0e35c000b58000b549c5350c7b238002a34000938c5d134c7a038001834000b48a2146c9c545cc76358ad3354a03154c78144c63344c7645cb45450ad2354b49344000b44b40134c7445ec73452000b5e58b35a480356000b529c534eb4534d002a3dc72239002a35c44231b1614da1f1459c713d000939a2013500093100183dc71039001835504031ad434cc623409d246cad334cc61340bda14400186cc6f060000b5cc67050a6e35cc5e134c6605002045cad435c00185cc5f134c6734ec66342b1513da1c13558b45d000c59480455000c51ad335ea0e35dc6d34ec6c342002a5dc4a259002a55c6b251ab815d000959a0d155000951c2c14abda146b1413da1b135c6a05e00185d00185c63a059001855c69052c68051c65050c5f134c6335cc5e134c62050 12 4095 5 31 11 2047 24 16777215
def cc_3_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xda01b403640e196c2038402e44d986af095e02bc05486a80318721c2c3018307000dfc0bf016434c20d8402f035e00bc017012e005a04a2242248008 0xa34ca135a002b56002b4e002b4d002b45c9c342ca025ec9f25ac9e256c9d252002a46002a45002a3ec9c23d00292d00092900292500092100182d1f80290018251b6021315234002b46002b45c9a25ac99256002a4e002a4d002a36002a35000a34002b5c002a5cb2124c000a3c002938990134002a5c000a3c99012c002920000a448a123c000a34932124c9402800182407b024002b4d002b45c4525ec9525abe4256c93252002a4e000a4a000a46002a42002a3e000a3a000a36002a3200295abdd156b1814e00294200293e00293299012e00292d00182d11c029001825c9202100281d0be01539125c67e24c20e23cc8f038001834c88024c8f13c192130001834204248001a441a7048001b5c001a3880215a74e15668314e3f31423ad13e1b713211d12a0bd126c8d05e80105ac8c05672e05200284e00184a0018460028421fb03e00183a0018361b603200082e11c02ac8b02600082220e01e19201d19523c00182cc87020c85054c8802cc83014194028c85024193028c83024192138c87134c8606cc8406421805c40804c00183c00282cc82024d0245fd0145bcfd457cf9453002b5fcf735b002b57cf5353002b4f002b4dca234bc9834a002b47cf2346002b45cf125fce725ece225bcd825acd7257cca256cbe253ca3252002a4f002a4e002a4dca223fc9b23ec9823dc4215f00295bbdc157002953b2414f00294ba2314700294300293f00293b002937002933c9712f98e12d00292b000929c96127c9112500292300092181c05f7ff05b74d05772c05368204f63c04b5520475050433ac03f00283b0028372f3033c9002f00182dc8e02bc8a029c89027001825c8102319102100281f11b01b0bc0170028139c545c000c58000c54a0e450c74358c6d354000948c78144 15 32767 7 127 11 2047 24 16777215
def cc_3_101 : Nat → List (Nat × Nat) := unpackCursorV4 0x8098007a37a07437406a56a06a06246206206205665605605605605604e44e04e04e04e04e04e04261570c40a1043002 0xcbc36ccc8364cc725ccc524ccc423c002928cc2124cc1028cbf024000a54cb4124ca8024000a44cb3124ca7024000a34cb6128cb2124cae028ca6024cb623c932124cad028001824cb415ccb314ccb213c00092ccac018ca5014cae23ccad128cac124001824ca815cca714cca613c1a712c001818ca5014cbd25ecbc25dcbb24ecba24dcb923ecb823dcb723c99312dcb512a000929000928cb1126cb0125caf12400092100182dcab02acaa029ca9028ca40260018250018241a6021002c5c002c54002b54002a5c315234315248203048001844201028001824 12 4095 5 31 11 2047 24 16777215
def cc_3_102 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18a28a08818808806906045c25a15a05a05435405405025005005004e117c1600e40c10c0082080080042040040002 0x315238cd0254000a44000a34c9a34ace0346cdf256cd6255cde24ecdd24dcdc23ecdb23d99612d000929cda12500092100182dcd90290018251af021cbd26ccd6258cc8250c9923c000a5ccd024c000b5ccc6238cd4134cd3034000a5ccd024c1b1054cd645ecc445d48135d002b59480355002b51cd5349cd2341002a5dc9f259002a55cd1251ccf249cce241c9923accd236ccc15d000959be4155000951c4614dbdf14500185d801059001855ccb05181f04d750045cc925ccc623ccc3124cc0024000a44cc6254000a34cb425ccc3254ca825ccc0254 12 4095 5 31 11 2047 24 16777215
def cc_3_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c23be2be0ba2a2ca209099007e97e07e064d5e35e05e05e058358056156056054121a1e11a21810e5026020001000 0xd0026ccff06ccfe060cef15ccd4154cee15ccd3154cc5348002b44ced26ccd2264002a4ccc4248002a44ce3240002948cfc144cfb048cfa044ce535ccf8354cec26cccf264ca124cc9f23cce3238cea234cc4230002c64cc735ccf6354ceb26ccce264c9d23ccc4238cd1234ce3230002b4ec9c34dce025accd256002a4ecf424dcf324c002a3e002a3d00284e00284268403d554035ce6268cbc260cdf254000b54cef134cee034000a541ab05cce345ecbc45dcf0359ced35148134d002b49480345002b41cec259ceb251002a4dcea249002a45c9d241c4715dbe1155c4514d000949ce914500094182105d75205500184dce804900184572e041cc9254cd0254000a44000a3431523c0009289321241a7028001824ce636ccd6364c9a34cce525cce424cce323cce124c 12 4095 5 31 11 2047 24 16777215
def cc_3_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xf801e21f2546480c7058a0a7d34f809d053a027404d829b0136026c04a8691091e0a3c047808d051a0234043868602b4b02688480080200200000000 0xd20354001a4c382244d1f128002924001828d1e024001b4f001b4b001b47001b43d2524fd2424bd22247d1d243001a3f001a3b001a37001a3300294f00294b00294700294300193f00193b00193700193300292f00292b00292700292300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813001a48002848001b50002850d1b35a002b56002a4d002a4582415e80615a75a15673315268614e5a414a5561462ab14200293e00293a00293600293200292e00292a002926002922d1a05e80405ad1905673005200184e1b604a1fc04600184200183e00283a00283600183200082e00282a00282600082200281e00281dd17248002a44d1405c24b050d12238002a34002938d11134d100381db034002a46002a4500293d002935825248002a44d0b35c75b35070804cd090446e003c00283400282cd080245a503cd1634fd1534bd13347d0f343002a4f002a4bd0e24a002a47002a46002a43002a3f002a3b002a37002a3300294f00294b00294700294300293f00293d00293b00293700293500293300292f00292b002927002923d0d04fd0c04bd0a047d0704368603fd0603b1d80372ab03300282f00282b00282700282300281f00281b002817002813002c5f002c5e002c5bd4345a002c57002c56002c53d41452d3c35fd3a35bd31357d2a353002b4f002b4ec9b34d002a5f002a5bd2625a002a57002a56002a53002a4f002a4e002a4d002a3f002a3e002a3b002a39002a33cf2232002a3100295f00295b00295700295300294f00294d00294b00094900294700294500294300094100293f00293d00293b00293700293500293300292f00292b00292700292382305f80305b75905772f05300284f00284e00184dd1c04c00284b002849002847001845002843002842d18041d0504068503f63d03b55503750603300282f00282b00282700282300281f00281b002817002813d03254ce4348002b44cf026ccd5264002a4cce3248002a44cc4240 15 32767 7 127 11 2047 24 16777215
def cc_3_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ac198a9618c58828618608608608228207e264d6215c35825425024c238a3423213010b30a00a0081023020001000 0xd17040d40468d3f460002c5cd3e458002c54c9d450d3d258002a54d2504cd16040002a34d3b35c002a3cce0230d2405cd1505000184c24b040000b5cd35358001b50d3304c24b040002c6cc9f468002c64d39460d38458d37450d30350002a6cd36260d3406cd32060d2204cd13040d2004c31523000183cd10030d1f04cd12040d1e04cd1104038204cd10040001a4c1db240d30464d2f35cd2e238002a34002938d2d134d1d05cd0f050d2c038d2b034002a54002a34002a5431524c002c5ed29452002b4eca134d002a56002a55002a4ed2824dd2723ece023200294d00294500293d00293500284e002849002842d1b041d0e040d21240d2335c001b50d20240d2134c 12 4095 5 31 11 2047 24 16777215
def cc_3_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xe429bc1b6826d00da01b00b6005f1abc057802d43da80b305600ec005781af015a0aac155018e39160e2c04501850a752ce80101a200004780800002 0x2b4dc9c34a002b46002b45cbd25ecc425acdf256ce3252002a4e002a4d002a3ec9c23d00292d00092900292500092100182d19502900182520e021002b54002a54a2624c000a3c00293899a134002a54000a3c99a12c002920000a4c000a34d5b35a002b56002b4d002b45c4c25ed5a25abee256d59252000a4e002a4a002a46000a42002a3e000a3a000a36002a3200294aa2514600293e00293299a12e00292d00182d11f029001825d58021d53028001824d5626cd5526438725455a24c1b623cd52038001834d5325cd48024d5213c1f7130001834d4e04cd4e254001a44001b50201050001a38d5035ad4f35682915e73715259f14a5591463af13e20f13212012a0c1126d4d05e80905ad4c05673605200184e00284a0028460018421a203e00183a00183620e03200082e11f02ad4b0260008221b601e1f701d1f823c00182cd47020d4802c1f7138d471341e40545b404c00183cdb945fdb845bdb5457db1453002b5fdaf35bdaa35a002b57da7356da5353002b4fda234e002b4d002b47002b45ca2343c98342d9d25fd8b25ed8425bd7b25ad79257d6e256d69253d5f252002a47002a46002a45ca223fd5e23ec9823dc4815f00295bbea157002953b2514f00294ba2414700294300293f00293b002937002933d5d12f99812d00292b000929d5c127d5712500292300092182805f80705b76005773405368704f63e04b5580475080433ae03f00283b0028372f4033d5402f00182dd5102bd4a029d49027001825d460231f602100281f11e01b0c0017002813d4045dd38455002b56002b5558a34ec9f34ad3e34658b342002a5d002a55002a3d002a39002a35002a3100295900295100294d00294500293d00093900293500093100183dd44039001835804031d3f45dd37455002b5e002b5d58b34ec9d34ad3934658a342002a5dd2925a002a56002a55002a54002a3dd2923a002a39002a36002a35002a34002a3100295900295100293d00093900293500093100183dd42039001835730031000b54002a54 15 32767 7 127 11 2047 24 16777215
def cc_3_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40b40b218f28e08268207c37c07c07c076374174074074041a4003e13a23812e52c12c02a1262260222201200200010 0x20112cc9e256d77255d3e246d83245cd123ed8223d99e12d000929d8112500092100182dd7f02ad7e029d7d028d7c026001825001824200021c9a368002b64d7a358ca026cd77258d6c250000a5cd7523cd78028000c50d75250d74050000a5cd7745ec9f45d002b5d58b359002b5558a351d7634dd73345002a5dcc4259002a55cdc251d72249d71241d7015d000959bee155000951c4e14dbeb14500185d809059001855d6f05180a049738041d6d25cd6425c000a4c000a34d6536cd6c364d6b254d6a24cc9f23c315234d6725c000a54d64244d6425c000a4c000a34d6835ad66356ca025ed6525dd39246d63245cea23ed6223d99c12d000929d6112500092100182dd600290018251fd021 12 4095 5 31 11 2047 24 16777215
def cc_3_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2049224032008e0c50a2810c28213f09f80fc0781bc01e00f007413a01c0456326112048044001c10e0038e1420610300180003 0xda1368da0358002b54d8a268d65260c9e254d9f058d9e054000c54d9b050d67244d90048000a54d64244d93048d8d04431535cd8f038d93248d8f244001844d9024ad8f24620334cd8d138c9d45ed6545dd9c35dd9a355002b4d58b349002b4558a341d9925ad98259d95256d97251002a4dd9624acb9249cb7248d95246002a45ce3241c4f15dbec155c4c14d000949d9414500094180b05973905100184dd9204ad91049d8e048d8c046001845001844736041d6d254d87028000a4cd75354000a34d8725cd78254d8a36cd77364d89254d8824cc9d23cd86028d85024000a4cd80028d75354000a34d78254d80244001824 13 8191 6 63 11 2047 24 16777215
def cc_3_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc35920f200d61c6196b221581ab005404942928025004a00861d0c01c8a38027000e001c00232a44048800910120012242400480001200000000000 0x2c5e002c5d48135dcc4359480355cde351dc1349dc0341002a5d002a59002a55002a51002a4d002a45da423a002a3600295d00095900295500095100293d00293500185d80e059001855dbf051001a48002a44002848001b5c002a4d002a4580f15a76615668914e3fd14200293a00293600292e002922dbd05e80e05adbc05673c0521a504e00184a00184620e04200183e00283a00283600183200082e00282a00282600082200281e00281ddd145fdcf45bdcc457dc6453002b5fdc235e002b5b002b5a002b57dbe356002b53002b52002b4fd5e34e002b4d002a5f002a5b002a57002a53002a4bda224a002a49002a47002a46002a43002a41002a37002a36002a3500295f00295b00295700295300294f00294d00294b00294700294500294300293f00293d00293b00093900293700293500293300093100292f00292b00292700292382e05f80c05b76505773a05368804f63f04b55b04750a04300283f00183d00283bdbb03900283700183500283300283100282f00282b00282700282300281f00281b002817002813d6a358002b54d9c26cd76264002a5cc9f258002a54c9d250002b4cc9a340d2f244d9b25cd74254002b6cd88360002a6cc9f268002a64c9d260d9a25cd73254db706cdb6060da0348002b44d3b244002948db4144db3048db2044002c64002c54d9836cd72364db025cd89254c9d23ccc4238cb9234c9f230ce1234d9935eda135dd7a355d68352002b46002b45002a56002a55dae24edad24ddac245c9a242d6823dc9a23ada0236dab235cb72349a213dd5b135d5003920c031002a34002c5eca145d002b59da9351002a5eda825dd9524ed66242002a36002a3500294d00294500292d002925d4f02920b021d9736cd71364da625cd6b254ca124cc9f23cce3238cdc234c9d230002b5ada4356c9c34e002b4d002a46002a45002a36da3235cf3234 15 32767 7 127 11 2047 24 16777215
def cc_3_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0015e064ce480390011a0e34046808a0714021c1be8a34926604c8095082a005400982130026004c009801300191a32006008c00022c02040008000 0x1a38de135ade035685915e6c715264314a5661463b113e25f13212312a0c412600285e00185a001856002852ddf04e64204adde04650d04228303e00183a00183625e03200082e12202addd02600082228801e22501d22823c00182cdd9020dd7044dda02cdd501424623c227028dd702423223c226028dd502425c34c225138dd913429f06cdd805cdd60546e204c00183c00282cdd4024e3045fe2d45be29457e25453002b5f002b5ddf135bdec35a002b57e1e356002b55002b4fda534b002b47cf5343002a5f002a5e002a5de1d24fe1624ee1324bd5f24ae10247dfc246df2243ca3242df123fdef23edec23dc5915f00295bbf2157002953b2614f00294ba3114700294300293f00293b002937002933deb12f9a312d00292b000929dea127de512500292300092185805f81005b76b05773d05368a04f64004b56504750b0433b003f00283b0028372f5033de402f00182dde202bddc029ddb027001825dd302322402100281f12101b0c3017002813d00354ce1234dc546cdc1464002b4ccc4348cbb344002b40dd0238002a34dcb450d0336cdce06cdcd060dcb564dc446cdc0464002b4cce3348cde344002b40dca238002a34002938dc9134dc8038dc7034000b54002c5e002c5ddc5359dc435148134dcbb349480345ce3341002a5d002a55002a4d002a49002a45002a4100294d00094900294500094100184ddc304900184573c041000b5c002a34 15 32767 7 127 11 2047 24 16777215
def cc_3_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1066487981e407511d407309cc07109c407101bc2662588461051da47011813934c872d14b402d00b012b0435e081418202100800104001 0xdff230e0334ee01342dee24adfe246b2a13da3413568d03d240035002c5e58b45a480456002c52e0f35ee0c352d6334ec9d34dded25ae08256002a4dc9f249002a45cd1241d6b239cf6231e0714d000949a38145000941b2913da33135e0604e00184d00184c642049001845e05042e04041dfd04068c03d567035dfb24cdf923cdf7124df4024df9244000a34cb324cdf7244ca724cdf4244cba35cdfa354ceb26cdf824cc9d23c002928df6124df5028df3024002c6c002c64002b64002a6c000a34002b5e002b5d002b55df0352ca134a002b46002a56002a55cde24ec9f24ad3e246cc4242002a3edf023d00293d00293500292d0009290029250009210028392f603100182d28002900182525e021dee040002b56002b55002a5e002a5dd6824aded246002a36002a35000a349aa12dde9125de102925c021002b6c9aa34c002a6cc5724c000a3c0029389a5134002a6cde924c000a3c9a512c002920932124082024002b5dde935a002b56002b55002a5e000a5a000a56002a52b2824ede824aa38246de7242002a3e000a3a000a36002a32c5215e00295200294aa3214600293e0029329a512e00292d00182d122029001825de602100281d0c50153a526c85624c28823cde303800183484523cdda024de134cde313c22513000183400284c1a7038 14 16383 6 63 11 2047 24 16777215
def cc_3_112 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b39439409409408e38e08c159a5615414864804613a63623222e22452212011a31431401211010c20c00a1043040002 0x2c5edf045de24349e21341002a5ee2025de1f25c002a4e002a4dd6623ae0823600294d00294500292d00292585a04d76d045de002925a021e15258cba250d39244000b44e1b134e1a0341aa04ce1c45ee19452002b5e58b35a480356002b52ce334ecba34dda6249cc7241002a3dcdc239002a35cc4231b2b14da37145b2813d000939e1813500093168e04d56804500183de1703900183550d031dfb244000a34e1535cd63354d6834cd9726ce1424cce323cdee23ccbb25cd63248dfa240ded23ce1205ce11050000b48e03030e0b144e020301c7230e0a144e09254df9238e0e134e01040e0d034e000201c6120e0b124dff030e0a024002b40e09240dfe03024b34c00184c68d14c1ed044e00134dff244e021341c7034e001241c6024 12 4095 5 31 11 2047 24 16777215
def cc_3_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xa403440a840d080a10140067814f009d03282650049817934514480410001e0438087000e001c00320c5818b0013060c341800281040200100000000 0xe3a134e39134e3e050315240e3a040e39344e23140e22140e3d454e3c36ce21250e3b238002a34002938e38134e37038e360340028407c715a77215669014e51214200293a00293600292e00292200185e25e05a286056001852e3404e64504ae3304650f04200183e00283a00283600183200082e00282a00282600082200281e00281d002c5f002c5edef45d002b5fe4f35d002b5b002b59002b57002b55002b53e4d351e4b34fe4734be3f347e35343002a5f002a5e002a5d002a4f002a4e002a4b002a49002a43e1e242002a41002a3f002a3bda723a002a37002a36002a3300295f00295d00295b00095900295700295500295300095100294f00294d00294b00294700294500294300293f00293b00293700293300292f00292d00292b00292700292500292300285f00185d00285b002859002857001855002853e3205185b04f81104b77104773e04368f03f64403b56a03750e03300282f00282b0028290028270028232f702100281f00281b002817002813e14358002b54002a5cce3258002a54c9d250e1c24ce0f24400183ce2f030e24364e2e244e2c26ce2b06ce2a060e23254e1b14ce0e144e22254e1a14ce0d144e21364df8348002b44e1925ce0c254002a4cc9d248002a44ce3240002948e28144e27048e26044e0b134e0a134e09244002a34e23134e22034 15 32767 7 127 11 2047 24 16777215
def cc_3_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xde01ae1f5c06a82cf0d9e03380e681b3355a1ab405601a70ab13d6001f1a3e003e7c7808d831b00340468008890f041c0438007000e001c002c1800b 0x39d264e5f25ce5e25477a24c25e23ce5b038001834e5c24ce540242fc140e5b13c27f13000284825c040001834201040001a387c215a77815669314e5181423b313e28913212612a0c812600185e00285a002856001852e5904e64b04ae5804651704223e03e00183a00183628803200082e12502ae5702600082225e01e27f01d002b482fa34028023c2fb04000182ce53020e5402c27f138e531342720647d004c00183ce8e45fe8d45be8a457e86453002b5fe8135e002b5d002b57002b55df1353dec352002b4fdaf34bdaa34a002b47d26346cf7343002a57002a56002a55e8024fe7924ee7324bd7b24ae72247e6c246e68243cd8242df123fe6723edec23dc5a15f00295bbf3157002953b2c14f00294ba3d14700294300293f9b213d00293b00293792a135002933e6612f9ab12d00292b000929e65127e6012500292300092185c05f81205b77705774005369204f64904b56e0475150433b203f00283b35e0390028372fd0332f9031e5d02f00182de5a02be56029e55027001825e5202327e02100281f12401b0c701700281358a45ec9f45ac9e456481452e4a35ae46356002b46002b45002a4d002a49002a45002a41002a3d002a3500294d00094900294500094100293900293100184de50049001845645041648039514031e4945ae4545648135ecc435acdf35658a352002b4e002b4d002a4dda924a002a46002a45002a3dda923a002a39002a36002a35002a34002a3100294900294100293d00093900293500093164704951304100183de4e03900183550f031002a34e4c46c002a4cd66240000b44e4a46ce49460c9e36c002b68002b64cc4360e24250e48238002a34000b5ce42050e41050e4235ce41350e3e340002d6cc9f568002d64cdf560e4635ce45350e3d340002a6ce44260e4306ce40060 15 32767 7 127 11 2047 24 16777215
def cc_3_115 : Nat → List (Nat × Nat) := unpackCursorV4 0x9204886441220910397dc04de16f03689b40cc76033001800bc25e02f01134880430a104f4a5342330e1c7003421a00d000b0002 0xe7e050e7f45ae7d45648135e002b5a002b5658a352cc434ecdd34ddae24adb0249d27246ce5241002a3de7c23acb9239cb7238d27236002a35ce3231b3114da3f145b2e13d000939e7b13500093164d04951a04100183de7a039001835517031e6b244e76028000a34e7624cd80244e7835cd83354d72264e7724ccc423ce75028e74024d68358002b54dac348cde25cd83248e6a240000b50e7005048145e002c5a002c5658a452e7135ae6f356d8334ec9f34d002a4dc9d249002a45cea241d89239cf8231e6e14d000949a40145000941b3013da3e13500184d64b049001845e6d04164c039519031e6b24c000a34cdd35ce6a354ccf264e6924cc9f23c002b5ddf035a002b56002b55002a5e002a5dcbb24ec9d24ad39246ce3242002a3edf023d00292d00092900292500092100182d228029001825288021002b64002a64bf524c000a3c0029389ad1349aa34c002b44002a64000a3c9b314c9ad12c002920e64028001824002b5d002b55000a5e002a5a002a56000a52b2e24ee6324aa40246e62242002a3e000a3a000a36002a3200295abf415600293e0029329ad12e00292d00182d125029001825e61021e5c028001824 13 8191 5 31 11 2047 24 16777215
def cc_3_116 : Nat → List (Nat × Nat) := unpackCursorV4 0xe903d203a407303bc557802f005c83b7056e02dc05b01b5035c1e1941bcf34065820b001502201440008001000190e32006400c8017040e400430001 0xe9d030e9d144e9c05c460054eab34feaa34bea9347ea5343002a4f002a4be8224a002a47002a46002a43002a3f002a3b002a37002a3300294f00294b00294700294300293f00293b00293700293300292f00292b00292700292329504f2d404b77e047ea1043ea003fe9f03be9e037e9b03300282f00282b00282700282300281f00281b002817002813001b5c372350e96240373340e93024374230e93244e96354e9524c001a44e94128002924001828e92024001b4f001b4b001b47001b43e9924fe9824be97247e91243001a3f001a3b001a37001a3300294f00294b00294700294300193f00193b00193700193300292f00292b00292700292300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813002c5fe6745e002c5dec935fec835bec5357eba353002b4f002b4d002b4beb5349002b47eb0345002b43002b41002a5be8125a002a59002a57002a56002a53002a51002a47002a46002a45002a3f002a3b002a37002a3300295f00295d00295b00295700295500295300294f00294d00294b00094900294700294500294300094100293f00293b00293700293300292f00292b00292700292385d05f81305b77d05774205300284f00184d00284b00284aead049e9a048002847002846001845e9004400284300284169503f64e03b57003751b03300282f00282b00282700282300281f00281b002817002813002b5cd68350e3c254e69348002b44e7f25ce71254002a4cc9f248002a44cc4240e7e24ce70244002b6ce77360002a6cc9f268002a64cc4260e7d24ce6f244e8c06ce8b060dab348002b44e4c244002948e89144e88048e87044002a46002a45df045e002c5d002b4de85345002a56002a55002a46e84245e1f24400294d00294500284ae83049e82048002846002841dad358dab348002b44e78258cdd250d3e244000b44 15 32767 7 127 11 2047 24 16777215
def cc_3_117 : Nat → List (Nat × Nat) := unpackCursorV4 0x8001f827e01f026d3db406d01ac26b014d8520548050094003668d4133083e40f003420d002c20b002c00b00146050014005000050000000 0x203048ebe044ebc248001a44ec3464eb7458eb2454002b5cce3358ca0354002b50ec2238002a34002938ebf134ea5058e91054ebd038ebb034000b44eb8134eb945eeb7452cbd35e58b35a480356ce3352002b4e002b4d002a4d002a45002a3d002a39002a35002a3100294d00294500293d00093900293500093100183deb603900183551d031000b5c002a34eb313458b45dc9d459480455ca0451002b5e002b5deb434eeb2342002a5d002a59002a55002a51e8524a002a46002a3d002a3500295d00095900295500095100293d00293500185d650059001855eb105100283800284051f030e8335a002b5685e15e2d415a77e1566d115269614e65114a57114651e14200293e00293a00293600293200292e00292a00292600292225005e00185a001856288052eaf04e65004aeae04651d04200183e00283a00283600183200082e00282a00282600082200281e00281deac248002a4429205ce2f050ea8238002a34002938ea7134203038ea6034ea404cea30446d203c00282cea2024 14 16383 6 63 11 2047 24 16777215
def cc_3_118 : Nat → List (Nat × Nat) := unpackCursorV4 0xab015602ac05286a5014a027c34f80990d32026404c80930d26024c0498093011c1600714d727043a286818c0215061e18341050308040e041410005 0xc548e0005468ede13876e89a104c0e1db806831523800151a000a4e1db426841203876c81a3b5c8e000546800093800409a10440e0003068ed523876a11a00024e001026841003876981a3b448e1da0468ecf13876709a00060d1dcc690ee43447711243b8491081e290edf1442550361c28170003098edb03c76c01a3b580b1da4048ecd01c82e22fc1591760a88b704845a839a2bc19d15a0ba8ab05c35f82c9af4158d760a869f04f34e8241a6bae897dd0c4b6e35257712929b71893db62496d2a24767c921c10c8fc00547b03d23b81a91d40c48e603247101823780791b000a8d6010468ffd233651918b1e457d85a2b6bfd1575e18a9adb453d5ee296a441474ed0a1bfc84fd66427afed13b7ef89d00024e5fb4270fd71377dc89b3ec84d5f14268f79133000498a6d04bd300256954127474891a1a417d0280b67870573a18299a8013ccce0966520492ba82394e410ca40082f6c03f000c1ebd880ede72074f3503979181c3c7c0ddde006c00183577401a3b300cc81a0623b402f1b00158cb409c5fc04616901f09380d832805c04a026d67244756024000b17193a8b0cbd4540016283ae4d61d686a8eca2480015223aac161d320a8e2c35475502c3a601500036b82923547621a838bc1206e4088e2e46c7619a83b1c1b1d8c0c0ea904874b8223b044d06e6088ec01347620283a58111d50090e940441ba01a3b04101d26068ec035475c1a43accd11d4e090e92044 15 32767 7 127 11 2047 25 33554431
def cc_3_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207903a89d40ea06f1b781bc0de06f03703b80da0e71a53b280940480a4012009004314cd46402a2150078c3c01620518280005 0xecf23cefe128efd124eea024ef715cef614c00193cece12cefb018efa014ef5140464144ef734def634aef4346ef3345659139ef2131f1845df1745af1c456f1a455658349f19341eef25ef1825deee24ef1724df1623eecd23d40e23cf1312df1212af11129f0f128f0e126f0d125f06124f03121eff02defc02a001829001828ef9026ef8025ef1024001821001a5c43a25009a23ceec128eeb124001828eea024eef34feee34beed347ee9343001a4f001a4b001a47001a43001a3f001a3b001a39001a37001a33001a31ebb14fe8714be36147e26143dc713fdb213bd2b137cfa13300192f00192b00192700192300184f00184b00184700184300183f00183b00183700183300182f00182b00182700182300181f00181b001817001813ee7034ed702ced5024ed101c4ac05c70c04cee503c00282ced4024ed001cede03c002834ee3024ecf01c4ab05c70b04c00183cedd02ceda024ece01cee003cedc02ced902400181ced3014 13 8191 6 63 11 2047 24 16777215
def cc_3_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd6e33998c1d5a77238944220f46a341a0c24b24120904822510812b140a026100804004 0x785124ef5049e3cd43c752e784924ef4049e36973c20927798244636a8a44933c4094783924001851de40900072a786124ef7048003913c2c9277b024522680003123c551e775924001851e28093b451e775924efe051df609196d1cf88231f0c2b9e16533bb09e76812cefd031df4053c28a0232944f0c69be16d2bc25a378434565a273e0e4c73b8ae70d14cf05279dd84b00060c782014f02479e024a3c0092775024 9 511 3 7 10 1023 23 8388607
def cc_3_121 : Nat → List (Nat × Nat) := unpackCursorV4 0x91024408c162c1880dadd6a05a80670d162450114045010c24205041410104041010404100fc23f00fc03f00f423d0056813084030c1000c 0xbbb14cf3e13cf3d134ecf12cf02014467044f3b244466054522044f5c45df5b45af5f456f5d455f3435ef5c35df3334ef5b34df5823df5723af56239f55238f54236f53235f52234f4f231f4c13df4913af48139f47138f44136f43135f3f134f3c13165c049f3a041ee9036f160350018341a7028002a38f3723001002086a15e61615a7881566e61526a114e60214a57614642a1423b513e36213a32e13630113216a12e12912a0cb1260271223d705e00185a0018563d405248f04e00184a001846429042f3803e00283a00283630003200082e12802af3602600082249c01e40f01d5ed05cf320506e704442b054f2a14c137144f27238f26230f3434ff3334bf31347ecd343ebd24fe8824be37247e27243dc823fdb323bd2c237cfb233c7a14fc2e14bbfe147bc4143b6e13faf813ba451379db1339b512f98112b9551278ea1235f304f61604b788047f300437e103f60203b576037f2f033f2e02ff2d02bf2c027f2b023f2901ff2801bf25017f2401352534065b04852424065a0485280403da2485232406590485270403d945852145041434cf22238f21234001938f2013465805852605000183cf16038edf030 14 16383 6 63 11 2047 24 16777215
def cc_3_122 : Nat → List (Nat × Nat) := unpackCursorV4 0x984a6431288441e8d46834168b0582c1609448240e87038150a050281405a28140a04204 0x3d79ae04d35409a689e844d3b411a7ad138f59269e0a0d3b411a7a5938f46269dd80d3b451e7a5128f45249dd6093b451e7a8928f50249e2a093d391c7a6a34ece2680030d3d2d1c7a5234ece2680030d3d0926767a3cf46251e8a493ba8127a0840f42695e80d199741cf9d831 9 511 3 7 10 1023 23 8388607
def cc_3_123 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc181b00600b4d33a424447cce19c038066acc16b2d05a09d8cf190320640aa1502a0540a810509810018803 0x3dfd1c001634000a71efc4d02681c000c34f7c4700058d00029c7bd93409a0700030d3e21a4001744000c91f0c91274cb65dd15c9c5299f084f3e089a7c012cf3c090003113df40c7bd014ee5469ee24e3dbc9a776034ee74780054a3db8927758243154700058d00069c7ba134f670700030d0c551e001634001a51ee6493d9814000c24867499dc68f3dd0947b9924eea049ee28e000b1a000538008269eca0e00061a00063c008469ede4a3db8927b2028001848d3cdb2199ae24e34cf78491eee913dd91c7baa34001a91ee4513dc09c7b6934f63090003113ba41a32e94852a2807b4121264207b3a38f66469eca4e3d909a770034f6b691ed4d13da5247b424465c2b0a52543d8ca678b14440f2807b216126028000c44f41269ec2d73d009a7b0050 11 2047 4 15 10 1023 23 8388607
def cc_3_124 : Nat → List (Nat × Nat) := unpackCursorV4 0xc206103081840c205b1ad816c0b605b02a8d501a415106803400a004f0640f2003961c00b8a5c0223110058c2c00a3050000a000 0x4a9358f9d6a1286d23e71a07cd83cf9a061f30572308aa7cb94c88f289f2c063e540a0a8344f934982709114bca029704052d060174d63e41a8056348f8f681f1c4f3e3498296040fb169ff60d2feb9a57d5b47fa568df44d0fe8527e17a4ba0648f53490fe811fd7ca3ba0546f8208cfafca7f4494be3828fc5050f7249feda13bd2d26f9f84cfe7c97fcf12bf9924ff2848e1ac27c0a84b78a08ee8810da881fb3403b65e072aee0dd4e819a95831f9205ff220afe3013fc58233b603e6c606ccbc0b981013bbc299f124d3e04967bf818f7c02976a533e1c9e7c292cf83249efc063dec0a18aa38002c680014e3e149a79f03800186862a8e000b1a000538f83269e7a0e00061a7c0a38002c680104d3b3c1c000c34 13 8191 6 63 10 1023 23 8388607
def cc_3_125 : Nat → List (Nat × Nat) := unpackCursorV4 0x8201f067c01f00761961e5801582530d4c04e1534127989812504940211084021007831e007411d006c2151820d080020002180410004000 0xfc234dfc134afbf346fbe345661039532031cef15ce1b14c00293cfa412cfbc018fbb014fd145dfd045afd4456fd2455fb125efd125dfb024efd024dfae24cfcf23ef8023d000a3cfcb12dfca12afc9129fc5128fc4126fc3125fbd124fba121660049531041f7202df4402af68029f3f028ef9026f20025ef1024ee1021449340c31148a70340c30148fb7050000a54000a44932124fb502800182409b024fb845afb6456a0e35e000b5a000b56acb3529c734e000b4a000b469d0342002a3d9b7239002a35fb4231c5d15ec2f15aa06156bc6152b4d14eaf914aa051469dc142b3d13e9c513d9b612e98312a9571268ed12265f04953004100183d128039001835fb303116c01d12a0190cc0150280119f9344faa4549f9346faa345faf039499031faa348fad05cfac05044c34c86d14c455044c31239a4f231ec113de3a13586d03d451035faa34e9fb34dc30239a66231ec013de39135fa904e5e3049fa8042fa7041fa604086c03d78b0359fb24c000a3cfa4128fa3124ece028eea024c5e344b4e354 14 16383 6 63 11 2047 24 16777215
def cc_3_126 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0060030017826d43601b00b49580a81110c8803c21b0cb0a5802c01600b004451828c00600300160871008c0400200100080001 0x18b9fb8143f79a7feeb4bfdb68ff00d0c00b2780164b002c8e00590c00b1f80163b002c6e0058cc002a780054b000a8e00150c0029f80053b000a6e0014cc0029780052b000a4e00148c00627800c4b00188e00310c0061f800c3b00186e0030cc00617800c2b00184e00308c0020f80041b00082e00104fee1ae00074cfd9471fb08d2cf49e7e7938f86261e860e3be01a7a0840fc7251f80493d041477a824fd64b9f8c4a3efc927ea850f40051de8093f4d2e7d524cfbe249de60900212a7e1124ef7048010913f20947e0924f42051dec093ae1267e723cfa3249f9a0a3f30127e424cf81479f46493d181477d824fc7081f90d2bf19a3331039533063f84573f04a67d213c002a59e8a063be80a7e0040 13 8191 6 63 10 1023 23 8388607
def cc_3_127 : Nat → List (Nat × Nat) := unpackCursorV4 0xf66daed24ca4be6b26b20b20a66a60a609a67cf7c07c07c07256286206015a35a05815615224a44a04a04244203a401d 0xca62387ff91a02684e00032680018387dd81a32e0d2200c688ced26c70c92e000a93200a478fe01487dd0a240104a2004248f4f04878182240000a1ffc048002a347d209a3fe00e1fea068f8923c7d18923fdc0a1fe804831523800151a3fc04e167e268f4e03878081a0c548f000546800292859f0923d340a1e00048ff82387fb91a3fbc4e167426809a038000c1a02688e0003468ff51387fa09a00060e1668068b4a45c5b41b631ccd70001698ffc2487fd9223fe88e1ff2468fee14859e8a23e884d1e98090eff0447fb01c3fcc0d1fe0470002a347c389a3fbc0e0003068ff13480015a23fb8931f9e488000a405060a23d2012000308844c1347f61ae27e44d1fd60a0fe935c0005aa0002d113f6268002a347d209a3d2c0e1dfc068f8123c7d18923d280a1dfa048f8123c7e70923f840a0003048fe745d7f322d3fa9159fd08aafde35e7f39aebf74d39fcc69a002a3d7f291d3f908e5fc6470fe223600151a800a8d1fc0462fa21367e789aa8104d0cc6092534041000c1ebd240e9ed2072f4703877e01b00060d4003068ee2031 12 4095 5 31 11 2047 25 33554431
def cc_3_128 : Nat → List (Nat × Nat) := unpackCursorV4 0xab029c4a7029c0a701fe87721dc07509c447101b836b0da0368012dd4b012c04b012c049091051ca070017144850c1830006181800018000 0x407c9707404a901e24c1c512240c0d3e05e69702c3478029a1b65893db56496e3b247815921b9f08fdb40476d2e237815119b1ec53d864296bff1475e38a1adbc4fd5f4276a461374ee899c0a44be050257025127810091a1c013d02e09678f0473a30219a900fccd407657903729e019c0740be03805701b02780d01185b407c2560360ce017014809b2e4d30005479010238803118000a4e1f86268f5303878681a3f00491e1404901725c7df8924058141e1204901425c7df0923c200900054a8fc2124786012000a911f82248f0b02480922ec04516a02a8ad01345580712f404897601a49d01124d80811f40148f596e478ffb12d7f1095000a4a4005250fc41267ec092bef449000524266404929a820bddc0b5ea8054f6a0297a90143c38099e4204af06024772010c0301720160a031523c0014943e8c491da0050eeb0248071a7c034d2e01468f009343001527800a92c00548e002a4300151f800a8ec00546e002a330014a7800a52c00528e00294300149f800a4ec00526e002933001497800a4ac00524e002923437027a05812cf1a08e74504335181f99a40ecaf006e53b033001417800a0ac00504e00282300140f800a06c00502e00281380391e000a4a20062490010287ff812000a8d1f02270fa413476881c3bb00d196c470002a3400049c00204d1ea207000183465911c400c8d00012700081347a801c3c100d195c4710012347f089c3ef04d0134070001834 14 16383 6 63 11 2047 25 33554431
def cc_3_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2d722b81581a61d3029034419e13275900bc35c08c886003001800c00504241100880040020010006083001800c0060000c000 0x80391a41084e208226904003881f81a40f8d32020688cb83400015223f90521f92288f560487888223f1c4d20786b8fc613481d82840e4d7062a6a83153447e409a40dd17606c8b503a45681c22ac0c0d7a06e6bb02f34e81b1a6c0248da02046a002a347fe09ebf944e9fe2272fe31387e509b3f644d5f8a268f8813133282494d8105ef007af5703a7b581cbd540e1e2406cf2203578781a3b980c516646000182c81a01006a40f1d846bcdab35a71d9ab37e0d49b9469cda034a6971a33314d099404bc002a5a00152b32749499bc49c002a4a00152333109099c647ccb823d4dc09ea6104e52b026a8ee1314db89680024a606624a0009211dc01e8d900e466006a303031000c16c0c80a400304a30002181702e40b4141bf2488cc625481381e40980c20482b88cd1548118a62268512044031021014 13 8191 6 63 11 2047 25 33554431
def cc_3_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xab14b5631516189139d9cc0e41637b105614b00570ab055047d63b19d04e807213901c049a44061a30a1838c00e0000000000000 0x105845c82f9ae415d17a0b68bb06635e8329aec188d720a269d04d34d6e5926b4c091607047501323657d8a4a778505fd0274fd213683002f4178148d4a09a57b0457ae81d3c680da0948d105746482722a412cd3206047100e2347ef09c3ec44d1e68070eef0340005aa0002d7089a0a058a45e82da2ec12cd6a0a46b305a35682d9a8c168d1890068a002a4d675124800a91593a482a0e14d0004a4ab3c51400128200184d25082480061147a80823db039244018c1601420ae8ad0554552409ab1628d540016a905234e8251a6c0dc8ea02446cfe713a7e889b1998124a6e082f5c03a78c01b414cd72094ad904d56482aa324148db205e47100d2347ee89c3ec04d1e66070eee0348299aa0002d700016889fb134825a2f41491760a28ab0504522401ab4144d54b1469d05034d00151eb3708e400546acc42314e50a6a91c51538e27a00093951009a80024c400307a48b039000c1a90a40c60986b89f91342258283ea84d2098688faf24482722b41351560966bd04a35d2c59a31628d1400168903623a80891b2d284f5fcc274fd01367dc09abeb84d20920924980417ad81d3c5c0da084470002a3400049c00204d1eb407000183400051c00208d20822700029347ac81c3c500d2080470002a3400149c3f344d013407000183404d11c00068d207e270002934000c1c3f300d1b886d8eb735c6719a640f89200054890092340014a43f2c51208e2710461347ac0243c4c11208a071044034 13 8191 5 31 11 2047 25 33554431
def cc_3_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xe505ca039407280e501be1acd6324f6204b819543a50b4804821d04020803f047e00f019e003a046e0c988859b090406180c00180010402000008000 0x42008e20fe46002305c83e82a00581320f808907b03c83d01a4250d3e12469d09134b8481a3c1d0d0e0d0684ec624f745925b90091dc54486dcd23f6db11db4c88dd9fc466c7d14f61b0a5b00851d798286b7a13f5b889eabf44ed4ec26ea4a1354f0099a6e84bd30c25695b127478091a1d413e11e09644f04725f8219a9c0fe11c0766f0037242819c2340be11805708b027842011c20807e10203707e01783c809c3a917e1d08bd04f45d8769afc3acd7a0b26bb0ed34f8759a743a8d2e1d06930733438339a14174d061ce4be002a5d87192db5ec9661bc4ae002a5586d129c358945d8a49ee8a24b71f923b8a490db9847edb523b69891bb3f48ce1aa2bf0d115d8668ad80025661902aeaad1558620a980025458f829ec3514b6008a3af2c50d6f227eb7013d57e09da9d44dd49226a9df1334dc897a6144ad2b424e8ef12386182fc2dc1780030bb0b405c85902d97641661620ae001855857029c26814a12a0a307805043a027a06012cf2808e74704335301f99ac0ecaf806e53d0331dc8178d940ac66404e3040230b700f84b006c1a002e02a013000c2e3cc81400034b85ed2548170944030490003050fad02482c22e40b48e2016468fdc1387d609a3cc80e087406905745c826a2c41d8db205847100a2347ed89c3eac4d20ea0d907406079881c3bb40d20da0b906b05081e11c405c8d1fd8270fd61347b00283d840e1e3a06907004e837821112d1720da4b8fa90248359ae3ea04d1f4e48887315c23e82a1134d3a0b069aec424d71f122c0ec8ea02c46cc341495e50a0ad204f5fd6274fd51367db89abe984d10e609a4500457b001d3c780da09a8bd05045d8391af41c4d760dc6b905a34e82b9a6bb0c935c7a48b03a23a80a91b30cc525792282b4713d7f509d3f504d9f6c26afa513483602f17881660d40a506905183402821c8134f2408af5f03a78e01b41841720be0a103923880a11a3fa44e1fa6268f5e03878d81a419013a0c608506125c 15 32767 7 127 11 2047 25 33554431
def cc_3_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42d80ab835c082b41020030007a19798b0258024211047843811a08d006803011608b005802c01600a0418e0810010000000000 0x29e11718086b90a025c84f9280006170894298a5c14404f22e42b117a1228bb0ad35e84a1aec248d7215a69d0ac3498351a14178d061564bb0a925985292ac2909461462bb0a115984f0aac2745456e627aa5913584e02f426c1740030b820102800151c425c8c001604109945e834a292dc89354ae48a87515e3ee8ad1e5455897e2a46a714e2f30a515f451890a2843ba13e1b389d0ccc4d861026416f12e097095034449805824400185e21482d12401580030a400184e1ea025160011800308509803e00141d000a0d860a06400082e09681542580980010443d601e2ed00ec160d4089669d05834d52b09ec24c4d489669844d35c000c2e1f78130bce0b908a02084300a42180921142682a505c84482a088013211008908702c84281204ecd002a8299083144 13 8191 6 63 11 2047 25 33554431
def cc_3_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0630f1818c0c6063030072d59604b011d08813639518a804c21c28d04602300180090c48024012005102800830400008000000 0x21548b90be05c000c2842891721742b90b915084822f426d17488e8b90c135e85a9aec30897a16c4bb0c223e86091cc1b08ca0c04630c015d85f8acc2f45561782a30bb05d000c2cc2e01540030a2b7502d52e8128006d3c003696001b47000da1800693c003496001a47000d21c2d88fe16a47709c23783a919800653c003296001947000ca1bb1c4fdd18276e43137715899b7384bdb6e256d3412767f891800613c003096001847000c2180060fc003076001837000c1980060bc003056001827000c11800607c003036001817000c09c2c0150bc88d90b316c2ed0b00006190ba00a87d904484800e0f595b0afe8d879836c84e036000617215e0a079635c85802e42651b21362d85da1688578b200061b013c6b809e35c6ba12a39c0912154048e4235c8540ae429c54214c0b8a5635c2251a829684d18462890a2014 13 8191 6 63 11 2047 25 33554431
def cc_3_134 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6bf60f60f22e85e80e23e20b38a28a209a49a06b86816426024e94a24243e23a224b240240202108084042021020001 0x193ead8d3846c7231b6000a9721b64a10e216c8708b043801b21be0c10bd05c85282843749721b82a0d8236886d9b2000a9b21780d90a406045211800060b21b2040e7735a7221ab3620d29a6c68c002a5e66212d337c9580054a4002a4e64e92534e4918005484c9f23e6c111ea6204e51e82629bc12d000494c36049400124200182d86b814800609460a042000d6c5389ae2724d421a02d0ab916453009a42ec1b21460c0000a5c00052643500a00030489c745d00062ca7191540018a2a0e35d0005acab48d540016a2002a5d86992c800a9553784a2ab91565068aab0dc52980a28caff13a53c89b26ec4b91e624400185d86902c800615425a0a30c6154000c2e02781400030b809e050868136000298141a2c8aea1546110a200061b21420c10cf01886700a42e81721400a0aba15c8638a842e417213e0a009e458000e28000617013c0a0000d6c53da36301cdb21984d90cb26055c8ae43145421940d90c906085c02e427814218e4a10c615c00053443149914be488ab816c4e48a629c85100030d909d0602272b642cc1a00030c909b060226a2e00069700034b90a6154 12 4095 5 31 11 2047 25 33554431
def cc_3_135 : Nat → List (Nat × Nat) := unpackCursorV4 0xda01885b1006181bd0d7016d815904b2016402c804c1a95072a02500c70643967a18f00970e280c50007458c0517022a084c10509080408100810002 0x16bcaa835a5069ab0002d4938a69c000b4a0005a32748d0800547a9be23900151ac3fc8c58722b4c091565b00a7278c5096b827c9c713d000c1e84c00e400306b0fe03187e09e29f89500014910fb2444e78b230a057138e29869b3643ce1ae10a4d321f00900018443cd9a643c40d20928b90f814c2450a000061121ec8bd0494525be126a9f4914fa62b479a1563548a712745080030bc3d605a1ea82b000614884a09c00184a000c23127010a1ea07c00283a00141b0c2c0c800105c13002a87a013000208885203c48a01d2459a600060f21e00610f103c24c22e12285221e028847c0643f402e00061322388bf11745e88a22ec3a915e1d08ab05445382422943a8d5e2266ad0e835582a1a7c448d3a09069aec825f74692db91c95dc5a4a6dcf24f6dc125b4e891da0248711123f00151ec43c8ee21847310923700151ac4188cd9b0462c7e15f61c0adb02055d79c2a6b8014f5bd8a6ac0052d50e28ea7c1454f10a1c4144fd6b427b10113b00049cc4004de1fa26b0fa133000498a6f44bd31225695e12747a891a1d817d0320b67990573a48299aa013ccd809658104729f821c3e40fc00307b0f703b87981cc3c80dc00306b0ef0332448188ef00bc6d005633502718481185c407c25e0360d3017016809c1495b20aa8b90e935882b9a842d81b21280c1093050874a2f412d1749006bc48135d0005ae4138d3a0ae69aa7113d87609ac308178bc80b30ad05284c828c2481420968d90e945c826a284138d3216a0d9091060874a2f41491749006bc58b35d0005ae4154d3a09a69ab7814d5398a2c30417a1580a4cd156c873134000a9921800d90ab06086e92a000617013c0a000195c04f0a84398db1b046c0002a646b992a39bc91217e0d90a9060872814439009217c0990a804000152e43709400030b90a705004f22c00071400030b809e050 15 32767 7 127 11 2047 25 33554431
def cc_3_136 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0d272e401c8008f031e023c0420b84010801f43b19a41447814ec09c033800700088b110022003a147400e01170a22184008800100010200830002 0x2db8ac447c550a8828060006c000c2e1bf41120b88bf11245e82b22ec470d6e22e6b51143598769abc3acd5a0b86a70563518769a3c3acd1a22668aec925f74712db92c95dc604a714324f001526c50092e27a49313c247001522c4e490dabe482dd123f6dc91db4f08dda04466c7f15f61d0adb03055d7a02a713814f5668a6c4d852c0012931351478990a2c4ac50c001282b8113f58089daa284dd3ca2669bf12f4c5895a58049d1ee24687705f40d02d9e7815ce960a712804f000c26c49412e244093121047000c22c47810cb6c0826aa03f33901d99b40e4b0606e5490332a08188ef80bc6d405633702718601185cc07c2620360d5017017809c3a51920948c107635488d828414117a0948bb05a3568749aac468d1a23268b06e3445430a6c4605161ec07249a031874a2b414515622c6ad1153558311aa416cd3a09469b05145e2c5a2ec168d789026bb05a34e8289a4c138d0a0aa682002a5d64f92c800a9559a24a2ab815d0004aca8345540012a29c913d54209ac2701780030ba00185c1eb02c80061561200a444e051223828416d1760a08b504e45682aa2a9204d7a0b66ba58b34e8281a6800a8f600a474cb923965b91c40248d800546a002a34671918a7144f5f0027400093900049c3e884d941826aa041340004988f64124a8008200183d76681d10500e481c070ee9036000c1a80060d0938062dc13647249ae3310d32220490002a4488411a4440d319b6680002a447349ad3920d59ba069cce434200152f327c96993c4ac002a5265d927000a92800548cce324266211f336c8f537c25a000929887092800248400305b10d029000c128c2c0859b8698002a3c883918442c13221408110823c66d9a4441cd119aa4c8e7f25c0015262d58d918146b8000b4c5400aa44105216b82890fc1345bf12e4410930001480b7f15c5238aa28805122060311020145a522e291d150001698b7d15c5ae09e43ec4c00014b8000a44 15 32767 7 127 11 2047 25 33554431
def cc_3_137 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c03969bc6de06e0b4958ccc415f1ad91644b203fd1f80f447a03d01e80f406893119880a50520271109884042007d0098040001 0x7651af3850d49ad4694d3d34665e92f000a9680054acce3252001527327c929a7c48c002a4264e91f35888f538227a9611354e009680024a627e24a0009211b601c8c400c400305b13e029000c128c380859d48b8002a4c89d12044ec931ac46b113a3546ce136000a971c1e488a8c46c00062e29c4d518da6891371585680aa44c451226e4b8000a505678aa00031721d8688ad014c8980a000029500014989c545e00062d00031593908a511835a8761ab2b04d34001692a0d3450005a0800a935380492002a4589a120b1e05797a22a4ad014e5070a6ac084e951626c00184d09902480061162660826710392a4018c4c4531756268000a5889812a2bbc5b141c2b8bb114489789e44b84d225a03112c0148938240006110a8e06058646c1ea22e218cd1225449112924489302c0006150a8a0611272488900224498570b6e2a0670148000c2a179012091008087815e3800a9170c528b0828c3bf13e18789904cc4a81ac24c42705e000c2d00061589380a400184e1eb025161411800308512403e00141d000a0d861c06400082e099015448c0980010443d401e2db80e9285170cdc6b8488350000c26447c100cde07112004c 13 8191 5 31 11 2047 25 33554431
def cc_3_138 : Nat → List (Nat × Nat) := unpackCursorV4 0x18b02f5068180 0x2284490002a4469fa363275171d6868914125800152a451412228808913b2448a10244504d71ac46a0002a54 7 127 3 7 11 2047 25 33554431
def cur_3 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_3_138 (Nat.sub p 4416)) (cc_3_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_3_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_3_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_3_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_3_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_3_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_3_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_3_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_3_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_3_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_3_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_3_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_3_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_3_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_3_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_3_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_3_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_3_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_3_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_3_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_3_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_3_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_3_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_3_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_3_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_3_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_3_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_3_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_3_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_3_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_3_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_3_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_3_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_3_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_3_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_3_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_3_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_3_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_3_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_3_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_3_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_3_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_3_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_3_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_3_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_3_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_3_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_3_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_3_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_3_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_3_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_3_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_3_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_3_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_3_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_3_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_3_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_3_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_3_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_3_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_3_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_3_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_3_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_3_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_3_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_3_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_3_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_3_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_3_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_3_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_3_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_3_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_3_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_3_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_3_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_3_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_3_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_3_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_3_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_3_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_3_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_3_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_3_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_3_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_3_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_3_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_3_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_3_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_3_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_3_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_3_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_3_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_3_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_3_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_3_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_3_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_3_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_3_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_3_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_3_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_3_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_3_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_3_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_3_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_3_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_3_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_3_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_3_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_3_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_3_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_3_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_3_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_3_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_3_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_3_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_3_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_3_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_3_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_3_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_3_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_3_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_3_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_3_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_3_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_3_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_3_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_3_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_3_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_3_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_3_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_3_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_3_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_3_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_3_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_3_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_3_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_3_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_3_0 p) (Nat.blt p 32)
def f_3 : Nat → Nat × Nat := unpackForestF 0x8a20488a204488f24f8a10488a0b5c88f24b89f12589f02988f24988f24789da4c89d35488f24388f14f89ba5c88f14b88f147899a4189984188f14589894c89625489613c89613489601889601488f143894a48894a4488f04f893a4889315c88f04b89183e89182688f04988f04789004c88f95488f043000b4f877c5f88d85088c34688c34588c145877c5e88ab5688ab55877c5d877b56877b4e877a3f88834c877a3b886925886829877a3988504c885040877a3788423c883b44877a3387793f88124c88101888101487793b87793787f23187f03187793587e13c87da4487793387783f87c14c87783b87a45e87a03e87a02687783987783787883c878144877833000b4b83c34f87613583c34e83c34b874c5e83c34983c25f87236c87202887202483c25b86f96c86f96086f86c86f86083c25786e25c86e15086db6483c25386c82086b92586b82983c25183c15f86a02886925986905983c15d86726c86701886701483c15b864a6c864a6086486c86486083c15786325086315c862a6483c15383c05f85c23e85c23985c15d85c15985f05c85c15585c15185c05d85c95c85c95085c05583c05e85aa3f85aa3b83c05c85996c83c05b83c05785805c85796483c05384db4e84db4984da5d85502484da5985315c85315085305c84da5584da5184d95d85101484d95984fa5c84fa5084d95584d95184d85e84d85d83c05284b45e84b03e84ba3084b02683c05183cb4f84993583cb4e83cb4b83cb4783c84b83c83b83c82f83c82b83c82784293484285484284484282c84302484282483c82384194483c81f83c81b83fa3883fa3083c81783d05483d04483d03c83d03483c81383c050000b4783a36c83a06c83a06076645783435e83435d83784e83784283435c836a5c83405e835b5c83405283405183405076645682f35e82f35d83184e83184282f35c830a5c82f05e82fb5c82f05276645576635f82d35182d34676635e82c05082bc5676635d82ac6476634f829b5482845d82835582834d76634e824c56824c55826344824b5e824b5d82484976634d82213882213482203882203476623f81f93881f93481f83881f83481f34c76623b81db5c81d85081b45681cb5c81b45581b35d81b34d76623a81a02081912581902976623980d34f80d34b81685c81685080d34780d24380d23380d12f80d12b81303c81303080d12781095c81094c81081881081480d12380f25c80f24c80d02f80d02b80d02780d02376623876623780b25c80b05080845680a25c80845580825d80824d80823e766236804b4f804b4b80585c805850804b47804b43766234803a3c7ff3447ff23c7ff128801a347ff124800a347ff0287ffa347ff0247662337f9a487f9a447f9a387f9a347fba387fba347f98387fa1387fa1347f983476613f7f73487f7a387f78387f724c76613b7f5b5c7f58507f04567f4b5c7f04557f035d7f034d7f023a7f02397f02387f02367f08287f023176613a7edb4f7edb4b7ee0507edb477661387ec2387ec2347661377eaa5c7ea8507dd4567e9a5c7dd4557dd25d7dd24d7dd23e7e623c7e60287e60247dd12d7dd12a7dd1297e334a7e38407e33467dd1287dd1267dd1257df34d7df34a7e00407df3467df3457dd1247dd8187dd8147dd1217661367d9c5a7db8507d9c567da8287d9a317d98317661357c5b4f7c5b4b7d78397c5b4a7d605c7d60507c5b477d334e7d304e7d30427d30417d30407c5b467d19287d19247c5b437c5a4f7c5a3f7c592f7c592b7cd3507cd3407cd03c7cd0307c59277ca95c7ca94c7ca8187ca8147c59237c9a4c7c582f7c582b7c6b507c6b407c693c7c69307c58277c58237661347c49347bd3487c393c7bd2447c29347bd13c7c19347bd1347c0a387bd12c7bf2387bf1347bd0187bda387bd9347bd0147661337b6a487b6a447b6a387b6a347b99287b99247b69447b8a387b69387b71287b71247b693476603f7b1b487b1b447b1a487b1a447b22387b22347b21387b21347b194c76603b7b035c7b005079d4567af35c79d45579d35d79d34d7ac9387ac93479d23d79d23a79d23979d23879d23679d23579d2347a81287a812479d2317a6a387a6a3479d13d7a52387a523479d13a79d13979d1387a29287a292479d13679d1357a034a7a08407a034679d13479e93c79e93479d13179da4479d04176603a79b03e79ba3079b02676603979234f79234b79905079234779204379203379202f79202b79202779202379514c79201f79201b79323879323079201779201376603879023879023479013476603778eb5078ea5c778c5678da5c778c55778b41778a5d778a4d778a3e78a23c78a02477892d77892a778929788231778928778926778925783b4d783b4a785140783b46783b4578393177892478213c78201477892178023c78012878012477882d77e92877e92477882a77d01877d01477882677882577934d77934a77a940779346779345779131778824766036774b4f774b4b774b47775128775124775024774b43766034773834766b4877283c766b44771824766a48766a4477003c76694476e13876e13476e03476683c76c93476c83476683476ba3876682c769a38769a3476983476682476723876723476713876713476681c766033000b4376524874835f74835b76306c76306074835776205075dc6475da3876084076035475d93475f04475d83875e24875d83474835375b45e75c13475b45275b039748349758b4e759934758b4275885174834575704e75704674804975624874db4f74db4b74db4775323875313475303474db4375104c75104475102474d84374d83f74d83b74d83774e14474e05c74d833748048748a4f748a4b748a4774935474924c749128749a44749024748a43748044000a4f72945f72945b74586c74586072945774394474384874384472945374134574124574104974104872935e72924f73d45a73f05073d45673d23a73d13573d03972924e73a35c73a24c73b24c73a02873a02472924b729247736b5a738050736b5673694d736841729246735a4c734b54734a4c72924372923e72912f729127732028730a4a730a4273082172912572f25c72f25472902f72e24c72d93c72902b72b84e72b84672b82672902972902772a02c729934729023000a4b72804971935d72703971935172646c71934f72446c72446072423871934b72035c72035072026072006c720b5c720b5072006071934771f05071b45471b36c71b23871d04071cb4471b13471b03871b03471934371984e719846719051000a476e9c5f7178307172446e9c5b71526c71506c7150606e9c577131447130487130446e9c5370fb4971113471103470fb4170fa5d70fa5c6e9b566e9a4f70bc5e70d13470d03470bc5270b93570b8396e9a4e70a35c70a24c6e9a4b70885c7088506e9a476feb5e7069347068346feb52705124705024704a406fea566fe94d6fe84e6fe8426fe8416ff34e7011346ff3427001246ffa306ff2466fe8406e9a466fda4c6f9b546fca446f9a4c6fba446f99246f98286fa2446f98246e9a436e9a3f6f823d6e9a3e6f70406f6a466e9a3d6e992f6e99276f335a6f324a6f32426f30216e99256e982f6f193c6e982b6eeb5a6eeb566ee84e6ee8466ee8266e98296e98276ed02c6ea1346ea05c6eb8246ea0546ea8246ea0246e9823000a436ddc5f6e82386ddc5b6e686c6e68606ddc576e3d646e3a386e39346e38386e38346ddc536e1b596e1b516e18496ddb5e6dfb496dfb416df8516ddb566de05e6de0566dd839000a3f6a345f6a345b6db06c6db0606a34576d91446d90486d90446a34536d825c6a335b6d5a4e6d5a4d6d5a456d5a356a335a6d43516d425d6a33566d325c6a33536d1b566d1a356a334e6cf3686cf3586cf0586cf0546a325f6c635d6cd8506c63556c625a6c62596c62516c624a6c62466c61456c9a486c604a6c60496c7a4a6c7a466c60486c69386c60466a325e6c2b6c6c2a546c2a4c6c3a5c6c28286c28246a325b6be2456be23d6be1256c02446be02a6be0296be0286be0266a325a6bd3586a32576bc0286b7c5e6b7b4d6ba2506ba0506b7b456b7a496b7a416b795d6b78516a32566b6a5c6b53646b52546b524c6a32536b035a6b3a5c6b03566b025d6b225c6b02456b023d6b01256b00296a32526a323e6a312f6a31276ac35a6ac25a6ac2526ac0216a31256aaa6c6aaa646a302f6a9a5c6a913c6a302b6a5b5a6a5b566a72546a585e6a58566a58266a30296a30276a402c6a39346a3023000a3b6a2039682c5a6a1039682c5269ec6869ec6069ec5869ea58682b5f69db5c682b5b69946069945869945069926069ab5869906c69984c699060682b57695c64695b5c695a38695934695838695834682b53693c52693a4d693a3e682a5a68ea4f68ea4b691b5c68ea47690b4c68f35468f12868f02468ea4368284c68cb5a68c85e68c85668284168ba4868334f68334b68a05c68334768823868813468803868334368324a68304f68304b685b5c68304768404468402468304368303b682840000a37681a54640c5f640c5b67f26c67f06c67f060640c5767d14467d04867d044640c5367c354640b5b67b354640b53679a4d679a4c640b46640a5f674359677134677034674351674259674251674249674145674049640a5e671b6c671a5c671a4c671a3c640a5b670a4c66cb4666ca5666ca4e66ca4d66ca3e66ca3d66c92566c829640a5a640a57665c5e665b49669934669834665b41665a5166824c665a49665a41665a3666595d665851640a56664a5c65fb6465fa5c66325465fa4c65fa3c661a5465f92465f82866025465f824640a5365225e65225d65224e65224d65223e65223d65223c65b23c65212a65915c65914c65913c65212665212565212465623c65612865612465202a65202965202865295c65294c65293c652814652026640a52640a3f64e35a64e25e64e25a64e25664e25264e23d640a3e64ca5a64ca56640a3d64092f64092764925a64a02864925264902164092564082f64793c64082b64585e64585664582664082964082764402c64113464106c642824641064641824641024640823000a3361e35f61e35b63e86061e35763d23863d03861e35363c14461e34f63b45c61e34b638c5e638c52638a3963883961e34963786061e347632b4e632b42632a5163285e63285263285163334e63334263285061e34563135c63105062e45462e23862f84062f34462e13462e03861e34361e25b61e25361e24b62a35262a24e62a24662a02961e24962912461e243624b58624a6c624a64626848624a5c625828624a58624a5461e23b621a6c621a64621a5c621a58621a5461e23361e04b61f04e61f04661f03e61e04961e04300094f610c5f61ca44610c5b61b26c61b060610c5761a050617564617348618840618454617244617048610c53615b45615946610a5e61095661345a61385061345661094e61135a61185061135661094600094b5e9b5f60ea4960e8495e9b5d60dc6c5e9b5b60c26060c0605e9b5760a35c60a25060a050609c645e9b53607a396079366078395e9b51606c6c5e9b4f604c6c604c606049345e9b4b60135c60135060116c601b5c601b506010605e9b475ff36c5ff2385ff0385e9b435e9a5b5e9a535fba4e5fc8405fba465fb8295e9a515fa3605fa1245e9a4b5e9a435f5c6c5f5c605f5a6c5f5a645f5a605f5a5c5f5a545e9a3b5eec6c5eec605eeb605eea6c5f28505eea645f18285eea605eea5c5f03405eea545ef2505ee9245e9a335e994f5ed2355e994e5e985b5e98535ea04e5ea0465ea03e5e98510009475e8a545c1c5f5e79445c1c5b5e616c5e60605c1c575e50505e25645e41345e23485e22445e28145e20485c1c535e095e5e095c5c1a565df9465c195e5dd45e5dda385dd8385dd4525c194e5dc0505d9b475da2385da1345da0385d9b435c194c5d6b5e5d7a385d78385d6b525d69565c19465d59445d434f5d434b5d41465c19445d034f5d034b5d20505d03475d09345d08385d03435c193c5cab4f5cab4b5ce0505cab475cd0405cb4545cb2385cb1345cb0385cab435c19345c6b4f5c6b4b5c88505c6b475c72385c71345c6b435c18185c234f5c234b5c23475c2c545c2a385c29345c28385c23435c181400094358245f58245b5be3455be13a5be1365be03958245a5bd0605824575b8c5e5b8b5e5b8b5d5b885e5ba35c5b88525b88515b88505824565b72385b70385824535b646858235f5b1b5a5b1b595b1b515b1b4a5b30505b1b465b1a495b184958235e5b046c5b013458235b5adb4d5ada395ad9365ad83958235a5acc585823575a9c5e5a9b495a9b415a9a515a98515823565a8b5c5a64645a62385a73545a61345a6038582353599c5a5a435c5a4050599c56599b5d599b4d599a3a599a39599a38599a3659f24c59f12859f12459993659d23859d23459d13459983a59983959983859a12859a12459a024599836582352596a5c596a54597838596a4c596a4458225b593a5c595040593a54593a4c593a4458225358224b58224358223b58d35a58d34259004858d25e58f02858d25a58d25658d25258d02958223958c12458223358945858a85058945458936c58936458215f58646c58646058635c586b4058635458215758203b584a4858305e58305658303e58203958203300093f58125456bc5f56bc5b57ea6c57f01457e86056bc5757c56457c34857c24457c04856bc5357ab5157a95e56ba56578b5a578b5657893656ba4e576b5d576b5557694656b95e57534d57534556b95656b94657134f57134b571347571a3857193457134356b81856c34f56c34b56f05056c34756e04056cc5456ca3856c93456c34356b81400093b4f445f56a0505673465673455672495671465671455670494f445e565d6c565b5c4f445b5642395640394f445a562a605628604f445755745e55735e55735d55725e55f45c55f35c55725255725155725055d15055715e55715d55b15c55b15055705e558c5c558b5c558a5c558a505570525570515570504f445655535c55525055505055356455335c5532385530384f4453547b5d547b45551344547a3a547a39547a38547a3654da4454d92854d92454793654b34454b23854b23454b13454783a5478395478385481285481245480245478364f4452545c68545c605459544f435f54483854435c4f435b53ec5e53ec5253eb5654183853eb4e53eb4d53e93e53f94c53e93253e8394f435a53b45853b45053b16c53bc5853bc5053b0604f435753a34c52545e52535252534e53834c52534953735c52534252534153134e53134d53123a53123653392453113653103a53192453182453103652534052515e52515252f23052505e52d35052d34052d15c52505252c450525051525b4e525b49525b42525b4152623a52623652812452613652603a526924526036525b405250504f4356522b5c522b4c522a385228384f435351f56851f56051f25c51f25451f24c51f2444f425b51956851956051925c51c84051925451924c51a35051ab4051a0405192445191244f42534f424b4f424351435251425e51425a5142565150285142525140294f4241512b505129244f423b4f423350dc6850dc6050dc5850db5850e34050eb4050e05050db544f415f50845e50845250835a50a34050ab4050a05050835650815650814e50813e4f415a50446c50446450446050445850445050436c5043604f41574fbb524fbb514fbb504fbb4e4fbb49500a5c4fbb424fbb414fba5e4fba524fba514fdb504fba4a4fc2404fc0504fba464f41564f413f4f7b5a4f98504f7b564f7a5a4f82484f7a564f413e4f404b4f40434f485e4f48564f483e4f40410009374f31544e1c5f4f213c4f1a444e1c5b4f016c4f00604e1c574edd644edb484eda444ed8484e1c534eb35a4eb3564eb14e4eb14c4e1a464e93594e93514e93494e195e4e63514e63494e63414e6a484e61364e19564e245a4e24564e235e4e235a4e23564e23524e21364e194e0009334e03584e02584c745f4df2484c745b4dd2604dd16c4dd0604c74574dab484daa484da9444da8484c74534d99264c735a4d624e4d62464d623d4d713c4d61264d60294c725a4d235a4d224e4d40404d22464d223d4d21264d20294c72524ccb5a4d08484cca5e4cf8284cca5a4cca564cca524cca3d4cc9264cc8294c724a4c7a5e4c7a5a4c7a564ca0284c7a524c7a3d4c893c4c79264c78294c724200092f4c61544b245f4c51444b245b4c33604c316c4c30604b24574c0b484c0a444c09444c08484b24534beb494bf0504beb454b215e4bd35d4bd3514b21564b8c5a4bb8504b8c564b8b5e4b8b5a4b8b564b90384b8b524b214e4b2c5e4b2c5a4b68504b2c564b58384b2c524b2b5a4b33404b3b404b30504b2b564b214600092b4b0b584b0a5847d45f4afb4847d45b4adb604ae03c4ad86047d4574aab484aaa484aa9444ab03c4aa84847d4534a6c594a91444a6c514a80384a6a4e4a6a464a682947d35a4a34594a34514a324e4a40404a32464a302947d35249dc5e4a194449dc524a084849da5e49f82849da5a49da5649da5249d82947d34a497c5e49c144497c52497a5e497a5a49a050497a56498924498828497a5249782947d342495b52495b4a495a3d47d25a49134f49134b493a5c491347491a3449193849183449134347d03c48d35a48d05e48eb5c48eb5048d05648d04e48d04647d03148c24847db4f47db4b48a05c48a05047db47487a3848793448783848783447db4347da4a47d84f47d84b484b5c484b5047d84748284c48284448282447d84347d83f47d83b47d83747e14447e05c47f03447e05447e02447d83347d03000092747c15443d45f47b14443d45b47836047826c47816c47881447806043d45747534847524447514447581447504843d45347035d47035947305047035547203847035147034947085047034543d15e46bb4f46bb4b46e05046bb4746c23846c13446c03846bb4343d15c465b5d46a038465b51465b4d465b49467a50467850465b45466238466038465b4143d15646034f46034b462a5046295c462850460347460a3846093446083846034343d154458c5e458c5a45e050458c5645ca3845c838458c52458b5e458b5a45a850458b56459238459038458b5243d14e45434f45434b456850454347454a3845493445483845434343d14c44c45e44c45a451a5045185044c45645023845003844c45244c35e44c35a44e05044c35644ca3844c83844c35243d146446b4f446b4b44925044915c449050446b47447238447134447038446b4343d14444234f44234b444850442347442a3844293444283844234343d01843db4f43db4b44005043db4743e23843e13443e03843db4343d01400092343c04840e35f40e35b43a86040e357439850435464438a44435238437a4843523443684043635443513443503840e353432c5e433934432c52432a3940e34943034e43113443034243025140e34542f04840e25f40e25b40e25742cb6442c82840e25342a35e42a35242a24e42a24640e24942904841fb4f41fb4b42785041fb47425a3442593442583841fb4341fa4742284c42284442282442281c41fa4341fa3f41fa3b41fa3742025c41fa3340e24841923f41923b41d85041923741c840419b44419a5c41b03041aa3441992441982841923340e244417b54417a5840e23f414b58414a58414a5441524841482840e23b412458412258412a4841204040e23740eb5840ea6c41024840ea6440ea5840ea5440e23300084f3da45f3da45b3da45740ab4840ab4440aa443da4533da35f3da35b3da3573da3534069484068484068443da34f40436c4043644040384040343da34b40215040205c4020503da3474001384000384000343da3433da25f3da2573fd1483fd0483fd0443da24f3fad683fad603fa85c3fa8503da2473da23f3f81403f804c3f80403da2373f5b453f5a493f5a483f58453da15e3da04f3f0c5a3f0c563f0a393f09353f1b443f19483f085e3f083a3da04e3ee95c3ef14c3ee82c3da04b3da0473ebb5a3ebb563eba413eb94d3da0463ea84c3e99543e982c3da0433da03f3e535a3e53563e524e3e524a3e52463e52423e51253da03e3e394c3e382c3da03b3da0373e203c3e11443e102c3da0333e002c3da02b3da0273dea383db24e3db24a3db2463db2423db23e3db2323db1563da0263da01e00084b3d92493a6b5d3d634b3d623f3d623b3d62373d62333a6b5c3d52393a6b513d134b3d123f3d123b3d12373d1a543d19243d12333a6b503cfc6c3cfb603a6b4f3cd46c3cd4603cdb503cd0383a6b4b3cab5c3cab503cb35c3ca8603a6b473c446c3c44543c436c3c835c3c42383c735c3c42343c5b5c3c5b443c41343c4b5c3c40383a6b433c2a4e3c2a463a6a513bf46c3bf36c3bf3603bfb5c3bfb503bf0483a6a4f3bc46c3bc4603bc3603bcb503bc0283a6a4b3b935c3b93503b92503b9b503b90603a6a473b646c3b64603b73403b63543b626c3a6a433b346c3b34603b336c3b3b503b30383a6a3f3b0c6c3b0c603b0a6c3b0a603a6a3b3ad4603ad36c3ad3603adb5c3adb503ad0403a6a373a746c3a74603a726c3aa9243a72603a9b503a725c3a8b403a72543a7b503a70283a6a3300084735645f3a504435645b3a406c3564573a23483a23443a224435645335635f3a083435635b39f86c35635735635339d84839d84435634f39ab6c39ab6439a93839a83839a83435634b39815039805c39882439805035634739683839683435634335625f35625739404839404435624f390d68390d6039095039085c39103c39085035624735623f38d14038d04c38d84c38d84438d04035623738835138b83638835038ab5038824d389b4038824538805d38805c35615635604f381c5e385a34385934381c52381a4d384040381a45381a3938194d38194538193535604e38015c38002c35604b35604737835e37da3437d93437835237824137823d37823537814d37813d37a45037813537925037805637804235604637704c37315437304c37584437304437484437303437384437302c35604335603f36ab5e36ab5236ab4a37004036ab4636aa4e36aa4a36aa4636aa4236a93d36c83036a93536a92536b35036a85635603e36894c36903c36882c35603b35603736703c36394436385c36583436385436483436383436382c35603336282c35602b35602735b24e35b24a36024035b24635b24235b23e35d94c35d94435b23235b15e35c45035b14635b13635602635601f35981d35601e35694e35803c35684635683e35682635601d00084333a45f35483833a45b35386033a457350d64350a38350a3435093435083833a45334eb5934eb5134ea4933a35e34cb4934cb4134ca5133a35634b35434b05833a25f349a4434982833a25b34836c34806033a257345a5c346840345a54345a4433a25334483833a24f33a24b34305033a247341b5434182833a24333d35a33d35633d34e33d34233d25e33d25a33d25633d25233a23933ab5633a84633a83533a82e33a05200083f2c7c5f33724533714a3371463370462c7c5e2c7c5b2c7c573343483343443342442c7c53329c5d329b4a329b46329a4a330a38330a34329a46329a45329a4432ea4432994a32ca3832ca3432c93432994632aa3432a93432a8383298463298452c7c523279583278583278542c7b5f32535c3253543250383250342c7b5b322c6c322c6032286c3228602c7b573209383208383208342c7b532c7b4f2c7b4b2c7b472c7b4331c95831c85831c8542c7a5f31a46c31a46031a06c31a0602c7a572c7a4f31845e3184522c7a4d2c7a4731445e31445231585c31425631424e3141422c7a452c7a3f31194031184c3118402c7a3731085c2c795b30b45e30f24430b45230b24d30dc5030b24530b04e30b04d30b04530b0152c795a306b51306b5030935c306b4e307b5c307934306b4230685d2c795630585c2c79533043563040352c794e30146c3013583013543011683011582c785f2f5b5d2f5b552f5a4a2f5a492f5a482f5a462f59452fca482f585a2f58592f58512fa2482fa2442f584a2f82502f8a402f81382f58462f62542f62442f61482f583e2c785e2f316c2f30542f395c2f302c2c785b2ed45e2f1a442ed4522ed24d2f04502ed2452ed0452ed03e2ed0262ed9442ed01d2c785a2ebc5c2eb9582c78572e445e2e435e2e9b5c2e434e2e434d2e43452e79342e43422e42512e415d2e413d2e41352e40492e40412c78562e305c2e19642e18542e182c2c78532db95a2dfb502df85c2db9562db94e2db85d2dd85c2db8452db83e2db8262db81d2c78522c783f2d434a2d43462d425e2d425a2d42562d42522d41252d405a2d53502d5a402d514c2d40562d404e2c783e2d214c2d293c2d202c2c783b2c78372d083c2cf9442cf82c2c78332ce82c2c782b2cda542c78272cca482c8a5e2c8a5a2c8a562c8a522c8a3e2c8a322c89462c885a2c78262c781e00083b2c6a392a645a2c4b4e2c4b422c4a392a64522c24682c24602c24582c20582a635f2c135c2a635b2bec602bec582bec502be8602a63572bb4642bb35c2bb2382bb2342bb1342bb0382a63532b8c682b8c602b8c582b88582a625f2b7a5c2a625b2b5c602b5c582b5c502a62572b325c2b324c2b32442b30282a62532af35a2af3562af25e2af25a2af2562af9242af2522a62412ae35c2a623f2acb502ac8282a623b2ab2402ab0502a62372a9b442a9a5c2a62332a6c522a6a412a684d2a684c2a683e2a605a0008372a50541e145f2a12452a32382a30342a114e2a11422a10462a10451e145e2a045c1e145b29f06c1e145729d34829d34429d2441e145329c054290c5d290b4a290b46290a4a299238299234290a46290a4529613a296b40296930296136290a4429524429094a293a342939342909462912382912342911342910382908461e145228f94428e15828e05828e0541e135f28b35c28b35428b13828b03828b0341e135b287c6c287c6028796028786c2880242878601e13572860382860341e13531e134f2848341e134b28385c1e13471e13432818582818541e125f27e46c27e46027e16027e06c27e83c27e0601e12571e124f27bc5e27bc5227b94a1e124d1e1247277c5e277c52279350277a56277a4e27794a1e12451e123f27604427394027384c27405c2740542738401e123726a35e27213426a35226a345270a4426a24926d34e26ea3426e93426d34226d23d26d23526a24826a04526aa4e26b02426aa4226a0441e115e26895426892c1e115b2679541e115325fc5e26624425fc5225fa4d264c5025fa4525f94d26304c25f94625f94525f93e26134026094425f92625f8161e1152259c5225e350259b5e25ca3425c934259b52259a41259a3d259a3525984d25984c1e1146258a44257c602579601e105f250b59255a34255934250b51250a5d250a55250a4925095d2509552509452508592508512508491e105e24e16c24e05c24e02c24e01c1e105b24545e24ca4424545224524d24524524aa4824515e24515224904c24514624505624504e24504d24503e24502624501e24501d1e105a24246c243a442424502421602421501e105721ac5e21ab5d21ab5521ab5221ab4e23eb4c21ab4923d35c23d13421ab4223ba3423b93421ab41231b4e231b4d231a3a231a3623193a23792823792423193623193523482a23523023502023482623193423393423183a23212423202423183621ab4021aa5123004821aa4d22f35021aa4521a95d21a94d22d35021a94522c34021a93d22a34022aa4022a14421a93522835022893422834021a85221a85122434e22613422434222413d224b4022413521a850223024220a4022192422182422123022093821a84e21f84c21a84921e85c21a84221a84121b35021b34021b92421b82421b24021a8361e105621985c21496421485c21484c21785421484421685421483421585421482c21481c1e105320705e20705d20704e20704d20703e20703d20703c20f85c20f84c20703520e83c20702d20702620b85c20b84c20b83c20b83420702520702420701e20803c20803420802c20802420701d20701c1e10521e103f20035a20035620034e20034220025e20025a20025620025220013d2010302001352001251e103e1fe94c1fe82c1e103b1e10371fd03c1f99441f986c1fb8341f98641fa8341f98341f982c1e10331f882c1e102b1f7a5c1e10271ef25e1ef25a1f5a501ef2561f493c1ef2521ef23e1f295c1f29541ef2321f13501f10501ef1561ef14e1ef8301ef1361e10261e101f1e9c5e1ed2441e9c521e995a1e985e1e985a1e98561e98521e981d1e101e1e1c5e1e82441e1c521e1a4d1e1a451e5b5c1e5a481e195e1e19521e193e1e39441e19261e185a1e204c1e18561e101d0008331dfa541df8581b745f1dea441b745b1dd26c1dd0601b74571dab481daa441da9441da8481b74531d98281b735b1d88281b73531d78281b734b1d68281b73431d2b591d51341d2b511d2b491d2b451d2a591d2a511b725e1ce35d1ce3511ce3491cfa381cf9341ce3411ce2491ce2411b72561c8c5e1cc9341c8c521c8b5e1c8b5a1c8b561ca1341c8b521c8a491c8a411b724e1c345e1c345a1c34561c34521c335e1c4a381c49341c33521c32391c32311b72461c025e1c02461c11341c004e1c00251b705a1b7c5e1be9441b7c521bd9341bd3501b7a5e1b7a461b785a1bb0341b8b401ba0241b9a401b895c1b894c1b78561b78251b704200082f1b5b581b585419d45f1b484419d45b1b31601b306c19d4571b0b481b0a441b09481b084419d4531af83619d35a1ae84c19d15b1ad84c19d1531ac84c19d14b1ab84c19d1431a8b491a8b451a8a4a1a88591a885119d05e1a635d1a63511a60491a604119d0561a235e1a235a1a23561a39341a23521a20491a204119d04e19e45e19e45a19e45619e45219e25a19e03919e03119d04619d01e00082b19c35818945f19b34818945b199b6019986018945719734819724819714419704818945319613419524e19524618935a193a4e193a4618935218fc5e19214418fc5218fa5e18fa5a18fa5618fa5218934a189c5e18e144189c52189a5e189a5a18c13418bb40189a5618a23c18a124189a52189342000827186b581869581868581868540bb45f1850481850440bb45b18296018286c1830241828600bb45717fb4817fa4417f94817f84817f8440bb4530bb35b17d13a17d13617d0360bb35a17c05d0bb35617b34c0bb3530bb34b0bb343177b581779581778581778540bb25f17436017416017406c17484c1748441740600bb257171b481719481718481718440bb24f16e35016e15016e05c16e85c16e85416e0500bb2470bb15b16a35a16a35616a14e16a13d16a13516a0160bb15a164b51167a3a167a36167836164b50166b50164a4a165a40164a4616485d0bb15616392c0bb15316135616125a1612561610350bb14e16012c0bb14b0bb143155c5e15da4415d844155c5215c934155b5a155b5615b044155a4d155a4515595a158934158834157b40157a4415595615593d1559351558160bb1421543681541680bb05f146b5d152850146b55146b49146b45146a5a146a59146a51146a4a146a4614695d14695514694514685a14685914685114b24814684a14a25014684614924414683e14735c1470541470441468320bb05e14416c14404c14402c14401c0bb05b13f85613f84e13f84613f83e13f83d13f82613f81e13f81d0bb05a13e35813e1580bb057134c5e134b5d13c134134b51134b4d13a850134b45139828134a49134a4113495d13494d136a5013685013494513583c1348491348410bb05613385c12f16412f05c13205412f05412f04c13085412f03412f02c12f01c0bb053112b5a12d85c112b5611295a12ab5012ba3012aa4412a85c11295612983411294e11294211285e11285d11284e11284d11284c12504012503011284612405c11284512024a12024612004a12193412004612003e12003211284411283e11e84411283d11d04c11d04411282d11282611a05c11a04c11a04411a03c11282511524a11524611504a116a4011712011693411504611503e11503211282411281e11304411302411281d0bb0521119500bb04f109c5a110050109c56109b5e109b5a109b5610d934109b52109a49109a4110994d1099451099351098491098410bb04e10715c10704c10702c10701c0bb04b0fbb5a0fbb560fb95a10435010405c0fb9560fb94e0fb942101a481018480fb85e10081c0fb85a0fb8560ff0240fb8520fb8460fb83e0fb83d0fb8260fb81e0fb81d0bb04a0fa9400bb0470e0c5e0e0c5a0e0c560f81340e0c520e0b5a0f63500f60500e0b560e0b4e0e0a5a0f41240f3b400e0a560f28280e0a390e0a310e094d0e093d0efa400ef8400e09350ee84c0e085a0ed3500ed2500e08560e08420e083e0ea83c0ea81c0e08390e984c0e08320e08310e134e0e79340e13420e124a0e61240e5a300e12460e113d0e104a0e2a400e31200e29340e10460e103e0e103d0e08300bb0460df84c0db1540db06c0de0440db0640db04c0dc8440db0340db02c0db01c0bb0430c905e0c905d0c905c0d80540d80240c905a0c90560c90550c90540d385c0d384c0d383c0d38240d381c0c90520c904e0d20540c904d0c903e0d08540c903d0cf05c0cf0540c902d0c90260cc05c0cc0540cc04c0cc03c0c90250c90240c901e0c98540c98240c901d0bb0420bb02b0bb0270bbb5a0bba5e0bba5a0c535c0c53500bba560c394c0c39440bba520bba4e0bba4a0c14580c14500bba460bba420bfa500bb9560bea400bb9460bb85a0bd3400bc2440bc1440bb8420bb0260008230ba15409ac5f0b914409ac5b0b796c0b786009ac570b53480b52440b51440b504809ac530b3b490b3b4509a95e0b235d0b235109a9560ac45e0ac45a0ac4560afa380ac4520ac35e0ac35a0adb400ac3560aca380ac35209a94e0a6b4f0a6b4b0aa0500a6b470a74540a72380a83440a71340a70380a6b4309a94c0a0c5e0a0c5a0a0c560a42380a0c520a0b5e0a0b5a0a23400a0b560a12380a0b5209a94609b34f09b34b09e85009b34709d84009bc5409ba3809b93409b83809b34309a94400081f09915809905806cc5f09804806cc5b09696009686006cc5709434809424409414809404806cc5309293809283806cb5b09113809103806cb5308f93808f83806cb4b08e13808e03806cb4308c84e08c82506c95a08845e08b24408845208805a08993408934008805608802506c94208504e08504608503e08502508501d06c85a08115a08114208104e08104608103e08102508101d06c85207b15a07b14207f24807b05e07e03c07b05a07b05607b05207b03e07b02507b01d06c84a07605e07605a07605607883c07605207603e07602507682407601d06c84206d35a06d15a06d14206d05e06d05a06d05607184c07184406d05206d04e06d04a06f83006d04606e05c06e05406d04206d02506c83200081b06b25806b05801945f06a24801945b068a60068860019457067a38065b48065a4806594406584801945306423806403801935b062238062134062038019353060a3806083801934b05ea3805e93405e83801934305ac5905d24405ac5105c23805a94e05a94605a93e01925a057c59057c5105794e05794605793e019252052c5e056244052c5205524805295e05295a05295605295205293e01924a04c45e05124404c45204c15e04c15a04f05004c15604d13c04d12404d01804c15204c13e019242047b4f047b4b04a050047b47048234048134048038047b4301923803d35a03d35203d34a04523403d34203d15e03d15a04324003d15604114c04114404112403d15203d14e03d14a03d14603d95c03d95403d92403d14201923203c04802d34f02d34b03a85002d34703823403813803813403803802d34302d14f03681802d14b02d14703225403214c03414403214403314403213403201802d14302d13f03081802d13b02d13702d95c02d95402d93402d81802d133019230027a52027a4a027a3202a14d02a145027a3002893802892002784e02782d01905a019c5e026144019c52025450019a52019a4a023944019a3202034e021a3402193402034202013d020135019a3001f23001985a01e03401ab4001d34001a95001b92401b82401b23001a92001985601982d01904200081701805400145f01704400145b01596001586c00145701334801324401314801304400145300fb5d01185000fb5500fb4901005000fb4500105e00cb5d00e23800cb5100cb4d00cb45001056007c5a00b050007c56007b5e007b5a007b56008238008038007b5200104e001c5e001c5a005850001c56003a38003934003838001c52001b5a002050001b5600104600081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 4422 bds_3 (dagTraceF m_3 s_3 8 f_3) (cur_3 0) s_3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_0 : treeBlockF 0 32 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_1 : treeBlockF 32 64 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_2 : treeBlockF 64 96 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_3 : treeBlockF 96 128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_4 : treeBlockF 128 160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_5 : treeBlockF 160 192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_6 : treeBlockF 192 224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_7 : treeBlockF 224 256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_8 : treeBlockF 256 288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_9 : treeBlockF 288 320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_10 : treeBlockF 320 352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_11 : treeBlockF 352 384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_12 : treeBlockF 384 416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_13 : treeBlockF 416 448 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_14 : treeBlockF 448 480 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_15 : treeBlockF 480 512 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_16 : treeBlockF 512 544 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_17 : treeBlockF 544 576 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_18 : treeBlockF 576 608 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_19 : treeBlockF 608 640 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_20 : treeBlockF 640 672 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_21 : treeBlockF 672 704 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_22 : treeBlockF 704 736 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_23 : treeBlockF 736 768 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_24 : treeBlockF 768 800 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_25 : treeBlockF 800 832 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_26 : treeBlockF 832 864 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_27 : treeBlockF 864 896 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_28 : treeBlockF 896 928 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_29 : treeBlockF 928 960 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_30 : treeBlockF 960 992 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3_138 : treeBlockF 4416 4422 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) = true := by decide +kernel
theorem nj_3_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_3_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_3_1 h1 h2)
theorem nj_3_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_1 (fun _ h1 h2 => treeBlockF_at nb_3_2 h1 h2)
theorem nj_3_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_2 (fun _ h1 h2 => treeBlockF_at nb_3_3 h1 h2)
theorem nj_3_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_3 (fun _ h1 h2 => treeBlockF_at nb_3_4 h1 h2)
theorem nj_3_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_4 (fun _ h1 h2 => treeBlockF_at nb_3_5 h1 h2)
theorem nj_3_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_5 (fun _ h1 h2 => treeBlockF_at nb_3_6 h1 h2)
theorem nj_3_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_6 (fun _ h1 h2 => treeBlockF_at nb_3_7 h1 h2)
theorem nj_3_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_7 (fun _ h1 h2 => treeBlockF_at nb_3_8 h1 h2)
theorem nj_3_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_8 (fun _ h1 h2 => treeBlockF_at nb_3_9 h1 h2)
theorem nj_3_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_9 (fun _ h1 h2 => treeBlockF_at nb_3_10 h1 h2)
theorem nj_3_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_10 (fun _ h1 h2 => treeBlockF_at nb_3_11 h1 h2)
theorem nj_3_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_11 (fun _ h1 h2 => treeBlockF_at nb_3_12 h1 h2)
theorem nj_3_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_12 (fun _ h1 h2 => treeBlockF_at nb_3_13 h1 h2)
theorem nj_3_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_13 (fun _ h1 h2 => treeBlockF_at nb_3_14 h1 h2)
theorem nj_3_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_14 (fun _ h1 h2 => treeBlockF_at nb_3_15 h1 h2)
theorem nj_3_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_15 (fun _ h1 h2 => treeBlockF_at nb_3_16 h1 h2)
theorem nj_3_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_16 (fun _ h1 h2 => treeBlockF_at nb_3_17 h1 h2)
theorem nj_3_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_17 (fun _ h1 h2 => treeBlockF_at nb_3_18 h1 h2)
theorem nj_3_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_18 (fun _ h1 h2 => treeBlockF_at nb_3_19 h1 h2)
theorem nj_3_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_19 (fun _ h1 h2 => treeBlockF_at nb_3_20 h1 h2)
theorem nj_3_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_20 (fun _ h1 h2 => treeBlockF_at nb_3_21 h1 h2)
theorem nj_3_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_21 (fun _ h1 h2 => treeBlockF_at nb_3_22 h1 h2)
theorem nj_3_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_22 (fun _ h1 h2 => treeBlockF_at nb_3_23 h1 h2)
theorem nj_3_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_23 (fun _ h1 h2 => treeBlockF_at nb_3_24 h1 h2)
theorem nj_3_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_24 (fun _ h1 h2 => treeBlockF_at nb_3_25 h1 h2)
theorem nj_3_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_25 (fun _ h1 h2 => treeBlockF_at nb_3_26 h1 h2)
theorem nj_3_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_26 (fun _ h1 h2 => treeBlockF_at nb_3_27 h1 h2)
theorem nj_3_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_27 (fun _ h1 h2 => treeBlockF_at nb_3_28 h1 h2)
theorem nj_3_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_28 (fun _ h1 h2 => treeBlockF_at nb_3_29 h1 h2)
theorem nj_3_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_29 (fun _ h1 h2 => treeBlockF_at nb_3_30 h1 h2)
theorem nj_3_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_30 (fun _ h1 h2 => treeBlockF_at nb_3_31 h1 h2)
theorem nj_3_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_31 (fun _ h1 h2 => treeBlockF_at nb_3_32 h1 h2)
theorem nj_3_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_32 (fun _ h1 h2 => treeBlockF_at nb_3_33 h1 h2)
theorem nj_3_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_33 (fun _ h1 h2 => treeBlockF_at nb_3_34 h1 h2)
theorem nj_3_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_34 (fun _ h1 h2 => treeBlockF_at nb_3_35 h1 h2)
theorem nj_3_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_35 (fun _ h1 h2 => treeBlockF_at nb_3_36 h1 h2)
theorem nj_3_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_36 (fun _ h1 h2 => treeBlockF_at nb_3_37 h1 h2)
theorem nj_3_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_37 (fun _ h1 h2 => treeBlockF_at nb_3_38 h1 h2)
theorem nj_3_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_38 (fun _ h1 h2 => treeBlockF_at nb_3_39 h1 h2)
theorem nj_3_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_39 (fun _ h1 h2 => treeBlockF_at nb_3_40 h1 h2)
theorem nj_3_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_40 (fun _ h1 h2 => treeBlockF_at nb_3_41 h1 h2)
theorem nj_3_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_41 (fun _ h1 h2 => treeBlockF_at nb_3_42 h1 h2)
theorem nj_3_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_42 (fun _ h1 h2 => treeBlockF_at nb_3_43 h1 h2)
theorem nj_3_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_43 (fun _ h1 h2 => treeBlockF_at nb_3_44 h1 h2)
theorem nj_3_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_44 (fun _ h1 h2 => treeBlockF_at nb_3_45 h1 h2)
theorem nj_3_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_45 (fun _ h1 h2 => treeBlockF_at nb_3_46 h1 h2)
theorem nj_3_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_46 (fun _ h1 h2 => treeBlockF_at nb_3_47 h1 h2)
theorem nj_3_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_47 (fun _ h1 h2 => treeBlockF_at nb_3_48 h1 h2)
theorem nj_3_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_48 (fun _ h1 h2 => treeBlockF_at nb_3_49 h1 h2)
theorem nj_3_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_49 (fun _ h1 h2 => treeBlockF_at nb_3_50 h1 h2)
theorem nj_3_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_50 (fun _ h1 h2 => treeBlockF_at nb_3_51 h1 h2)
theorem nj_3_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_51 (fun _ h1 h2 => treeBlockF_at nb_3_52 h1 h2)
theorem nj_3_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_52 (fun _ h1 h2 => treeBlockF_at nb_3_53 h1 h2)
theorem nj_3_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_53 (fun _ h1 h2 => treeBlockF_at nb_3_54 h1 h2)
theorem nj_3_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_54 (fun _ h1 h2 => treeBlockF_at nb_3_55 h1 h2)
theorem nj_3_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_55 (fun _ h1 h2 => treeBlockF_at nb_3_56 h1 h2)
theorem nj_3_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_56 (fun _ h1 h2 => treeBlockF_at nb_3_57 h1 h2)
theorem nj_3_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_57 (fun _ h1 h2 => treeBlockF_at nb_3_58 h1 h2)
theorem nj_3_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_58 (fun _ h1 h2 => treeBlockF_at nb_3_59 h1 h2)
theorem nj_3_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_59 (fun _ h1 h2 => treeBlockF_at nb_3_60 h1 h2)
theorem nj_3_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_60 (fun _ h1 h2 => treeBlockF_at nb_3_61 h1 h2)
theorem nj_3_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_61 (fun _ h1 h2 => treeBlockF_at nb_3_62 h1 h2)
theorem nj_3_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_62 (fun _ h1 h2 => treeBlockF_at nb_3_63 h1 h2)
theorem nj_3_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_63 (fun _ h1 h2 => treeBlockF_at nb_3_64 h1 h2)
theorem nj_3_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_64 (fun _ h1 h2 => treeBlockF_at nb_3_65 h1 h2)
theorem nj_3_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_65 (fun _ h1 h2 => treeBlockF_at nb_3_66 h1 h2)
theorem nj_3_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_66 (fun _ h1 h2 => treeBlockF_at nb_3_67 h1 h2)
theorem nj_3_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_67 (fun _ h1 h2 => treeBlockF_at nb_3_68 h1 h2)
theorem nj_3_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_68 (fun _ h1 h2 => treeBlockF_at nb_3_69 h1 h2)
theorem nj_3_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_69 (fun _ h1 h2 => treeBlockF_at nb_3_70 h1 h2)
theorem nj_3_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_70 (fun _ h1 h2 => treeBlockF_at nb_3_71 h1 h2)
theorem nj_3_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_71 (fun _ h1 h2 => treeBlockF_at nb_3_72 h1 h2)
theorem nj_3_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_72 (fun _ h1 h2 => treeBlockF_at nb_3_73 h1 h2)
theorem nj_3_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_73 (fun _ h1 h2 => treeBlockF_at nb_3_74 h1 h2)
theorem nj_3_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_74 (fun _ h1 h2 => treeBlockF_at nb_3_75 h1 h2)
theorem nj_3_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_75 (fun _ h1 h2 => treeBlockF_at nb_3_76 h1 h2)
theorem nj_3_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_76 (fun _ h1 h2 => treeBlockF_at nb_3_77 h1 h2)
theorem nj_3_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_77 (fun _ h1 h2 => treeBlockF_at nb_3_78 h1 h2)
theorem nj_3_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_78 (fun _ h1 h2 => treeBlockF_at nb_3_79 h1 h2)
theorem nj_3_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_79 (fun _ h1 h2 => treeBlockF_at nb_3_80 h1 h2)
theorem nj_3_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_80 (fun _ h1 h2 => treeBlockF_at nb_3_81 h1 h2)
theorem nj_3_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_81 (fun _ h1 h2 => treeBlockF_at nb_3_82 h1 h2)
theorem nj_3_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_82 (fun _ h1 h2 => treeBlockF_at nb_3_83 h1 h2)
theorem nj_3_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_83 (fun _ h1 h2 => treeBlockF_at nb_3_84 h1 h2)
theorem nj_3_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_84 (fun _ h1 h2 => treeBlockF_at nb_3_85 h1 h2)
theorem nj_3_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_85 (fun _ h1 h2 => treeBlockF_at nb_3_86 h1 h2)
theorem nj_3_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_86 (fun _ h1 h2 => treeBlockF_at nb_3_87 h1 h2)
theorem nj_3_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_87 (fun _ h1 h2 => treeBlockF_at nb_3_88 h1 h2)
theorem nj_3_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_88 (fun _ h1 h2 => treeBlockF_at nb_3_89 h1 h2)
theorem nj_3_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_89 (fun _ h1 h2 => treeBlockF_at nb_3_90 h1 h2)
theorem nj_3_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_90 (fun _ h1 h2 => treeBlockF_at nb_3_91 h1 h2)
theorem nj_3_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_91 (fun _ h1 h2 => treeBlockF_at nb_3_92 h1 h2)
theorem nj_3_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_92 (fun _ h1 h2 => treeBlockF_at nb_3_93 h1 h2)
theorem nj_3_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_93 (fun _ h1 h2 => treeBlockF_at nb_3_94 h1 h2)
theorem nj_3_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_94 (fun _ h1 h2 => treeBlockF_at nb_3_95 h1 h2)
theorem nj_3_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_95 (fun _ h1 h2 => treeBlockF_at nb_3_96 h1 h2)
theorem nj_3_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_96 (fun _ h1 h2 => treeBlockF_at nb_3_97 h1 h2)
theorem nj_3_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_97 (fun _ h1 h2 => treeBlockF_at nb_3_98 h1 h2)
theorem nj_3_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_98 (fun _ h1 h2 => treeBlockF_at nb_3_99 h1 h2)
theorem nj_3_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_99 (fun _ h1 h2 => treeBlockF_at nb_3_100 h1 h2)
theorem nj_3_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_100 (fun _ h1 h2 => treeBlockF_at nb_3_101 h1 h2)
theorem nj_3_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_101 (fun _ h1 h2 => treeBlockF_at nb_3_102 h1 h2)
theorem nj_3_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_102 (fun _ h1 h2 => treeBlockF_at nb_3_103 h1 h2)
theorem nj_3_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_103 (fun _ h1 h2 => treeBlockF_at nb_3_104 h1 h2)
theorem nj_3_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_104 (fun _ h1 h2 => treeBlockF_at nb_3_105 h1 h2)
theorem nj_3_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_105 (fun _ h1 h2 => treeBlockF_at nb_3_106 h1 h2)
theorem nj_3_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_106 (fun _ h1 h2 => treeBlockF_at nb_3_107 h1 h2)
theorem nj_3_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_107 (fun _ h1 h2 => treeBlockF_at nb_3_108 h1 h2)
theorem nj_3_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_108 (fun _ h1 h2 => treeBlockF_at nb_3_109 h1 h2)
theorem nj_3_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_109 (fun _ h1 h2 => treeBlockF_at nb_3_110 h1 h2)
theorem nj_3_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_110 (fun _ h1 h2 => treeBlockF_at nb_3_111 h1 h2)
theorem nj_3_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_111 (fun _ h1 h2 => treeBlockF_at nb_3_112 h1 h2)
theorem nj_3_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_112 (fun _ h1 h2 => treeBlockF_at nb_3_113 h1 h2)
theorem nj_3_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_113 (fun _ h1 h2 => treeBlockF_at nb_3_114 h1 h2)
theorem nj_3_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_114 (fun _ h1 h2 => treeBlockF_at nb_3_115 h1 h2)
theorem nj_3_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_115 (fun _ h1 h2 => treeBlockF_at nb_3_116 h1 h2)
theorem nj_3_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_116 (fun _ h1 h2 => treeBlockF_at nb_3_117 h1 h2)
theorem nj_3_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_117 (fun _ h1 h2 => treeBlockF_at nb_3_118 h1 h2)
theorem nj_3_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_118 (fun _ h1 h2 => treeBlockF_at nb_3_119 h1 h2)
theorem nj_3_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_119 (fun _ h1 h2 => treeBlockF_at nb_3_120 h1 h2)
theorem nj_3_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_120 (fun _ h1 h2 => treeBlockF_at nb_3_121 h1 h2)
theorem nj_3_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_121 (fun _ h1 h2 => treeBlockF_at nb_3_122 h1 h2)
theorem nj_3_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_122 (fun _ h1 h2 => treeBlockF_at nb_3_123 h1 h2)
theorem nj_3_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_123 (fun _ h1 h2 => treeBlockF_at nb_3_124 h1 h2)
theorem nj_3_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_124 (fun _ h1 h2 => treeBlockF_at nb_3_125 h1 h2)
theorem nj_3_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_125 (fun _ h1 h2 => treeBlockF_at nb_3_126 h1 h2)
theorem nj_3_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_126 (fun _ h1 h2 => treeBlockF_at nb_3_127 h1 h2)
theorem nj_3_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_127 (fun _ h1 h2 => treeBlockF_at nb_3_128 h1 h2)
theorem nj_3_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_128 (fun _ h1 h2 => treeBlockF_at nb_3_129 h1 h2)
theorem nj_3_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_129 (fun _ h1 h2 => treeBlockF_at nb_3_130 h1 h2)
theorem nj_3_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_130 (fun _ h1 h2 => treeBlockF_at nb_3_131 h1 h2)
theorem nj_3_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_131 (fun _ h1 h2 => treeBlockF_at nb_3_132 h1 h2)
theorem nj_3_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_132 (fun _ h1 h2 => treeBlockF_at nb_3_133 h1 h2)
theorem nj_3_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_133 (fun _ h1 h2 => treeBlockF_at nb_3_134 h1 h2)
theorem nj_3_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_134 (fun _ h1 h2 => treeBlockF_at nb_3_135 h1 h2)
theorem nj_3_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_135 (fun _ h1 h2 => treeBlockF_at nb_3_136 h1 h2)
theorem nj_3_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_136 (fun _ h1 h2 => treeBlockF_at nb_3_137 h1 h2)
theorem nj_3_138 : ∀ i, 0 ≤ i → i < 4422 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := block_join nj_3_137 (fun _ h1 h2 => treeBlockF_at nb_3_138 h1 h2)
theorem nc_3 : ∀ i, 0 ≤ i → i < 4422 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 4422 (dagTraceF m_3 s_3 8 f_3) cur_3) i = true := nj_3_138
theorem lb_3 : LowerBin m_3 s_3 g_3 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def g_4 : Nat := 0x151515ff157717ff
def ep_4 : Nat := 0x620200000000ea00000288000000ea006200e8040404000400060010101000102212001515150015441400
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
theorem rc_4 : dagCheckRootsV4 fullMask g_4 ep_4 0 bds_4 (dagTraceF fullMask rootStock 8 f_4) (cur_4 0) rootStock 8 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_4 ep_4 bds_4 0 (dagTraceF fullMask rootStock 8 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin fullMask rootStock g_4 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def wg : List Gate := [⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [14, 11]⟩]
theorem wfits : Monotone2 ⟨wg, 15⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 15⟩ (List.ofFn x) = Nat.testBit (3941263872 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941263872 * 2 ^ 32 + 3934840832)) (10 - 1) := by
  rw [show canon fullMask (3941263872 * 2 ^ 32 + 3934840832) = g_4 by decide]
  exact lb_4

end PEqualNP.Outside.L_meta_123159

theorem PEqualNP.Outside.L_meta_123159 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941263872 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941263872 * 2 ^ 32 + 3934840832) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123159.table2_from_lowerBin (3941263872 * 2 ^ 32 + 3934840832) 10 PEqualNP.Outside.L_meta_123159.root_lb PEqualNP.Outside.L_meta_123159.wg 15 rfl PEqualNP.Outside.L_meta_123159.wfits PEqualNP.Outside.L_meta_123159.weval
