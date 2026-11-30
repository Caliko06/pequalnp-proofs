import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87731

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

def m_0 : Nat := 0x22222222
def s_0 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_0 : Nat := 0x20222
def ep_0 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22222222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaa00aa
def s_1 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_1 : Nat := 0x2002a
def ep_1 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa00aa g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f000000000
def s_2 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_2 : Nat := 0x10007000000000
def ep_2 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_2 : ep_2 = edgePack 0xf000f000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xf0f000000000
def s_4 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_4 : Nat := 0x107000000000
def ep_4 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_4 : ep_4 = edgePack 0xf0f000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff000000000000
def s_5 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_5 : Nat := 0x17000000000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_5 : ep_5 = edgePack 0xff000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x2222222222222222
def s_6 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_6 : Nat := 0x2002200020222
def ep_6 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x2222222222222222 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xaa00aa00aa00aa
def s_7 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_7 : Nat := 0x200220002002a
def ep_7 : Nat := 0x800000020000000280000000000000000000200000002000800020022000200200000000000000000
theorem epk_7 : ep_7 = edgePack 0xaa00aa00aa00aa g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xcc00cc00cc00cc
def s_8 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_8 : Nat := 0x400440044004c
def ep_8 : Nat := 0x40000800000040000000080000000000000000000400000000000800000000000000000004004400440040
theorem epk_8 : ep_8 = edgePack 0xcc00cc00cc00cc g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cc_8_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_8_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_8_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_8 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_8_2 (Nat.sub p 64)) (cc_8_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_8_0 p) (Nat.blt p 32)
def f_8 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 64 bds_8 (dagTraceF m_8 s_8 5 f_8) (cur_8 0) s_8 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_0 : treeBlockF 0 32 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_1 : treeBlockF 32 64 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
theorem nj_8_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_8_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_8_1 h1 h2)
theorem nc_8 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := nj_8_1
theorem lb_8 : LowerBin m_8 s_8 g_8 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf000f000f000f0
def s_9 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_9 : Nat := 0x10007000500070
def ep_9 : Nat := 0x40000000000060000000200000000000000000000000000000000000100020000000200010004000500040
theorem epk_9 : ep_9 = edgePack 0xf000f000f000f0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xff000000ff0000
def s_10 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_10 : Nat := 0x17000000570000
def ep_10 : Nat := 0x40000000000000000000000000000000000000000600000002000000120000000200000014000000540000
theorem epk_10 : ep_10 = edgePack 0xff000000ff0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaaaaaa
def s_11 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_11 : Nat := 0x20a2a
def ep_11 : Nat := 0xa2800000000000200200000000000020a0800000000000200200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaaaaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x33333333
def s_12 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_12 : Nat := 0x11131333
def ep_12 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_12 : ep_12 = edgePack 0x33333333 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f0
def s_13 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_13 : Nat := 0x10501070
def ep_13 : Nat := 0x200000000000400060000000000000000000000000100010200000000010501040
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f000000000
def s_14 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_14 : Nat := 0x1010107000000000
def ep_14 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f000000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff
def s_15 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_15 : Nat := 0x57007f
def ep_15 : Nat := 0x280000000000000000000000000002000800000000000200200000000000540040
theorem epk_15 : ep_15 = edgePack 0xff00ff g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff00000000
def s_16 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_16 : Nat := 0x17007700000000
def ep_16 : Nat := 0x60000000000000000000000000000600000000000000120022000000000014004400000000
theorem epk_16 : ep_16 = edgePack 0xff00ff00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff
def s_17 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_17 : Nat := 0x1f7f
def ep_17 : Nat := 0x600000000000000e0800000000000010200000000000001040
theorem epk_17 : ep_17 = edgePack 0xffff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff0000
def s_18 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_18 : Nat := 0x15570000
def ep_18 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_18 : ep_18 = edgePack 0xffff0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0xffff00000000
def s_19 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_19 : Nat := 0x157700000000
def ep_19 : Nat := 0x6200000000000004000000000000001022000000000000154400000000
theorem epk_19 : ep_19 = edgePack 0xffff00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff000000000000
def s_20 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_20 : Nat := 0x1517000000000000
def ep_20 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_20 : ep_20 = edgePack 0xffff000000000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xaaaaaaaaaaaaaaaa
def s_21 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_21 : Nat := 0x2002200020a2a
def ep_21 : Nat := 0xa080000002000000a2800020022000200200002000000020a0800020022000200200000000000000000
theorem epk_21 : ep_21 = edgePack 0xaaaaaaaaaaaaaaaa g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_11
theorem sub_21 : ∀ b ∈ bds_21, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 5 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x3333333333333333
def s_22 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_22 : Nat := 0x1113113311131333
def ep_22 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_22 : ep_22 = edgePack 0x3333333333333333 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_12
  · exact lb_0
theorem sub_22 : ∀ b ∈ bds_22, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccccccccccc
def s_23 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_23 : Nat := 0x404044404440c4c
def ep_23 : Nat := 0x400808000000400000080800000040004000400404040004000c0800000000000000000404044404440040
theorem epk_23 : ep_23 = edgePack 0xcccccccccccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 6 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f0
def s_24 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_24 : Nat := 0x1010107010501070
def ep_24 : Nat := 0x40000000000060000000200000006000400060000000000000000010101020100010201010104010501040
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f0 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_3, s_3, 4, g_3), (m_14, s_14, 5, g_14)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_13
  · exact lb_3
  · exact lb_14
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_24 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 9 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 9 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff
def s_25 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_25 : Nat := 0x1700770057007f
def ep_25 : Nat := 0x40000800000060000000280000000000000000000600000002000800120022000200200014004400540040
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8), (m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_7
  · exact lb_9
  · exact lb_16
  · exact lb_10
  · exact lb_15
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504404403e33a23811ce02d001 0xa15d4959415549513125685e585d585c3859585578523851385058254c5e825d42554949492a2126685e585d585c38595855885238513850481d5815535c585c3850495038503850635a435632564a3e495a21564929583d3839583538313829381938119247494b7147492b1127384b5847382b5827481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_25 : Nat → Nat × Nat := unpackForestF 0x295d191e25d151cb5a5d70b562958956149c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 11 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 11 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000ffff
def s_26 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_26 : Nat := 0x157700001f7f
def ep_26 : Nat := 0xa08000000000000000000000062000000600000040000000e0800001022000010200000154400001040
theorem epk_26 : ep_26 = edgePack 0xffff0000ffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3), (m_19, s_19, 5, g_19)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_3
  · exact lb_19
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1e0f0783c1c2e07038193c86432190b95c2e170a1d02813190c824111883503801 0xc95cc150b234a938a134835c7b50694c614459343130214421343244295c19541134db4fd34bbb479b43914f894b71475143493f413b39370933001f 9 511 4 15 10 1023 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0xe9e1d2f0ae61500e8f48d289c51340e86153c2a5bf5c7ea0151d6a62d445a68150c29f853b0a6e29104ae113412a824d0299801f 5 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 28 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 28 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 28 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 28 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff0000
def s_27 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_27 : Nat := 0x1517000015570000
def ep_27 : Nat := 0x40000000000000000000000002000000420000040600000402000010120000100200001514000015540000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_10, s_10, 5, g_10), (m_20, s_20, 5, g_20)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_10
  · exact lb_20
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 6 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffffffff
def s_28 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_28 : Nat := 0x15571f7f
def ep_28 : Nat := 0xa2800000000004200600000000004020e0800000000100210200000000015541040
theorem epk_28 : ep_28 = edgePack 0xffffffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_12
  · exact lb_13
  · exact lb_15
  · exact lb_11
  · exact lb_0
  · exact lb_17
  · exact lb_1
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x87030e021c0430285830a0614042418306f73d9d4b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x19130070d400695001a4e0181440604d0192440125701715408c9782025207c9281e2460228e808a360125781d15a06c558049520685381614201a4b80692d01a1585545f15116c5045712d14c06b5f012d7806b5b118d6806b5701ad5806b53012d4806b4f01ad3806b4b01ad1c06b430f4d0808a5f02295c08a4f02291c3b15f0e856c361570c454c2e14f0b052c2914709050c0693f00e4f40693b01a4e40693700e4d4069330544c40892b02249c0685602c5700814c0165200594401a5000a24c00e9b0122600445b0069600245300625c01a4b00681400ed500525c01a0500393401b17806c5d020d640d35102297408a5500e5740794901e5040892a01e4980385601a1180684401a0b803816012d100a15001a0500b45a02515804b5e020d6807356012d4806b4e01ad3408a4902290408a3d0228d4061490145040892a0224980685601a0b807c5f04d16c1045701f14c07b5f022d6c08b5701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f03c92c03a4703890c03a3f0228ec08a3a00e8dc08a360228cc0695f0125780695b01a56806957030558069530125480694f0105380694b01a51c0694301a5080693f01a4ec0693a01a4dc0893601a4cc0685601a0f80382600e05807c5e01f14808b4d022d1403a4d00e91408a3a00e8d80495e01e568079560125480394e00e5340893a0224d80685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4e00e92c03a4700e90c0224200e8fc03a3b0228e803a3700e8d803a3300e57c0395b00e55c0395300e53c0394b00e51c0394300e4fc0393b0224e80393700e4d80393301a1580382e00e07a4f34f938d2e3b3478c4d0e2f24f8a492e2024786890dfd23f7e48edf62377c08cded14f79852dc61476f050db413f6bc4edad13756c4cd5712f4484ad041273a848ce904f35c128cb0472901189303f2440dc5702f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa017f17e07076846806806805c65c058258054240a3e13e03453402c42c02a11e61a21a01811800a7081080080023001 0x694c8a8bd0914845a688b45094bd04969f92b04a520d49c1a93580a6aa1450725af84a41c92961210d0ac0ed71e1ac06b54076a00e4f11898068540f2981a52034a21d140728d8e118035b603b68076c8dcd801c9e2213007258844801d26202406a2b8d055198a6049480d28812501909a068140d488c0d401da62f3480d6880ed001d261f2405a2981a510c89006b5c566a0a8d0140a00393c3c2609c4f0c89827144504a89853034a4069442c280944d0340a0684444488848d0349206924 12 4095 5 31 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x98098098098098098082b5b45a05244a44a04a04a04244204014003e12c92c02822802610ec0c10c00c0063060060003 0x6125a5f2565e24e5d2420495e5c15a5b156049525a14e59142068568f45f8e45b8a4578545304a5e822567b24e7915f7815b741576f1536d14f6a14b68147621435812903925068560684e0681e5635806b54453400685406b4c05b4805b444134006b6c533605216c5116044240432404235004b4c4f34806b4404b404e2444d1484c144068444a138039344814c08b5d08b5506a5606a554924e412420392d47129039251d1210685606854068444434406a444314406b500395c40150 12 4095 5 31 11 2047 20 1048575
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03c0f02fdbc2c39d67094a5079de0781e078186601354c13040cf130cb12c0a1280910601004001 0x8145a7f45604b5e7e35a7d35604b526c149671410393d7c13903935591310685603a5c7a254068546123803a345c138079340681c60128039247746c764607526c03a645f128039240686c7315c721547114404938701340681403a4c6e2445e12803924068446c35c6b13406814661406925c651400685c03a446624c0683c6735c652545d23803a346414459138631340681c60350 10 1023 4 15 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x881e1048011fc17f01f817e01f417d01f406b48fec333081320007821a106801a006411414500140050014003860d04301012c0400100001 0xa04609f36c03b6803b6406b60991380393406b4c9814803944068349724803a440394c06814049249a3500681408b4d08b459b25a992569824e9724208a3e08a320495e9615a95156049520893a089360692e0692d068560683e05c5b05c5305b5f04b5e06b5b06b5a06b57a235605b5304b5205a5f08a5b08a5705a5308a4f08a4d08a4508a4306a3f06a3d06a3b06a3708a3506a330595fa115b9e157059539d14f9c1430693f0393d0693b94139069370393506933069310892f0892b0892708923068560682e08b4d05a5e05a5208a3a08a360495e0595a05956049520893a089360585605c5a04c5205a5f05a5b05a5705a5308a4d08a3d0595f0595b05957059530394d921410892f0892b08927089230585690254068548125c7e24c05a440684c8024c8d26c7f24c8c16c8b1600686c8934404a4c8824487148861440684404a34049347e359843510395d5c15903955831510685606846068440683e0681e80150 14 16383 6 63 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa562844a1026c6990a5c29606580940a44390064008f063c07e45f807e01f80791562158015c157015c05508f5817985c0083c0860008000 0x6a5908a5107a4d08a450395d0695a06956039550794a079460793eb91320792e089220385e0385d0384e04842bf03eb60320882a088260681e0681d0393406854b40440383405a340593407924bc05cae054ad02403934b204406854b104404b400484cb7024059340485c0383c038240382404a4e07a4205a3eb4232b314dae145b212d059250484e058420783eb10320382d0382505824aa01a0781606a58af25004a4cae244ad14405b5ebd35204b4e04b4205a4dbb245ba23d05a350795eb91520494e049420393d0393505934a912a07926b805e0685a06856b60520484e0584d0484c0584a05846b5045b0044048420383e0383da602aac026aa0440484ca704408a5e08a5207a4d08a450695a069560794a079460793ea91320392d039250885e0685a06856088520484e0784a0784604842a803ea6032038260382505a4f06a4b05a47c924304a3f05a3b05a3704a330894f0694b06947089430493fc813d0893bc7137c213504933c012f0592b05927089230784f0684b06847be0430483f0783b07837048330782f0582b05827ab0230781fa501b078170881306c5e05c5d05b4905b4108a5d08a5508a3d05a350395d9615903955a315105846068440682e9b24803a440694c9614807944069409a14803944 14 16383 6 63 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa815502aa0518fa301401a35340598080ef49de037526d06d905b00b6006b04d50592624f649807e54bd010db21023f0c7c08ec30b4a160000b0000 0x7a5a07a5607a4ede24203a3d03a350495e0795a0795604952dd14edc14203936039350785603a350495e07956da14e0792e0785605a4f05a4b05a4705a4304a3f04a3b04a3704a330694f0694b06947069430493f0493d0493b0493708935049330592f0592b05927059230684f0684b06847068430483f0483b04837048330582f0582b05827058230781f0781b078170781304b4f05b4b05b4704b4304a4fe824be724704a43e523f05a3b05a37e32330494f0794b07947049430793f0593b05937df1330792fdb12b07927d9123d804605c5a05c5605b4e06b4d05a4908a4108a3d08a3505949d21410393dd613903935ce1310585605836048340682e07a5a07a5607a4ed124207a3e08a320395ed414ece1420893a089360692e0692d068560683e03826068160481403a4403944068140681404844cf1340481405934d246003a6cd126005a44d016c0696806964ce1600495ccd1540681c0681405b5f06b5b06b5905b5706b53d535104b4f05b4b05b4704b4306a5f08a5d06a5b06a5706a5506a5304a4f08a4d08a4b08a4708a4504a4308a3f05a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0593b05937cc1330792f0892b07927089230485e0484e0683e058360682e068260681e0681606b5a05b5605b4a05b4604a4205a3e06a3d06959089510594d0894505939089310892d0892505839bd0310382dca02903825b602104b4f08b4e04b4d05a4f05a4b05a4705a4304a3f04a3b04a3704a330894f069470493704936089350592f059270784f0684b06847078430483f0483b04837048330582f0582b05827058230781b0781706c5505a5905a5104a3d05a3905a3504a310495e0495d0894e089420493e0493d0493c049320592a059260385d0785903855078510483d0783907835048310781d078150592405b5405934049240782407954079240482406b4708b4305a4fc624b05a47c524305a3f06a3b05a3708a330494f0494e0494d0893f0893e06937089320892f0592a05927059260784fc404b07847c30430783f0683b06837088330782f0582b05827bb0230781d0881b078170781506b5a05b5605b4a05b4608a5e06a5a06a5608a5204a4e05a4a05a4604a420895e089520594d0894505839ba0310382dc102903825a6021 15 32767 6 63 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd03244c903105c10f040af4abc0af02b81ae02b80ae02b80ae027909e027809e0231272690713920a50290070d1c0058615045401404014 0x3b447f1223c8571e024803b547e1223c4571dc278ec12c0251a00e4d00d068f43597d1a881ed35f268a0395d03cac80e5540f2a20794903ca080e4940d0ba0685503c2681e1280f08c08845044223d8541ee8b4f5456025af3d0d69e66ac04b52790a4bc4505e0272ec1316d02d0221581109a088450341e81a0d40f4b403a5601d273b89080746a0495e03cad01e558092a4ed14e760a100e4d40f0b4078560441680e0940d03a0681503e2fc0d16dfe8ae07c5301d2f81e96c074ae07a5301d27bf492c0748efb24301d1a812579f02acef14e7589701e17db20b4088570442b02213c1108e0882f01c1381a054096be04b5b025ab812d4c0969e04b4b02da4812d1c0968604b410252f812974094b604a570452a81294c0949e04a4d0252581291c1148a04a4302d1f8168ec0b46e05a33024af81256c092ae04953024a780e5340929607949024a380e514092860494102c9f8164ec0b26e0593303c9781e4ac0f24e079230242b012119b008804b5e02da30129580b49c0793503c9480e494090ac05b5902da8812978094ba04a4e025210168e80b46c0395d03cac80e5540f2a20792d03c928121181108805c5a02e2b012d780b6b405b56025a9016525c42820393d7309c80e4d5b8262058560252f0169580b49ce412901c9281615807488e103c0262f013149c469a05b450252f0129480749a03a4502d223788e80f46c0495e02cad016558092a40394e01ca6b704e9c026c05856 14 16383 6 63 11 2047 21 2097151
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207c41f103b44ed03b01eb07ac0e90ba40e80768ea3de4529006400891e20188022008022000800200068612200cf024309001830600006 0x47c5322e2991825c8f12a47451238278a70448b89a45c5322a25915134024af46856a322ac04952768a74605361a26d16135780974504b5b80b4a60560340e81a0540f8bf5645ba922b81f14c0f6bf51357a81a7d3cd1c074be07a5ba712d00e95e904ac07a5301d27d1893a8a49603a47a2121cf49080747a03a3701d1a81e57c092bd3b15b9c0ad4d855e642ac07953024a94c053e4c29d2214b900a3c6c50e262840393701c9b00e4d40f0bedb05a0442ba941581109e088470441b8220bc1105a038270441282207c0d03a088170340a81f1780f8a51034d861a28129780f4b407a560252900e9380749aec23a8691b00e5340728a0785a03c2b01a0b40d04a03944881a800ed31d868109150878a400e510110780683c01dae434d42186800395c858a8420500110b80883c03e2f01f148076bc04b5201da680ed140f4b407a5684926c209140747cee23d03cad01e5580729c0394d01c9f41c4f40f0b40785601c1f00e0c80d03a0681503da781ed2c0f68e07b430352781a92c0d49406a4703d2301a90c0d47e06a3b0351b81a8cc0f29e079470449f8224dc0d25e0692701c2780e12c0708e0384301c1f80e0ec0706e0383301c1380e08c070360381703e2f81f16c0f8ae07c5301daf80ed78076b607b5a01dab80ed58076a604b5201da780ed380769603b4701da1c44d080f4be07a5a03d2b81e95a1c49f0a24701d1f80e8f9d647a0395f01cad81e568072ae0395601ca980e53c0729c0394b01ca380e50e0c2840392b01c9480e4840f0be0785a03c2b81e1581109e0884701c1f80e0f80d07b0503c01c1b80e0d4070640882701c0f8220740702e038157b8ae3d05300b28902234024ae3d8530074d901260800b6012571f22a8f514c 14 16383 6 63 11 2047 21 2097151
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0a34a209669609607ae7816c66c06a16a04724603e43c13c03a13a03a03a03a03a0381152121120120085080004000 0x7c5e03e2950cd368468a04a5e025294c49364248a03a3601d1ad0456a802ac0394e01ca6cfc4f67c26ade05a5482b01a0740d02a07a6c9a93200e9100f2893c13c0249600e8f40746a079569a8aace853a342840793603c9a81e4ba7225a0785a03c2b01a0740d02a03a3401d324dc960092d93515803ca800e4d0072693545e03e2ecb0d66686a203a5d01d2a81e9366648a0395d01caa81e5240f2820392d01c9281a1740d0aa0784a03c234c494007499251588c0a8012d125c2a11713497a2d4b5158096bd2c35a959ab012d49d869d1834d95126ca49140747a03a35940a4c9c505ba0b4a80560341e81a0d63e2892525c920a248c4f1d82580881401d2e484901da2b91e140 12 4095 5 31 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc13f00fa0b03aac526148d2dc1d68219c167019c061195ca51192873848dc13700dc02e24b801d447010c40204021808002000800008000 0xaf9aa0145712e27806824ae9aa01a0700f8bc05c5b02e2981f1480b6bfa835bd19ab816d4f4469f9f34dce9a2e6cd0c074be05a5e03d2d80e95c0b4a605a5201d2780e9340748b9724401d1fd108ee7a47403a378311b3ec8cc0b2be0495ecb0ade4c56b242af8d15602ca98125480729e0394e01ca6e204ff062771313abe09bdc04dac22660585f6f82d33015d560ac9c04f3101f8900dc1c05e03827af00f81a076b802e0681503e2f01f1680f8ac07c52025af01ed680f6ac04b5201ca680e5240728a0394101c9e80e4d40f0b407856044268221140d07a0683503da781ed2c0f68e07b4301ca780e52c0728e0394301c9f80e4ec0726e0393303c2781e1280f08e078460441f8220dc0703e0381702d2300e53c072960394701ca181613c0b0940584702c2300e07c0702e07c5f03e2d81f15c0f8a607b560252f01e95ab449d5924cac12200e57c072b60395701ca980e53c072960394701ca180e4e40724a0785f03c2d01e15c0f0ac0884f0442381a0940703e0381703d2e00e932824812f15c960a60165200b2891a1409712600e9b2aa4c007a4caa0b654c5825a29803a6c9e13000e5b00f2d003964024b0012572662a8039340442a50c9423849003a44950ae00e531d828003a5c91928508900072b8ec150948a6022170094bc07a5d9b92a8129480746c03a3501cab00e5540f29d4114203c9e81e4d40925a0492503c2d01e1580d03a0681502c9a5308ea9646c0494e024a10164d80724c0392503c2501e118078bc07c5d01daf00ed64076a54d351a51a800e57a922ba0494e024a100e4980724a0685d01c2a81e1280f08c0392403e2d01f158076b407b56771a700ed34092bc0495201c9b51c4d40724c0392503c2d01e1580707a068359412e490511dc278ec12c01dae00ed50076892725c8e8a23b0480076a0aa044 14 16383 6 63 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c17c87a17437407407406c46a16a06a06a06623973802e52a22a02242012001e11a21a0181180161122028020001 0x5f8510078b98235cbf92a00e9127c47116138b58985f41300d05803b500342e2b8112f06a004a50bb8a82b41122a271720540341e012d7af66b57a356025a900ed38076857925abb12b5d493ae84851623e7611ec744a5f8242e005a5602b5cc0f80d07a0683c0341adc40c8c805a25025b691a016572d42a96f14cb280a5a4512c80296d244b40aa5b04f2c602969124b489a5a8912d026964124b209a594912c62696e354b59220165b2ce2c8f115cb309e3b04b2c40296014c 12 4095 5 31 11 2047 21 2097151
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xab026d09a065068a2a2808419ad9641d8c162052d741290013f04f033a08565150054015004c20c1c3000b04281090410504001000400004 0x131480b6b405b56ce1a68169780b4a403a4da111d4208d80b2b405956cf0a68161680b0ac0681d0340a80e913386b96623801d1a5d0511d827003934025a7012d080b29405946c089ee284d71625b8012502c250161180969c04b42c091ee648d40b09405846025a101693c0b49605a4702d21e688f40b29e0594b02ca501651c0b28c05943cc09ee244bf0c2577f127b709181613c0b0940584702c231940bc5004f5f01fae80b816d500b4d99126401d2e01e5700b2780492c01d2201a0f0098bc04c52ca9a6816d14094bc04a5201d2680e9140b4894123a03d1b01655b222aa0594e03ca6c684eb2826c0592e02c968161680b0ac0681d0340a80f1800f8a003a6c02d28016910092d99115802ca800e5316a0a805a445982a0168d00b2680792401c9a2c8113228bc05c5d025af00ed640f6a403b5101da8012d380b69204b4202da0e40976f44aa05a4dc7922e388f40b46a0495e01cae80e5540b2a40494e03ca48125080b2820393d01c9a8164d280254079260342e81a1540b09a0584a02c23334115600898b34cc5126631170076b9892549f92400e8d30a2910d134c38a65b04d22a26986354c29264589124e2b98413cc09a6600932da2417e03c 14 16383 6 63 11 2047 21 2097151
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf26ac26884888008506850082858280828077965c375c00560c4e104512361e2d911e9e1e011e001e001d81190917041602158114820d8e0b050a810a800015 0x25a7812d2c0968e04b4301d2781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0593e02c9d80e4dc0b2660593201c9781e4ac0724e07923024278121280908e0484602c1f8160df8205fbf02703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252381290c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0593b01c9b8164cc0725e0792b01c9381e48c0709e04847024218160fc0b0760583702c1981a0bc0d056068270341181a07c0702e068130262f81316c098ae04c53025af812d6c096ae04b5302da7816d2c0b68e05b4301d2f80e974094b604a5a01d2b812958074aa03a4f02d2701692c0748e05a4302d2100e8fc0f47603a3703d1980e57c072bc0395d024a78165380929bc514c024a581251c0928bc4144024a18125080927e0493de189e0124ec0927404937e109b0124d77c268049330249781e4b80925a0485f0242d01215c090ac0584f02c239bc0fc6206e0782f01c1381207c0903a0481a0240b8120580d02bbd014ce22e3b0d2007681b7244dd89c00e4d36c68803a4c769226e44a00724804c5e03e2d01f158098a407b5a03dab3b0d25da68207a5a03d2b00e9380749bb723edb11900e4e4072620392d01c9281e1680f0ac0684d0342281716c0f8b407c5602e2980ed7c096bc03b5b01dad00ed5c0f6ac03b5301da900ed3f6069c03b4d02d2f81e96c0f4ae05a53dd127ee090c0747e03a3d01d1d80e8df6a46a03a3301caf80e578072b60395701ca9816548072920394301ca080e4bc072574612a01c9380e498072460585f03c2d01e15c0f0ac9d04f01c1f80e0f40706e06835368178b809c0703e038170262f0131480b4b405a5601d2680e9140b2adb3146ce0970161680b0ac06815025af016d680b6ac04b5202d2d0169580b2b4059567609cbc04c648252fe12102c2d0161580d07a0683502e29670d34074bc05a5201d26bb88e80746c0495e02cad016558092a40394d7609d4344d80b0b4058560340e81a0540b8a405b5f02dad816d5c0b6a7b234d01d2f81696c0b4b403a5702d2b01694c0749a03a3fa291d80e8ddfa4660495e02cab6c44db6025c0585f02c2d01615c0b0ac6a03f1601b83c0bc0704e0681502e2d012d780b6b405b56025a9016568072ac03941cd0a000e4f40726a0392d01c928161680b0ac0683d0341a817168098a405b5a02d2f81696c0b4ae05a53d712680e57c072b60595a01cab80e558072a60394d01c98e5c4c00725e0392b01c9380e48c0b0be0585a02c2b8161580d09a6802f1481380e07c0702e03a4403416017153586b805a5403d226ac8e00746979144d509c6a44d00968803a4401ca25e04d009469771345e0220124d00d029a746002da200e9b34c4c005a4403d1a6945b2342d17a164d20b00125731e2a9761345d82a610920074880394c760a05d44d00748804c5e026290169780b4a403a4dd09256809180748a03a44a191d4248db2a2b58e15601ca680e5171827b821357102d2e81580d03a06815 16 65535 7 127 11 2047 21 2097151
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x850285008481848084018106800280006c286c006410630263006281628062015e085e005b855b805b805b805b015787364325221a161014011e010001000002 0xee92276c093ba469db234ef1a2012973b84a9c912801c927680913427003934025a781ed2c0f68e04b430252781e92c0f48e04a43f111ff848efbe46fd923301ca780e538072960394701ca18125080727e0393b02c9d00e4dc0726c0393301c9780e4ae942540392701c9300e48c0909e0784a03c2381e11bb007fd70373b0178e009c0703e0381703e2d01f15baa693d134103d2d01e9580748c03a4501ca680e5140725a0392503c2d01e1580d09a06845e80a400e51007269d0350e9a30748db0076d003b64e89b00165239e27003934e69a201297007489c912801c92724d43988c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daf80ed7bca6b803b5b01dac80ed5c076a603b52f19a8f58d400969e05b4b02da3812d0c074bfd425d01d2d80e95c074aa03a530252781e92c0f48e04a43e711f8168ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393b02c9d00e4dc0726c0393301c9780e4ae902540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1193c07e058373a0178d809c0703e03817025a7812d2c0968e03b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0728e0494301c9f8164ec0726e0593301c9781e4ac0724e07923024278121280908e0484602c1f8160dce605e3502703c0f80e05c0949e04a4b0252381290c0729e0494b024a500e51c0928c0494301c9781e4ac0724e07923024278121280908e04846390178d009c0f03e03817025a7812d2c0968e04b4301ca781252c0728e0494301c9f8164ec0726e05933024278121280908e0484602c1f8160dc0f03e0381701daf00ed480b69c05b420252f012968094ac04a5202d270169280b48c05a420251f0128f4092b40495602ca70165080f2720793101c9681e4a40724a079210242d0121580d07a06835388168c809407279c0130 16 65535 7 127 11 2047 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf885e1aeda8ed58ad00bc712c00eb614a89ba7829f11978f97808f9085157a1667264740468146804288428042804084213f1714158304a20382020302000004 0x450921ff2444a85700394c5d44d005c5b86516a1345601714c05b5f012d7a1235b83cd6a0d357828d5805b53012d4805a5f81c95c0595f7a856dce15701654dba14f6c8525a214367c5060613f00e4f60413b8084e60113700e4d5fe13344c4c55012b43849c0585f394168088573001580884f022134088450220fc0683d0220dc0683502209c0881f02205c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05a4600e53c0394b00e51c0394301613c0584a01611c0584600e07c03817016d5804a5e0169580595f01656c0595701654dfc1297ec4a0039257e84900585f016168058570161580682502207c0881701697805a5248c8e90b2360125780595a016558049523b04e90d1360161680585601a07406815016d3c05b4b016d2805b47016d1805b4301653c0594701a4fc0693701613c0584b01611c0584301a0fc0683b01a0dc0683302206c0881701716804c52016d6805a5f01696805a57016959f324d01657c0595b01655c0595300e535f81416744c54f12b42849c0585f016168058570161580684d7dc1300883d02209c0881f02205c0493401a05005b59016d4405b49016d040395d7a0564039557d45440594d7285140685d01a1540584d016128058460221140884401716804b5e016d6805b56012d499c14100e4f4f013900e4d4ec131016168058560221340683d01a0d5e925a720959b924e5989080495e7a0569f2156012548ed14e3b0508e405a0221580882d0220940681d01a05405c5b01714c04a5e7d0959f324e01657de715b71c55c059536e053d9b1437c44a40392501617ce305a02215c0885602213c0682502207c0881701316404c51016d6405b5100e97803a5d01293804a420168e805a3600e574039550125280394600e4f80593200e4b40392501a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0494f01252c0494701250c0693f01a4ec0693701a4cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed2c05b4900ed1c03b4300ed0404a5f01296c04a5701294c03a4f00e93403a4b00e91def24500e90c05a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4f80393b00e4dc039330164c80392f00e4ac0392700e48c0485f012168048570121580384f00e1340384a00e11c0384601a115ee0440160fc058371e40bc3b02700e07c0381701249005a587b092003a446545400794c7ac52007944468501e923800e8d1e813801e4d004c5f01716c05c5701314c04b5f01ed6c07b57012d4dea34f016d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c05a4b01692803a4701691807a4300e8fc07a3b5388e803a3701e8d807a3300e55c0395600e5540794f01e5380594b01651c0794364c5080793f01e4ed3813a01e4dc0793601e4cc0492f0124b80492d01217c0785a01e15c0785628413c058471e00fc3a03701e0bc0382701e07c0681d01e05c0681501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058461dc0bc3902700e07c0381700ed01cd24001a0f004c5e01716805c5601314805b5a016d5803b4e00ed35d324d01692405a45730905d123d7908d40395e0125480394d00e5240594800e5140394400e5040393d00e4d80393500e4d14d12a00e4980585a016158a004d0161140683d01a0d5d013800e4d14c1380164a0039247788c00394452c4a1e004c 16 65535 7 127 11 2047 22 4194303
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05de529eb21771fb0c1840bc35e02f0159096b462a30118070e3801a10d0068026713009804061a30c845482a00580090040001 0x4a4601253c0494b01251c0494301213c0484a01211c0484601e07c07817012d3c04b4b012d1c04b4301253c0494b01251c049430164fc0593b0164dc0593301213c0484a01211c048460160fc0583701e07c07817012d3c04b4b012d1c04b430129180394f00e52c0394700e50c0393f00e4ec0393700e4cc0484f012128048470121180583f0160dc0381f00e05c04b4f012d2c04b47012d0c0494f01251c049430164fc0593b0164dc0593301213c0484b01211c048430160fc0583b0160dc0583301a07c0681b01a05c0681301317c04c5b01315c04c53012d5804a5e01693a1f24c8789100495f01256c0495701254c0594f01652c0594701650c079298744a0039258704900485f012168048570121580584f01611c0682586c0900781f01e05c04c5e0171760e45501314804b4d012d1405a3a0168d80394d00e514059396544c40585a0161580683d0160d403a4c00e91007944012d3804b4200e4f4079358584b615125016128058460171761835d012d3804b4285c5461415000e4f40393501a1740584a01611805c6c8311920935c012d3005a34016d5a0c355016d3a1134d0168d805a3500e4f61013900e4d51a1310161680585601a0f40683583916004b6c830d6005b5083117805c5d016d2405b410169360824500e575eb15900e5560b15101a174068550161280584682518005b68012d8004b5c820d5008854440d70ec34c6dc8d20514800e510088348004d1a12508149311424000e511ec25a73c959bb24e6109091c23a43c8d80495e7ac56a03156012548ec12e4504b4e605a3041580681d01a054f034c6805400393c7fc4c20013c 13 8191 5 31 11 2047 22 4194303
def cc_28_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x910191008b5783de800f791c7900790078c1715e6ada635e5bde4c7e44de373732d132c02ed02ec02a52235c220520c520c01bd41a4618c618c0131705380014 0xa14c012d0804a4f01692c05a4701290e1423d01253c0594b01651c0494301e4f64812f91c4ae451278fc48c0484f016128058470161188b02f14409e3e01f8f405c05c5d012d0a4c25d01293c05a4b01691c04a4384c8f40395d92c572491518f05400494f01652c0594701250c0793d01e4bd5212b01e49cff12301a1740484f016128058470161188a02f14009c1001f01e05c04b4b012d0c0494f01252c0494701250c0593f0164cc0484f012128048470121180583f01e07c0781701316804c56016d3805b4201297804a5a01295804a5201693805a420128f804a3d0165240794100e4f40793900e4d40793101e4b40792901e494079210121680485601a0f4068352240b44e0258dcd0004b4b012d2804b46012d0c04a4b01291c04a430168fc05a3301253c0494b01251c049430164fc059390164cc0793101e4bc0792b01e49c0792301213c0484a01211c048460160fe3802f8d809c0781f01e05c04b4b012d0c04a4f01292c04a4701290c05a3f0168cc0494f01252c049470164fc0593301e4bc0792b01e49c0792301213c0484a01211c048460160fc8702f13409c0781f01e05c04b4b012d2804b46012d0c03a4b00e91c03a4300e8fc03a3900e8cc03a3101253c0494b01251c049430164fc0593300e4bc0392b00e49c0392301213c0484a01211c048460160fc0382f00e09c8601f13005c04b4b012d0c04a4701290c05a3f0168cc0494f01252c0494701250c0593f0164cc0692f01a4ac0692701a48c0484f01212c0484701210c0583f0160cc0682f01a0ac0682701a08c0781f01e06c0781701e04c04c5b01316804c56012d3c05b4e012d3404a5f01296c04a5701294c05a4f01690c04a3f0128f404a3b0128ea3a2380128dc04a368e48d6352340128cc0495f01256c0495701254c0594f0165240594301e5040493f00e4f40493b0124e8079398d04e0049370124d8039358cc4d0049330124c40792f01e4ac0792701e48c0485f012168048570121580584f0120fc0483d0120e8048370120d8068358c80d08502f12c09c0781f01e05c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0494f01251c0693f01a4dc0592f01649c0484f01212c0484701210c0683f01a0ec0683701a0cc0582f0160ac0582701608c0781b01e05c04b5f012d6c04b57012d4c04b4f012d2c05b49012d1c04b43012d0404a5a01295c04a5601291c04a468b891405a3f0168dc0495f01256c0495701254c0494f00e5340494b01e5240494700e514049430125040593f0164ec059370164cc0792b01e49c0485f0121740485a01215c04856022154c805401213c0484d01212804847012118068458c01100583f0160dc0882701e07c07817016d6405b5101297804a4e0168d80395d01e5640395501e5440792501a174068550121340484a0121180884502211005c5a01715805b5a016d58059496b05040393d8b44e4039356a84c40585a0161580884d0161140683d01a0d407a5a01e95807a4e6ac90803a3500e5780795a01e558039528ac539aa14200e4d40785a01e1580882d01e0940681d01a05404c5f01716c05c5701314c04b5e016d1a2e2568b09380495f01e56c0795701254c0794f01652c059476a050c079358a84a40392501217ce805a02215c0885602213c0584701a0940881f01e05c05c6c845182083540168d0c60548451a005c6401691004a3431415005c5a01715805b4e844d360924d01691404a3d0168d804a350128d00594969c5040393d8984e4039356904c40585a0161580683d01a0d407a6c4e4980039644cc550079343101513926801e99007a3400e5b00493430c15007a5a01e95807a4e69890803a3d4f08e807a3600e8d40395e00e54a2214e6905080393d0124e80493601e4d40493401e4b93912d01e1680785601a07406815016d7e2835b83cd6405b5789cd4e25351012d3c05b4b016d1c04b4301297c04a5e01297404a4f01293804a4281c8fc05a3a0168dc05a3601e57c0395d89056d3815901e55c0395588c54e2115101253c0794b01e51c0494301e4fc0593b0164dda313301e4b55112b01e49c0792502217c0685d02215c0685501213c0884d39c1280884731c118088453081100883f0160dc0882702207c07817012d3c04b4b012d1c04b4301253c0494b01251c049430164fc0593b0164dc0593301213c0484a01211c048460160fc0583701e07c07817 16 65535 6 63 11 2047 22 4194303
def cc_28_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x2cd09c5e01c4bd52c03f30ad429084190e083410d0024407081c006041800504005 0x4c5e01314804b5a01297804a5200e5340794900e5140794101e4c40792d01e4940485a0121580684d01a11404b4f012d1c04b4301253c0494b01251c0494301a4fc0693b01a4dc0693301213c0484b01211c0484301a0fc0683b01a0dc0683301e07c0781b01e05c0781301317804b5a01297c04a5b01295c04a539449140495f01256c0495701254c0794900e5140793101e4bc0792b01e49c0792301217c0485a01215c0485601a1165004423c0bc5502701e07c0781701317804c5301314804b4f012d3804b4d01297c05a5b01695c04a5301693e1924d01691405a430168fe0f23d0168ec05a370168d405a3301257c0595b01655c0495301653c0794d016514059430164fc0393d0164ec059390164dc039350164cd9313101e4bd5612b01e49d0312301217c0585a01615c0585601613c0583f01a0f4058370160d48e02f15009c1301f01e05c05c5d01715405a4a0169180395d9345640395554c5440685d01a1540584a01611803b4f00ed2c03b4700ed0c0394f00e52c0394700e50c0493f0164ec059370124cc0384f00e11c0483f0160e8058370160d88c01f14805d0212001a0f004c5285cd3404a5e01696805a5601294803a4d01e93007a3e5548e807a364048c80395e0165680595600e5480394d54c4ea4a136016168058560480b40782501a07406815858d3007a4c4b853003b4c854932441209180f2431449040524312490449244234012572421543d853240014 14 16383 6 63 11 2047 22 4194303
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_18 (Nat.sub p 576)) (cc_28_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_28_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x25048b28044005a7802d2e4d2b31e25d8f0ae4944da3c2a31e92f8f495c8c0f23d24f2023490c9248055241249200148f491c7a07e3d02f1e150005a3c648e23246b1b02f8dda046c09e32469191388c89a4640d0016871804400527c5495a2d2731524e8aca74544a40149710b5b885a9c4c4e6216a31095b884a9c4453a212a200a4786d264369121b2510d92486c1200290dfe8b50a35d850a8c2a4b61524b0a1507fa2b3fcd6e1069b081397f9ad41d161fe6af05c5e82ca8bfcd5a088c1043547f92bbfc4fe05498ff13b80cab3fc4e5fe26f0013c7fd223fc4cc0147efd1297e8943f449001476fb9417dc260028ddf52a2f8a567c5273e4559f125200a337b922bdc1100129ef5a487aca43ced3de8470f413879da180252dc76b8f223571da8bae8fdd7476f004c75d1bbb4d11dd468ed25476d1a3b4091d7466eb83f75c1bb8ed41d5692e3a5d73e3039edb1cf6c0e835073c9c38e8fdcd688e446072136390951c96a0e412871d1980251dbd298de9446f49e37a4d9bf05ee01306fc13b7a4d1bd028009436ec9c36a93db9250daa436d91f36c8c9b546a0093f6cca3360d35b026cd812e0049db5c9340126ed4b5c6a51c3524e1a9268ae35b69230348981a42d8d2160571abab8d3da0494d0246571a6b3c5355c68ace35c571a1b308f59946acc13d571222b856d9469aca136570ad2b855d8e8bcc725d63922b1c8f55c2acc4c5c629a6314931894a8ae13f61ca6308d5184498c213c5709dafad7180698c024c5f52a2fc5117d098ae1375c5ad2e2d59714b4bbb505dca82e29597149cb8a425c41f2e415171064ae1365bca62c4d516c488b613c589222d091169268b4134588b22c44f163488b213458c9a2c40515c266b014c57daa2b807d5d6a8ae01700499ab093958498ac24400497a2716d534c0a996c54cb022715d136ae89b4f44da3a26969496a2a5a3a52d1b292d41492ba89a5651c9aa269391349689a434f9a6a7cd153e2b49f1564f89ea7c4d5134849e13c44cada725393925a8995a4dd2c22655d338bc99b514cd22a26559314a08994f49e2d25c541278ac93b5a49dab24e9352748a9394949ca0a26539234b89194448c9e22652d214808994747ca62389511c2888e13c44ca1a28569142ac8a14d45ca62284d5152688a12d44ca10024ad0568487b5043ca420a93d0b6a085b4042ca820a91d0749a83a4541c9ea0a50905078009273ae2da048d1004c08016c3ae2b9fc910eb4967e2443ad219f2d44f968a759563c22d1ec540f08ac7835a3c1ab1e0524f0282781393aca71d8908ec29c761423ac9700248c0109e6c24b361239cc4e4d847e72129361199c0d34e107870136360999b8908dc29c6e142360959b4538d82466c046004251ac4e4cc6a26a14e330a899b180cd4c06696c33c9a19a580cd2a866133004239940a4a54865293d2949b98692cc34866184b30c2194a4d4c10525292f2fc1f14a10cac6a45e05c2b1229588f4ac2a45605e2dc12158148ac08a58a322c4a69624b4b1064560442b52815a910ad2885602629411954110a62645303e29c2214c0c8a50360084628ca8928d58942b64fc6027db612855c9429e4a1432552d134d40954ac4aa4e2552112a568952ac4a1390041f9245040106e482541622f8b116c8b4d84596c22cb00b115c8668843244218a410c510588a641b5120ca88b09587c8b4401501f22b0f8d687c6ac3e139161270f4950582be2c15b1d6360eb180754d82c1571c0ae0e05507028838134160a98dc9105829e35b5c1ac9a0b052c694b82c14718dae0cc930634a83194418c9a0b050c594b4303501652b0b2938594842c95a164ab0b2538592842c129004178acd60158be0ac5b145b00a25b0512c00ac57131a40989104c29026144056298944e04749c2414c11c9482ad683e8bc21b4410ca207d1483e4b4201500f92b07c4a4156841e358054af82a56c378d81bc600ddb002a55c322b8191540c8a60644d0152a617b500bda402a53c2d2980a94b0a9a8054d001528e12a5409ca204a530252680a9430592f042910214680b2520592502c918162b40e350058ab02c538174880c13405caa02c50815262008270122d822980112d8024570112580890c0d6a2021560162d014540058ac02b5a015ab00a524052820214e0040f8049080102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 594 bds_28 (dagTraceF m_28 s_28 8 f_28) (cur_28 0) s_28 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 544 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_17 : treeBlockF 544 576 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_18 : treeBlockF 576 594 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nj_28_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_16 (fun _ h1 h2 => treeBlockF_at nb_28_17 h1 h2)
theorem nj_28_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_17 (fun _ h1 h2 => treeBlockF_at nb_28_18 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 594 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := nj_28_18
theorem lb_28 : LowerBin m_28 s_28 g_28 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffffffff00000000
def s_29 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_29 : Nat := 0x1517157700000000
def ep_29 : Nat := 0x60000000000002006200000000040604000000000010121022000000001514154400000000
theorem epk_29 : ep_29 = edgePack 0xffffffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_16
  · exact lb_19
  · exact lb_20
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x2c58b1621c080ac601 0xc9714a81c50346844e0e1c434f76968d1c5a1801f 7 127 3 7 10 1023 15 32767
def f_29 : Nat → Nat × Nat := unpackForestF 0x74f3a5d972aa074751a24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 9 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 9 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def g_30 : Nat := 0x1517157715571f7f
def ep_30 : Nat := 0x400a080000006000000a2800020062004200600406040004020e0810121022100210201514154415541040
theorem epk_30 : ep_30 = edgePack fullMask g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 9, g_28), (m_25, s_25, 8, g_25), (m_23, s_23, 7, g_23), (m_26, s_26, 7, g_26), (m_27, s_27, 7, g_27), (m_24, s_24, 7, g_24), (m_22, s_22, 6, g_22), (m_21, s_21, 6, g_21), (m_6, s_6, 5, g_6), (m_8, s_8, 6, g_8), (m_7, s_7, 5, g_7), (m_29, s_29, 7, g_29), (m_3, s_3, 4, g_3), (m_9, s_9, 5, g_9), (m_2, s_2, 4, g_2), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_4, s_4, 4, g_4), (m_18, s_18, 6, g_18), (m_17, s_17, 5, g_17), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5), (m_0, s_0, 4, g_0), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_13, s_13, 5, g_13)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_25
  · exact lb_23
  · exact lb_26
  · exact lb_27
  · exact lb_24
  · exact lb_22
  · exact lb_21
  · exact lb_6
  · exact lb_8
  · exact lb_7
  · exact lb_29
  · exact lb_3
  · exact lb_9
  · exact lb_2
  · exact lb_19
  · exact lb_20
  · exact lb_10
  · exact lb_14
  · exact lb_4
  · exact lb_18
  · exact lb_17
  · exact lb_12
  · exact lb_1
  · exact lb_5
  · exact lb_0
  · exact lb_11
  · exact lb_15
  · exact lb_13
theorem sub_30 : ∀ b ∈ bds_30, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8081010202040407f84fc0dc4d38807100e201c403745671ec6218a0b0836100c10582030406080c0057c12a94528aa50146122d82aec21d00300001 0x4d6c00f860004b6000f96c004960005d6e005d6d01e46d00f465007b6e004b69004b62004b61004b60007b5e01d359007b5201c351006b4a006b4601b26201a16e00496900496200496100496000495a00615600593e01906201086000495a00c95600593e00492a00c92601746a016466005b6a015366009b56005b5501434e005b4d005a3a01323800496a00c96600594e004939004931004c68004c64006c58005b5800396c00496000593c004930004940004b6000496000b86000e26000a238004c5c00e84801056a00f566009c6a00d466005c5e005c5d00c36a00b366004b59004b51009349009b4100496a00416600815e00495900495200495100495000593e004d60004a6000aa5000f86000e85000546000e860003d6e004d6d003b6e003b69003b6200db6100ab60007b5e007b52006b4a006b46003a6e003a69003a62005a61005a6000ca5a00625600ca4a004246004a3e004a3d00386200e86004d56f009d6b049567009d6304746f007c6e04546b04446a04146703346602d463007c62009c5f02b45b006c5a029457006c56009c5302636f005b6b02236a01f367018366005b63009b5f005b5b01235a011357007356005b53004b4f004b4e004b4d00396f00496b00496a00396700316600496300395f00495b00395700495300394f00594e00394d00393f00593e00493b0049390049330049320049310049300df56f009d6b0d4567009d630cf46f0c846b0b74670b0463009c5f0a845b095457009c53003a6f004a6b004a6a003a67088266004a63003a5f004a5b003a57004a53003a4f07b24e004a4b003a47004a43004a42003a3d00496f07816e00496b00496a00496705416600496300496200495f00495b00495a00495705115600495300494f00594e00494b00494a00494700214600494300494200393dc9f45fc9945bbe3457b7b453b6635fb4735ba5d357a3a3539f434f9de34b97034796b34392a25b9042538ed24b80c24375a23b73e23371c15f67a15b5ce15759215357814f52614b4e614748f1433d713f2e613b1b713711e1330e512f00112300003f 15 32767 6 63 11 2047 24 16777215
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xda4da0da0da0da0d24d20ce2ce0ce0c83a71a60a41a21a20a0186d8037276e26456405e34aa4434213e21b21a01a000d 0x6c6c744c0e05b1a8303b46c748c00e5b07c3038360072c0d91b1aa300fa6080adcbd5b5fa3706c6d0d8d81b195f2313d36e786da58d2859a339262074c0dc5b81cb6b4062170c0c8db02498049300faf8c55d0e23a09b6c606c8bcd702da604b445c47012500249c039341d0701b15051aa0493013ad81b5904a3204b4809680b08e024a004948170901b1604e282a36c072d8124c0363603a60170c0a11e03e3804c6c098d09d190263025364092d00e590249804b60092c02e18024a804938170701f1b83e3106c5a0d8ac94d982db285b5a486ac8cd382da68496a192cc165382c9f0493909264124c4249807c7c098f0131d02638214680f8c016da101380397c092e0164f024980e870 12 4095 5 31 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd70334acd03301cb070c8c303081c202ec78dba3407b4946a51013834b0d04a4004f433a0cc0a2e08a0627047890e403410c0408a0200002 0x179f0273c04e7409ce17cdb02db05e270072f8125c0843806c6c0d8d81b5f02e3c16474b86f816de2d9ba05b70b44700e51036be585780dae95d5c2b23205b78166e8135bc26b704d6dee8de1b1b44e35f54670d8ca2718c562ff345d138b7c515f722a89c53da6dfb0db749b585b69cc6ceccd9711b185b61156bf80d6ee9ab8ab531369f64d2ea9a389b43072de0e5b41caf8495b092b21254c24a88394f092960e51c24a18393f092760e4dc249988d6a0dacc1f1b8463508c660f8c413168262b06b5a0d6ac1ad1835a28496a112cc1252424a0d304a170901b5bc36b706d6b11ad41b59c36b306d630fac41b1bc463506c670d8cc1317c262f04c5d116de22dac45b388b630d6bf48d7435ad85b590d6ae1ad5435a985b510d6961ad1c1cb78496b092d40e59c44b304963092961252424a08393f092760e4dc249986c5c074a02e14025a804950170a01b1b282344f4640d8c01b1602db44e364092d00e5902498049300d6a812d1024a006c541c6a8124c2623e06c780d8e92d1c0362a05b781e6e834d52513804930092c02e182323c07c704e8c920d901cb204930646c9195f202ba1d4740f6b812d2025a00494007278124c14236a14652e8b43115939b3403650d6b41ad582da704b4a0968c12d081c9e849390726a124c424980495886af8275c03e3e40468628c108df01d380397c092603a1c1d93036060 14 16383 6 63 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe503883be924ac9201f944dc520548011044400f863d04dc63700dc02c2ca431b386811a0058416005800d243400c0430006181800018000 0x7f2607e16c049608045f09c5b7d45709c5305b5f05b5b05b5705b5305b4f05b4b05b4705b430495f0495b04957049530494f0494b04947049430493b0493a0493705936049330392d0b85f0b85b0b8570b8530984f0b84b0b84709843048330481b8656f09d6b8356709d6305c6f05c6b05c6705c6305c5f05c5b05c5705c5303b6f03b6b03b6a03b678136603b6303b5f03b5b03b5703b5303b4f04b4e03b4d0496f0496b04967049630495f0495b04957049530494b0494a0494705946049430393703936049350392d0383a7c03805d6d04d6904d6504d6106c6d06c6507b6e07b6d07b5e07b5208b4a08b460396d0496903965049610495a079567a0620b86004d6f04d6e04d6d07c6f07c6d07c6b07c6708c6507c6307c5f06c5d07c5b07c5706c5507c5307b6f07b6b07b6707b6307b5f07b5d07b5b05b5907b577935507b5305b5108b4f08b4b08b4708b430496b0496a04969039670796604963049610395707956039550394f0494b03947049430393f0493b039370493304d6804d6009c7806c74704647657c06c6c09c6003a707456e0ad6d0ac5609c55049590495106c6c04e7804e7406c6c0ac5c09c507227004d6904d610ac6e09c6d7045e09c5209b4d563456f262049690496105d7c6b3783d37405d6e04d6a04d6604d6206c5d06c556136a5f3663d356273550395d049590395504951653546b47c05c70273746a36405e7c6857c6747c09c703d36c6436003a700397c108706536c05c78644743c37c6323804938039346147c05c7004b7c04b782737404b70 14 16383 6 63 11 2047 20 1048575
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd513405ce0b341cd03301cc03300bf362f4880e1c18119fc27f01d897409b866e01b806b0d1e417c05c0140c4c112043840e0000e0000000 0x9f17c0b1749715c0695404d6c0496806964081340e85804d6c04b500396c9a26007d6e5856a9b56607d6209c6a9946605c5d04c559836a9736604b5904b51039550ae7ea767aa46760ae7209d7aa257605d6e05d6da047a9e47605c5905c5104a7a8d2769d26e03a6d03a6c04a6903a6504a6204a6104a6005a4e04a4203a3d0897e0497a55176049729c16e0496d9616c0496a04969049680696604965069640496204961049600495a069560594e0494d0594c0494a111460494507144049420393d0795c069448c0608b050942709317c049700795c069448a06005b600e86003e7c04e7005b60912709017c04970061340f8700e860089440513403d788e5700495806954041340e8708c2608b16c049600ac5f09c5b8a45709c530ab5f0cb5b0eb570ab5309b4f0cb4b0eb4709b430495f0495b049530494f0494b04947049430493f0493b0493a049370e936049330392d0485b0984f0b84b0b847098430b83f0b83b0b8370b8330481b03d6f03d6e04d6d03c6f03c6b03c6703c630ac5f09c5b9245709c5303b6f03b6b03b6903b6703b6305b610ab5f0cb5b8f3570ab5309b4f0cb4b8d34709b430396f0396e0496d0495f0795e0495b04953049520494f0494b0494a0494708946049430493f0493b0493a0493703136049330392d038628906003b6887364800387f0387e028852708417c049707d03803d6e03d6d04b6904b6105b5905b51822620496d049650495d049550493a059360392d 14 16383 6 63 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xad9f5a06a0553c1a7034b0e844c2b88483031a0603bd46b32c34d1bb234044888318caf19403280544449807080d041a002050304021004000020000 0x5d6d04d6904d6504d6106c6d06c6507b6d04b6904b6504b61af34a9f346039650495a9015611a6c04e7c2157c08c7c5f37c03a70bd2603716c049600b870b90600393404b6008c6c03a601486cbb3700fa7c04a70ba17c04978b9174049700594c1914405e7e05e7dc657da45750ac7e0ac7d0ac6e05c690ac6205c61ae45a9e456c5372c2370c027e03a7d03a7c04a7903a7504a7204a7104a7004a6a8f26605a4e04a4203a3dbf17e0497dbe17c0497a0497904978bc17604975331740497204971049700796e0496a5d166049620495a089560594e0494d0594c0494a1f1460494518144049420393db80721087004c54b616c049680696404960049580695405c6a0ac6604a6a0aa6605a4e04a4203a3d0796e0496a0a96604962b415e0495a06956049520594e0494a05946049420393d04a6a0aa6605a4e04a4203a3d04a3a0aa3603a350796e0496a0a966049620495a089560594e0494a05946049420393e0393d0493a0593603935039340493205c6a0ac6607b6e04b6a04b6604b6206b5a06b5605b4e04b4a04b4604b4203a3a0496a0a9660594e049420393d0392d05d7d05d7a0ad7605d750ac7e05c7d05c6d09c6c05c6ab546605c65b346405c5e05c5d05b4ab234804a7a0aa7605a5e04a5203a4d04a4a04a4904a4805a4603a4503a4404a4103a3d0797e0497a0a976049720496a089660595e0495a05956049520594e0494d0594c0494a04949049480594604945b11440494204941049400393d0584a10848af17c161740594cab1440897c049785b174049700594c1514405c5d05c5504a6a0ca6605a4e04a4203a3d04a3a0ca3603a350896e0496a5a166049620495a069560594e0494d0494a059460494513144049420393e0393d0493a0593603935039340493205c6aab46607b6eaa36a5b36607b6204b5a06b5604b4a04b4603a3a0496a0c9660594e049420393d0392d05d7aae57605d6d05d650ac7e05c7aad47605c7209c6605c6505b4aac34804a7a0ca7605a5e04a5203a4d04a4903a4504a4103a3d0897e0497a59176049720496a069660595e0495d0595c0495a059560495512154049520594e0494d0594c0494a04949049480594604945a91440494204941049400393d03a5c04a505815c0495808954049500594c101440594c03934a637003a7c04a70a517c0497806974049700594c0f1440b8700896c9a15c069540e14405d70a33700896c561649915c069540594c0d1449816c069640594ca1144 15 32767 6 63 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa401411e704ce009b83148e24143848604fd3d959b2026400c2196a6a1ee43028600f851f003a1062485da0b41130e1f1c3c0878005a60a040830004 0x4a7803a7404a404c17c04978de174049700ad7cd817c0497806974049700896c6f1640695403934db0300ad6e09d6209c5da345504a6a942668524e04a4203a3d04a3ada23603a350796e0496d0896c0496a7216604965049620495d0495a0695604955069540594e0494a4a146049420393e0393d0493a0693603935039340493204d6006c6c04e7c04d6006c6cd82700396c0b86004d6904d6106c6d04c654c36d05b69d636505b6103a62039650495a931568413e049320392d0ad7e09d7d0ad6e09d62dd47d05c79a447505c7109c5da2455dc372d937003a7d04a7903a7504a7104a6a922668324e04a4203a3dd717e0497dd517c0497a04979049780697604975069740497204971049700796e0496d0896c0496a71166049656e164049620495d0495a0695604955069540594e0494a49146049420393d0695403934d3370d217c0497806974049700695405d6e04d6a04d6604d6206c5d06c550ab6a0ab6604b5d04b592735504b510395d05e7e05e7d0ad6dd15650ac7a05c790ac7605c710ac66cc46504a7a0aa7603a6d04a6a04a6904a680aa6603a6503a6404a6105a4e04a4203a3d0797e0497a0a976049720796e0496d0796c0496a04969049680a96604965d01640496204961049600495a089560594e0494a26146049420393d03934ce37003a7c04a70cd17c0497827174049700594c251440b87003a6c04a60cb16c0496806964049600594c2414405c5aa145604b6e04b6a2736604b6206b5a06b5605b4e04b4a04b4604b420496a0c9660594e049420593e0393d0ad7e05d7d05d7505d7205d6aa0566cc47605c7505c6aca46605c5e05c5d04a7a0ca7605a5e04a5205a4e03a4d03a4c04a4903a4504a4204a4104a4003a3d0797e0497a60176049720496a089660595e0495d0595c0495a059560495522154049520594e0494d0594c0494a04949049480594604945c91440494204941049400393d04c5c0696c04968c716404960049580594c1e144c127c04a7004978bd1741b14403934bb0700e83004a6a9126605a4e04a4203a3d04a3ac423603a350496a5e1660494d0494a20146049450393d0493ac313603935039340392404e7cc127004978371741a1340f87004e7c07b6c04b60ba070 15 32767 6 63 11 2047 20 1048575
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd705a52746167c4b9d9653a7b44d879a0533065643e337c00f50dde33b427488bbb9740ae025c00b801662a90f3d5446d08a091401d943b006058030 0x24b003e1800bcf803e7801f3a00f9c1fc6d805b6001cbe0125c01f0e00494805c2401b5f023af006d747e2b800f5bc07adc03d6d08e3781b1b4138d611c670363282718c158be09c5b8022b82714c236deff36d065b5816da4236ce11b65065b1816d84156be0cb5b7e9ab82ad4c1369e0cb4b7d9a3826d0c072c60396101caf80e574072ae0395501ca980e53c072960394701ca180e4fc072760393701c9981f1b8118d408c6603e3100f168078ac06b5a035ab01ad180d68a0896a01cb300e5340728a06d6f036b701b5ac11ad406d67036b301b58c0fac406c6f0363380f17c078bc03c5d045b7822dac116ce08b63035afbe4d740d6b605b59035ab81ad540d6a605b51035a581ad1c072de0396b044b500e59c072cc0396301ca680e51c0728a0393f01c9d80e4dc0726606c6c066340471900d8c00496801cb202e100076d00b83005c200471f00d8f006c74066383d8df00b6e0f527005c203dd5bc13ad6f456704eb18331bc0f8dc0cc6b0663503319c238cc0cc6303e3102717c198b606c5a0662b81b158138a60cb6f02db5832d9c0b6c609b5f02dad832d5c0b6a603b4f01da700ed34072de0396b08cb500e59c072cc0396301caf80e56c072ae0395301ca1816508072820393f01c9f00e4f40726e0393501c998164c8190840b840791b80469f0074e011a7c01d3800e5f0092e00594c07c38022550170b003a68035323bc5b0092c00ad6f04eb5bc559c13ac60ac6f06635bc119c158c609c5f0662dbb915c138a603a6f03d3700e9ac074c603a6201d2f80e96c074b403a570452b00e94c0749e03a4b01d2500e91c2348c03a4301d1e80e59c072cc03965024af81256c092ae04953024a78165380929604947024a18125080724e039260249282e140092d0ec1647523e0171c1d26e011a7c01d380135b809ada03b6901db0816d640b6a20396d01cb280e574072aa0393a02c9b00e4b41d0c40b86075ab78275add0ace09d6302e378171ac0b8ce05c6302e2f81716c0b8ae05c5301d3780e9ac074ce03a6301d2f80e96c074ae03a5301d2580e9280748e05a4601d2180e8f4092de0496b024b501259dce2cc04963024af81256c092ae0495301ca780e5380729a0392701c9301249638ade09d6b8aab382758e248de0cc6b86a3383318c138be0cc5b8222b82714c074df0226e01d3580e9a8074cefa26601d3180e988074be03a5b01d2d00e95df04ac03a5301d278169380749603a4a01d23bcc9180748603a4201d1e80e5bc072d6ed16a01cb380e598072c60395f01cad80e55c072a60394f01ca700e52c0728e03943730a100e4c407268e436001d36012981c62d804968278b20125800b2984e14405c300135a809acc09c6a056330131740d8aae135d02dac93cd540b6a20395d04ebd02b5d815acc09d65056368171a5c48ca05c610253d02a9d8074da04a6a025348129a0154cc03a6501d320129850c49c04a4201d1e81e5f8092fa0797c024bd02a5d8092ea73174024b901a5b8092da0696c024b50125a4092d00a966024b2b80590092c404961024b00125680d2ac0594e024a5134518092840393d 15 32767 6 63 11 2047 21 2097151
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd17b9b1edf65989b00d600286ed0c0a08515b2280c3c570dcdc15b4134c767889dc92e3258147108e0118123004582880cb1811920ae214042020010 0x6c55bf56ad78d567beab18171bc0b8d605c6702e3181717c0b8b605c5702e29de4daee46c76935bae1a9816d2c0b68603a6f0253580e99c094c603a5f0252d80e95c094a603a4f01d2681292c0949403a4702d2300e9140747ee623e025198128c8092df5b16e024b58125a8092cf2f166024b1812588092be0495b024ad01255e582ac0495301ca780e5380729a0493f8f89f0124cc092640492f024970124b4234d803a6808d3200e980072d80496005c300275e815aec0ad6604eb282b1b40b8d31d46502e3081e9f8074f40aa7601d3901a9b8074da06a6c01d3500e9a4074d00aa6601d32846990074c403a6101d3000e9680d4ac05a4e01d253dc9180748403a3d054bd00e5d8072da0a96a01cb48125a0072cc0396501cb200e5840729ceb14201c988469f0074f011a7401d38016931ec4880497801cba3a850015af91737c01dbc01add0076e004a34056b7027588138bb0945503db700edaa026cc03b6201dad01ad580b69c03b4a7a9a300ed080747a03a3a0251c80e8d80d46a04a3401d18bc85a8072cc0394e748a14644a8072520392601c9080f9f22e4e00ad7e04ebe82b5b813ac51b47d02e3cc291d40b8e209c5d8422ac68dca306e11627e01d3e8469f0074f403a7901d3c01a9d8074ea06a7401d3900e9c4074e007a6e01d35400998074c403a5a0352b01693807494f424601d2100e8f4072fa0397901cba80e5c5e22d40396601ca73a05080726204a348a1b80469f0074f006a7401d380179f80bcfa0ad6d89ab282b1e80b8f20ac7602e3882b198198ca07a7e01d3d02a9d8074e407a6e01d3681e9b0074d403a6901d3402a998074ca11a6401d3100e984074c003a5a0452b016938074940ca4601d2100e8f4152f40397601cb682a5a8072d20496801cb300e594072c80396101ca70165080726206a6c01d34046990074c006a5401f3e04e1c007cf80cd7c7f1be00e5b0232c00b87009c3000e9e0234e80397c084380179f80bcfb1157d852ba82b1f8158fa0ac6e02e3482b1880b8c20cc5a83a2b4409f8074fa11a7c01d3d00e9e4074f10f27601d3a8469d0074e403a7101d3801e9b8074d4fd26601d3100e968114ac05a4e01d250329180748403a3d01cbf00e5f4072f80397901cbac385c8072e204970780b500e5980729c0594201c9884e1c81f0e011a5c01d2c022950074a00395c024a80128d2166e011a7c01d3c01a9d0074e00397c024b802e1c00bae10937001eb600e9a00d4c80396c0573f4319ea14cec0ae7204ebd4215d80badc05d6d0663d41d1d80b8b205c510453f00e9e9f64ec03a728313700e9b4234d803a6a01d3480e9a00d4cc03a650353200e988074c203a6001d2d01a9580b49c03a4a0652300e9080747aee17a01cbb00e5b8072da0396c01cb480e5960a2c403961024b000e5380b2840393102eb680f5a407aca03d610363681b1940f6dc07b6d03daf01ed481169408b4601cb680e5a4072ca0396103cad00e55807ade03d6e01eb681f1bc0f8d607c6703e3181f17c0d8ba07c5b03e2b81b1540f8a607b6f03db581ed9c0f6c607b5f03dae81ed6c0b6b207b57819aa81ed4c0b6a208b4f045a5822d1c116860396f01cb680e5ac0f2d40396701cb300e594072b60795a01cac80e53c072960394701ca180e4fc072760393701c9981e168170b006c6c01f3c00f9d00d8d90127002eb700f5a807acc03d620362e81b154196d4fe36608dab032d54072ba0395901caa80e5440727203931 15 32767 6 63 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x958195019304930093008f088f008e818e808e808e808b868b8089847c9a59c6530d4e893239318131012e062d812d802b05238f238023801e8a1e80170f002e 0x351a02e140076c006a60024b002e1800daf93e3709e93e4f09d2764d93a26405c3803a0a02d0893636c01db04d4980072d8049609a036016d22646880494801ca20135b809adb3846d9ba34ccd196628c205b6d01db4816d940b6c205b5902da883a9a41d4c20396d024b480e594092c204959024a88124e80b26c0e92e024910120741d02a04d6f026b70135b6b48de06c6daba35d5119c0d8cb50463a722fd3516e948af4645302db7816db4076d603b6902db3816d940b6c603b6102daf816d6c0b6b205b5702da9816d440b69e05b4b02da3816d0e8a4d720269a2131d0c986824b7402539f925ce490c0b47605a3301cb780e5b4092d60496901cb380e594092c60496101caf81256c092b203957024a98125440729e0494b01ca381250c0727e0493b0249d00e4dc0b26c0392f7389701248c092453006205c30022d880d6b405b4a03d370229a8114cc07a620252d0169380b48406a3d024948124840dadc07d62045b101ad680b69408a660352f0169380925206d6f036b701b5ac11ad406d67036b301b58c0fac406c6f0463501b19c0d8cc04c5f0262f0131740b6de05b6b02db3816d8c076b603b5902dab816d4c076a205b4b02da4816d1c0b68208a6b0453181a96c0d4b206a539712881a92c0d4932d24102d1d8168cc072de0496b01cb381258c092b60495901cab81254c092a20494b024a480e51c092820393f0249d80e4dc0725e049230251a02e0a2566d124350035364a89a01b4c806a600251a4a0dc01b4f806a780353a49c9c00f6dc0db6d06db281ed880d6b406b5602d270169080f47a04a3a0251b0128d4094680492902490c915b80b8aa07b6e03db1036d56464cc05a4e0251b0128d0092520da6606d3281a9680d4ac03a4e02d25016918074852123d01c968124a40724a049210741502e0a252ade09d6b932b382758c0b8de05c6b02e3381718c0b8be05c5b02e2b81714e4a6d52235202da10369bc0f4dc0da6b9013503699c1b4cc0da6303d3102697c1b4b606a5a06d2b81a958134a603a4301d210128f4072de0496b01cb381258c072be0495b01cab81254c0729e0494b01ca38124c40924604921 16 65535 7 127 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc401742a6cfadc05806ae055c0290552009e0d145228045008608f039e003a046c10d4099822a125204a0093811f103610641058e0b00100c1810006 0x3d375789aa784cc07a6201d2700e534092940594601ca28124a6cecfc05d65b2a3901716ac66fd5f37602daf016d58074ba04a5a02d2b00e9540947203a35044bf0125ea722ec04972024b2cb4590072bc0395d024a6c8853009272049380249ad744d00925c0492d0741c0135bc09adc04d6d03e3781f1ac0f8ce07c6303e2f81b1740f8b607c570362a81f14c0b6de05b6b02db4816d9c0b6c605b6102daf816d740b6b603b5902dab816d54076a603b5102da7816d2c0b68e05b4303d3581e98c0f4b60aa5903d2981e9441149608a4302d1d8168cc072de0496b024b480e59c092c60496101caf80e574092b60495901cab80e554092a60495101ca781252c0728e0494301c9f8124ec0726e0392f02491d651e00d8e938070a9a2a5655f00d8e9584649b83803a1200d8d9524609a8305595f00d8d951460a61be00edc2aa4e00397c024b803a1c2660c15346ca91305455d00d8f805b48a41a20125200728931070a7abe02e1c00daf804c7c0363a02e1c0170a006c6c05c300139e009ce806c6ca61be016dc2964e00397c024b802e180170a00b86005c305251f00b69148344a3924012520072880b87007424484dc01b4c80e87007414484de01d0e14236a9f1a90129a80d4b406a5602d270169280b48c05a429091e80e4b4092520392502490d08dc0094e00b87006d3e02e1c00daf809a7c0353c0269d00d4e00b870 15 32767 7 127 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa4b622d7074c4cf1296aa5027489b0a60398021535e9d7805c0964359016404f293814a1072e1c00643190054414043860e003410d0000d 0xbfab301b1b8098d404c660263100ed280769209a5904d24826904092940494901c9e8124e80b26c0393504c9701248b14ced8857e02e2c8171600b8ab8245404db4826d67026b004a590252c00e954074a803a4d025250169180748a09a3e0251901e5f8092f546176024b9012564092b004955bf0aa00e5380729a0993e024990124b80925a0e85805c2c5f05b0092d006964024b00369d28449804a3c05c145d91cade8d405c5ab61b55ecd980b6bc05b5a02dab016d4aec69a03a5d0252d016958074aa03a3d0251c80e8d4094620797e024bd5045d8092e40496a044b300e578072ba0494d928a65e84f80927b2013c0249d0124e4092700a9360249a82a4d00926404931024980124b80925b6136001d36012982f02d804968034b20125800d2a80793cba09a5d0930094780b830ba1b5598d48094d406a5a0352b00e9380b49405a4601d2100e534092940594601ca280e4b409252039250249083a088170417647ab2a315a8daaee6cc05b5e02dad016d580b6a57634d01d2e8129680b4ac03a5501d1e8128e40746a04a3103cbf0125ea802ec04972024b5022598072bc0395d03c9f0124f40f2780493a0249c8124e2ea26c04935b989a0124c80926204930024970124b40d2d971164034b201a5301328805b5cb71aa584d300947003a34034b201a4f0092716d1340249802e0800d27804938b589a0124c2e0cfc09e7202eb6817596de8f409b7eb61bd026ddad46e405b5e02dad016d580b6a403a5d0252d016958074aa03a3d0251c80e8d4094620897e024bd4fc5d8092e40496d024b501a598092ca0696401caf00e5740d27c0493d0349e0124e8092720493804c9b0124d41326804932024988124c00925c0492d034b65a05924829961344044b201e532cc2880b85003cbe4ec5d00f2d804968b20b20125800d2a96247c02e38584dc0074f804a70b00be0125e2782e804970044b64e8590112a92313c 14 16383 6 63 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xab2eac0a90aa40a806a00a60a2db8b022c08a0608882020417d11f406f38cfc3300c422d10b012810a0027049c0260494113480520100001 0x1d249804a4001d1e0128c00d2c92814c024a049c4f0092719f1340249801a5733a2a99b1240249802e0c338add8b56202e2e8171540749a04a4a02d2300e9173447c04a3203cb70125aa962cc04962024ae8125680d2ac04955034aa00e5380729b9913e0249d6604d8092640492e0249681a51009cf99637c02db86549f3284e004978034ba01a5100d8d804e7c036366489f3224e004d69026b081b1b4098ca05b6d01db4816d94076c38f2699393080e5b4092d203965024b0ea55fb10afba956ec52b16a11f80b8fba447c02e3c8171d40b8e405c7102e380171740b8aba237eb61bce80dcb3c6e397370c993f00e9f4074f804a7901d3a8129c8094e204a7001d268129280b48c03a457411f0128cb202fc0497dc70be0125e8092f204978034bb0125d40d2e804972024b88125c00f2dc0496aa50b3012588092ba0495a034ab0125540d2a80394e01ca6c984f8092640492e02496e1d153002a98c57cc322a62cdc2fe2a80b850034b60125a3122c804960c39b0614530170718656604dac80e934094958424601d228268f8094640796e024b5520598092c58314e024a68264f8092640492e0249680e9340949405a4601d228268f8094640796e024b551c598092c40394e01ca68264f80927409936024990124b80925b80260 14 16383 6 63 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b8336066c049cf93032211d7babbd548aa60d4c02980473060b8c0017432e805d00a650d5e1a02310c5240a4014022608307060007140d040650003 0x2e081be1346f4d89bc35a6e8d2807a6e01e98806a5a01a95804a4a00e8f40396600e5940594e0125080493d0124b40d9346e8d4004a500124a00d92475d5bdd656b74d59dce56300f1bc03c6e00f1ac03c6700f18c07c6200f17c03c5b02316803c5700f15803c53734dbc05b6b730d9c05b63728d7c05b5b720d5c05b5300ed3c03b4e012d35c726b71098dc325b6fc94c03a4b00e92403a436ec905b923b0168cc0396700e5980396501257c0495b01255c0495300e53c0394e0125340493f0164f80493b0124dc049330124c80492f01248edf56fb695aec4567ad158c03c6f00f1b803c6ba5d1a803c6700f19803c63a5918803c5f00f16e9445a00f15c03c5600f14e8a36f016dae7c367016d8e7235f016d6e5e357016d4c03b4f00ed3804b4d9589ae442638e896e2225300e92c03a4900e90de92417648ec05a3300e5bc0396b6e05a80396700e5980396300e57c0395b00e55c0395300e53c0394e00e5340393f00e4f80393b00e4e4039330164c80393100e4bc039234ac5312a13c0124e00a9340124c004d6c6a91500b8600135a804d666c11a9aa46601317406c55016d7403b59016d5403b514a8965b42515c49256824100e5740495900e554049510124e8059363b04b8049226cc1480b8506bd5e9a95766a5599ac5650171b405c6901719405c616d8da56a3615c0d656735100e9b404a6900e99404a6100e93404a4a01691803a453ac8f804a3201e5f80497a5385d80497201a5b80496d01a5b00496a0125a4049686d4598049656c859004962012584049600125680695600e5380394d4a44f8049320124b80492d6315900696c6c0591ae47c0171c16137000e9f004a706b45f00497801a5d00497001a551af67e6b15d805c6501716405c55026d6404a5900e95403a4d01292805a4600e91409a3e0128c80797e0125e94d1760125c80496502259004959012560049550225500394e00e5340993e0124c80492e0124b59d260670dc00695c6a855005e7c68cdf1a13706589f004a700125e00697401a511a71540125800b8606989b803a6d00e99404a623a88f804a32694598049650125694c156012528069460124b80492d5859f1a337c016dc19527c0129c19217c0125e0069740125c00694401a5119c57c6851f005c706509f004a706445f00497801a5d00497001a55004a300124800b820 15 32767 6 63 11 2047 22 4194303
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0fd07a91d40dc3c89a2090047c13e01f00ec37603a05d00e416242b1920e9003c31c08b0c502260900c50c1c30e00700380007 0xe8d009681de3500252e00e960074a804a50ee9220124a007249db3500252e00e960074a804a500249400e49007afde857a01ebb02b5cbccad403d6601e2f013177ca6f5e336201da9780d400b6840da7eef93d0369dbb84e5da26a06d3300e948094a204a5002d1eee45e8072ec0395e01cae80e538072920594201ca08364a8072520492801c9300e494072480392103da801ad200b4a00b85001e3601b1800d8b1d81640462c00f150078f9d5470ea138022d60116b008c68e922c00f1500b6b1d1354e812c73c5501f0b007c7001e360131800b6f00c9640249800f1f0098e007c6001cbe0125c00b2780f87004634013160078a804958e58aa03e160096b00b8580263400f1900d8b1c916c024b00124c0154b803a54025a06f89000f2800b810de9a800e9600f4a005a4ce3122714493786a003a5803528708970074a805a4ce09220124a3802480f828 13 8191 6 63 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8602141830a081820208081060017e09b906e01b026c01a826a01a805f2d7815b0d6c0571097220147c11a145c3170054214045000734007 0xe98006c6c00e981f72487e49b009a5c7dd17009a6c7f95b9ef56d7f51b806c6d01b1b006c657f1189fb45d7e91543c36d00e98803a607e0949f624a7848e80396d7d09b1f225401e9b1f226401edf1f33740269b1f126401697004a547c0931ef23c0124a00392403a0a006a54026db006b647b493003b687acd6006a580269421f56f0275ae1b56702758e1946f0171ae1746701718c09c5f01716e1645701714e10362830d69e034a8289bc07a6e81c9ae0226a7fc99df52667b898c07a6202697dec25b01a969ea25701a95809a5301292c04a4a00e8f40396f00e5adbb16a00e59c0396600e58c0395f00e56c0395700e54c0394f00e5380394b00e50c0594200e4f40392f00e4b5e234002a93011a4802a91004a400168d1e734801a93009a4802691004a4002a971e22500168d1e425c0168d005a34036db9de36276cd680db567889a9e12666e85a80396600e538059420364e80393600e4d404a5c00e96003a540129400492800e4900b828 14 16383 6 63 11 2047 22 4194303
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3fc0f44e48e02d08ce1be8aaaaa0aa0a62a60a607977617417214b44a03e63c13c03443213202e22e00f00e00e0007 0x7a6c01a95003a3401a95004a4400e4900b828878dc21d27c01a9e006a748709c007a6c7e899006a5401b17003a50778d8007a6c0469a21a2640129800496800e5900594000e8d21837002a9f004a7809c9d00aa7000e5f00497003a1c1db368838d6009a6c0129a006a6402698006a5800e5b0049600165000394c02e1020d35a854d5a1434d778d2a13346848d160b26d8189a9f826680099403a3d8188e803a3600e8d403a346f45a80396600e5380594200e4f61113a00e4d8039357dc9900594000e8d20f56e02758809c5d83915409b6e834d89db34a026d1a0526a7d899809a5d7ac95403a3d00e8d5bc16a00e5980394e0165080393d00e4d60b37000ed820927801e9c20426400e591f4264824df1fe37482093007a3c00e8d006c6c00e98206362814d69e234a810999fe26501a96806a5601693804a4a01291805a4280c8f40392d00e4a40392500e4860157c0275c003b70800d8007a7c7f89a1f3260 12 4095 5 31 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xae16b80ad0690975bdd017305cc06a259c366058c3630168958096004e293804e013414b092c04a04f8c3914e403900b8b0d843400b0800b 0x23f25c00e96003a5401a9422f23c012d020d3508f497003a5800e95006a500169323c2440124a00392490d9f809e7200f5fa4257a00f5d808d7201b5a803d660271b64146500f17804c5d900de803b52830d4009a7e8f89e809a768ec9c803a5e02697409a5c00e96803a5900e96003a5600e95403a5400e94806a5101a94005a4e76892809a46016909c317a00e5d80395e00e5740394e00e5240594200e5040392d00e4a40392500e4862d25c01a8d006c648e0d2005a5c8949522b24c8dc9100492800e4900f8288b097005a4c0165022923c8d0d122825c8bc8d003c7c00f1d003c6c8c91a003c6401f180039740125a00396400e4d00b83800f1f22b47800f1d23047000f1b003c648bc9c00497800e5d00396401a8e003c6c02e182292448b55ba2c45501edba2b36a8a8d9807b62012d2a28262790929c216a00e5980393d0131600395c0125400393c0164c22536a00ed9803b497045a80396600e538039498905080394100e4f80393d8e59f803d7e8d95e803d760235ca3546500f17804c5d8ccdc9e334a8c49fa2e27600e97a2725c00e95803a5401693805a4c89891a232446fc5e80397600e5780395d00e538039490165080394100e4a40492800e4940392403e0a006c5c00e9420d36083cd6007a7c7ec9d006a6c8849a22026401a98006a580125a003964 14 16383 6 63 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d7382ce03245c903240c512f8794aa482900a3c1881e1827b2dd466b298c863018814d55301490d24048050860fcc30306180840008000 0x27167e9c19ea6e6769ad9ca6a57a99d5d805d6e0175b403c7e98d1e803c760231c804c6a00f1a404c6800f19803c6500f19003c6101b16803c5901b16003c5600f14405b7a984dd805b59016d4403b4e012d35da269980986412598d494403a49858905c817a00e5d80396e00e5b40396c00e5a40396597c588039610125800394e00e5340393e00e4e40593200e4c405930964d2003a4800f1b006c6800f1925c46001b1620634c9689d25924c00e8f003c5c01316003c540131400395c0125400593000f5fa5d57a00f5d807d720235a803d6600f17804c5d920dca4036a794d2a3e26a96c99803a5e02a9740aa5c00e96803a5900e96003a5600e95403a5400e94a5825180894005a4e77c92a5724601690a4823d71c5e80397600e5780395d00e538039490165080394100e4b40392900e4940392100e8c00b830818d025524400ed5003c6c01b1a003c6494d18003c548bc98215240818d0003a4400ed9806b5a01ad5805b4e012d2804b46016d080393d00e4e40393500e4c61435000e96007a507749124712800e49003c5c01316003c540131421324000e5700495000e4f00593002e14004c50848d0005a5c00e92007a409248f24612800e49007b4000edb807b62022d6803b5600ed3803b4901ed0803b41012d024926a8d094803a327185a80396600e538039499305080394100e4f80393d92c1080aa3c02ad720635092491004b40844d4003a5801e9424724c9189100392400f5fa5457a00f5d807d720235a803d6600f17804c5d920dea3336200ed4a103508ec9aa5226600e97a5125d94097003a5a00e96403a5800e95803a5500e95003a5201e94407a5001693a4f24d016931dc24a93891a4d24592891005a429208f5c417a00e5d80395e00e5740394e00e5240594200e5040392d9144a8039290124a00392600e4940392400e4860f35002697006a5001b1920534002693006a4802691006a40838d4009a5c01a9400594002a97205250 14 16383 6 63 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc506fc685ea14085020838201ec77909cc66d198ca4188e483414d002c20ac12b0084a1f087811d04605180050414003470d00205050c005 0x12d6004c7800f1d27f4689f8df00397c0421c005e7e0179f68857d9b95d403c7e00f1f403c7c0131e803c790131e003c7600f1d403c74a1d1c803c710131c003c6ea191a803c69a111a003c6601f18803c61a0d18008c5a00f15a8137e016df68136e016da405b62016d8405b5a984d5803b4e012d35df279a009c403a4985c9040397e00e5f40397c00e5e4039759f45c8039710125c1cc16a00e5980394e00e5340393e00e4e40593200e4c41387203e1c006c789ed1c27a27000f1b27846800f19007c600231600496800e5900393402e0e003c7c0231e003c749d91c00497800e5d006b68022d6008b540125600395403e16008d6e01715406b6a022d9806b550268e406a310225a80396600e556796769dd5fa7557600f1fa7447a00f1d808c7200f1a67346800f16404c5800f15403c54016da405b5500ed3804b4d0269a409a5900e92409a417285e80397600e5640495800e5540395400e5380394d00e4f8039390164c80393103e16003c6c0131a003c6401318006c580125a0039640164c008c5800f1526445000e5700495000f1f004c7800f1d004c709bc9c00397c0125c00b8700124c005d6401b1a26d45800f15007c509b09600495800e5500593002e16008c580164c0059400164c005d7001b1e2694709a09c005930017152662580125600b8589891d26536c012da006b64990d8006b58016d0004b70988da006b480125c00f87004697003a5402694004c6800f19006c5800e5b003930 14 16383 6 63 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf80be03bb06ba81b38eb380b28292c06f47651448b9488048804586440340083f023d043b0438851d371d001a851805130a13000b8f058c0580028600050000 0x29f464a78dd006b4c00f5f003d74a151d005b5c012d2004b4080cd025936a8e0d4803a6a01a96806a5601693811a4a04691805a4280c8f40392d00e4a40392500e48603348a649d2b156fac15aeae567aa958e9046fa3d1b405c6ba1919e8446501718e7445f01716e6345701714c03b6700ed9803b65a9cd7ea235b01ad6aa135701ad5a9d353016d3c05b4e012d2c04b4aa70d1c04b46016d0c05b429749ae5426390896e362537a092c05a43a6c8ee9a239a608ce0223100e5bc0396d00e5ac0396700e5940396300e57c0395b00e55c0395300e53c0394b00e50c0393f00e4f40393b00e4e40393700e4d40393300e4c40392f00e48c07d6f01f5ac07d6701f58c07c6f01f1b405c6b01f19e8346501718c08c5f01716c08c5701714c03b6f00edb803b6d01ed7c07b5b01ad6807b5701ad5807b53016d3c05b4e012d2c04b4a01ed1c04b46016d0c05b4201e9ac07a6302296c08a5302a92c05a4301e8ec0aa3901e8cc07a3100e5bc0396d00e5ac0796a00e59c0396600e5940396300e57c0395b00e55c0395300e53c0394b00e50c0393f00e4f40393b01e4e80393900e4dc0393600e4d40393400e4cc0393100e4bc0392301e0e80b83801b5b808d6202717406c55022d8806b5a79cd2807a6e0229a808a6601e98803a5a02692811a4601a8f40896a00e5980393100e4b40392501b5bc06d6e01b59c08d620231bc05c6b02319c05c639cd17405c5b01b15c06c5501adbc07b6e01adac06b6a01ad9c08b6601ad8c06b6200ed5c03b5600ed5404b4b012d2806b47012d1805b430229ac08a6301a96de624b01690c06a3ba548e406a3301a8c40396f00e5ac0896a00e59c0396600e58c0395d00e56c0395700e5540394f00e52c0394300e4fc0393d00e4dc0393500e4cc0392f00e48c03c7c01b1e003c74a4d1c2922700164c282474032d9005b40a0919805c65032d980cb65016d3805b4200e5b4039650125800f86000f1e005c7000f1928e36402a97003a5800e95011a5001f1c003c6c0131800396400e4c005e7e0179f67156da4559403c7ea411e803c79a3d1e003c7601f1c803c7101f1c003c6e00f1b403c6ca351a803c690131a003c6600f19403c6401318803c6101318008c5a00f15805b7a016de681376016dc681366016d9403b4e012d368c26977098403a49864905cd17a00e5d80396da2c5a8039690125a00396600e5940396400e5840394e00e5340393e00e4e40593200e4c40593000f1b28946800f19006c6001b16003c7c0171a003c6001edf010870a091b005c6000ede003b74016dc005b4c012d100397c0125c00f870a091b805c6d01716a6245600ed9405b62016d3805b4da14d1405b4200e5b80396d00e5967f16204e18807c6e0171b40cb6e01edb405b4e016d080396d00e5940793a00e4d81386201e0e804b70a08da007b60012d600497003e1c21835004697003a5800e9500aa50 16 65535 7 127 11 2047 22 4194303
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e1df90771ddc07701d037401cc15f513522990a40260c902210c8011c106c11b006c013204c013002c8090824009001c203100420100001 0x3c6cafd1a003c6401b18006c580125a00396400edb803b6a00ed9806b62012d2804b490268e409a317485a80396600e538039490165080394100e4f80393d0231a004c58012d300395c0125400393c0164c006b68aecd82ba260ae04f2b956600edbaad36a00ed9807b6200ed6408b58012d2803b4902696403a390268c5d116a00e5980394e00e526b714200e5040393e00e4f403c6eaad1a803c6601f18803b4e012d3409a4d00e92403a45026905d016a00e5980394e00e5340393e00e4e40593200e4c6c0676af95f803c7eaa91e803c7601f1c803c690231a003c59af516003c5500f15005b59016d62bc355ad8d5003b4e012d3409a69026966b525800e92409a417385e80397600e5640495800e5540395400e5380394d00e4f8039390164c80393103e16003c5cacc9400b850ac8d9006b5801ad9006b5800ed5006b5400ede003b7401ad52af27001ad6005c58ab515006b68ab0d52ab2580125600395403e16005c58aa5152a636801ad52a82580125600395403e162a0354a908e2a435c01ad52a646c01b192a5374a8c8e006b58a7cd42a035c 14 16383 6 63 11 2047 22 4194303
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd0af40b816d04987254391124409101e587121c406c15b00671598165056ca5b016c0561558055055405404e1c07c41c006041410014000 0x2c356402316003c7c01b1e003c74b751c22f2700131600395c01254005930b799fadc57600f1fab047a00f1d807c7200f16408c5800f15403c549a8d9405b59b6cd5403b4e012d3409a5900e92409a417585e80397600e5640395500e5380394d00e4f8039390164c80393101b1e2d7470b309c2d757c00edf2d327cb449c2d756eb0958a7b45d9a515403b6e00ed8806b5a00ed5805b4e012d2804b46016d0ad62398708c5d516a00e5980394e00e5240594200e5040393d00e4e40393500e4c403c7c0131e003c740131c004b4c0125e0039740164c22f67c00edf006b7800edd2d3370b315f003c7c01b1e003c74b451c003a38012d0003b58878d42cf25c00e96003a5487094005a4cb389100492800e49007a6c01a95004a4400e4900b828012d02c714cb315bac156200f1baaf46a00f19807c6201b16803c569e8d766835500ed3804b4db2c93403a4900e916ca241b248f6c82357505a80396600e5380394d00e4f8039390164c803931b184a803926b655fabe57db655bac056200f1f803c7d00f1f006c7a00f1e406c7800f1d803c7500f1d2d847200f1c6d547000f1baae46a00f19807c6201b16803c56b50df405b799b8dd405b719e4d766735500ed3804b4db489fa3e279b409cacd271b149c003a4986c9040397d00e5e40397500e5c5d316a00e5980394e00e5340393e00e4e40593200e4c6bb454ae8d52c357c01b1e2c2470ae4d52c1270 14 16383 6 63 11 2047 22 4194303
def cc_30_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x95812b025214a4086b90d01f693e817d00e945d203a407480e60dcc034556880d005a0034006800cd0d7e7252b2afe5308a60114e1e9039106a20035 0x5c60bf49830556ec115ab01566bfd58afe46abf119805c5e01717405b6abecd9805b49016d040ea5903a9440ea4903a9040ea390168c40395d012564039550125440393d00e4d40b85d00e1640b85502e146f6362bccd680eb4abc496af92560169380ea4a03a91805a42bd88f40392d0124a4039250124840b82d02e0a40b82502e086ea250bd8daaed352bc096af72560169380ea4a03a91805a42bd88f40392d0124a4039250124840b82d02e0a40b82502e08405a4cbc8912ea23cbd15b809d620271740ec55bccda809a6ebc49a809a66bc098805a4e03a92809a460169080392d0124a4039250124840b82d0260a40982502e086ea234bacdb005b60ba8982ee56e03b156ed36203ad2aec26eba499805a4e03a9180492900e4940b82902e0a00b8250520932e45fca916f1c457c4914f0f35f016d6f0c357016d4f0634f016d2efa347016d0ef825bbd494eef24bba090c0ea3b0168cc0395f01256c0395701254c0394f01252c0394701250c0393f00e4dc0493300e4bc0492302e17c0b85b02e15c0b85302e13c0b84b02e11c0b84300e0ec0b82f02e08c04813f455bfcd56bed959faa563e991bc05c6be8919c05c63e7117c05c5be3d15c05c53e2cdaf85363df8d6f75353db0d2c05b4300e9bc04a6b0129a803a67d4499804a6300e97c04a5b00e95c04a5300e93c05a4e00e93403a4700e91404a4301290803a3f0128cc0496fd405b80496b0125a804967cdc598049630125880495f01256c0495a01255f3515601254c0394700e518039450124ff3113e0124cc049320124bc0492e0124b40481ab9c06003b6401ad6003b6a00ed9806b5a00ed5805b4e012d2804b46016d0ae42398848c40393d00e4e40393500e4c403c6c0131a003c6401318006c5800e5b00496002e1800aa5c00e96003a5488494003c6c01b18006c5800e592de57ab655dad9566b7159403c7eac51e803c7601f1c803c6e00f1b403c6cb951a803c69b8d1a003c6600f19403c6401b18803c6101b18006c5a00f16406c5800f15803c519c4db405b69b88d9405b6100ed3804b4db849a63b26190c9663925100e9261f24175c5e80397600e5b6e016a00e5a40496800e5980396500e5900396100e5380394d00e4f8039390164c803931 15 32767 6 63 11 2047 22 4194303
def cc_30_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c04411b76da06c0b48da40d206903405984cc0558aa814c473a3901c807f43e01d10e807023610c786003001800c00318180006 0xc7917b1a452c2cd36fd345ca51bb1846dca517b19452ca0dbb2736dc98db005b69c04d9725362016d8405b60c28d36fc345c8c9baf1269c8098b1f261c749800396d0125a4039650125840b86d02e1a40b86502e18716344c6d1b315344c6898316250c5515809a49c6559b1846e016d2405b48c5cd171434402696409a49c4c920049490125200394500e5100b84902e1200b8450521130336cc4498005d6e0175b70545dc4115405b6a016da70d366016d870d356016d570734e016d080ea5903a9440ea390168c40395d012564039550125440393d00e4d40b85d02e1640b85500e14405d6e0175b70e46dc051970d36e016db70d35e016d6405b52016d4405b4abecd180ea6903a9840396d0125a4039650125841486e02e1b41486c00e1a40b86502e1880b86102e18005b60c2c9830336cc0cd530a566c251bb08466c1cdb805b62016d6405b4502696409a490125240394502e1240b84802e11414844c0cdb30226000e5b0049600521b00b860017153002480125200394402e12014844 13 8191 5 31 11 2047 22 4194303
def cc_30_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8381810580818080808080807c095c40521436b733863301308518b0178217800d940d010b830b80068a06010483048004800303030001830180018000030000 0x469f006d7c0269f006a780269d006a7001a8d006d7ccf0dc33b27c0329d33a26cce49900492800e490108280135bc04d6e0135b40cc6f01b1b40cc6b03319c06c6503318f4e45fd3516f4a457d0914c0cb6f00edb405b6b016da403b6700ed9405b63016d840cb5f032d7405b5b032d5c0cb55016d4c0cb4f016d2c0cb47016d0c0ca6b0329a40ca63d049873f25bcf894f3d24bce090c0ca3b0168cc0396f00e5b40496b0125a40396700e594049630125840395f01256c0495900e55c049530125440394f01252c0394701250c0393f00e4dc0493300e4bc0492302717406c55022d8806b5a032d2807a6e0229a808a6601e98804a5a0269280ca4601a8f40496a0225980393d0124a40492104e0a80b82801b5bc06d6e01b5ac08d6a01b59c06d6601b58c07d6201b1bc06c6701317c04c5e01317408b6f016dac08b67016d8c06b5f00ed7405b5b00ed5c03b55032d3405b4b01ad1c06b450229ac08a6301a96c06a5901a94f3625101a92c0ca3b0168cc0396f0125ac0496a00e59c0896601258c0495b0125640395701254c0495101252c0494900e51c0494100e4fc039370124cc0392f01248c06a6c0329a011a6401a9800496800e59004a34cccdc011a7c01a9e006a740329c33456f0275af3256702758c0cc6f0171ac0cc6701718c09c5f01716c0cc5701714c0cb4a0329bc07a6e0329ac0ca6a03299c11a6603298c07a6202697c0ca5b01a9680ca5701a95809a5300e92c03a4a0128f40396f0125ac0496a00e59c0c96601258c0395f01256c0395701254c0394f0165380394701250c049420124c4049230124841485c02e1432d46aca519b29456cb11570535d016d6730355016d472f259bc0946f4249bb89040395d012564039550125440b85d02e1640b85502e1471b454c0cdb005b60ba89832d56ecb119afe355016d272b3450269240494900e5140b84902e1171e2600175b32426cc889830336c0369b321260ba95b32426c0369831e46cc88db321360 16 65535 7 127 11 2047 22 4194303
def cc_30_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xec03d803b007208e401c8039007200df0bbe037c06c86ab5ce2e8b2295812a024e0c9c012821e0e3a046c10d801b0034046408c801110043c0800002 0xb850d789f003a74d749b35c2640124a00c92403a1c00f828d60db005b60d5c9800c96c01258005b48d54d13542480125200c94402e1235a45fd6516f56457d4d14c0cb5f016d6c0cb57016d4c0cb4f016d2c0cb47016d0c0ea5b03a94c0ea4b03a90c0ca3b0168cc0495f01256c0495701254c0494f01252c0494701250c0393700e4d8039350124bc0c92e01248c0492201216c0b84f02e12c0b84702e10c0583f02e0ec0b8370160cc0b82f02e08c0481b01206803d6f00f5b804d6d00f1bc03c6b00f19c03c63da917f6945bd9915f6245300edbc03b6b00eda403b6700ed8c05b61032d7c05b5b032d5c05b53032d3c05b4b032d1c05b4300e9ac03a63d8496f60253d7c92f5b2430328ec05a3300e5bc0396e0125b40495f01e5780495b01255c049530125480494f01252c0494a01251c0894601250c0393700e4d8039350124bc0c92e01248c0492200e18b5206001206804d6f0135b804d6d01f1bc07c6b01f19c07c6301f17c06c5d01f16c07c5701b15407c5301edbc07b6d016dac07b67032d9405b6300ed7c03b5d016d6c05b5901ed5c03b55016d4c05b51022d3c05b4b022d1c05b4301e9ac07a6301e96c0aa5901e94c07a5102292c08a4302a8ec05a3300e5bc0496b0125a80496900e59c0796601258c0496100e57c0395d01256c0495a0125640495800e55c0795600e554049530125440394f01252c0394701250c0393f00e4dc0493300e4bc0492302e1234f57c01b5f004c7c01b1d006c6cd2514004e780139d006c6cd211434c37c016dc34b270d18d1345344d2498346250d1515348564d1d1f005b48d10d1343248012520039440421234036acf0d4805b420129a806a5a01a95805a4e0329280ca460169080ca3d00e4b40492900e49404921d00dc004a70 15 32767 7 127 11 2047 22 4194303
def cc_30_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xbabee41b60ed02aa2aa02a70668d9515d217209c026c11ac167117c8581d44725b090120107431c046c1151850113044810a201c30310003 0x38467e0279c809d6de0d5978247a026dfb8037a026ddb7f372016d7b6d35a026d5805b520129eb5f27601697803a5d00e95404a5200e8f404a3900e8d404a310225f80497acf45d8049720125a80696600e5580395501a4f80493d01a4f00493a0124e4049380264d8049350264d0049320124c4049300124b80492d01206aef018bb8063714580324d00e818de0d12ed018d749d004a6800e9900797cce85d00796c0125a00c964012582ec01800e552eb018ba80637947c0171c3783700129e003a74d709900c97c0125e00c9740125c00896cce4592e901800e97004a5000e5500394403a0637d67edf15977b472dc116b7a37eddcdd805b5edd8d5804a7ad6c9d805a5e00e97403a5501294804a390128e003a3500e8d00897e0125eb381760125c80395600e554049390124e0049350324d00492e0124b41083801206ae801800e5900e818dc51400e818016d100c93c02a4d00e81803a06371564016d100c93403a06004a3800e8d00393c0124e0039340124c00b83803a06004a3800e8d00393c0124e0039340124c00e8180128e003a3400e4f00493800e4d00493003a0637457e0175c805d6adcd59b7247adc118805c52036dfb6f37a036ddb6e372db4da80db66016d3404a7a0329d805a5e00e97403a5501294803a3d0128e804a390128e00ca3600e8d403a3402a5f80497a0325d8049720125a80c96600e558039550125340c94c00e4f80393d00e4f00492e0124b40481a03a06007944dad5f00695c0125435a07001252008944d641c358050d5c1836837c016dc3672700325f004970d581800b850d5418354060d951f005b48d90d13632480125200c944d4c1c00f8480124a00a92403a1c011a7c01e4b00492003a1c00692c0124800e870 14 16383 6 63 11 2047 22 4194303
def cc_30_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x97912b120b33f877c0cf609ea0baca7502e125be137816c0cd411a0225f9490a8b1d101972c2a8e4c2496091c4230217bc2c0848408820f080e40007 0x39947c0129e003a740325f0049780225d004970c200639946400e59003944c1c063a0676e7d5fb9e576e751f805c720171a405c55026da409b590129e80ca7601296404a5800e95403a5401693803a4d00e91404a420225f80497a0325d8049720125940c9640125640495800e5540395400e518039450264f8049320124b80492d0421600481ac1806004a6800e9900396c0125a0039640125830501800e97004a50032570049580225530401800e59303018c080639947ce60dc003a7c0129c00397c0125e0039740125c00b870c04063000180175939635801296003a5401e570049580325500b858bfc06008954bf8062fd0180175c005c70e4cdc00c97c01a5d2fc01800e5f00c96401a512fb0180264f0049380324d00e818e6d9fb9a67ae5d9db95672e515eb925760175b805d6d0171eb9147601716405c510171436d369e40d8783359df0d4773349016d0404a7a0329d80ca6e00e9b403a6c0129a403a6501298804a6101298005a4e00e93403a450129080897e0125e80c9760125c80396d0125a8049690125a00396600e594039640125740495a01a5580495501a5500394600e5140c93e0124c80492e0124b40481abe80600c96c0125a006964012582f901800e97004a5000e5700495800e5500495003a06011a74d0093004a3ce211cb8246adc916b8036ae38d9805b5edbcd6b8d356016d4b8834d0129eb6127601697803a5d00e95404a5200e8f404a3900e8d404a3101e5f80497acfc5d8049720125a80896600e55803955e304f80493d0324f00493a0124e40493802a4d80493502a4d0049320124c4049300124b80492d01206af8018de0d800c96c0125a00696401258006954bdc06003a5c0129400395c012560039540125400394402e1400e818bd806004a3c01e4b00492003a0c004a3ce211eb7b462dfcdab8a366016d7b6e35ae24d5805b52e20d3404a7ad809d805a5e00e97403a5501294803a3d0128e804a390128e38723600e8d403a340128c40797e0125eb3e1760125c80496a0225980395600e5540793e0124f40793c0124e8049390124e3861360124d40c9340124c8049310124c00492e0124b40481abd4062f4018016d700693c0264d00e818bcc0600394cbc806005b5ce04d537834c01a4f0049380324d004930bc406004a3800e8d00693c0124e00c9340124c2f0018 15 32767 6 63 11 2047 22 4194303
def cc_30_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xb401660aca0d940a4b94902920518387ef0e0614241067e8ef61de813c437880ef09b6a31d451c8a205363a5852d7854189e2924606f80c040e28007 0x66c4f3be0300124a3bf56eed158ba145de4d15404a6ad9c99805a4e00e93403a4501290804a3aef48d80796e0125ab4b1660125880495a01a5580394600e517bc13e0124ebbb1360124c80492e0124b40481ac7406004e7cee49f3b8270f315fbb257df315bbb3562f2d1fbca47df1d1f005c79e5d1d7c64720171c405c70e8117792455f10dfb80379f04dcbc0371ee8dc003a7d0129e403a750129c404a6ad9899805a4e00e93403a4501290bb717e0125f40c97c0125e8049790125e0069760125d4069740125c8049710125c00796e0125ab4a1660125880495a01a5580394600e5173213e0124c80492e0124b40481ac700631b018ec11500796cd245931a018ed55f3af454ed0dc00796cd20593190180129a003a6401a5b00496803259004960c6006003a5c01294005a4c0129000395400e51317018d1855316018ec0d8345154c5406185134eb80e3af566026d6404a6ad9099bad24e00e93403a450129080796e0125ab441660125880394600e5140993e0124c80492e0124b40481ac5006004a6ad8c99805a4e00e93403a450129080796e0125ab431660125880394600e5140993e0124e8099360124c80492e0124b40481ac4c063b3676ec95f805c59017163b1455eb115009b69026d67ab3580129eb6227601296404a5800e95403a5401693803a4d00e91404a4201e5f80497ad085d804972012564049580125540c95400e518039450264f8049320124b80492d0421600481ac4806311018e651f3a93700325f00497801a5d004970c400600c93c0124e00a9340124c00e8180179f805e7de6d5b7a85650171e805c79e911d805c71e9119805c65e7517805c52e9cda76e361dd0d2405b410129e80ca7600e9b404a6a0129a404a6803299803a6500e99004a6101693803a4d00e91404a4201e5f80497d01e5f00497a0325d8049750325d00497200e5b80396d00e5b00496a0125a4049680325980396500e59004962012584049600125680895600e518039450324f8049320124b80492d01206b0f01801a5b004968032590049600125630e01800e5f00796c03259003954c340600494002a4f0049380324d00493003a06005e7e0179f7a557de5d5d7a447e0171f7a446e0171a405c6201718405c5ae4515b6f379e8cdc40ca7e00e9f403a7c0129e403a750129c804a710129c004a6a03299805a4e00e93403a450129080c97e00e5f40397c0125e8049790125e00397600e5d4039740125c8049710125c00796e0125b40c96c0125a80c9660125940c9640125880495a0225580394600e5140c93e0124c80492e0124b4138720421c00481ac300630b0180171c3a13700325f006974c2806004a6800e9900796c0125a00c96401258309018 15 32767 6 63 11 2047 22 4194303
def cc_30_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f813e067c04f809d872b41f97af7f5a90b0156002b04558277d0ea11b4834884b7892110871d103a0070109530f8c1d082a404c209020a200248001 0xf6c8d1ed93000396c0092c0f795b802e2abdd36200b694f709b9ed133005a4e00b48c01652801ca300392900724a02e0a405c1400b82501904900517dff22dbf34577d28a6016d7c02dad805b5700b6a6016d3c02da5805b4700b686f9c96df2129bdf24b7b24860168ec02d1980395f0072b600e55c01ca980394f00729600e51c01ca180393b00b27400e4dc01c9b00393300725e00e4b801c9187c1220170be02e16c05c2b80b85301709e02e12c05c2380b84300906602e0bc05c1180381b914adf2155ae372b3c5e56300b8de0171ac02e33805c6300b8be01716c02e2b805c530076df174db801db5803b6a0076cf114d9801db1803b620076be00ed6c01dad003b578866ac00ed4c01da7804b4e00769b0f49ae18931c2725b8204a601692c02d21803a3b80647200e8cc01d1880396f0072d600e59c01cb180395f0072b600e55c01ca980394b00b29400e52401ca380394600728600e50401c9b80393600726a00e4bc01c970039230f624400e0e9ec01c003a6c0094c000e5b0024b40039640092c002e1819800c00c93c00927002a4d00249832f018009ad801a570024a83d4060009ad8f415e9e62bb3cc56679eacae6d1b402e34bd646500b8c2f54da5bf9b0b843596fa6a20129e9b513b003a6d0094d40129a4025343d32660074ca00e99002530805a4e00749a00e9140252100797e0092f4d385d8024b900696e0092da01a5b0024b50049690092d0f48598024b280c9640092c4012584024b000495a00d2ac00e51801ca2b3413e0092640124b80249680481a65c030ed55919680c39947c00b8e0de0dc0064be00497800d2e80125c19600c003a5c0094a000e5519580c3d067e79eaece5119402e2cbce4550136b20129e9b493b004a590074aa01693801d26803a4500948401e5f8024bd34d1760092e4012564024ac0049550112a800e51801ca280993e0092640124b80249680481a654030efcdc19480c005e7c78a6f8f0cdc0024bc0069740072c8ca00600253c003a7400948000e5f0024bc0039740092e0c9c060d38b63c90600074da0129a9e4133003a650094b4da095801cb680496a00d2cc00e59401cb200495a6982ac012528034a300492e00925a0120699300c39947c01b6f8f08dc0024bc00697464a03000e5519200c37867c78a6f8036dc1dc8be00497800d2e80125c19180c003964644030c84061dfabe3c347c7848e0ee05f0024bc0069740092e0c800600251c003a346662980125000649e0049380192680124c18f80c31e018 15 32767 6 63 11 2047 23 8388607
def cc_30_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e74e866872e393249824c12418a445021c6d1f6803385906c8064031858c0ba659222551006142d196806a63401a00b8c5c0017 0x800adcffd19802daa805b4900b68a02692401ca480394500b27400e4d801c9700992201709202e115fc9303db56c0072d8046581fca3600396c7ea2c000e4f03f89800392c009240fe04d1fca2f3f145200b69a016d1402c9d00393600725cfdc48808d363f52600072d8ff51b9f7a36bfd45e7e08a4016db402db4805b6500b6c2016d3402da2bfc26e7c24d2fec989fd130bf62600072dc00e5b401cb60039690072cafd058801cb080496000b27400e4d801c9707d1220170da02e1a405c3280b8617dc688fc91b1f69a23f12607dc4a0fb515804d24bec13a00726c00e4b804c9100593a00726c00e4b804c913f05667de8dc016d2402da4005b457d668802696404d24bea24800729201252001ca280394400b27400e4d801c9700992201709202e12005c2280c8447ca6c4f88d6802da53e125a7d04ac01693802d25005a4600b484f948f402ca500394600725a00e4a401c9280392101705a02e0a405c1280b8217b64a000e570024a83e536a7ba6a4f80969f312b005a4e00b49401691802d213e523d00b29400e51801c9680392900724a00e48405c1680b82901704a02e085ed91e004928007248f8d5b804eb1005c5d00b8aaf88da804d373e126a0134ccf8098802d27005a4a00b48c01690802ca500394600725a00e4a401c9280392101705a0260a404c1280b821 13 8191 5 31 11 2047 23 8388607
def cc_30_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1b300cc03147c503140c30adccb702dc0ae26b41ab0a84a7e8df417d01dc67605d41701584f610184057295c04a3472e1c001180304003 0x463242035400f69107cd120c11a3dd04800f6f9074dd003db6003b688386c800ed81ee01c006b547b6071068df001dbc4123740076e0022db20c9b2008b548304e101c8e001cbe0049707b407000edaa0b1b341534e00769a00e52401ca080393600726a00e0e805c1c006a600072d801f1ba09a3541246600f8c4012d2401ca280593a00726c03a12805c2442567e00baca0231f801e3d4224760078e400f19610a32004c5e0078bb078dc802dad003b4a80c69106c9fa0b93b005a5e00b4b801695a0a12a003a4e00749800e91a0892200595a0072b200e55801ca880394600728a00e4a401c9280384a7b209003a0a001d1a40f3688106a001a9b20713400da6400d4c000e8d00252640c37001b4f801a9e00353a40b27000f6dc036db406db2807b6200d6b401ad5802d27005a4200f47a00e8e801d1b003a3500746800e4b401c92c0856e00b8aa01edb803db100db5580e4cc01693801d1b003a3400724a03699806d32806a5a00d4ac01293802d25005a460094850148f401c9680392900724a00e48606ab7809d6b814ace02758c02e37805c6b00b8ce01718c02e2f805c5b00b8ae01714e049b540635200b6840369bc03d3700da6b8084d403699c06d3300da6300f4c402697c06d2d806a5a01b4ae01a95804d29804a4300948400e8f401cb780396b0072ce00e58c01caf80395b0072ae00e54c01ca580394700728600e4f401c9780392d8008d4ff5199fea2b3ff45500b6ba016d6402daa805b518044b2f80945f1924bde2410072ba00e56401caa80395100b27400e4d801c970801220170ba02e16405c2a80b8517e48a8f6c98001cb6004960 14 16383 6 63 11 2047 23 8388607
def cc_30_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0f0acc107040b826d04b40298ea40a54f9502540911192d64018435c1560458013c94f013c0481c630180050413044c00a240490004000 0xda7487e49800e8f003e3f003c7a8848ec00f1c801e35008c660098bc00f176191b942d36a00b6b400ed2a049a442b26a8804cc01697802d2d005a5600b4a400e93801d26803a4c0074950f892602124003a4601548a02a91001d21003a410074810c88f402cad0039590072ac00e54401ca300394500725a00e4a401c92803921007094f9c12006d3e43b36c0076d001ad9001db0006b548304c000e5b0024b03e603800b4b801e92001d2043423c00f6dc00ed8801dad008b5687069c00ed361a13542025200729200e50401c9b00393501d08400e0e801d2e43323c0078d401b1680362b005b4d009692016d14025a0c3326a83e4a400e53401ca48039450072820164e801c9b43425400f4910cc911f2824007c7e0078f50f11d801e39003c6a0118cc01317801e2ec3237a83c6c50a09aa1d133005a5e00b4ba01697002d2d005a568724ab0dc95002d29003a4e00749a00e93001d25007a4900f49000e91a1b122c3524400748400e90401d2043223d00b2b400e56401cab00395100728c00e51401c9680392900724a00e48401c253e404800d8d90c1191f1824006d7c0134f801a9e004d3a006a7000d8c801ad2004da23e204800d8c800e9300352442c2440074810608f0024940039247c20900169721512a003a4c00d4910a491001d203e004885ecfc0279c802eb6805d650118fc00f1ea1723b003c720078da00f1a803633003c6500d8c801317801e2ec2d37a0134fd0ac9e804d3b42827200b4bc01696802d2b005a5200749c00e93401d26003a4a00d49201a92001d23009a4501348800e90801d20803a4000b2b400e56401cab00395100728c00e51401c9680392900724a00e48401c253df04800d8d9099192041a43de04800d46801b5f2121b842327c8244e90749b20c932005a4c82c48803a0a0036b7007d620116c401ad6802da5008a6600d4bc01693801c92808b54 14 16383 6 63 11 2047 23 8388607
def cc_30_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8824684067026681668065036500640261066100610060025c875c015b815a0359815686568056805680530752025102498f27c4200f03b90282028000050000 0x8d6ced1a55f802e2c805c5800b8ab19115003dbf003b7a8926ec00edc801dac803b580076ab180d50025a7003b4d0134d20269662f92c009a3900746200e564024ac0039550072a801652801ca480394600728200e4d801c9a80392e01324403a16001c1d3e9038007ade00f5b801eb6807c6f00f8d601f19c03e31807c5f00d8ba01f16c03e2b806c5500f8a6016dbc02db5805b6900b6ce016d8c02db0805b5f00b6ba016d6c025ac805b5700b6aa012d4c025a8805b4f00b696016d1c02da1807a6b00f4c601e96c0552c807a5300f4a202292c04521805a3b00b46600e5bc01cb680396b0072ce00e59401cb180395f0072ba00e56c01cac8039570072aa00e54c01ca880394f00729600e51c01ca180393b00726e00e4cc01c978039238b68f001b1d22aa2a45b57c00d8e9169190036364544608b0af801b1b229a304572700072f80125c22aa364542608a6ae801b1f002da444b34400929000e5100742400b8488a2af801b5f001e3e006c7400d8d800f9e001f3a006c6c89c4e000e5f0024b844c47c00b69112cd122512400494800728803a122029b800da6480a6f02084c21f9b54243520074d401a9680352b005a4e00b49401691802d2140523d00726200e4b401c9480392500724200f5bc01eb7003d6d8b88de01b1b62ca35c5646700d8cb14918e2822fc4f45b89a8af12514c02db7805b6d0096d6012da402db3805b6500b6c6012d8402daf805b5b00b6b2016d5c02da9805b5100b69e016d2c02da3805b438904d70109a623931c462618844b70f094e17125c2224300b4760168cc01cb780396d0072d600e5a401cb38039650072c600e58401caf80395d0072b600e55c01caa80395300729e00e52c01ca38039430072760164e801c9b80393600726600e4bc01c97003923102244022d88035ad005b4a00f4dc0229a804533007a620074b401693802d21006a3d00725a00e4940741500b82800dade01b5b8036b5808d6a00dace01b598036b1807d6200d8de0231a803633806c660078be00f17801e2e805b6f00b6d6016d9c02db1804b5b0096b2016d5c02da9804b5100b696016d2402da3805b410114d602298c0352d806a5900d4a711094403525806a498424820168ec02d1980396f0072d600e59c01cb180395f0072ba00e56c01cab80395500729a00e52c01ca380394500727600e4dc01c9980392f0072470fcdc001d3844136c0076d001ad9001db03e8038 16 65535 7 127 11 2047 23 8388607
def cc_30_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8275c1ce27341cb0af4ebd02e83b906e01b706d81b30e51f920a2c751e94014d0d20548010c542050024000f822a50a802904a011450014 0x41867c8fe4f800e9e00353a003a7000d48800e5f008cb83fc02800d8d91dd5f23e9be003b7800d6e800edc0035aa00397c8e02e0fec0e0024a0003a4000729801b192061a4003b4000b4b91ec95001d2640b2488f448800e90001c9e085130007258012481fd024006b5c8f06a8fe40e0024a0004a4c007298fe00a2398a22c71347ee0711dd5ba362b1005c5d00b8aa01edb801db544e3660076c400ed7401dad006b560076aa01ad50025a7003b4d00b49b1d891401d1ec752398e846a00e8c402ca500394900728c00e50401c9b00393500725d1c848801c1d3f603800d6a8fd40e001dbc006b7400d6a80469f23813800397c7e807120d5fa34abec8356e8d6ac40171f402e3c805c7500b8e201717402e2ac8237e0076fb200df001dbd003b790076f001add801dba806b740076e400edc401db8007b6e0076d5134d9801db1003b5d0076b401ad5801daa806b5400969c00ed363f13f42b2798f84e51e49c63893840a23900746200e5f801cbe80397c0072f200e5d6378b90039710092e001652801ca480394600728200e4d801c9a80392e10624400e0e9f981c3f20388d08a918cd51f881c46d57c8ce8a9188d52361383f003800d6d800eda2351b2003b607de070fb80e2341303ed038570268fb00e233ab3007b6e0076d512cd9801db146634e00769a02696404d1c803a318ca29400e52401ca300394100726c00e4d401c97009922007074fac0e2319300039448c4acc01b1b801e35003c660078c4012d28025a4809a5901349202690401ca300394500b27400e4e401c9b00393100725c02648a3082500b84800f6dc00edaa251b3003b6200969c00ed3401d1e809a3901346a00e8c402ca500394900728c00e50401c9b00393500725c02648801c1d3ea038 14 16383 6 63 11 2047 23 8388607
def cc_30_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8088ff09fa13d487a80f501da43ac27580eb01d213a407306d73d5b5251949049200f8b1d862360460084210801c9219803008504080810000080000 0x4a147800f8e127d1924e9b20049600170c00124e005c1c007c6e00f8c5274d9802db2c9c34e00b69a0124e402498c9a57c00f8f92651a003e30005b680072f80125c0084380049609260c00135b007c3049346c01f2d801258002eb7005d6d92e8dc01edb803daf49635900f6a5254d464a0b70049690092c4012584024b04920620210c12e11bc03e374b646b96a8d52c919e532334a246300f8c5278dbc02db5c9b36a9306cf244d9802db1809a6b0134c602692c04d24809a430134820268ec02d1980396f0092d600e59c024b180394f00729a01252c024a480394700728a01250c024a080393f0092760124e401c9b80493300926200e4bc02491ce446f9c08d734919e66a31809b6b0136c6026d2c04da1803a6f0094d600e99c02531803a5500749e01292c01d23804a4300747e0128ce650b74ba16600b29d24051804c9f00492e007ad921115001eb5003d669128d521119801e2e806c5500b6ba012d6402daa804b5181c4b323494618124c262410072ba00e56401caa80395100b27400e4d801c9708712281e69000e9320712400aa44007481008122442bd483576906acd21959402e36805c6900b8ca01718403dbf003b7a8a06ec00edc8035b7003b6d00d6d800eda801db4803b6891c6cc00ed96461b2003b620076c200ed8001dad006b5600969c00ed3645934c2826185e4b30949460691c803a310072da00e5a401cb280396100b29400e52401ca300394100726c00e4d401c970861220070750040e236ab2006b6c9126c90000e2439be003b7800d6e800edc0035aa4182700072f80125c1ff81c48867e90caec01719402e2c805c5500f6fc00edea279bb003b720076ca022d9001dac803b580076aa022d50025a7003b4d0134b20268e401d188039590072aa01652801ca480394600728200e4d801c9a80392e01324400e0e9ff01c47826000d6b9210d523b9383fd038007cf801b1b23f93e47d270007ad200f58403636803c6500b6da012da402db2804b619024d302c98401cb68039690072ca00e58401c9c803931 15 32767 6 63 11 2047 23 8388607
def cc_30_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07a0fd01cc7974490a289101802352da80d40584ac01504a805402a013089804c024092008431c98e006823400650300180003 0x4be47c00b8e127cdd002f3e008c7c9786d8016d8001cbe0049700210e1324dbe641b6cc536b00b6d3308d9e531b2cbf36300b6c2022d7e5e9adcbb3570116a60269ac04d34809a630134c202696c04529809a3b01346600e5bc01cb680496b0092d200e59c01cb28049630092c200e57c024ad8049590072ae01254c024a880393f00927600e4dc0249980392f00924601258005c304b747800f8e127d1925c9b24a536496eaf92c55d24b23a007b5c9428db2651964f9b34b136500b69c0268e404d1880393d00927200e4d402498c9a57c00f8f92c51a2522304b437c9664e000e5f0024b801087095a4c001258256a364aa16c0092c12a0180026b64aa1600134d92a0980024b04b156e4c8adb2c11ba579b74ae36d0134dc0269a656131009a619564c12a45b801cb68049690072ca012588024b080496094e0c402e182529b6007d7c948ae92551d002db226435c00b69928c8e00249c003934021071280980024b000b860 13 8191 6 63 11 2047 23 8388607
def cc_30_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb27ac0e617902dc23604cf27381ce03380cb0f107a18e50d94023087c4162458012cd23a0803152c5011400404100040007241c00604006 0xd4bc00e97401d2a804a520112cc01a55a4d0a300993e00925c0139f26ea3e4a917492826803e1c003db64d607000bada01edb404d34809a610072da0125a401cb280496195a8d92a85b0024b04d5060932af92c11b25e1be4d92700092e12a45b0024b000b8709a80c124c5126a9300049600290d935d5f007d3e004a709ac2f93505d002ca649214400bcfc0179f66fabf4de57c0118fc0231f404637005c690118c401718404dbc809b719b84fc00e9f401d3e004a790074ea0129c802538804a700074ab36c5fa6d0be4d817694c2e801e5ba5d8b300594e00b29926051a488a200993e00925d34c1c808438005c6a0118cc00e9740252d006a560074aa01e5b8044b300695e00b29c01651804c9f00492e0074aa01e5b8044b300594e00b28d3404f80549b00492e00b8d402319803db7005b5500b6a8016d3804d1c809a310072aa00e4f40249d00493900b26c00e4d401c9a00493100bafa0175e8046bb005d750118fc0171f402e32cd146400b8bc01717402da5009b4999e690016d1802da0803a6500749a01292802524804a4800b48c00e91401d22004a4100f2fc0225d802caf00595600b29c01653002ca34ce14401327c0124b802c2501084800bada01edb803db6807b5e00f6a40269a404d3080396d0092d200e594024b0ccc0620170c001edbc03db5807b6700f6c601ed7c03dae807b5b00b6b201ed5e659aa807b5300b6a201e9ac03d31807a5b0134b201e94c03d28809a3b01346600e5bc024b58049690072ce01258c024b080395f0072ba01256c024ac8039570072aa01254c024a880393f00927600e4dc0249980392f0092460175f2639bc4af37400badd2f8daa5e1b34af35693e6aa02696404d2880395d0092b200e554024a8cc135498e8f80171c24f9ba4c636400bcf93115f00463e4af36c9806c130c9c001cbe0049700210e1304db002e3c4c047495c6f8022d500249c003934 14 16383 6 63 11 2047 23 8388607
def cc_30_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x998732066404c808fa71f02342c6418a891502222440188011002027b62962a6c501880adcd5b80b701681a1ae29e6492860c8c00141020200ad8005 0x55364fd26000b4680168d0045b7008b6200d6b401ad5a7e9354fc26600b49c0329367d922805a4200747a0168e801d1b003a350074693a85a801cb300393d00726b3e49b001d34003a649e64c002e0a005c24003d7c01baf000f5d27bab84f525401949800e8f005c1400b82800f4dd3cc9aa79133007a620094b4012958065234f124501947b3a45a801cb300392900724204e0a805c14003e7e9fecf400f9d805739003d6e009ada0331b401e34803c6500b8c33f8de801db14fa36000b6840229fa7c13d4f62760114e400e9b806d3680da6c0074d400e9a401d34003a660074ca00e99001d314f42619e04c001a9680352b005a3d9d02f400e5d801cac80395100725a00e4a401c9280392100f8dc01f1880262d004c560116dc022d88035ad006b5600768c00ed1406524ce92410072cc00e594024a680494500927a0124d4064254ed14c0116c401ad6a751a5007a6e00f4c401296a749254ec24600747a00e59801cb280493d00925b3a8d8001d344e9260007ade00f5b801eb5803d67007ac601f58803637806c670078be00f1780262e808b6f0116d6022d9c045b1803b5f9dc6ba00ed6c01dab803b550076a601ad2c035a3808a6b0114c600e96c01d2c803a539d64a201a92e7411d80ca330072ce00e59801cb280395f0072bc012574024a580494700927e0124ec0249b80493300925e01248c01eb7803d6e007ad74955a801eb3803d66007ac748d58803637806c670078be00f1780262e808b6f0196d7470d9c045b1803b5fa326ba00ed6c01dac803b570076aa00ed4c02da8806b4b00d68f4489ac04531803a5b0074b200e94e80128806a4b9de4760328cc01cb780396b9ce2d400e59c01cb300396300729600e52401ca080393f00727600e4dc01c9980392f0072460175b8045b5008b6693e6aa02696404d2880395d0092b200e554024a8805e7e00bcfa0231e802e3c808c7600b8e202319a71232809b690116c200e9b402534803a650094c200e95403cbf00897600f2dc01e5b0044b34e516400b29d27851804c9f00492e00daf800e9f0025384e317c93e2e80165324e8a200b87093e6cc016d3804d1c809a3100727a0124e401c9a804931011afc0175f402eba805d729c48ec0171d402e2f005c5d013692016d0401d32803a4d00949200e9140252080797e97a2ec01657802cae0059569362a801653802ca60059469c22880264f8024974dd27c0094e12c05d24b8a24d7070 15 32767 6 63 11 2047 23 8388607
def cc_30_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c81321e05840807920b8e9623ac405688ad01580a9083e507b04f601e8139106e10dc0180e2d0c5a00b40130e238a41188200f441e022f340b50005 0x511360a3c4d800e9a001d3250f26000925000e49002f3f005e7d007afc00f5f401ebe52257a007af34695e001ebb003d75007ae94855c801eb8d1f570007adc0235a801eb3007d6200d8fa01b1d401e2f004c5d0116fc022df4045b7005b690116c4016d84065ae803b590076aa016d44035a5006b469f04f34749c401d2cd0e2510072fa00e5e401cba8039710112d400e59801ca48039410270e403e1c00463300cc650098b4013158045b7008b6200d6b401ad58045a3008b45a364933cc90401ca480394102709402e120036b7806d670118de01f1b806635d1a46a0198ce03319804631807c620098b60131680362b804c560116de022db802db580cb6700b6c6022d8802dad806b5a00d6ae01ad5801da3803b4600768b4609ac04531806a5b01949603292406521cf02410194760168cc01cb780396b9dc2d400e59c01cb30039630072b600e52c01ca480394700728600e50401c9f80393d00727600e4dc01c9a80393300725e00e48c0642500b8480154b80329600552a4f325000b49945091005c2c008b4ca2e4e802293001d1e003b480158d800f1a001e32515460a286d8016d8001ca6004940007cfc0239e801f3b007e72007adc0135b68c236803c690078ca017184045b9006b5a9fc69400e9b80553680aa6c0074d400e9a401d34003a660074ca00e99001d31516261a164c001a9680352b005a4e9f049544c91802d21008a3d0112f400e5d801cac80395100725a00e4a401c9280392100746801e912889b851027c9e64f140c9d287938005a4ca0448803e1c0045be50937401149801e8f0045b1006b5a9fa69402299a84932804a5a0094ac01693a7992550c24600b4840228f401c9480392100daf800edc0045b0007a7ca124d002298284ab7008d6d0118dc01b1b6841b6805b69a066ca016d8401d31003a600114a401a92a7e11d00396d0196b93c4d5006526005a3c01f05000ed627d9a4005a5c9e249003290001cae006c6c0074c000e5b005c30007b6000f8dd4111aa81a33007c6200d8b4032daa811b34f134e01969b3b05a801cb300394e00729a01b5bc036b3808c6f0198d743919c04631806c5b00d8ae022d88035ad4fa34a0114de01e9ba86935d0b26aa144cf41c99804531807a620094b601296806527805a4ea0c4973c092a82923d0124601948601690801d1e80396f0072d73ac5a801cb38039660072c600e56c01ca780394b00728e00e50c01c9ecfd35001b4b80229600452a4f3250 15 32767 6 63 11 2047 23 8388607
def cc_30_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd1f9a033016600c3a351daa00d400a58b4a0694050c798272f065e047d08e851d023a0440d8801100200835aa51e66fd0b2b07fa0c8c160c2c00016 0x53d34a00f4dd5009aa9f933007a6200d4b401a9580252552c23d0092d54ec59801c9680492900724a0124869e9a8004a50007adc0135b401db7003b6200f6bc01ed4801da5003b460074dc00e98803525006a4600947c0128f69489cd3b1310070c401b5bc036b3808c6f00f8dd5391aea623554b467a8c8cc02318c03e31006c5b0078b400f15c01e2b008b6f00b6d7510d9c02db1805b5b00d6b401ad5c035ab004b4f00969c012d36a1935808a6300d4b750892e95924d41243a7c4834f08ec02d1980396f0092d60125a801cb3d3a1660092c600e55c01ca780394d00728e00e514024a180393f0092760124e401c9b80493300926200e4bc02491804a34a706900169329b924011a4400b4800128d0036be5353700234f94b89e008d3a5342700210e14c4da808db3005b4e02369a046d1402da1008a6e0114c401a9680352b005a3d0094740128d80251a804a340092d54a85980249480492100b468022d88035ad53134a0114cc04699401d2d003a5600b49d4b892a98123005a4201147a00e4b401c9281882a01705000e95005c14007a6ea5c4d54b499803d31003a5a0074ac04691808d22d2c23d0092d54a459801c96803925007adc0135b401d31008a5200d4954a88e801cb100795e0112ba04655403ca900394aa522740464d80249680386200dade01b59c04637d3646ba668ce02318c0362d806c570116c401ad6a991a5008a6f00f4dc0469ae97935011a670234cc02298c03d31003a5b0074b404693c02d27011a4ba5649404691c08d23011a4300b4840128f401cb780496b0092d400e59e940b30049630072ae00e53c024a58039470092860124c4036b7806d670118df5d11aeb4233808c6300d8b601b15eb21b5808b6300d6b7574d2eac1a1803a6f0094d60129a801d33d562660094c600e97401d2b803a5500749e01292c01d23804a4300747e0128cc024b7d5316e0092d60125a8024b3d4f1660092c601258801cab8039560072aa01253c02ca700494b00929401251e9c8a30049430092840124fe9389f00493300926401b5bc036b6806d6700daca00f19c01e33003c650098b60131680362b804c560116de022dac045b3808b6300d6b601ad5c045a7d1a34d011696016d24045a3808b45011686016d0404535808a6300d4b602292c04524808a43a164833fc8ec0651980396f0072da00e5ac01cb38039650072c600e56c01ca580394900728e00e50c01ca080393f00727600e4dc01c9980392f00724600f1b802e35003c660078c401b1680362b007b6e00f6c401ad68035ab007b4e00f69a02a9240552080796a0072cc00e53401ca480394500728200e4e401c98806d6f00dada01b59c036b2803c6f0078dc00f1b40262d804c5a00d8ae01315803db7807b6b00f6ce01ed8c035ad806b5700f69e01ed3403da5805b4900f68f490d1403da1805b4100f4d601e98c0352d807a4b01549201e90c03d2080aa3b01546600e5bc01cb680396b00f2d400e59c01cb30039650072c600e56c01ca580794a00729200e51c01ca300394300728200e4fc01c9d80393700726600e4bc01c9180784a01709000f1d006632008b7c01168804e1c005c24003c7c0116f804e1c001e37005c6a0078cc00f1880262d004c560116dc022d88035ad006b5600f69a00ed2401da2803b41a4049343c904044b50039660072b200e54401ca4803941 15 32767 6 63 11 2047 23 8388607
def cc_30_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3073da67a04d879b012a320153f43675ece016cc1fb83c8a7804e430fb41d863b0052908c6118022044400841082210001040104010401040200001 0x11a54a7a4980128f2b1a3d005c520116fd584deaaf9bb008b7200d6d401ad9802da6804a7aaae4ec00e9b401d32803a3d00947200e8d40251880a97e0092f55485d8024b90039660072ca016578024ad53c1560092a4012536990a655e13e00927b4ac4f00249d0049390092700364d80249a80d9340092640124c402498006d7c0094f000e9d2ae0be004978aa22e80125c002da5007a6eab44d554499803d31003a5a0074ac012928024b500c96600725a00e49402e2d008b7e00b6f556cdd802db9005b6a00d6cc016d340253d00ca760074da00e99401d1e804a3a0094720128e002d1b003a350074680128c4054bf00497aaa02ec0125c801cb300396500b2bc01256802cab00495200b27c0124f402c9e00493a0092720124e002c9b004935ab22680124c802498804930a542794a44b002490003d6f007adc0135b401e37803c6700d8be01b15c01db7803b6b0076ce00ed8c045af808b5b0116ae022d4c035a5806b470074d600e98c0452d808a5300d49755c8ec0651980396f0072dc0125b4024af80795e0092b601255c024a980495200728e00e51801ca280493f0092760124e80249bd3a1360092660124be9409700492300924400e18802eb6804d69009aca01358403636806c6500f6dc01edb403daf007b5200d69401ad180553480aa610072da0125a401cb28049610092b401e55801c9e803935aaa0c402e180026b7804d6e009ada01b1bc03636806c6700d8ca00f17c01e2e806c570078aa01edbc03db5807b6700f6c601ed7c03dae807b5b00b6b201ed5eaa1aa807b5300b6a201ad2c035a3807a6b00f4c601e96c0552c807a5300f4a201a92c0551d80aa330072de0125ac024b50049690072ce01e598024b18049610072be00e574024ad80495a0072ae01e55801caa80394700727e0124ec01c9b80493300725e01248e989bc008a7ca5c4f00369d004538003c6c0114f80169e2a893a005a7000925000e490026b7804d6e009ada01b1bc01e36803c670078ca01b17c0362e806c5700d8aa022dbc045b6808b6b00b6d2022d9ea31b2808b6300b6c2022d7c045ad808b570116a601ad2c035a3808a6ba5e4d202298c04530808a5b0114a601a92ea911dd502330072de00e5b401cb38039650092c600e57c024ad8049590072ae01254c024a880394700727e0124ec01c9b80493300725e01248c046be54a57400f6b80231b6a2a32806c5a00d8ac022d9aa51b2806b5a00d6ac016d38025a5004b460096855348e6a011880393d00927200e4d402498803d7c00f8f95291a004630008b7c0210e000f1b00463654a56e011ada0231b801e36803c6c0078cb525188045b7008b6d00d69401ad1a97134d482610072da00e596a383100b86000daf801f1f00263c004c740098e15151a003e300108700154b94b89600552a540250a586a0046912961ac006c6c 15 32767 6 63 11 2047 23 8388607
def cc_30_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xc001723a8d64d128f2d0175ced38857100d04945727844f00971d2a1254041a47b20f601ec03c84731881990001d0c35141b40283050004180800004 0xbadc0175b403e37007c5e0198b201f14806628809a690134c200e5b801cb6803965afc2c404e188066b7807d6e019ad60335a8066b3d7f566019ac601f588065b7805b6b0196d4032d9ebe9b3005b630134d602698c04d2d809a590134a602694404d1d809a3900b4660268c401cb780396b0072ce00e58c01caf80395d0072b600e56401cab8039550072a600e54401c9f80393d00727600e4dc01c9a80393300725e00e48c02eb7005d6d0116d4016da4045b3005b610116ac032d5404d2c808a510072ba00e56401caa8039510110ba02e16405c2a80885100badc0175b4045b7008b6d0116bc016d64045a9005b510134d202698401cb68039690072ca00e5840643700b86d0190d802e1a405c3280b8620170c202e182bd9af80cb5baf46ae032d4c04d2d809a530134760268cc01caf80395b0072ae00e54c01c9f80393b00726e00e4cc01c978039230170be02e16c05c2b80b85301707e02e0ec05c1b80b83301305e02608c01c0dd9046eb188cd628dbc065b5d833670196c6016d26be1a2809a6b0134c602692404d1d809a330072de00e5ac01cb38039630072b200e51401c9f80393b00726e00e4cc01c97803923af20914e05329b89e00493801b2680124c002e2d006c560096dc012da8045b3004b620076b400ed5802da7004b4a00968c012d0a9b91cd762310092d402259801c9e803935011afc0175f402eba805d7200bad401b5980463b005c7500b8d401b19802e2f005c5daee692016d040253d008a760074da00e99401d26804a4900748a01290403cbf00497a0112ec0125c801cb300396500b2bc01256802cab00495200b29c01253402ca600494a00929201252002ca3004945aea288012508024a0804940a6c27c0124c8036be004978a922e95b01c00251c003a34a6a2994d04f00249c5721340092600139f2b5838005d6d009ad2013594026b0803c6d0078ca01edb4025b4804b650096c201ad28035a356f269a684c200e5b401cb280495a0112ac0139f2a2abe003c7c0118d9525180045be00b870ad40c000f1b00a436008d7cad8ae15ac5f0024bc56a1740092e00179f802f3e808d7e00dafa01b5f0036bad735720118fc0231f404637005c690118c40171840362d006c56ac26f35c4dc401d3e804a790074ea0129c402535008a660074ba00e956b80bf00497dadc2f80125e8024bc804978ada2ec0125d6a30ba0049720092e20125c003cb700496a0112cc01258801cab00395500b29c01252aa20a3004942a6627c0124cab48390108700074b8012942b38ae0049580152a8012540045a6011a740114980128f005c14008c7200d8d558d168035b5006b6600b6bd584d6ab31ab005b5201169a0129e80453b003a6d0074ca00e8f40251c803a3500946201e5f8024bd0089760092e400e59801cb280595e0092b550c558024a956513e00927b4bc4f00249d00493900927002a4d80249a80a9340092640124c402498005b44a6227802a4d0035b252e13c0092715884d00249800b838ac02f80125e006cba004970 15 32767 6 63 11 2047 23 8388607
def cc_30_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bc045a0a1a26eb447148b8a01b61ec3305c4aac835561c95ab3b9e9c234b9505b032a469441c7a50380a158d0a60c481620870fc107218350809a20441022000f04000f 0x1678d4002528003d6e009ada00edb801db1003b5e0076a401ad28035a3003a6e0074c401e97803d29008a4a01148c0128f80251e80a93901526200e18803eb7808d6b011ace01f58c01e37803c6e00b8d60171a943a33805c6600f8c600f18ad422f808c5b00d8b402315c0362b5a745300f6de01edb802db5a8736700b6c601ed8ad31af805b5b0116b4022d5c045ab005b5300969e012d38025a680aa6b00f4c602296ed1129da124bb3049368090ecf920d9d23b00b46600e5bc024b580496a0072cf67059801caf80495b0072ae01254c01ca780394d00929601252401ca380394500928601250401c9f80493b00927200e4dc0249980493100725e01248c02da700ab4d01568a016d0803d37007a620114b402295802d1e804a3a00946c0128d40251a00496a0152cc0124a402490803a6e0154d402a99801d31006a5a00d4ac02a91805522d9923d0092d402a59801c9680492900724a01248403eb7808d6b011ace01f58c03e3780ac6b0158ce01f18c04e2f808c5b0118ae02714c03db1008b5ab3469400e98c01d31009a5f0114b601a9680452b806a560134a602a93c02d2700aa4bb3049402a91c0552300aa4300b4840128f401cb780496b0092d400e59c054b300395f0092b600e55c024a980394f00929600e51c024a180493100924601248402eb7005d6d0118da02319403db7007b6d00f6bc016d6403da9005b51011694022d180553480aa610072da0125a401cb28049610170c402e18405c30008d6600f8dc02319802dac808b450114b2026924024a480394501709202e12005c2281484400fadc02315403db100eb4a00f4dc02299802d2700ea4600925200e49405c1480b82801704a05209003e2f808c5b0118ae01f14c03daf80eb5bb2c6ae01ed4eca9a7808b4b01168e03ad0c0552d807a5301149765090c0751d80ea330072be01256c01cab80394f00929600e51c024a180393f00927600e4dc0249980392f00924600e14c05c2780884b01108e02e10c05c1f80b83b01706e02e0cc05c1780b82300902601f5bc046b5808d6700fac601f1bee6235dca46700f8c771d17c0462d808c57b8a8a602adac03db1808b5bb806a76f0d2edd1a1803a6f0074da0129ac02535003a67b6a4cc00e99401d2f804a5b0074ae01294c01d27804a4b00748e01290c01d1f804a330072de00e5b801cb680495f0092b6012568024abda91560092a601253c02ca700494b00929401251ecd8a30049430092840124fecb89f0049330092640124bc0249700492d00903564c06002eb5007b6e00f6c401ed7803dae809a590134a200e57401cac8039550072a204e14805c28007b6f00f6d601ed9c03db1807b5f00f6ba01ed6c02dac807b57b226aa01ed4c02da8807a6b00f4c601e96c04d2c807a5300f4a20268ec04d1980396f0072da00e5ac01cb38039650072c600e57c01cae80395b0072b200e55c01caa8039530072a200e4fc01c9d80393700726600e4bc01c91805e7c0196f1608dd002eb4d823660196ca032d6ac31ab009a690134c200e5b401cb48039650072c200e4e401c98805e7c019af9608db0065b000397c0092e003e1c2c79b7d8e36d0196d6016da6c69b3d7f3650196c6016d84045af80cb5bb0a6ae022d4c04d35809a690134c602698404d2d808a530134760268cc01cb780396d0072d600e5a401cb38039650072c600e58401caf80395d0072b600e55c01caa80395300727e00e4ec01c9b80393300725e00e48c02eb480cb650116b4022d5804d34809a610072da00e5a401cb280396100bcfc0179f403e3f008c7600f8dc01f1b00463358b4640116f4016de4045bb005b710116cc032d9402da480cb450134d202298404d2480396d0072d200e59401cb080395900728b5ec12003dae0138700170a00175a803dae809a590134a200e57401cac8039550072a200e52409c2900b850019af9618df001cbe00396cb002c002e1c009c3000495001f0a00179e2c31be005b700072d801258007c30580474afc68800e5f008438005e7e00bcfb6251fac423e587476afe8e801f1bac2a33008b7e0116fa022db802db4808b6200b6c2016d2402da400cb45afa6880269e404d38809a490072fc00e5f401cbe0039790072eb6105c801cb88049700072b200e51409c3900f870af409160458009c3058136c0072d80335b8066b6d8236e0196da0269a404d3080396e0072da00e5b001cb4803965b002c400e58409c3100b860 17 131071 7 127 11 2047 23 8388607
def cc_30_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1075f0e676494e7ed0fc05f413d846bbe9fe13e027c047a085290809b9636826b08ca31940300a27e446207850c8a19003008600090c10081e0800f 0x5b44b7e26803a0600552a59e24c00947802b1eadf231005c5200f6fc02ade8055bb007b720116d4022d9802da6803a7d0094f402a9d801d3a803a3d00947200e8d40251880397e0072fa0125aad60b300595e0092b5674558024a900494db342996f44f80249ed9813c0092740124e40249c00d93600926a0364d0024990049310092600124b80249680481a01d030016d2801d37005a6a00b4cc00e9880352d006a560094940125a8054b300392d00925200e49402490805c5a00f6fc016de8055bb005b7200b6d4022d9802da6803a7d0094f402a9d801d3a803a3d00947200e8d40251880397e0072fa0125aad50b300595e0092b4016558024a900593e00927a0164f00249d0049390092700164d80249adbb1340092640124c40249800492e00925a0120680740c01386001f0c004e14009d2e813a550152b202a54401e2f803c530116be022d6c045ab808b5300f69e01ed2c03da3807b43b724be03296edc12b80ca5300f49e01e92c03d23807a4301147e0228ec0451b808a330152b602a54c03ca58079430112760224cc0549580a923b6e0a400f5bc01eb7004d6d0078de00f1ac01e33803c6300f8be01f16c03e2b807c530076de00edac01db3803b6300f6be01ed6c03dab807b5301169e022d2c045a3808b430074d600e98c03d2d807a5301149602290c0551d80aa330072de00e5b8024b6db616c0072be00e57801cae80494f009296012528024a38089460092860124fc0249d80493a00926f6704d80249980492f01525c01248c0249100386200903401f1b803e31004c5a0098ac01ad68035ab006b4600d68b6d0926d692080496a0112cc012524024a0db304a01709001f1b80362f005b5900b6a201ad140352c809a510092d4022598024a480494000dadc01f58804e2e806c5500f6c401ad6ad71a5007a6e00f4c401296802d275ad24ab6048c0169080351e80496a0112cc00e4f40249480492103105402e0a002d1a004a540170516b8d8006d36006a6800d4c96b49800352a5ab26c00b4d001a99002d30006a54007ade00f5b8036b3806d63007ac401b1bc03637006c6700f8c401317c0262f004c5d00f6de022dac045b3807b6300d6bf6c8d74035ad805b5900d6ae01ad54035a9805b51b6269a01ad2c035a3806b450114d601e98c0352d806a5900d4a76bc94403525dac23bb5446600e5bc024b580496a0072ce022598024ad8049590072ae01254c024a880494b00929200e51c024a080393f00927600e4dc0249980392f0092460231a00362a008b540210b002359004632006b5c00b698012d1003634004c5800d8a8022d500842c0049400118c9694972d212a005a4cb464880420a2cc9a800aa44b326b1678d2803d37005a6a00b4cc01e9880352d006a560094956648f4024b500a96600725a0124a401c92804921 15 32767 6 63 11 2047 23 8388607
def cc_30_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a8344c121326ff15780f3c001df02ee8272c935a799a26c58f5d0bae20d6120992f3be19b650b44e59022254912007d182ea0148586e6c370017090b4083a40003a0000 0xf8ac022926ef89d00393600725c026489aa09d00393600725c02648803eb3007c6e00b692032d22f01a2dde3440114b2026926ee92400394900929000e51401ca235313a00726c00e4b804c9100b8490170900175b802eb6807c5d0118aa01eda802db4807b6600b6c201ed58065aa80aa5900f4a200e57401cac8039550072a20324e801c9b00392e01524402e16402eb7005d6d0118da02319403db7007b6d00f6bc016d6403da9005b51011694022d180753480ea610072da00e5a401cb280396101927400e4d801c9700e9220190dc02e1b4064360048690170ca02e18805c3080b860bb24c000e5b0024b05d856600f8dd75d19802dac808b450134b202692401ca480394501927400e4d801c970099220170aa02e12405c2400b84501908801f5b8046b5008d6600fac40231a804633005c5e00b8ba022da8045b3005b4900b68202296407528808a4901d48200e57401cac8039550072a20324e801c9b00392e01d24402e1740442c8088550170a202e13404422807b620116b403ad280452d008a5600b49c03a92805523005a4200f47a03a52801ca300392900724a00e48405c1680a82901504a01208403db5008b5200f4b402295802d27007a4a01d48c01690803d1e80e94a00728c00e4b401c948039210170520235b8046b1009c5d0118aa022da803d37008a6a0114cc01e98802d27008a4a01348c016908074a500394600725a00e4a401c9280392101105a0260a404c128088210114c000e5b0024b000ad6e01d8aa022d88075a5007a6eba24cc0169380752300e94a00728c00e4a401c9280b82901705002e094064125e845fbce8b778515eee229ddb35f0196b7768d5c065a9dd634f019697754d1c065a1dd425bba64a774892ee812180ea3b01946600e57c01cad80395300729e00e52c01ca380394300727e00e4eda909d00393700726c00e4cc01c9780392e0072462244880242d80b84f01709602e11c05c2180b83f01707602e0dc05c1980b82f01704600e06c01eb7803d6e009ada00f1bf3a236803c6b0078ce00f19401e31e6f45fcdc8b799915f2d229803b6fc9c6da00edac01db4803b670076ca00ed8c02db0e4c35f0196b7918d5c065a9e3b34f0196978d8d1c065a1803a6b0074d200e98f13130e2225bc3c4a787092f01121dea23b01946600e5bc01cb700396d0072be00e57801cad8039590072a76d454801ca880394f00729755852801ca380394600728600e4fc01c9db5113a00726e00e4d801c9980392f00725c00e48c44091003862b9e0c001f1b802e31005c5a0118ac00edb802db3006b5a00d6ac00ed38025a5004b4600768402a8e40551880496a00f2cc00e4f40249c80393500926201f5f802ebe805d7500bae40175a8046b3007c7600b8ea0171a804633005c5e00b8ba02ad2402da0803a7d0094f401e9d801d3a803a4d00949200e9140252080397e0072fa0125a8044b300595e0092b4016558024a900594600928b7345100549f00493200925c0124b40240d00e8180192f802e06002f3f005e7d011afa0235d403e3f007c7d00f8dc0171a403e31005c610118b4023158055bc80ab710074fa0129e401d3a804a710074da0129a803d33003a650192fc0125f4064be00396e0072da012568044ab00594e009294a1c518024a100a93e0092640124b802496dcb0720210e001206acb00c003c6e00969a012d24035a2804b41013492026904024b500896600929372412805c24008e7600fafc0235d802e34808c550116d2026d6401d3e804a7a0114ec00e9d40252c803a550072fc00e5f4024b2db11640092b2012560024aadc815400b29c01252ad30a300494201327c0124c80249700492d0210b001206aca80c005c550076dc016d38025a5004b460096840268e404d1880496a0112cc0124e402eb2807c7e0118ec01717804da4803a7d0094f40229d801d3a804a4900748a00e5f801cbe80595e0092b4016558024a9004949009290012516e30a200993e0092640124b80249680481a01d03000e970025285c415c0092b1690550024a800594cb4628803a06005c14007d6e0118aa01ed8adf9a5003a6e00b49d70892ad2123005a420072da0125a8044b30039650092520620a805c14007e7e011aca01f1cadf22d007b7e0116ec016d7ae19ab003a7d0094f40229d801d3a804a3900746a00e5f801cbe80595e0092b5688558024a90049390092700124d6e089a00492e00925a0420e00240d594018 17 131071 7 127 11 2047 23 8388607
def cc_30_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xd227480cc1b2c1ca07280c907048c102f44bc06ec1bb02ad0ab0284aa102609950e38758d95824154cce300cb042c00ac1232011f0010000 0x17f4da8065ad5fa342be04d57b899801d2d005a3d00725a00e496fea3e005c7001b6f97d0dc002d1a00e87000b4697e4992fc9ae5fb57cbf48f80171c006dbe5f3370bf04c80168d007438005b4cbec4a803293001d1e005a3400d4697d0daaf99a9005b4200f4dc0129a802533007a6200d4b401a958065235f224501947a00e4b401c948039250072437c11f002e38004a7c0074f000e9d00253800492800724803a1c005c14003e7c009cf000f9d0027385ee36c00b6c000e5f0024b800e8600156c00365b007430005c7001b4f800e9d2f60a200c93c00725803a1c001f3f004e7dbfeafa00f5d401e3f00cc7dbfc8f800f1e401e3a803c7200b8e20171c2fe1b55f735200b68400e9f806d3e80da7c0074f400e9e401d3c003a760074ea00e9d001d395f5271be24e001e9baf79355ed26600f4c40229680452b005a3d0072fc00e5f401cb70039690152c400e586ab8ad00395601929400e51801c9700392d00725800e4a401c92deb12200724201248001c3900e8700190b802e14003e35007c6600f8ac02315403dae805b59bd26aa016d440552c807a5101149202a90401cae8039590072aa00e545ad09d00393600725c02a48805c2c807d6e0118cc022d5402da4808b4501149200e52401ca2b5913a00726c00e4b804c9100884901108a00e5b0024b03581380072782304c001c96004920bc826801f17803e295d934d01168ad5c4e801c9b00392ebc624401f1b803e36807c5e00f8a5798db402db4808b6500b6c3760d34045a2808a6e0114d202298af2930de22600072dc00e5b401cb60039690072ca02258801cb08049606ac27400e4d801c9708a1220170da0121a40443280b86100929000e511aa89c003934 14 16383 6 63 11 2047 23 8388607
def cc_30_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xda9f4889ae2641902618a860204580060008001f827429c827201a0a68016cd5b0140b4f053c04f013c03d48f403b08c4a0a9c2410708007 0x3e7e009cfa0235f401ebae2147d0078f200f1d402e38807b6a0116a400e9f803d3e811a7c00f4b402295802d27007a4ac3e48c01690803d1e80397e0072fa00e5b801cb48079620072c202256801cab36014a00728c00e4b801c9680392c00725201e48801c908049200070e574c1c0036b6009c5c0134d801a9a004d32006a6000b49802691001f3f004e7d007afc01b5f4036be003d75007ae40235b8046b161d47d0078f200f1d402e38809c5d0118aa022da801d3f008a7d0134f800e9e801d3c803a780074ec00e9d401d3a003a7200d4e201a9c003d37008a6a0114cc01e98802d27008a4a01348c01690801cbf00397d0072dc00e5a4044b100396100d2b400e559af8a500394600725c00e4b401c9600392900724a01a48801c908049200070e57481c00652e006c5dc368aa022d88035a95fb34a0114cc01a95802d2700392500dad97ccd82fd1a460e27cc144e98149b00653200492800724803e0a0036be618570c2c6e182499007438614344c286a80168f0056b7616455c2a6ab7ccd2b099a360c26600b49c00e8d801d1a0039250078d802e180026b560535d00b6b3844d5402da880395d6bc27400e4db0802900b850007adc01f5b7071b6803b650072dc00e5b401caf00395900f2a400e545ae89d0039360070c40139e00463600ac5c0114e18309800452800397c0092e000e570044a85d1060bf247000f5a405637003c5ec146ba00ed57049a2e082620074a57e08e801cb7003969c0e2c400e58401caf00395d6b827400e4d801c290039440072698151f001e3c003c74c088e000ede001dba00494800728800e4d007438003e7e009cfa00f5fb0d2be00ad6ec328fa00f1e401e3a805c71c2e8aa00edcb091b8008b62bee69400e9fb0793e003a760074e801e9bb0693660b266c0c4c801693b0192300397e0072fa00e5b801cb48089620072c2d6c52801ca300392900925000e49401c92003872ba00e003e0a002d1a003a54017051804da2fd9a8006a6cc004d003699003530006a54 14 16383 6 63 11 2047 23 8388607
def cc_30_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5834b0286446e88d80fa85f403c885b78b505602abc15390a6054c029414e909d01341a58449088b1d1409e90265c44208800ec908d40b18160000b 0xc7e4c18f91980662b63d3660076ac00ed5004d24809a3900726a00f9f80273ee445660078fd9051f001e3b003c7400f8dd90119801dbf00cb7dc786f800ede401dba803b7200b6e2016dc002dac808b450074f20269c404d2c809a490072fc00e5f401cb70039690112c400e58401ca480494800728a00e5100649d00393600725c02648801c395d607001f0900235a8046b3006c6e0098d401319803631005c5a0078ac022da8045b3005b5900b6a200ed2401da0808a59c304a38e89271792080396e0112c401a56801cab00394d00d29400e52401ca300394500728800e5040649d00393600725c23848b189b863827c0074f000e9d31793800492800724803a1c001f3f004e7d007afc01b5f4036be003d7a007af200f5e001ebb003d75007ae800f5c8046b8e3957000fadc0235a8046b3007d6200d8fa00f1d404635008c6600b8bc017174065be803b790076ea016dc4045b5008b6600b692016d0401d3ce2e2710114b38dc94404524e172410072fc00e5f401cb70039690112c400e58401cae80695a0072b201256001cab0039550072a800e544034a500394601927400e4d801c9708d1220070e57541c001d1a6353700134f80129e00353a009a700074698ccdc006d3e004a7804e4e80369c001cbe00497001f0e000e8d001c92631360c2c6a18c09b003534006a64c5e4c001693314122009b6c00d6c98b493001db061535000d4b0026940065ae5f23540194980168f001da800cb4000b4b97c89200652000395c01f0a185090017a35006c5a00d8ac032d6b141ab5f234e01969b8909ab09929003a420074800168c801ca700394d02708402e100056b7809d6bc68ace02758c0563780cc6bc648ce02b18c04e2f80cc5bc5c8ae02714f119b56123520196840129ac02535009a5fc584b601a96b1592b806a560134a603293c02d2762a24bbe24958a491f1392300ca4300b48400e8f401cb780396b0072c600e57c01cad8039570072a600e53c01ca580394700728600e4f401c9780392dbe86c17f4d200553600ca680154c8012982f8124005a4000b69c016d080352d006a56be84958909180549d00393600726a00f9f80273e808d7d007aeb8951f401e3c803c7500b8e200edcb119b8007b620116b57f0d2801d39004a710094e00229680452b005a4ebde49402a91802d21007a3d0072fc00e5f401cb700396900f2c400e584044ad0039566c229400e5180549500392900925000e49801c9280392400724200e1caea038011a6c00b4d003299003d30005a4cc404880471f001e3c003c7401b8e1880df002db800394c00928000e4d00743800b840 15 32767 6 63 11 2047 23 8388607
def cc_30_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf02be81b396a91597249681968093869203918190828c098c008c008c0088086644589b412f38913880330b3300308510c00e840c050c000b81031100060000 0x728800e4d2ef830003d6e009ada01f15b2f9b6803b690076cb978d8401d34809a6101149200e5b801cb680395e0072b201e54801ca8e5d13a00726c00e4b804c91003862bbc0c000f5b8026b6e5036d0076d200ed9402db0809a6d0074d202698401cb700396d0072bc00e56403ca90039516c627400e4d801c970099220070c577418001f3f004e7d00facc00f1fb3123e007c6ec9e6fa00ede401dba805b7100b692032d23301a2e5c3440074f20269c40452c809a49cb649000e5f801cbe80396e0072d201e58801cb080394900929000e51401ca236213a00726c00e4b804c91003872bb80e003e12005c2465956c00bad0033590036b0005b58cb06a801b5b004636008c640078c801b1731f9a600cd7c009af001b5d2572b8006c5ccaa6f8016dc31f1a6654270ca48d803319002da4651344ca049001252001ca200f84800bade0175b8026b5804d6a019ace013598066b1805d62cae8df9591af29a33e4f4630198be01b1740662d80cc5700d8aa03314c065b7805b6b0196d4032d9f259b3005b630076ae00ed5801daa80cb4fc7869c016d2c065a3805b430196858949af1093180ca5b0194b203294ef8928e1d24bc324860328eeff11c805a3301946200e5bc01cb58039630072be00e57401cad8039590072ae00e55401ca980395100729e00e52c01ca380394300727e00e4f401c9d80393700726a00e4cc01c9780392300f8d401f19801db5005b6200d6b401ad5801da7004b4a00768c00ed080551c80aa310072dc01e588044ad00395601929400e51801c9e80793a00727200e4d801c9a80393400726200e4b805491003e7e009cfa00f5f803ebee4d57c00badc0175b40463e803c7500f8ba023154065be803b790076ea016dc403db5005b6900f6cc016d8403dab00cb550074f202a9c40552c807a510072fc00e5f401cb700396900f2c400e58401caf00395d0072b800e56401caa8079520072a2012540044a500394601927400e4d801c9700a9220070e576c1c002eb7005d6d0078ca01718802e2f005c5d0198aa017148035a6806b45be04d392898401cb700396d0072cb92058809c3164a47c00b8e18ccdc008d3e003a780074e80369c04889800392c00924003a1c00273c003e74c906d800e5f008438003e7e007cfa00f9f00273d003e79009cf000f9d801f3a803e7400bce400f9c402738005d7e00bafa00f5b8026b6808c7d0118ea0231b401e32807b7e00f6fa00edb8065b6e4b36c0076d200ed9401db1005b6100b6c001ed7802dac807b5200b6a2022d28045a35ef279c924e200e9a71913080397e0072fa00e5f001cbc803975c8e2e400e5c4024b800396e0072da00e57801cac8079520072a202252801ca300c93a00726c00e4b84789101387201f0e000e18aed03064346cc7e6d8016d82ec83064246cc7c6d8016d83229385d8060c864c00135ab21233006b5d0076b200ed5401da8805b490134b202694404d2480395d01927400e4d801c970099220270a402e1400273c63d36c00b6c000e5f0024b85d7060 16 65535 7 127 11 2047 23 8388607
def cc_30_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xf601f600ee8fd82db7c1b780ac17ac00ac00a48f883988007b997b01760a5eaf4ca44c014789420b420041813f842f2112b912801103110007930682000d0000 0x6a34cfe6d59f8d4803d37003a6a0074cc01e9880352d006a5602348c0469173e91e80392d00925200e4940249080ad6f013ad7a3559c04eb180ac6fd168d7a2919c05631809c5fd0e8b7a1115c04e29e8336ad006a400e9ac01d35009a5f0234b601a96808d2b806a560134a604693c02d27011a4bcf849404691c08d23011a4300b4840128f401cb78039670092c600e57c024ad8039570092a600e53c024a58039470092860124c402491804921e32adfc615af88ab3f08563e0e8dfc111af7fa33efb463de88bfbb916f7422bee5453dc86d7b80d8f6f9aded7353da0697b34d0c01d37ecb26e0074da00e99c01d32804a630094c400e97c0252d804a5a0074af39c95802529803a4f00949601292801d239b824600948600e8fc7691f004a3300946400e59c01cb30039650092be01256c024ad004957d7a2ac01254c024a780594e009296012528024a3e8f1460092860125080249fe7b13e0092660124c80249780492e00925a0235a8046b3008c6a00d8cc00f17801e2e803c5c0078aa017148035af006b5d00d694016d24035a3005b41c004b39e494403524e1b2410072ba00e55409c2900b8500116c401ad6b009a5008a6a0114cc00e96802d2760024acee48c0169080351e80392d00724b9d80a805c14004d6b009ad401b59c026b3006d6300d8de0231a803633806c660078ae00f15801e2a808b6f0116d6022d9c045b1806b5f00d6ba01ad6c02dac806b57cf06aa01ad4c02da8806b4b00d69201ad1c065a0808a6b0114c601a96f3a92c806a5300d4a201a92c03524e1a241bfe4760328cc01cb780396b0072c600e57c01cae8039570072aa00e54c01ca680394b00728e00e51401c9f80393b00726e00e4cc01c9780392300fad401f59801e35004c5a0078ad964d3402da4e7334500b6820229640552880aa4901548200e5b803cb100695a0072ac01a52801ca4803946007282dac4e801c9b00392e01524402e1432cabe003d78007ae99c55c32c1be005b700072b8012542f483800b850007cfc0139f401ebf007d7dce4af801b1f401e3a807c6a00f8cc01f1580462ae5737d0076f200edd402db8807b5d00b6b39c0d5402da8803a790154e202a96403d28808a4901548200e5f801cbe80396e0072d201e58801cb080395e0072ba00e57001cac80395500d2a400e544024a800694a00728cda84e801c9b00392e01524400e1caf4038003e7e009cfa00f5f8046be007d6e0078fc0131f001e3b003c740118cd958df401dbc803b7500b6e2022d5402da4808b450074f20269c40452480397e0072fa00e5b801cb48079620072c200e524024a4003945007288da44e801c9b00392e01324400e1caf3838003934cdacf000f9d25733865536c00b6c000e5f0024b8368138bcc0c001b5f001dbc6353700234f800e9d004d3800393c12826000e4b0024905e5070bc80a001e570034a2669134bc60c000f5b8026b6803c6e00d8da01b1b001e32803c6200f8bc01f14b2a1b6803b690076ca016d87229a6808b45cd44da00e99404d30e082550072dc00e5b401caf00395900f2a400e544034a50039466ce27400e4d801c976681220070c57881800273d003e79009cf000f9d801f3a803e74007ce200f5b8026b6807c7e00f8fa00f1b803636806c6c0078ca00f18803e2f007c52cd86fa016de4045ba805b71ca66da00eda401db2805b61c8869a022d140453f008a790114e59ac9c733938003a69c684c200e5f801cbe80397c0072f200e5d4044b90039710092e000e5b801cb680395e0072b201e54801ca880694a00728cd984e801c9b00392e12424400e18af0830003c5ccca4a002e14001eb5007c66ca46ba016d67321aa805b510134b20269440452480396e00f2c400e57801caeb6513a00726c00e4b804c916630520170a000e51001c9a65247c0078f000f1d330a3865137c0076f000edd002db8004948007288d904e001c9a5e0070 16 65535 7 127 11 2047 23 8388607
def cc_30_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f053a0a583c8068f031e023c0430984050606080c100731ee601c4118c030025614ac01384200e3e047c00d0519022e0844305070a0014000448001 0x3a4001708001250005c206943500194b801e9634f12a005a5000b499a74910036b26933500134b801a96004d2a006a5000d47001b5933f1ac69a25cd324a80169334c1220049280072480420a33e9a8011a44cfa6b000e8d34a1b169335ad226940169b8f793520426600b4c401a9680352b004a4acfa47a00e4b402494803925009243a44d40025286bb56fd74ad7add59f5a2b1a8d46f00b8dca711ac01e35003c670078cc01718c02e316b145fd5a8b601b16b55a2b806c56d508a6a34dbc02db5ea636ad4a6cfa88d9802db1ea135f00b6b7a80d5c02da9804b4f00969c012d374f935e9c263d364b7a5c94f4b125e7c249d2a487a489074811d805a330072de00e59c024b180395f0092b600e55c024a980394f00729a01252c024a480394700728a01250c024a080393f0092760124e401c9b80493300926200e4bc02491804a34d1c6e00269f001d3c006a740134e001693346124011a440074800369f001d3c00ca7401b4e000e5f0024b8010870009469a24d2002d266882480234880169000251a004928017051a18d83411a8011a6c00d4d001a99342930006b5a00d6ad9fcd2808da300492a00925202a498056b76824550236ab9f8d2808da368126600946c0128d002494805a34 15 32767 7 127 11 2047 23 8388607
def cc_30_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xa419b776b09907610d8015f0564658056004f253c04f01207460918044090433f08f033c00ec13908dc22d288ca21087c20e44206050c005 0x35f936005a6800d4c80169800249400392400dade01b5ac01eb5003d67007acc01b1bc04635006c6700d8cc01317c0262f004c5d0116de022dac045b3808b6300d6bfb20d74035ad805b5900d6ae01ad54035a9805b5100d69601ad1c04535808a6300d4b601a96403529ec625100d49601a92762120ec023bd7c46600e5bc01cb38049630092b601256401cab8049530092a201252c024a480394700928200e4fc0249d80393700926600e4bc024918049500170a001b1b00663466446400b8c001b16002db46bc36400d8c80231600462a005b5400d8a80331f00363c003c74d728e001b1535c138006b5800d8d003316339a2a005b58d6c6a9ad4960024ac0039540210b1ac11a00362a6b3354d644b001256001caa010858d546a9abc8e357a2e006c54d60ad801b5935711c00494801709001b16354a286ac36cd546b9aa5590035ae0049380170700171b802e31006c5a00d8aca38d9802db2ea734e00b69a0124e402498805c7c0098f000f1d001e34005c6000b6d0016d8001cbe0049700210e00135b007c3000f96c0092c00175b802eb6805b6e0096d2016d79429ac805b5200b6a201ad28035a36a416e0092d2012588024b0804960d460c404218003634004c5800d8a801256001caa0108580098d00131900362c67f3580154b800e9600552a1ef250 14 16383 6 63 11 2047 23 8388607
def cc_30_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xa501470e803cf829a93340654541e382070011f23bcc6770aeb0d7782d46541a7ab8ce98c76188031003aa0740081a100010401c1038006040030000 0x36f0b6006964d04298022dc001d3e004a700072e800e590044aa68113c00929002e1200252c003a54382489b6c570024ac6991540092a00165334c0a200b8280074cc01693b6c92569924600b48400e5b401cb280494a38028c0124a40573f6dd5650118e5b5516803dbf6dc37600b6bdb68d580453f003a7d0074ea0129c80252d1bf2560094720128e001d1a803a340072ec00e5d4024b2ec416400b2bc01256b4b8ab00495200929ba005300249c80493800926bb604d00249700492d021070016d133f8a600d94400b689b085933f0a600d94400947000e8d001c9e0049380072680124c005c1c003a7c0094e000e5f0024bc0039740092e0046950dd126004a3c0092700364d008d2a69124c009479b591eb6aa31005c5200f6fdb50deb699bb007b720116d4022d9802da680aa7e0074fa00e9d402539004a6a9d04cc012968dc92b6d223e00747a00e8f00251c803a350094640128c4025180039760072ea0125ab600b300595e0092b5a40558024a96d113e00927b9f04f00249d0049390092700364d80249a80d9340092640124c40249800492e00925a00e9f00253800397c0092f000e5d0024b8005a6e0074d400e99802d31006a5a00d4ac012928024ad00c95600725a0124a401c9280492100b8b401edf802dbd6cf37600b6e4016da8045b3005b4d0154fc00e9f401d3a804a720094d40329980252d005a5600747a0128e80251c804a3800b46c00e8d401d1a004a310072ec00e5d4024b56be16600b2bc01256802cab00495200b27c0124f402c9e00493a0092720124e002c9b004935d9c2680124c80249880493000925c0124b4026b4804d6100d8da01b19401db7003b6d00f6bc01ed48045a5008b460154d202a984024b68049650072ac00e5540249e8049350190c400f5bc026b7003d6d00f8de01f1ac03e33807c630078be00f17401e2d803c570118aa00f14c03db7807b6b00f6ce01ed8c01daf803b5d0076b600ed5f661aa803b5301169e022d2c045a3808b4300f4d601e98c01d2d80aa590074a600e94404525808a4301547602a8cc01cb38039660072ca00e55c01cab004955b6c2a801253c024a58049470092860124fc0249d8049370092660124bc02491808d6a00dacc0231a804633004c5a0098ac022db8045b1006b5a00d6ac01ad18035a2806a59d8a4a3b2892760920804949009283b2412805c24008b6200d6b5b0cd2804535008a660094b401693b609256c724600b48401a8f402494804921d8a8ba01b154045b1006b5ad846940229980352f00492900b46802e0a3619b06c235001b4d801a9a0035326c1260 15 32767 6 63 11 2047 23 8388607
def cc_30_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e1287d9821774b6744173c27303730072c16f4e66e2644a64405dda5dc059524b394b0049474940490140e1327a31832f8827df1de81b4a1b4016d20da50036 0x3d37003a6d0074ca01298802525005a4601347c0128c801cb300396500b29c01252802ca300494201327c0124c80249700492d00b8d401f19803d37003a6d0074ca0129880252d006a560094940169180551f004a320072cc00e594044af00495a00d2ac016538024a500594600928402a4f80249900492e00925a01e9b801d36803a650094c40129680452b004a4a00b48c02a8f8025190039660072ca012568044ab00594e009294016518024a100a93e01526c0124c80249700492d00bafa0175e803ebb005d7500f8fc0171f402e36efe46c00b8d402319802e32efd46400b8bc01717402da500ab49df8690016d1802da0807a7e0074fa00e9d402539004a6a0114cc01296802d2b003a4d00949401292402524005a4600748a00e9100252080aa3e00946400e5d801cba80496a0112cc016578024ad0059560092a4016518024a2e4d14401527c0124c80249700492d00b0940421237b8aa6fa370dec2a800e9f002538003974dee4c1bd959801e33004b4d00969201ad14025a0809a59013492026904024a480493a39626c0264b8024916f967600fafdbe15d802e34808c550136d2026d640453f003a7d0074ea0129c80252c804a580074aa00e950025251ca24601347c0128c801cbb0039750092b2012560024aaef515400b29c01252b508a300494201327c0124c80249700492d0210b003293002520003a3c009461a24530024a068813c0092700364d002498005c5d00b8aa0229b801d36803a650094c40129680352b004a4a00b48c0328f8025190039660072ca012568034ab00594e009294016518024a16f213e0092740364d80249900492e00925a0171a804633005b6e0076d400ed9802db1004b5a00d6ac012d28025a3688239de0462012568034ab00393d00927200e4d402498805d7a011aec0175b402eb2807c7e00b8f40231d802e39008c6600b8ca016d2b799a4ef134800b68c016d040453f003a7d0074ea0129c802535006a660094b401695801d26804a4a00949201292002d23003a450074880129040651f004a320072ec00e5d4024b500696600b2bc01256802cab00495200b29c01253402ca600494a00929201252002ca3004945dde288012508024a0804940d0e27c0124c80249700492d00947000e8d3430a668513c009271bb44d00249800495800dadc00f5a801eb3006d620118d402319802e2e804c550116d4022d98025ac804b51dd64b3a1494404524ede2410112dc01258801cae80495a0092b2012560034ab0039550092a2012528034a300493a39226c3bc4b8024916ea05a0170b001f9f80473d008e7600fce40235e8046bb005d6e00bada0231e80463b005c5900b8a2022da7761b0808b59dba6a20229f801d3e803a750094e400e9b402535004a690094d001a99801d32803a640094c20129680352b004a4a39048c3b88f8025190039760072ea0225b8024b6ee916c0092d40125a4024b40069660092ca01a590024b10049610092c0012568034ab00594e009295a80518024a168413e0092640124b802496803a7c0094e000e5d001db3005b4e009694012d18025a1009a390134620124e402eb2807c7edce8ec01717804da4808a7e0074fa00e9d402539004a5a00b4ac01292402524003a450074880268f8025190039760072ea016578024ad0059560092a4012524024a4004945dcc2880264f80249900492e00925a01f1c8046356d645a0116d4022d9802daf6d435a0156ac016d4803da6807a7e0074fa00e9d402539004a6a0114cc012968e392b003a3d0094740128e40251c00aa3600746a00e8d001cbb0039750092d402259802caf00495ad3e2ac012548024a6e8314c00727c00e4f401c9e00492e00925a00e970025281c624401b2b80125634f0aa00495000b299a7451005c28007b6a0116a401a9680352b005a4edc4495a7891802d2100796e0092c4012568044ab00494a38a28c01e4b801c9681882201704001f1e804631007b6a0116cc016d7803dad6e335600b6a401ed3403d3f003a7d0074ea0129c802535008a660094b471095803d1f003a3d00747800e8d402519004a3100946000e5d801cba80496a0112cc016578024ad69c1560092a401e4d80249aee113400925c0124b40473f008e72013ada0235940463d007b7e0116f4022dd803db9005b5e0116b4026d5802da9008a7e0074fa00e9d402539004a6a00d4cc012968e192b006a3e00747a00e8f00251c803a350094640128c4025180039760072ea0125b4024b50069660092ca01a59002caf00495ad362ac0125480349f00493d00d2780124e80249c80493801126c0124d404c9a0049320092620124c00249700492d 16 65535 6 63 11 2047 23 8388607
def cc_30_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x98518dea7f3b7f007cc971ad692267086682640a640063c15c5e4eb74a124982468c464145c2458140943bd33362282d25c92446157c14c212c811850f88003e 0x253700aa6a0154cc0129880352d006a5601548c02a9140651e80a96a0072cc00e4b401c9480392500724204e0a805c14004e7e007cfa00f5b7922b2803c6d00b8d203319401e3080ab7a0076d5c8cda3901a9005b4200f4fc02a9e80553b007a720074dc00e9b401d36003a6ae3e4d3c789a001d3300da6501b4c800e98801d30803a600114b402295802d1e80a97a0072f200e5d801cb88039660072ca00e4b401c9480392500724200f5bc026b7003d6d00f8de0231ac04633807c630078be00f17401e2d803c57e728aa00f14c03db780cb6be6e6ce01ed8c01daf803b5d0076b6016d6401dabf363550076a600ed47999a7808b4b01168e032d0c05535807a630074b7cc896401d29803a51011497c9c90f8e91d80ca330072d7b2c5a801cb48039670072cc00e58c01cb08039570072ac00e55401ca780394b00728e00e50c01c9f80393b00726e00e4cc01c978039230074d80129838d8b6004968cc82c801258002ca66bc1440170c001f5e803ebb007d66011aca01f1b402e34f1a46500b8c202ada403db0808b590156a201e9f801d3e803a750094e401a9b801d36803a6c0094d200e99402531004a610094c00129680352b004a4a3ae48c02a8f8025190039760072ea01e598024b2e621640092b401a55802ca700494ad7628c0125080549f00493200925c0124b403f3f008d760118ca0171640462a808b5900f4fc00e9f401d3a804a720094b201296001d2a803a5400949475891804d1f004a320072ec00e5d4024b28089640092b201256001caa80395400b29c01252b5d0a300494201327c0124c80249700492d0074f80129c00252400c97c0092f00325d0024a400494000746002e08079126004a400074780128c0034b268e14c0092800264f00249c71613401706001f5b803eb16fa45d0118aa01e9b801d36803a650094c40129680352b004a4a3a848dc508f8025190039660072ca012574024ad0069560092aa01a55002ca700494ad7028c01250804c9f00493ae2626c0124b802496807d7e00fafa01f5b803eb171747d00b8f20231d402e38ef945d0118aa022df8045bc808b72e2a6e3c48dc00453f003a7d0074f80129e401d3a804a720094e20129c003d37003a6d0074ca0129880252d006a5600949474c9187891f004a320072fa0125e8024bc8049780072ec00e5d401cba0039660072ca012574024ad0069560092aa01a55002ca700494ad6e28c01250b4689f00493200925c0124b403d37003a6d0074ca01298802525005a4601347c0128c801cb300396500b29c01252802ca300494201327c0124c80249700492d00929002e1200252c003a54009490744913878ae004958ce62a801254002ca6004948d6c2880125000462c00493801707001b16003eb3008b5900f4dc00e9b401d32804a62009495c3491804d1f004a320072cc00e597860a700494ae1628c01250804c9f00493200925c0124b403d37003a6d0074ca012988025251d024601347c0128c801cb300396500b29c01252b5a8a300494201327c0264d80249900492e00925a01f9d803ebf005c59e208b1c391578522a008b690136b3c24d6003d3f003a7d0074ea0129c80252c804a580074aa00e950025251ce24601347c0128c801cbb0039750092ab9c855002ca700494ad6828c01250804c9f00493200925c0124b40842c005e7e00bcfa01f5b4046b2807c7a00b8f201f1d802e38807c66e0c8ca02ada403db0807a7e0074fa00e9d402539007a6e0074da00e9b002534803a650094c401298402530004a5a0114ac012928e692300aa3e00946400e5d801cba8079660092ca032590024ad00895600b29c012529468a300494201527c0124c80249700492d0074f80129c001cbe0049780072e80125c002ca628e1440170e000e8f00251868c13c0092700364d002498007d7e00bafa0175d402eb9005d6a011acdc191d802e3a805c6a0118cc01717802e2ef0534900b68201e9f801d3e803a750094e40129a804533004a5a00b4ac00e93402525004a4900949001691801d22803a440094820328f8025190039760072ea0125a8044b300595e0092ba016570024ad0059560092aba98550024a900394e00729a00e530024a500494900929001651801ca2803944009284012504024a068b13e0092640124b802496803a3001704001290001d1e004a300092800364f00249c7031340092600139f001cbc003974d4826803e1c007d3e004a7000b2f80125e001cba00497000b299a8c51002f3f005e7d011afa0235d403e3f007c7d00f8dc0171a403e31005c610118b402315b6a1bcf02371e024fc00e9f401d3e004a790074ea0129c802538804a7000f4dc00e9b401d32804a620094b4022958025251cc2461e047c0128c802cbf00397d0072f80125e8024bc8049780072ec00e5d401cba0049720092e20125c001cb30039650092b402255802ca700494d00b29801252b528a3004945d4428801250b4509f00493200925c0124b780039010870 16 65535 6 63 11 2047 23 8388607
def cc_30_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc30cc00c410c302b9149cb99b0387a764c65f8a5a8a4b9e33b02f092f002e81288c2880228c2280218221801d880f1d0e810e800c0503910380038002030004 0xeb0ade0275afa7ab3809d6300b8de0171ac02e33805c6300b8be01716c02e2b805c5300b6940169bfa7137005a6b00b4d401699fa0133005a6300b4c401697c02d2d805a5a00b4afcfc95802d29805a3d0192dfb345ac064b3dba1630132bf56056c064ab80995300b29e01652c02ca380594300b25e00e4b402c9580492900b24e00e49402c9180492100fad201f58401e36803c6500d6cc01ad94035a5006b46e7a4d3c9498401cb68039650112b400e55801c9c80393100729802e100036b7007d620138ba01b15403db1006b5ae4c69401e9b803d31003a5a00b49dc9492b9d923005a4200d47a0225a801cb300393100725a00e494026b5804d6900dace01b58c026b0803c6f0078dc00f1b40362f806c5e00d8ae01f148035b7f3c36d00d6d6016da4035b3806b6500d6c6016d8403daf808b5b0116ae01ed4f9a9a6806b4b00d68e01ad1403535806a6900d4c7ce89840452d807a5300d497c908ec0651980396f0072da00e5ac01cb38039650072b602256801cab8039560072a600e53401ca580394700728a00e4fc01c9d80393700726600e4bc01c91807c7c00b6d004e1c002f3f005e7de70afc00f5f6e6abe004d6e007ada0231f40463a803c5d0118aa01edf803dbe807b6e00b6d201ed8802db0803b5d00b6b2032d5401da8808b4a01168c02a9e40553880aa590074a200e5f401cbc8039750072e201e5a801cb48039660072c200e55801caa81387201f0e00175bc02eb6804d6b009ad203359c02eb2807d63009ac20231bc0363680cc6b0118ce01b19406631807c5f0118b602315c03e29803b6f0076dc00edb403daf807b5e00b6b6032d5c02da9807b5201969e016d2c045a5008b4701168c016d0c06535f1e2690194c60329840552d807a53011497cc490c0651d805a330072de00e5b401cb58039690072ce00e59401cb18039610072b7b3056801cab8039560072a600e53c01ca580394700728600e4fc01c9e80393b00726e00e4d401c9980392f00724603218805c30006c6e00f8bc016da402db0806b4500d4d2026984044ad00395600728a0135a401db6803b6900d6ca00ed8404d34809a610072ca02256801cab004e7e007cfa0235d801eb373556400f8fc0231d801e37003c6c0078cdcd119001db6805b690196ca00ed8402dac808b450134d200e9840452c809a490112f400e5e401cbb0039710072cc00e59401ca480394501f09001f5bc046b5808d6700fac601f1bc0563580ac6700f8c602717c0462d808c570138a601ed88045ad72334a0094c601298804d2f808a5b00d4b402295c0352b009a5301549e01693805525f1e24a01548e02a91805521805a4200747a00e5ac054b50039670072cc00e58c01caf80395b0072ae00e54c01ca780394b00728e00e50c01c9e80392f00725a0231500653e72a27400f4d9cbc99002d267292440170e003e0a0045a273056e007ada01f1b801daef2f35501168a02298b9111d0039690072c200e55801caa804d6900f8bdcb4db402db4f2a36500b6c2022d1403d2972123a0072ca02256801cab00396c0170c000f1b395a3472a4640078c0016da3949b200394c0092800139f801f3e807d7e0078da0171a798a32803c610118aa01edcb901a5007a7e00f4f80229db9713a003a6e0074d800e99b96132005a4ee5048c0225e801cbc8039760072e200e59801cb280392900724a03e0a002d1a72637001b4f801a9e00353a72527000f6dc01ed88045ad008b5600b49c02a93405522805a4200747a0168e801d1b003a3500746802a5a801cb300393d00726bc889d390932005a340154a803293001d1e00b828 16 65535 7 127 11 2047 23 8388607
def cc_30_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc07b707507dfe9a6e54132334440988011001e2fbbc27588eb01c05ac6f41dc7e14fc01f023c087800e239c01350c6a00d40178c2d08570c5178028 0x4a4c00492800e82800492876136a76035275f34275e26a00da6675d25a00da56005a3d00496a5ec16600594e00492a00492900492800d92676e47a76d462005c5200db7e76b37a00db7676a372009b6e76936a00db66009b62005b4d004a7a5eb276005a5e004a52003a3d004a3a004a39004a3800da36003a3500da3400a97e00497a76417600497200496a76216600d95600495575c15400494d00c94c00393e00393d00393c00492e00492d00481a00e81880456f009d6b7f4567009d637f246f005c6b7ef467005c63009c5f005c5b7e8457005c537db36a7ca352005b4200da6f7c926e7c026b79e26a00da6779b26678e26378c262009a5f77e25b77d25a00da5777c256009a53005a3d71d16f6d016b5ea1675bc16300995f55d15b4ef15700995300594f36c14b1d914700594376f12f00392d00d92b00492900d92700392575b123004921005d6a005d66009c6a00ac66005c5d006c55005b5d005a3a00395d004959003955004951009d7a00ad7600ad66009d65005c6d005c69005c65005c61005b4a007a7e005a7d007a7c005a7a00aa76005a75748274005a72006a6e005a6d006a6c005a6a005a69005a6800aa66005a65759264005a62005a61005a60005a5a006a56005a3d00396d00496900396500496100392d00492900392500492100ad7c75327c005a78006a74005a70008a6c744264006a54006a3400ad6e009d62005c5d005c55005b4d005b4a005b46756345007a6e005a6d008a6c005a6a747266005a65005a62005a5d005a5a006a56005a55006a5475523e005a3d005a3a006a36005a35006a34005a3200392d004929003925004921005d60006c6c005e7c005d60006c6c753270005d69005d61006c6d005c65005b65751262005a3a00396d00496900396500496100ad7e009d7d00ad6e009d62005c7d005c79005c75005c71005c5d005c55757372754370005b4a75227e005a7d75027c005a7a005a79005a78006a76005a75006a74005a72005a71005a70007a6e005a6d008a6c005a6a746266005a65743264005a62005a5d005a5a006a56005a55006a54005a3d00397d00497900397500497100392d004929003925004921005d6f005d6e005d6d007c6f007c6d007c6b007c67008c65007c63007c5f006c5d007c5b007c57006c55007c53005b6b005b69005b67005b63005b61005b57005b55005b4f005b4b005b47005b4300796f00796b00796700796300795f00395d00795b00495900795700395500795300495100894f00894b00894700894300593f00593b005937005933005d68005d60009c78006c74745464006c6c009c6074c57c006c6c009c6074b27074956e00ad6d00ac56009c55005b59005b51005a3a006c6c005e78005e74006c6c00ac5c009c50747270005d69005d6100ac6e009c6d74545e009c52005b69005b61005b4d005b45744262005a3a00ca7c004a7000397400c964004a7800ca7400397c005d6f005d6e005d6d74d46f006c6d009c6b74a467006c65009c6300ac5f74845d009c5b746457743455009c53005b6f005b6d005b5f005b5b005b59005b53005b51005b4f005b4b005b47005b43005a3a00c96f00396d74216b00496900c96700396574116300496100a95f6cf15b00c95700a95300994f55b14b00c94700994300593f00593b005937005933006d6f006d6e006d6b008d6a006d67006d66006d63007d62006c6f008c6a006c67006c66005c5f005c5e005c5d005b6f005b6b005b67005b63005b4b005b49005b4100896f00896b00896700896300695f00395d00695b00495900695700395500695300495100694b00694700593f00593b005937005933 15 32767 6 63 11 2047 24 16777215
def cc_30_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xea7f06998a64868d161098305e4a721dc807201c806a21a80631cf27351cc052e0888c1924448110044010044000820200011c0400004000 0x78b47a00b8a4022dfbc51bd00db760116e4026db404db6006b6601b6ca01ad9002da680aa7ef0c4f5e0c9d805539009a6601b4ca02695804d2a809a54f0449bdfc933bb09e80d93901b26bda44c401c9680492900724a012484036b7806d670118de0171ac04633805c6300b8b6022da803537807a6e00d4d601a9a803533808a6600d4c601a9880352b806a5600d4aa01a91c04d23006a4500d47a0225bc044b58089670112c601a56c034ab80594f6da29676851c02ca180692f00725a01a4ac0249480692700724a01a48c02490806d6f00dadc01b5ac046b5006d6700dacc01b58c03eb1006c6f00d8ce01b17c0362f006c5d0116de016dac045b3805b6301369a01ad1c035a2808a6a00d4a4016940044b780896b0112ce02258c034af80395d00d2b6012564034ab80395500d2a6012544034a580694700b27e0364ec06c9b8059330156f9dd4dd008daa005a443c447002a8d006e327713640236a8016910f391a00ab7cee86e800e8f00251c00aa340074600124a001c9200e82800949801edf3b99ba1de34cef04a800e8f00251c011a340074600124a001c92006b643b66980128e004d1a003a3000925000e490f11bc77536800f4f80129e00553a011a70ee84d1dcc980f39b07713500094d001a99004d30006a580134a1ded1ebbd231005c5201b6fdde4de806dbb7773720136dddd8da806db3009b6200b69a02a9f801d3d7722760074e400e9abb813300ca560074aa04695001d269e024c00947c00e8f40251e6d217a0072ec00e57802ca900d93a0072720364e001c9b00393500726800e4c401c9300392500b68802a5f3b40ba76115401927802a4d00740c005b44ec62c9d805500649a00e818ece2c800e4d3b61a6004a3800746802a5f3b30ba75e1540072780124e00549a00493001d07003a0600251c003a3400f2f9d945d001c9e0049380192680124c00740c004a3800746801a593ae8aa00393c0132680124c00740c76723c0196f1da0da003d3e003a780154e80329c3b31347652600196c1d8cd4001d34006a640134c001a96004d28005a34 14 16383 6 63 11 2047 23 8388607
def cc_30_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8bb9c1e312decb606b88ae02b80a71e9c0a50a9409932505940224b668d59028b8808191c640190064013184c0130030708101c10700007 0x56b7809d6bf7cace02758c05637805c6b00b8c602717c02e2dfbc45700b8a603699c06d3300da650134bfedc96c0352d7b625700d4ac02694c0552380aa4601548bed48f4054b7ed416bbde2ce02a58c04cafd6115b9f02ae02654c02ca7b6f14b3be28e01650fd889780392df5a2560124a7d6093803925f4c246012487cf81500b82800d8d801b9e00373a006c6cf3a4e00375bc06eb778f56d01b8de01b1b404e3580dc6700d8ca02718c0562f809c5bf388ae02714c02db1805b610156be036d7406dab80db5500b6a6026d3c02da580db4700b6860365bc01cb680d96b0092d203659c01cb280d9630092c202a57f698added1570152a602653eaf8a5cf61470132860164fc06c9d80d93700b267e5491003e3e00dc740118c9e5cd93ca1aa79a27400b489e608d3cc1b079735000d4d001a99004d30006a580134a1e5499002d1a00ab6af286a5e4cd0803d3700aa6d01b4ca0229680452b005a3def025a03649407421007b6e0156da036d94045ad008b560154cc0369940352d006a56f2047a00e4b40249480392500924203a0a805c1400ac7af328c401714803dbf00ab7d00f6f802ade8055bb00db7501b6e8026db8045b5008b660136c4016d340553f00aa7d0154d5e5899806d2b00aa55f244a802a937c892600da3e01547be3c8f3bb89e80d93901b26bda84c401c9680492900724a01248402e35006c5a00d8ac016d8802dad008b5600f4d402294801ca680494900728a01250402c9e9dd13501d08402e10003eb7807d6b00face01f58c02e35807c6700b8c602317c02e2d808c5700b8a601eda8045a9007a6f00f4dc01e9b403d2f807a5b00d4b401e95c0352b007a5300f48fe3491803d22807a3d00f2de01e5ac03cb38079630112be02256c044ab80895300b29edb852cee0a380594300f25e00e4b403c9580492900f24e00e49403c9180492101b8e801b190055be7853740136a8016913c091c00aa340156f9e10dd003532006a3c01346801a8c007414789254f10499e1c8f002494003924017051e04de3c29b4007a7c0134e80229c3c2134008a600138d801b19006db2009b5400b468022db8045b1009b5d00d6ac036d57c0935780266 14 16383 6 63 11 2047 23 8388607
def cc_30_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xbab742bb561a6740e78c69866ea5c8b906c6b29602c0526915021e23c0744d91b0252480901201aa3406800d 0x3df9b8006a7800d4e801a95005c147bd678015ce001a9a003532006a54017051e940a004dae006b54f480700269700352a01082801f050026db0035b2784274f764a9ee8933dc8947b8124f4407003a0a00352c009a50f42050036d9806db2809b5e0136a402ad18055a2fb0139f56263e800e807c147af13800726803e0e3ba13a009a6cf684c9ecc953d9126004a3cf5c27000e4d007c1c00e8280134b9ebc8f3d50927b034cf5c4780128c001c9a01083800947800e4b3d489000f828ece2c800e4d3d5096004928021051eacd300251c7a9234ecc2e9ea0553d38a600393c02107003a063d29227a423c02125003e493d181200da6601b4ca02697bd112d7a12560134a402a91805522fa023d01f25a0424a407c92810921 11 2047 4 15 11 2047 23 8388607
def cc_30_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x918091808e866d436d00680a680065856580658061095f04588d5880580158005702570057004e91401d2536220621811e071e001e001a871805140801a50003 0x2ad13ef0ba00595cfba2a99fc53002ca200ad6f013ad7f9d59c04eb180ac6f00b8d7f9919c02e31809c5f00b8b7f9115c02e2980ab6f00f6dc036db7e41b580db6701b6ca02ad8c03db1009b5ff166b6022d6806dab808b560136a602697ff092d80aa570134a601693c02d2700aa4df9049602a91c05522805a4300b48402a8fc03d1e805a3b00b47402a8dc02d1b00aa3500b469f208cc054b7ed616bbf82ce02a58c04cafd6315b9fc2ae02654c02ca7b7214b3ca28e01650fbd89f80d93b01b26fdb84cfef89780a92b01524ff7048c0562efda45500f6dc01ed88035af00ab5d01b6aa01ad480553300aa56015ad801edf3e893a7d826400b469f595f3e9a2a007b700116d9f549f3e8132005a4c00b46803a1c0045ae7cf25400b46803a180056b700ad6200b8d5f4d198045b7008b62f9c4cc03697802d27005a3600b468dc452402ca0fcf3440158c1f3cd500563700ac5e00b6d2016d87e89aefd0355f9c68bf349b806d3680da65f984c401e97be392c807a52f344a3c88576fc0aafd956efae8de0171afea233805c63fa48aa036dbc045b77c636b01b6cfe64d8c045b100db55f964cc01693802d1b005a34e402dfb545aefb8b3dbe16300b29edc052cf18a3805943ef427e0364ec06c9bf6d13300fade01f5b803eb6807c6f00f8d601f19c03e31807c5f00d8ba01f16c03e2b806c5500f8a601edbc03db6805b6b00f6ce036d9402dad805b5901169e016d2c045a3805b4300f4d401e96802d2c008a4200f2de01e5ac03cb380796300f2be00e57403cad80795a0092b201256003cab8079560072aa00e55003ca980495101129e02252c044a380894300b27e0364ec06c9b80593300f0b402e16002da200da740154a801e93002d1e00e828015489f10d90055aa007b4cf8e4e8016913e291a00e838f8a6c1f10d4003534006a640134c001a96004d2800dc7c01b8e8036dd0055aa00e83801b6da036d9806db2809b5e0136a40169a806c9cf6c131f908f5f1918802e2900ab7e01b6fa036df006dbb00db7501b6e802adc804db778a36a01b6cc026d8802da680da7601b4ebe189abe193300aa560154aa02a953e1126fc124c01547c02a8f403d1e77913d01b2720364d7b589880392d00925200e4940249080e82a01d05001ad5002d1a00b838 16 65535 7 127 11 2047 23 8388607
def cc_30_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xf603d02f20bc80f203b84ea13a80ea0374db4a6bc5899a0878009628511d3054b051c442150411d9068314185000e183800d041c60700007 0x78767c7fe27075537000da7c005b4c7fb2547fa24c006a3c005a4000394c00494000b8407e236a005b42007a6e007a62006a5a006a567f82467f72457f623d00392d00492900392500492100ad7e009d7d00ad6e009d6280347d005c797ed475005c71009c5d7eb4558023727ff3707e736a005b427fd27e00da7d00da7c006a7a786279006a78006a7600da75006a747fc2727f92717f5270007a6e7be26a79c266007a62006a5a006a56005a3d00397d00497900397500497100392d004929003925004921798370009a7c006a78006a74009a70005e7e005e7d00ad6d7f3565005c7a005c7900ac76005c7100ac66005c6500ab7a00ab6a7913687d7352005b42007a7e00aa7d007a7c00aa7a00aa7600da7500da7400aa6a00da6978f268008a5a008a56005a3d00396d00496900396500496137414900594100392d0049290039250049217c53687d6350006a6c009a68009a64006a60006a5800db6400e870005e7e005e7d7f157d7ed57500ac7e005c7d00ac6e005c69005c62005c61005c5a7ea4567f03727c13707e636a7d4352005b42007a7200aa71007a70007a6e00da6d00da6c00da6600da6500da64007a62008a5a008a56005a3d00397d00497900397500497100392d00492900392500492100e87200e8707e53787813507bd278008a70009a5c008a58008a5478837078727000397c00497000b870005a34005d707ec37000da7c006a747d3340008a6c00da64006a4400e870006b5400ae7e7ee67a7ed67600ae72009d7a7eb576005d6e005d6d005c7a7ea476005c59005c517e437a7e936277f3607d2350005b42008a7e7bc27a00da76008a72009a5d006a5600da55006a54005a3d00396d00496900396500496137314900594100392d00492900392500492100db7c7e2370005a34007b70007b6c005a70005a4c005a3400e8707e567800ae70006b5400aa6c781260005a34005a34008b44009a74005a5c7e32547e224c005a4400ab44011a74005a5c7e02545f424c005a4400e828 14 16383 6 63 11 2047 24 16777215
def cc_30_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x80010001e863bc57702ee01d22ba407288e501c80b7c55fc0af415c0ab804d288260d6b99c42d1a5a00ac215802b00493443407c20c8c19003200019 0x5d6e005d6d82146e007b6e007b5e820359007b5281f35181e26200396d00396581d062004c5c81a15800395400393400e84881514481a25c004a5000395481914400e818004c5c81735c00394c81414081514c004a5881425422424400395c00394c84a46f007c6e84846b84746a84246783346682c463007c6282936f005b6b82636a82236781c366005b6372816f6da16b6031675c316381b14f00394d81814b00494981614700394581314300494100593f41413d37613b226137223135005933005d6e005d6d008b6a005b69008b66005b61008b5600eb5500395d00495900395500495100885d00b85900b85500885100bd6c005d6e005d6d008b6e008b6d008b5e005b59008b52005b5100396d00496900396500496181006e00b86d80f06c00b86900b86500b86200b86100b86081135f00eb5b80e35700eb5300f95f01095b00f95701095300e93f01093b00f93700e93300b85f00b85b00b85700b85300b83f00b83b00b83700b83300b81f00b81b00b81700b8138e956e8e746f8e046b8c84678c14638b34558b03627ca34a8aa26e84c266005a4e81224672716f6d716b6021675c016341014f37514b22214715c14300492900392580d0288093607da350006a6000b860007b6e007b62006b5a006b56005a4e00aa4d00aa45005a42006a3d005a3a005a36006a35005a3400aa5480924c006a3c00b828009a6a00aa66006a5a006a5600aa4600aa4580723d00392d00492900392500492180602a00b828009d7a00ad7600ad66009d6500ac6d005c6980b465005c6100ab7a00ab6a80a3687d9350005b42007a7e00aa7a00aa76007a72006a6e00aa6d006a6c00aa6a80826980526800aa6600da6500da64006a6200aa61006a60006a5a006a56005a3d00396d00496900396500496100392d0049290039250049217fa378006a7800ad7c7fe37c006b78006b74755370005a3400ad6e009d62009c5d7ec455007b6e7bf36a79d366007b62006b5a006b56005a4e80124d800245005a42006a3d005a3a005a39005a36006a35005a3475523100393d004939003935004931 15 32767 6 63 11 2047 24 16777215
def cc_30_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808048007a37a07a07a070570070068447146044144044044044030a300284204200200108100100100008000000000 0x6c6c83c16c838160835060004d6c83c16000f86083a46c83936c83826000396c01086083636c83526000f96c01096084156e83056d84046e83f36e83e36d83d262006a6083b16e00396d00396c00496900396583716200496100496083406200b86083236c007d7c83157481f474005b6483035c005b4c82f23882e13882d13400e838006a6000396c00496000b86082b478007c7082a464828364007c6e007c62828366005b6582734e005b4d00393d00393582557c007c7c824468007c60005b68005b6082327000e870 12 4095 5 31 11 2047 24 16777215
def cc_30_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0671f381981c61e3031817c4be05c0e915441a2051027073809a0c61cfce7c03621a04b083491a00d006803400848400104002 0x86037085f27c004a7000397485e16400895400893c85926085826000396c852160006c6c85936c85836085606085626000396c010960004e7c85c57c008c7c85b37c85a370008a7085726000396c85016085507084f01885236085116c01086084f260853370004a7885027460726400397c00396c84e01800ac6e00ac5e8a936f8a836d8a536b005b698a0367833365898363005b61008b5f89635d89235b88d357887355008b53882345875262863260008a527cb23a86116f00396d85d16b00496985416700396584d16300496100895f72e15d6dc15b60b15760615500895341713f37713b22e13715f133849478007c7082a46484b36483236484957c841574820474007b5c82b46d82446582a366841365005b4e00393d00493900393500493182557c007c7c84146883146084637c84527084417c84317000e870006a6083a160839160836060 13 8191 6 63 11 2047 24 16777215
def cc_30_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08648608608607e47c17c05925615605605605035005005004654604604604414404404403a50f60e0045021001 0x6c6c87f16c87e16087d060006b5487b13887a134879038008b44007c6e006c6c007c5e88136d88036987c365878361008b5d877355008b457cc23a87623686216d86016985716585316100895d608155006b5487314c872140871040007a6c006a5486f12886e12486d02886903000796c00695486714c866144865018006c5e007b5f008b5b008b57007b53006b4587423f75523b87023786c23300795f00895b00895700795341813f37813b22f13716113386b12f86a12b868127864123004e7c86227085f178003974003954006954851164 12 4095 5 31 11 2047 24 16777215
def cc_30_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80e23e20e01de1dc1c6bc60aaeaa0a81a8098896196096090378c7617417217016e14d146346046032a057021001000 0x89f36c89e16000e86087b26087a160879260005c7889d47488a46483e37c008b6c008b5487827089c23889b13889a13489903889756e008d6d007c6e007c5e005b69005b61008b56894355008b45008a62007a527d123a00395d003955008b4489547c005c70008c5482a374894364008b54008a7089323888f06088f36c005b60008a60005e7c008c7c00ac5c89136c005b60008b5c008b50008b44890270008a60008a5088e070007b4c007b4c008b44885344884344005d6e88c46e00ac5e008b6e008b6d88b35e005b5988a352005b518863458833448892628772527d023a00396d00396588806200ac50005b587cf238005c5e007b5e007b4e008b4900ab42008b41885252008a42006a3a884052007c6e008c6900ac62008c6100ac60007c5e008c59007c52008c51005b69005b61008b5d008b5a008b56886355883354008a62006a60008a52006a4a7ce23a00895d609155006c5c006b54 12 4095 5 31 11 2047 24 16777215
def cc_30_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xc903009be0af41bd02ec2ac3eac1a90aa40a80629e8905f4c6171840610158b56012cb2b80907192c601180044711004010d0c2830028000 0x6d7c00ad60005c688bf3707d33488be27c886264005a4c00e8708852548ba060005c5c8ba360884254005d6e005d6d007c6e007c5e008c59007c52008c518bc362008b52006b4a8bb26e008a56883254008a4e8b9062009b448b735800e8588b514c006d6f00ad6e008d6b006d67008d6300ad62008c6f005c6b8c046a8bd4678b8466005c63008b62006b5a7d234a88226600da5e005a4e00896f6dd16b6171670089638b615f00695b0069578b415300594f37c14b235147005943008b54007d6e008c55007b6e007b62008b55008b54007b4e007b4d008a6642013d2341358b2042007d6e007c6f008c6b008c67007c63008c55008b55008b4f007b4b008b4a008b478b1346007b43008a66008a3686323400796f00896b00896700796341e14f37b14b23314716514300793f00893b0089370079338af56e007d6d007b6e007b6d007b5e005b59007b52005b5100396d0039658ae062005d6d007b6e007b6d007b5e007b5200396d0049690039650049618ac06200b860007b6f007b6d007b6b007b678ad365007b63007b5f007b5d007b5b005b59007b578ab355007b53005b5100796f00796d00796b00796760d16500796300795f00395d00795b00495900795700395500795300495141b13f37a13b231137163133005d7c007c5c8a737883f37488b3648812707cc250005d6e89536a89136683f35682a35500395d00495900395500495137913916213189f3548a747c005c7082a3748a6364008b54880270008a3887f15083936c89e36087e26083636c00eb6087d260005e7c8a457c008c7c83f36c89d360008a7087c2608a317c8a21708a1070 14 16383 6 63 11 2047 24 16777215
def cc_30_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xf823dc1f01fc00f0039c9e217880d82b582cd27301c90f240c903105c403100c20adcbb702a4e8399d4e67395914b2d00b32383650130001 0x6c5d008b62006b527d634a008a66006a56825246004929006a348dd57c8bc4548d527488926481e244008a348d207000ad6e8bf4558db355007b4a8902668232468da236006a34004929005d6c007b6c8bb3448d107000b860005d6d007b6d8be3457d523a00396d0049690039650049618d706200b860009a6c00496082457c84046c89137c008a708d526000397c00497000b8708cf0608ce0248ba454008a348cd02488f36c008a6000396c0049608d006c8ce46c8cd2608d357c8b94548d23708d127c8cf2748ae26c888264005a4c81d24400b8288cc02400ad6e00ec55008b6200eb4a007a6e88e266005a4e00ea4600492900392500b82900b82800b8258ca024005e7e005e7d8df57e8de57c00ad6e008c7e008c7d008c6e005c69008c62005c618bd4558b84548dc3728d9370008b627d434a8d827e8d627c8d4276833274007a6e8ad26c88d266887264005a4e005a4c82224681c24400397d0049790039750049710049290039258cb0728c907080e028006d6e005c6a008c66007b62006b5a005b4a007a6e008a66006a5e005a4e005a4600492900392500e828007d6e005c55007b62008b55007a6e008a66005a4e005a46008a3e005a36005a3400492900392500e828007d6e005c6d005c6a008c66005c65005c55007b6e005b4e007a62005a4a008a3a00393d00493900393500493100e83a00b838007d6e005c55007b62005b4a007a6e008a66005a4e005a4600492900492500e828007d6e005c55007a62005a4a00796e00896600594e00594600393e00393600e818007d6e005c55007b62005b4a007a6e008a66005a4e005a4600492900392500b82900b82800b82500c824007e7e005d7d005d7a008d76005d75005d65008c7e005c7d005c658c7464005c5e005c5d007b72005b5a005b4a8c6348007a7e008a76005a5e005a56005a4e005a4c005a468c524400394d00594a0049498c41480059460039458c314400494100492900392500584a8c204800e828007d6e007d62008c66005c65008c5e005c5d008b62006b5a005b4a008a66008a5e005a4e00ad60 14 16383 6 63 11 2047 24 16777215
def cc_30_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xfbabc4cf2f6e581c88b91031a26301c38b870306252b99c250bb61603d9566d29ebd3c027804a927a6cd6792a1248248047a58dc6180e28200d10006 0x8d6e008d62009c5d008c55008b6a007a6e008a6a008a66007a62005a4e008a4a009a46005a4200392d00492900392500492100882d009829009825008821005e7e005e7d008d7e006d7d006d7c006d75009d72008d6e008d62008c7e008c7d008c6e005c69008c62005c61009c5d006c5a006c56008c55008c54008b6a009a7e008a7d009a7c008a7a006a79006a78009a76008a75009a74008a72006a71006a70007a6e008a6a008a66007a62005a4e008a4a009a46005a4200397d00497900397500497100392d0049290039250049218ff0728fe070006d6f006d6e006d6b006d67006d63008d62008c6f005c6b008c6a008c67008c66005c63008b6a006b52006a6f006a6b006a6a006a67008a66006a63005a53005a52005a4f005a4e006a4d006a47006a45005a43005a4200896f00896b00896700896300695f00695b00695700695300594f38314b24114700594300692f00692b006927006923009a34009b4400da74006a64006a4c8fb028009b448f9274006a64006a4c009a34009b44011a74006a64006a4c8f7028009b448f517400696400694c006d6f008d6e006d67008d62008c6f008c6b008c67008c63009c5d006c5b006c57008c55008b6f007b6e008b6d006b6b008b67008b65006b63007b62008b4f006b4b008b4a008b47009b46006b43009a5d006a5b006a57008a5500aa4f8fa24b00aa478f8243006a3f007a3d008a37009a35006a3300896f00896b00896700896300695b00695742d14f38214b24014716f14300693f00893b0089370069338f612f00a92b00a9278f4123005c6e008c6a008c66005c62006c5a006c56008b6a008b66006b5a006b56006b4e006b4d00394d00494900394500494138113916e131006d6f006d6e008d62008c6f008c6b008c67008c63009c5d006c5b006c57006c55006a67008a66006a65006a57006a56006a55006a4f005a4e006a4b006a4a006a478f2246006a43005a42006a3d86323c00896f00896b00896700896300695b00695742b14f38014b23e14716c14300692f00392d00692b004929006927003925006923004921007c6e005c6a005c66007c62006c5a006c56007b6e007b62006b5a006b56006b4e006b4d007a6a00394d00494900394500494142a13d23c1358f004200b840006d67007c6f007c6b007c67007c63006c5b006c57007b6a006a6f007a6e006a6d006a57006a56006a55006a4f005a4e006a4b006a4a006a478ef246006a43005a42006a3d00796f00796b00796700796300695b00695742814f37f14b23b14716a14300692f00392d00692b004929006927003925006923004921006d6f90156e006d67009d62008c6f90046b8fd467008c63009c5d006c5b006c578fc4558f336a008a6f009a6e006a6b8f126a008a67009a66006a638ee262009a4f005a4e006a4b77d24a009a47009a46006a43005a4200896f6df16b61c16700896300695b00695742714f37e14b23a14716914300692f00392d00992b004929009927003925006923004921007c6e007c62006c5e006c5d007b628ec3527da34a00aa668eb052007c6f00ac6b00ac67007c63006c5f00ac5d00ac5b00ac578ea455006c53007b62006b527d934a00aa6600aa5600796f00a96b00a96700796300695f00a95b00a95700695342514f37d14b239147167143005d6e007c6e007c5e008b6a008b6682a355008b45007a62008a52006a507d823a00395d004959003955004951005e7e005e7d007d7e007d6e00ad6c008c7a005c79008c76005c71008c668e4465008c55007b72007b62008b607d734a007a7e007a7c008a76896274007a6e007a6c008a668e8264005a4e82924600396d004969003965004961004929003925811028006a3400b860006d7c008c548e63708e527c82a274007a6c894264005a4c82824400b87000e828008b62006b5a005b4a008a66006a5e005a4e00ad6e005c5500db55893266005a4e005a36005a34005c6d005c6582a366005b4e00393d00493900393500493100ae7e008d7e005d7d005d75005d72005d658c05648e4476005c75005c658e3464005c5e005c5d008b72005b5a005b4a8e2348007a7e892276005a5e005a5c005a56826254005a4e005a4c005a468e124400394d00494900394500494100492900392500e828007c5c8dd37084027488c2648212448d3070 15 32767 6 63 11 2047 24 16777215
def cc_30_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20fc3077a36e83d98fb3036606c42d50f974ec7a58c0ab1b22d2324c3ca87810f021e042077248de19bc034cb61229c98d789ac0309438a40f88007 0x4c5c003b4c003b4091d15800395400393400f85091814491d25c004a5000395490c14401085000e81800394c91914000f840004c5c90835c91b25000394c91714000e85000f84091924091814c004a5891725424c24400395c00394c007944010850005c6a009c5e008c5a008c56009c52007b6e007b62008b5a008b56007b4e007b4d91326a8b225200f94d01094900f94501094100e93d24b135007d6f008d6b008d67007d63005c6b005c6a009c5f008c5b006c5a008c57006c56009c53007b6f007b6e005b6b005b63007b62009b5f005b5b008b5a008b57008b56005b53007b4f007b4e007b4d91226a8b125200796f6e316b61f16700796300995f00895b00895700995391e14f00394d91c14b00494991a14700394591614300494100593f43713d38913b24e13724a13500593391504200b840008c5a008c56007b6e007b62008b5a008b56007b4e007b4d00aa3d00aa3543413d249135913042007d6f007d6b007d67007d63007c6f007c6b007c67007c63008c5f008c5b008c57008c53008b5f008b5b008b57008b5300ab4f00ab4b00ab4700ab43007a5f007a5b007a5a007a57008a56007a53007a4f007a4b007a4a007a47912246007a4300796f00796b00796700796300895f00895b00895700895343214f38814b24814717614300a93f00a93b00a93700a93300792f00792b007927007923247254004a48003a4400595c90d15400394c00494890e144004940003a5c004a5024624400d95c00495800395400495000594c90c14401085069435090e25c007a58003a54005a5090d24c90c244007c7a008c62008b6e007b6a008b66007b6291035e007b5a90f356007b52007b4d007a7e004a72004a6a008a66004a5a245256007a3e003a3d007a3c003a35004a32004a31004a3000397600496a00896600595e00495a90b15600495200393600393500393400492e00492d00cb5c908354005a3c004a3800ca34007a30003a5c004a58003a5400da50908248005a4000395c00495000394400f85000e820007b6a008b52008a5e007a5a008a56007a5200ca4e007a4a00ea46007a42007a3d00e94a00394600392d003929003921004829007c7a008c62004b7a008b6a003b66003b5e90935a003b56005b52008a6e007a6a008a66007a6200ca5e007a5a907256007a52007a4d003a3e004a3d004a3c00397e00797200896a00396638715a00395600393e00393d00392e00392d00392c003929007922003921007920003832906030007d6f008d6b008d67007d63007c6f92846b925467007c63009c5f008c5b008c57009c5391136a8b0352008a5f007a5b8ee25a008a57923256007a5392224f005a4e007a4b78c24a91f247914246007a43005a4291123d00796f6e016b61e16700796300995f00895b00895700995343114f38514b24414717214300792f00392d90a12b004929905127003925007923004921007c6e007c62006c5e006c5d008b6a006a6a008a66006a5d006a55903052007c6f008c6b008c67007c63006c5f006c5d006c5b006c57902455006c53008b6a006b5a006a6f006a6d006a6b006a6a006a67008a66006a65006a5b006a5a006a4f006a4b006a47006a4300796f00896b00896700796300695f00695b00695700695342f14f38414b24314717014300692f00692b006927006923008e7e008e72008d7e005d7d005d75005d72005d6d005d6a006d66005d65008d64008c76005c75005c6d005c6a006c66005c65006c64005c5e005c5d008b7a007a7e008a7a008a76007a72005a5e005a5a005a56005a52005a4e005a4d005a4c005a4a006a49006a48005a46008a45009a44005a42005a41005a4000394d00494900394500494100392d004929003925004921008d7c009d70008c54009a7c008a78009a74008a70 15 32767 6 63 11 2047 24 16777215
def cc_30_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7c7cc0f8846e8ad911b2035e1e7d0bd4b780ae045bc1b2955d22ba05740aa1354029844a637be4e83d8f0b1815c9a988516697ad1d4836104e78027 0xac728f846a005c5a009b6e94336a00ab66009b62005b5e005b5d005b5c005b5a005b5600ab5500ab5400ab4d00aa76005a75940274005a6a008a66005a5e005a5d005a4d93f24c00aa3e005a3d78f23c00c93d00a93900a93593113100392d004929003925004921006b54004a34939038006b6493d24c004a38009a34003a30004928003924938038005b5c7b3354003a3c004a3800da34003a3000492800392400e83800f8285f43587e0348005a5c004a5800aa5400ca507b324800ca4093923c00492800392400ab628f735a00eb4a009a5e93825a00aa56009a5200aa4e00ea4a00aa4600ca4200aa3d00392900392500392100482100ac728f646a7df45a009b6e93c36a00ab66009b6200ab5e93b35a00ab5600cb5200ab4d00aa76003a75011a74003a6a008a66005a5e003a5a93a256003a52003a4d62324c004a3e003a3d004a3c00a93a00393900a93800393600393500393400393100392600392500382a93702800695400393493534c004a38003a3492f17400696400393c00993400493000393493334c004a38003a3400595c7a815400393c00493800d934004930010838004a38003a3400595c92d15400393c0049381ef1340049309303628f535a7de34a92f25a00aa5600aa3d00492a00492900a92667f3587dd348005a5c003a5800aa541ef2507a824892d24000ac728f446a7dc45a009b6e93436a00ab66009b6200ab5e93235a00ab5693135200ab4d003a3d004a3a004a39004a3800aa36003a3500aa3400a97600497592e17400496a00896600595e00495a92c15600495200494d68314c00393e00393d00393c00492e00492d00ad6f009d6b969567009d6300ac6f96846b96346700ac63009c5f95f45b959457009c539113628f335a7db34a009a5f95525b8f125a00aa57952256009a5300aa4f005a4e94924b79e24a00aa4794624693e243005a4291123d00a96f6e416b62216700a96300995f56415b51215700995343d14f38b14b25614717914393612f00392d00a92b00492900a92700392592b123004921007c6e005c62005c5a008c56006b5a006b56005b4a007a6a008a5200393d00493900393500493100e83200b830008e79007e71007d7e005d7d005d75005d72005d6a008d66007c76005c75005c6a008c66005c5e005c5d007b7a008b62007a6a008a66005a5a005a56005a52005a46007a45929244007a3d00394d00494900394500494100392d00492900392500492100da7c007b6a008b52007a5a008a56005a4e007a4a005a42007a3d00392d00492900392500492100b829005e7e005e7d008d7d008d75007c7e007c7d007c6e005c69007c62005c61008c5a008c56007b6a008b5200da7e007a7d00da7c007a5a008a56005a4e007a4a005a42007a3d00397d00497900397500497100392d004929003925004921927072926070007c6e007c62006c5a006c56006b5a006b56006b46006b45008a6a00394d004949003945004941006c6f006c6e007c62006c5f006c5e006c5d007b6f008b6b008b67007b63006b5f92435d006b5b005b59006b57006b55006b53005b51009b4d006b4b006b47006b45008a6a006a5286325000796f00896b00896700796300695f00395d00695b00495900695700395500695300495100994d00694b00694700694543a13f38a13b252137177133007d7e005d72005d6a008d66007c76005c6a008c66005c5e005c5d007b7a008b62008a6e007a6a008a66007a62005a5a007a59007a58005a56005a52005a51005a50005a46007a4578d244007a3d00595d24f15500394d00494900394500494100792d91012900c925007921005a5c007a48007a4091323c007b6a008b52008a5e007a5a008a56007a52005a4e007a4a005a42007a3d00792d01092900f925007921005829005d7a008d6a008d66007c7e007c72008c6a008c66007c5e007c5d007b7a008b62008a6e007a6a008a66007a62005a5e005a5d005a5c005a4e007a4a007a49007a48005a42007a41007a40007a3d91223c00395d00495900395500495143914d24d14500792d90f129907125007921921052920050 15 32767 6 63 11 2047 24 16777215
def cc_30_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xad135a02ac25580a41d14d21a3c3407ca8d591aa031504fcc9721242a20a44008315060200338204b9496011850d581a003010408080010000e48007 0x6b6a008b5a7e534a006a6a006a66006a5a7bd24a948246008a3d008b4c95d274008a4c006a3c008b62006b5a78134a008a6695b265005a5a005a56005a4e005a42008a3d00392d004929003925004921007e7e008e7a008e7995e678008e76007e72008e7100ae70008d7a008d76005d6e005d6d008c7a008c76005c59005c51008b72006b6a008b68006b5a008b587e434a008a6e00aa6d00aa6c006a6a008a69006a68006a66008a65006a64008a6295c26195a260006a5a008a59006a58006a56009a51005a4e7bc24a947246005a42008a3d00396d00496900396500496100392d0049290039250049217e23587e3348005a5c009a54009a507bb248945240008d6e008d62009c5d008c55009b5d009b5c006b56008b55006b5400ab4e7bf34a00ab46944342006a5a7e224a95724693d13d00a93900a935935131008e7e008e72009d6d008d65008c72006c6a7e145a009b6d009b6c006b66008b65006b6400ab5e95135a00ab56943352008b4d008a76008a75009a74008a66008a65005a5e008a5a958256005a52008a4d95624c93c13d00a93900a93593413100392d004929003925004921008d6a006d66008c6a008c66006c5a006c56006b5a006b56006b46006b4500394d00494900394500494195404a00b848008c6a006c67006c66006c5f006c5e006c5d008b6f008b6b008b67008b63006b5f95335d006b5b005b59006b57006b55006b53005b51006b4b006b4700896f00896b00896700896300695f00395d00695b00495900695700395500695300495100694b00694744013f38e13b25b13717b133006b64005a5c7bb2547bf24c005a38009a34006a3094b03800ac5c00ac5400db7400ab5494e038009b5e009b5200ab4d00ab4600ab45006a5a006a56007a4a00a93993313100ab5c00ab5400da7494e24c005a3c005a4c7a524494c23c00ab628fb35a00eb4a009a5e94b25a00aa56009a52005a4e00aa46005a4200aa3d00f92d00a92900a92501092100582100ac728fa46a7c845a009b6e95136a00ab66009b62005b5e00ab5d00ab5c00ab5600ab5500ab54005b5200ab4d00aa7600da7500da74008a6a008a6600aa5600aa5595024d94f24c005a3e005a3d005a3c93b13d00a93900a93593213100392d00492900392500492194d02a94a02894867800ae70006c68006c64006c5800ad6f009d6b00ad67009d63005c63005c62009c5f00ac5b006c5a00ac57006c56009c53005b6b00ab6a00ab6700ab66005b63009b5f005b5b947357005b5300ab4f00ab4e78f34d00a96f00a96b00a96700a96300995f56615b51315700995300a94f00394d00a94b00494900a94700394500a94300494100593f38d13b257137005933006a54006a34005b5c94535494434c941274006a64006a3c009a34005a309423628f935a005b4a94125a00aa56005a4e005a4d00aa4500aa3d006b5a006b56009a5e009a52005a4e005a4d00aa45 15 32767 6 63 11 2047 24 16777215
def cc_30_75 : Nat → List (Nat × Nat) := unpackCursorV4 0x9083908090418f0585678405840082c57c5a70706f446f406e83632e55774b684a4449833f6939193804302026282582258024842051166810580f050a92002a 0x4a3c00392c97c12097d12c004a3897c23400595c97314c00393c006d6f006d67008c6f005c6b985467005c63005c5b008b62006b5a77f34a008a6f007a6e98426b95a26a983267982266008a63007a62005a5b005a5a006a3d00896f6ec16b63716700896300695b00695700594f39014b26014700594398112f00392d97f12b00492997e12700392597b123004921978368004a6800492800392400e8689783608b7350004a60004a4c009a44006d6e008d6a006d66008d62008c6a006c66005c5e005c5d008b6a008b66005b49005b41006a5900ea51006a4900ea4100395900395500395100c93a00393600392e00e92200485100b84d006845006e7e008e7a006e76008e72008d7e003d7a008d76003d72004d6e003d6d004d6c008c7a006c76005c6e005c6d003c5d005c55008b7a008b76004b59003b51005b49005b41006a69979261977259003a51006a498b624100397e00897200696a00396900696800396600396500396400396100395600395500694a00394600c93a00393600392e09d12200385a976058004a38003a3497314c00393c9733608b5350003a60006e7e008e7a006e76008e72008d7a006d76005d6e005d6d008c7a008c76005c59005c51006b69974361006b598b4351008a7e004a72003a6d004a6a004a69004a68006a66003a65006a64004a5a006a56004a4a25f24610523e004a3200897e00497a00897600497200396e00396d00396c00495a00595600394e00494297213e00493200492e00492d006d6f9db56e008d6b9da56a006d679ca566008d639c8562006c6f9c746a006c679b6466005c5f005c5e005c5d008b6f005b6b9b536a9a6367988366005b63005b4b005b49005b4195926b008a63006a5b77d25998725397a251006a4b8fc2498b32417e823b005a3300896f6e816b63616700896397515f00395d00695b00495900695700395597115300495100694b00694700593f38f13b25e13700593310412f095123005b6f005b6b005b69005b67005b63005b61005b5f005b5d005b5b005b59005b57005b55005b53005b51007a6b007a63007a5b009a59007a53007a51005a3b005a3300796f00796b00796700796300795f00395d00795b00495900795700395500795300495100593f00593b00593700593300992f00992300ca7c004a7000397400c964004a7800ca7400397c005b6f005b6d005b6b005b69005b67005b65005b63005b61005b5f005b5b005b59005b57005b53005b51005b45009a6b009a69009a63009a61009a5b008a53005a3b005a3300c96f00396d96e16b00496900c96700396596d16300496100895f6e715b00c95700895300593f00593b00593700593300992f009923005c6f005c6b005c67005c63005c5596f36e96c366005b4e009a6b009a63005a4b005a43009a3900c96f6e516b00c9675c516300594f00594b00594700594300493900393500992f0099237e2370009a7c009a7800aa74007d7e007d7d007d6e007d6296a47d005c79008c75005c71009c5d008c55008b72956370007b62006b5a7e734a009a5d006a56008a55006a54005a4e7be24a00aa46005a42007a3d00397d00497900397500497100392d004929003925004921009e79009e71007d7e005d7d005d75005d72005d6a008d6600ac76005c75005c6a008c66005c5e005c5d007b72008b6a005b5a005b4a93f348008a6a008a66005a5e005a5d005a5c005a5a005a5600aa5500aa54005a4a00aa4978f248007a3d00394d00494900394500494100392d00492900392500492100ab44966070966370005a70005a4c00aa44007b62008b5a00eb4a008a5a008a56005a4e00aa46005a42007a3d00392d00492900392500492100b82d00a82900a825005821005e7e005e7d008d7d008d75007c7e007c7d007c6e005c69007c62005c61008c5a008c5696737294f370007b62008b5a7e634a005a72005a71005a70008a5a008a56005a4e00aa4d005a4c00aa4600aa4500aa44005a42007a3d00397d00497900397500497100392d004929003925004921965072964070005c5d005c55007b6e008b6d00db65007b62006b5a006a5a006a56005a4e005a4a005a46005a42008a3e007a3d005a3a005a36005a35005a34005a3200392d004929003925004921008b4c00da74008a4c005a3c00b828005c5d005c55008b62006b5a005b4a008a6600da65006a5a006a56005a4a005a46008a3d00392d00492900392500492100e82a00b828005d7a008d76005d6d005d65007c7e005c7a008c76005c72008c66005c65008b72006b6a005b5a005b4a962348006a6a006a66005a5e005a5a005a56005a52005a4e005a4d005a4c005a4a961249960248005a4600aa4500aa44005a42005a41005a40008a3d00394d00494900394500494100392d004929003925004921 16 65535 6 63 11 2047 24 16777215
def cc_30_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xb406d00b402cc1ad1aa83aa029c3a7029819e227809e027809d066839a02602980260097060564cd4aa229048c61e145c709381050304003 0x99c01899c46099e57099d47000c96400695400694499b018006c6c99826099606099846099116000f86099646026257c006c7c999460006b7c99727099016099507000f860991260993570992470990274007c56008a498ba340005d6e005d6d007c6e98e462008c6198d460007c5e008c59007c52008c51008b6e98c362008b5a008b56005b4e005b4d98b26998a261008a398b923100f96d00f965005d6f005d6e005d6d006c6f007c6e006c67008c639a5462006c5f007c5e008c5b008c59006c57008c53007c52008c51006b6f008b6e006b679a4362006b5f008b5a006b57008b56005b4f005b4e005b4d9a226b9a1263008a5b008a53006a4b008a43006a3b008a398b823199f16f99a16b99416798f16300895f00895b00895700895300894f00694b00694700894300693b00693710712f09e123989062006e7e008e7a006e76008e72008d7a006d76005d6e005d6d008c7a008c76005c59005c51008b72006b6a006b68006b5a006b587e934a008a7e008a7a008a76008a72005a5a005a59005a58006a3d97916d00696900696597416100392d004929003925004921006a34006d7c98637000aa7c009a74009a7000e870008b7c95b374006b4c008a4c007a3c006d7c006b70008b60007a7c95b268008a60006a3c95b56e008d6d008c6e006c6d83e36d008a62006a60008a52006a4a78023a00396d00496900396500496197824c004a3c98013800393400e82897d12498023c004a30003934 14 16383 6 63 11 2047 24 16777215
def cc_30_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3016602c61d8c0b1816302ba34d687bfcc7c18232c5058809a5d34025454a808c25180230046008c0104519db157a18481a58301030c02100400002 0x9be348005b409bd03000896c9bb15c00695400594c9ba1449b9018006c5f006c5e006c5b006c59006c57006c53007c52006c51008b5f005b5b008b5a008b57008b56005b53008a57008a53006a4f006a4b006a47006a43005a3f9c523b9c1237005a3300895f00895b00895700895300694f00694b00694700694300593f39313b2681370059339c012f9bf12b9bc1279b8123006c6f006c6e005c6b005c69006c67006c63006c62005c61005c60006c5f006c5e006c5b006c59006c57006c53007c52006c51006b6f006b6e005b6b005b69006b67005b63006b62005b61008b5f005b5b008b5a008b57008b56005b53006a6e006a6b006a69006a63006a629c62619b7260008a5b008a53006a4b006a437eb23b005a3300696f00696b00696700696300895f00895b00895700895300694f00694b00694700694300593f39213b26713700593310812f0a2123006d6f007d6e008d6b006d67008d63007d62006c6f008c6a006c67008c66005c5f005c5e005c5d005b67008b66005b65005b5f008b5e005b5d005b4b005b49005b47005b41008a6b008a63006a5b008a53006a4b008a498c0241005a3b005a3300896f00896b00896700896300895f00695b00695700895300694b00694700593f00593b00593700593300c92f0a0123006c7c005c68005c60007b7c005b689ac070008d6e006d6d006d659b0562006c65005c62008b6e005b6d005b5a005b4a005b49008b46005b417bd2699ae2619ab062006d6d006d659b246e007c6d007c5d005c55007b6e005b6d005b5a005b4a005b49007b46005b4100aa6900aa61008a5900aa51007a4a007a4600794a0079469aa06200784a9b0568006c7c005b68005b489a90709ae67800ae709863608bf350009a6c006a68006a64009a60006a58007d7c008d749ac5709ab5689aa560008c7c9a9470005b68005b48005b40007d6e008d6a008d66007d62008c6a008c66005c5e005c5d005b6a005b49005b41008a5900ea51008a4900ea4100ea39005a3100395d00495900395500495100593d00f93500b85d00785900885500b851005e7e005e7d007d7e006d7d006d7c008d76006d75006d749b4572007d6e008d6a008d699b3568008d66007d62008d619b1560008c7e006c7d006c7c006c759af472008c6a008c66005c5e005c5d008b7e005b7d008b6e005b6a005b69005b68005b62005b61005b4a005b49005b48005b41005b407bc2799ad271008a59985251008a498bd2417ea239005a3100397d00497900397500497100395d00495900395500495100593d3911392611350059319a80729a7070005d6e005d6d007c56006b6e006b6d006b5e005b59007b52007b51009a69009a61008a499a016d99e16999916599316198e06298d060005d6e005d6d008c59008c51006b6e005b56008b4e009a3999d16999216198c062009c60009d7000da64006a54006a4498b0709a3028009d708bc340006a4898a0709a047000f870 15 32767 6 63 11 2047 24 16777215
def cc_30_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xcab6ca80c113a7b38cb68c80850f7d8f7d807d807d807d807c037c007c007c007b817b807a826c1d5136421e1d4a0b2401930180018001800180000300000000 0x6d6f006d67005c6f005c6b005c6a005c679e7466005c63005c5d005c57005c55005b6f9e636e005b6b005b6a005b679e5366005b63005b62005b579e4356005b5595f26b008a63006a5b005a4b005a43005a3b005a3a9e32399df238005a36005a33005a3100896f6ee16b00c96700896300695b00695700594f00594b00594700594300593f00393d00593b00493900593700393500593300493100c92f0a8123005d6a005d66007c6a006c66005c5d006c55007b6e005b62005b4a00aa5900aa51006a4900aa4100395d0049590039550049519dd05200b850006d6f007d6e006d6d006c6f007c6a006c67006c66006c57006c56006c55007b6f005b6b007b6a007b67007b66005b63006b57006b569dc355005b4b007a6b007a63006a5b00aa59006a53006a51006a4b006a4900aa4100aa3b005a3300796f00796b00796700796300695f00395d00695b00495900695700395500695300495100694b00694700593f39b13b27113700593300a92f00a923006d6f006d6d006d67006d65006c67006c66006c65005c5b005c5a006c57005c56008b6f008b6d005b6b008b679b3365005b63005b5b005b4b005b49008b47005b43005b41008a6b95e269008a63008a61006a5b008a4b008a49008a4395a2417ee23b005a3300896f00896b00896700896300695b00695700894f00394d00894b00494900894700394500894300494100593f39a13b27013700593310c12f0a7123005d69005d61006c6d005c65005b5a008b56005b4a9d926978726100396d004969003965004961399139005931008b6a008b62006b5a78834a005b42008a6a006a5a78724a006a3d10b13d0a613100392d0049290039250049219d514c9d41409d30409cf03000594c9cd144006c5f006c57008b5f005b5b008b57005b53005b4b008a5b008a57008a53006a4b006a479d623b9d2237005a3300895f00895b00895700895300694b00694700593f39813b26f1370059339d112f9d012b9ce1279cc123006d6f006d6e008d6d006c6f006c6e006c6d006c5f006c57006b6f006b6e9d836d008b5f005b5b008b57005b53005b4b006a6e006a6b006a69006a63006a629d72619cb260008a5b008a53006a4b7ed23b005a3300696f00696e00396d00396c00696b00496900696700396500696300696200496100496000895f00895b00895700895300694b00694700593f39713b26e13700593310a12f0a412300686200b860006c5f006c57007b5f005b5b007b57005b53005b4b007a5f007a5b006a53006a4b006a47005a3f00aa3b009a37005a3300795f00795b00795700795300694b00694700593f39613b26c13700593300a92f00a92b00a92700a923006d6f006d6d007d6a006d67007d66006d65006c6f006c6e006c6d007c5d005c5b005c5a006c57005c56007c55005c54007b6f007b6d005b6b007b6a007b67007b669b1365005b63005b5b005b4b007b4a005b49007b47007b46005b43005b41007a6b00aa69007a63007a61006a5b008a5900aa51007a4b007a4a00aa499c9248007a46007a43007a4100aa3b005a3300796f00796b00796700796300695b00695700794f00394d00794b00794a00494900494800794700794600394500394400794300494100593f39513b26b13700593300a92f00a92300784a00b848006d6f007d6e008d6b006d67008d63007d62006c66008c5e008b6f005b6b008b6a008b67008b66005b63005b49008a6b008a63006a5b008a53008a49009a3b005a3300896f00896b00896700896300895f00695b00695700895300593f39413b26a13700593300992f009923006d6e006d69007d62006d61008c6a008c66008b6a008b62006b5a006b527ec34a005b42006a5e006a52005a4e005a42006a3d10913d0a31319c414c9c31409c2040 16 65535 7 127 11 2047 24 16777215
def cc_30_79 : Nat → List (Nat × Nat) := unpackCursorV4 0x82c08089808080027fc17c0f73636ed26956621d5b1c580c57c156c45681564156405544554054c254c054c0510f45ed37f82a761fea14ad0ed70e8107db001f 0xa0157ca0047c008c749ff46c9fe464008b7c008b4400b848019844005b609fc260008b6c9fb566007c6e9fa466008b6e005b62005b59005b45009a59009a4900494900394500b84900b84800b845016844005e7e005e7da0c57ea0b57ca09566a0847e9dc47c008c76006c74007c6ea0646ca05466a02464008b7e005b7d008b6e005b69005b62005b61005b59005b45008b44009a79009a71009a59009a4900397d0049790039750049710049490039459fd0729f90709f6048005d6e005d6d005b6a005b69008b66005b61008b56005b55009a59008a5100395d00495900395500495100885d00b85900b855006851005d6e005d6d008b6e005b6d008b5e005b59005b52005b51009a69009a6100396d00496900396500496101786e00b86d01786c00686900b86500b86200b86100b8609f735f005b5b9f6357005b53009a5b009a53009a3b005a3300f95f01095b00f95701095300593f01093b00f93700593300992f00992300b85f00b85b00b85700b85300b83b00982f00982300b81f00b81b00b81700b813a20566a1f46ea12466a0d36f005b6b9f8367005b63005b599e4345009a6b009a63009a59009a49009a3b005a3373316f6f416b63b1675c716300494900394500593f39c13b27213700593300992f0099239f5048005d6e005d6d005c5e005c52006b6d006b65006b4d006b459ef1699ec1619ea0629e906000e86000da649f224400e87000e82800e87000e8189ef47c00c9649ee14400e8189ec47c00ca74005d6e005d6d9ea36e005b6d9e936c007b5e005b52008b46005b4500ea6900ea61005a3a005a3600c96d00c965005d6f005d6e005d6d006c6f006c67006c5f006c57005b6f9f336e005b6d005b5f007b5e005b5b005b57005b53005b52005b47008b46005b459f126b9f0263008a5b008a53006a4b005a3b005a3a005a36005a3300c96f9ed16b00c9679eb16300895f00895b00895700895300694b00694700593f00593b00593700593300c92f0ae1239e8062005d6f005d6e005d6d006c6f006c6d006c67006c65006c5f006c5d006c57006c55005b6f005b6b005b6a005b69005b67007b66005b63005b61005b5f005b5d005b5b005b5a005b57007b56005b55005b47007a6b007a63007a5b00aa59007a53007a51006a4b005a3b005a3300796f00796b00796700796300795f00395d00795b00495900795700395500795300495100694b00694700593f00593b00593700593300a92f00a923005d6f005d6e005d6d006c6f006c6d006c67006c65006c5f006c5d006c57006c55005b6f005b6d005b67005b65005b63005b5f005b5b005b59005b57005b53005b51005b4d005b47005b45008a6b960269008a63008a61008a5b008a53006a4b005a3b005a3300896f00396d00896b00496900896700396500896300496100895f00895b00895700895300694b00694700593f00593b00593700593300c92f0ad123006d6f006d6e006d6b008d6a006d67006d66006d63007d62006c66005b6f005b6b005b6a005b67008b66005b63008a6b008a63006a5b006a59006a53009a51006a49005a3b005a3300896f00896b00896700896300695f00395d00695b00495900695700395500695300495100593f00593b00593700593300992f009923006d6f006d67005c6f005c6b005c67005c63005c5d005c57005c5596236a008b62006b5a005b4a005b42008a6f007a6e00da6b96026a00da6700da66008a63007a62006a5b006a5a005a3d00896f6f316b00c96700896300695b00695700594f00594b00594700594300c93d0ac13100c92f00392d00d92b00492900c92700392500d923004921005c5d005c55008b6e008b6d00db65008b62006b5a006b56005b4a008a6600da65006a5a006a56005a4a005a46008a3e008a3d00392d00492900392500492100e82a00e828006c6c005c5d005c55004a6a00ca66005a4e004a42003a3d004a3a00ca36003a3500896e00496a9e116600496200495a00695600494d00494a00594600494501314400393e00393d00492e00492d00481a00e818006c5f006c57005b5f005b5b005b57005b53005b4d005b47005b45008a5f9e225b00da57008a53006a4b006a47005a3f005a3b00895f6f115b00c95700895300694b00694700593f00593b00593700593300c92f00d92b00c9279e0123 16 65535 6 63 11 2047 24 16777215
def cc_30_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xa712903a3068c09f127c09d0a5879602502940240468a19825e217805818da23210a8826107c71a1468011242870a0028001240010000000 0x5e7c005b78006b74a03354004e7ca1c178003974a16164a1c27c004a70003974a1b16400396c010960004e7ca1957c008b7c005b7000396ca15160a18070a1616c010860004a78a1527400397ca14018a1e36f9d836d005b6b005b69008b67006b65005b63005b61008b5fa0e35d005b5ba05357a02355005b53009a6b009a69009a63009a61009a5b008a53009a3b005a33a1d16f00396da1a16b004969a17167003965a1316300496100895f6f815b64015700895300593f39e13b27513700593300992f009923007c5e005b45006c6e007c5e005b45006a6e006a69006a62009a61a11260a0f56e008d6d005b69005b61008b56005b55005e7e005e7d008d76008d66a10564007c7e007c7c008c76a0e474007c6e006c6c008c669d8464005b7a005b79008b76005b71008b66005b65005b59005b45009a69008a61008a59009a4900396d00496900396500496100494900394539d1390059319f7048006c74a04464006b44a01070005d6a008c66006c56005b45009a59006a51009a49004949006c6c007c5c006b449fc060005e78006c6c007c5c005b70006b44a0a2709fb060005d68007b7c006b5ca0007000b850a0756e007d6d007c56007b6e005b6d005b59005b51008a499ff062005e78008c6c008b7c005b70008b5c005b509fa060005d69a0445ea0336e005b69005b62005b61008b5e005b5d9fe052016844 14 16383 6 63 11 2047 24 16777215
def cc_30_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2a5931f839f6e2b4a48448b44804205410240023a0c3a003a003a0039813803380038003800378137803780378035052a162a00298129802980288215a6002b 0x7c5f008c5b008c57007c53005b5f005b5b005b57005b4f005b4b005b47005b43007a5f00aa5b007a5300aa4f008a4b008a47a40243005a3f005a3b005a3300795f6fc15b00c95700795300c94f00894b0089474cf14300593f00593b00593700593300c92f00a92b00a927a3f123007c5f008c5b008c57007c53005b5f005b5b005b57005b4f005b4b005b47005b4300aa5b007a53008a4b8c4243005a3b005a3300495f00495b00495700495300494f00494b00494700494300493f00493b00493700493300492f004923007c5f008c5b008c57007c53005b5f005b5b005b57005b4f005b4b005b47005b43003a5f003a5b003a57003a53003a4f003a4b003a47003a43003a3f003a3b003a37003a3300a95b00795300894b8c314300593b00593300392b003923007c5f008c5b008c57007c53005b5f005b5b005b57005b4f005b4b005b47005b4300aa5b007a53008a4b8c2243005a3b005a3300795f01095b00c95700795300c94f00894b00894701094300593f00593b00593700593300c92f01092300785300b84f00884b00884700b84300583300b82f00b82300b81f00b81b00b81700b813007d6f008d6b008d67007d63005c6f005c6d005c6b005c6a005c67a4e466005c65005c5f005c5b005c57005c53005b6fa4d36e005b6d005b5f005b5da4c35c005b5b005b5a005b57a4a356005b55a42354005b53005b4f005b4e005b4d00aa6b007a63008a5b8c1253005a4b005a43005a3b005a3aa41239a3e238005a36005a33005a3100796f6fb16b00c96700796300c95f00895b0089574cd15300594f00594b00594700594300593f00393d00593b00593a004939a3d138005937005936003935a3c13400593300493100c92f0b012300583aa3b038a3836d006b65006b4d006b45006a6e006a69006a62009a61a36260006969a23161005e7ca3847c006c6c006b44a35270006b4d006b45006c6c006b44006c6ea3646c007c5ea3536d005b69006b65005b61006b45a2516d006969006965a22161016844a3214ca31140a30040a2c03000896ca2a15400594ca29144a28018007c5e008b5f005b5ba0a357005b53006b45005a3fa3323ba2f237005a3300895f6fa15b64515700895300593f3a113b27a137005933a2e12fa2d12ba2b127a27123a25270a2357ca22370a3946e007c5ea3736f005b6b005b69006b67005b63005b61008b5f005b5ba09357005b53006b45009a6e006a6b009a69009a63a34262009a61a26260009a5b008a53009a3b005a33a2416f00696b006967a2116300895f6f915b64415700895300593f3a013b27913700593300992f009923007c66007c56007b6f007b6d005b6b007b67a06365005b63007b5f006b5d005b5b005b59007b579dc355005b53005b51007a6b007a63007a5b009a59007a53007a51008a49009a3b005a3300796f00796b00796700796300795f00395d00795b00495900795700395500795300495100593f39f13b27713700593300992f009923 16 65535 7 127 11 2047 24 16777215
def cc_30_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d15beafdf500f0947800bc001e000e09f7000b7e05ba0add006dc1b6e01b700d017595da5ed91e22859332a099008c7025f8827d01125889003b921590848c8161c0016 0xa6845fa6745ba62457a60453a5f35f005b5b005b539f934f005b4b9a7347005b4396425b9262538fe24b8c924300ea3b005a3300f95f01095b00f95701095300f94f01094b00f94701094300593f01093b00f93700593300f92f01092300585b00b84f00b84b00b84700b84300b83b00b82f00b82300b81f00b81b00b81700b813005d6f005d6e005d6db4546fb4246db3e46bb384679ca465b2e463b2b45fb2a45bb21457b19453b1836fb1736ea4d36db1835fb1735e005b5b005b59005b53a4e352005b519f834f005b4b9e734a9a6347988346005b43b0d26b79e269b07263afa26196325b9252538fd24b8c82437ef23b005a33aef16f00396dad716b004969ab7167003965a9a16300496173715f6ff15b6461575ca15358314f56814b51c1474d214300593f3a213b27c13700593310d12f0b7123a69062a5e060005c6e005c6d005c5e005c52005c51008b6d008b69008b65008b61006b5d006b5500aa6900aa6100c96da5616900c965a53161a51062a50060a5c05200e818005c5f005c53008b5f008b5b008b57008b53007b4f007b4b007b47007b4300aa5b00aa53007a4b007a43008a3b008a3300c95fa5a15b00c957a5915300794f00794b00794700794300893f00893b00893700893300a92f00a923a5805200e818005b6ca5647ca4945400c964a5514400e818a5347ca4845400ca74005d6e005d6d008c69008c61a5136e005b6da5036c007b5e005b5d005b4d005b4a008b46005b45a4734400aa6900aa61005a3a005a3600c96d00c96500593a00593600583a005d6f005d6e005d6d008c6f008c6b008c67008c63007c5f007c5b007c57007c53005b6fa5b36e005b6da5736c005b5f007b5e005b5d005b4f005b4d005b4b005b4a005b47008b46005b45a46344005b4300aa6b00aa63007a5b007a53008a4b008a43005a3b005a3a005a36005a3300c96fa5416b00c967a5216300795f00795b00795700795300894f00894b00894700894300593f00593b00593a00593700593600593300a92f00a923a4f06200583a007c6f007c6b007c67007c63007c5f006c5d007c5b007c57006c55007c53005b6b005b6a005b69005b67007b66005b57007b56005b55005b4f005b4b005b47005b43007a6b007a63007a5b00aa59007a53007a51008a4b008a43005a3b005a3300796f00796b00796700796300795f00395d00795b00495900795700395500795300495100894f00894b00894700894300593f00593b00593700593300a92f00a923005b5f005b5b005b57009a5b007a53005a3b005a3300795f6fe15b00c95700795300593f00593b00593700593300992f009923006d6e007d62005c5d005c55007b62006b5a005b4a007a6e007a62005a5a005a4e005a42006a3d00392d00492900392500492100e82a00b828006d6f006d6e006d67006d63007d62006c6f006c6e008c6a006c67006c66007c62005c5f005c5e005c5d005b6f005b6b005b6a005b67008b66005b5b005b59005b57005b53005b51005b4d005b4b005b49005b47005b45005b41008a6b007a63006a5b006a59006a53a4b251006a4b006a498c7241005a3b005a3300796f00896b00896700796300695f00395d00695b00495900695700395500695300495100c94d00694b0069490069470069454d114100593f00593b00593700593300c92f0b512300c95400e81800ca64005c5e005c5d008b59008b5100aa5900aa5100c95d00c955005c5f005c5e005c5d006b5f008b5b006b57008b53006b4f007b4b006b47007b4300aa5b00aa53007a4b007a43006a3b008a3300c95fa4915b00c957a4815300794f00794b00794700794300893f00693b00693700893300a92f00a923a47052006d6e007d62005c6a008c66005c5d005c55007b62006b5a005b4a007a6e008a66007a62005a4e005a46005a42006a3d00392d00492900392500492100e82a00e828005c6a008c66003a5d004a5a006a56003a5500796e00896600496200395e00395d00594e005946004942a4413e00493200492e00492d006c5f008c5b006c57007c53005b5f005b5b005b5a005b57a46356005b4f005b4b005b47005b4300aa5b007a53006a4ba45243005a3b005a3300795f6fd15b00c95700795300c94f00694b006947a4314300593f00593b00593700593300c92f0b3123007d6f008d6b008d67007d63005c6f005c6b005c67005c5f005c5b005c57005c5300ab6a007b62008b5a8c6352005b4a005b42007a63007a62009a5f008a5b006a5a008a57006a56009a53005a43005a42005a3d00796f00a96b00a96700796300995f00895b00895700995300594f00594b00594700594300c93d0b213100a92f00392d00a92b00492900a92700392500a923004921007d6e005c55007b6e007b62008b55005b4a007a6e008a66005a4e005a46008a3e00492900392500e828004a6a00aa66005a4e004a42003a3d004a3a00aa36003a3500796e00496a00a96600496200495a00895600594e00494a00594600494200393e00393d00492e00492d 17 131071 7 127 11 2047 24 16777215
def cc_30_83 : Nat → List (Nat × Nat) := unpackCursorV4 0x8281820180837c097c007c007c0078877684708c6e056512640263815a925786560356005483548053822e4b2591208a2080208020801e84111b1100098f0013 0xa7f350007b44008c6ca7d460008b44005e78008e74005e70008c6ca80460a7e37c005b70008b44a7c270a7a47c005b4898e344a79248a7814801394400b848005e7c005d6c005b68005b60005d6e005d6d005c5e005c5d008b69008b61007b4d008b4500aa6900aa6100f96d00f96500ac7ca7137000da6400aa4401782400ac6e00ac6200ec5a98b45600da6600da65008a5a008a5600aa4600aa45a7123d00392d00492900392500492101782600e82501782400ac7ca7137801783400ac6e00ac6200ec5a98a45696636a8d235200eb4a005a6a008a5a008a56007a4aa7123d0bb13100392d00492900392500492100e83d013a7c004a7000397400c9646a314400c814004a78013a7400397ca6d57c008c74008b44008c7ca6b470005d6f005d6e005d6da9946fa9746da9546ba94469a90467a8b465a85463a84461a8245fa8145ba7b457a77453a7636fa7536ea5f36da7635fa7535e005b5b005b59005b53a4f352005b519fd34f005b4b9e834a9a8347989346005b43a7426ba73269a72263a7026196525b9272538ff24b8cb24300ea3b005a3301396f00f96da6f16b01096901396700f965a6e16301096101395f70015b0139575cb15301394f56914b0139474d314300593f01393b01393700593301392f0b812300585ba6c04f00b84ba6a04700b84300b83b00e82f00b82301381f00b81b01381700b813007c6a007c66007c56008c55007b5d005b59a00355005b5100aa59007a51008a4900aa4100395d00495900395500495100b859007d6e008c66008b55005b49008b45008a49004949003945008849008845007c5e007c529fc34d008b45007c6e007c6d007c5e007c52008b6ea6636da6536c005b69008b65008b62005b61005b609fb34d008b45008a6e008a69008a62a64261a6326000396d00496900396500496100b86d00586900886500b861007d66007c6e005b49005b489ac34598d344008a59009a49a6124800494901094800394500f94400b84900b848005d6e005d6d007c5d008c55005b6a005b69005b61008b4e005b4200aa59007a5100aa39005a3100395d00495900395500495100593d00f935 16 65535 7 127 11 2047 24 16777215
def cc_30_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xc502c54b102b837cc9dc575097585b095464c2528248091823e20f803e00f803e009d727009c027009c022147060c40300090c0c6000c000 0x3d6eaa556d003c6e003c62aa4460003b6e00cb6daa235e00cb5200cb4a990346003a6e003a69003a62aa1261a9f26000396e00496da9e16c003862a9c370003a70010870005e7e005e7dab657dab4579ab0575aaf571aad47eaae47daad46e005c69a52462005c619eb45a98f456aab379aaa371003a7d004a7a004a79004a78aa6276003a75a9d274004a6a64726658425e004a52004a4a27d24610e23e004a3200397e00397d00397c00396e00496a00596600496200495a00895600394e00494a287146004942a9b13e00493200492e00492da6e072010870a96478008c74007b5c005b50008b44009828017824005d6a005d66007d62008c6a008c66008c56008c55007b5da00355005b51a0134d008b45a98259008a51008a498d324100395d0049590039550049510089494d7141a6d04d008845a8a454016844a9657c008c749fe464008b7c008b440198449fa466008b6e008b62008b45009a49004949003945019845016844008c6ca89460008c6ca88460008b5ca873509ab57c008c6ca86460a7e37ca9327001397ca92170a9107c008d6e008d6d008c6e008c6d008b6ea6636da6536c008a6e008a69008a62a8f261a8e26000896e00396d00f96c00496900396500896200496101096000886ea8d06da8c06ca8a46ca7f36ca89260a88160a8706ca86574008c7c008b7c98c354005b4898e344a80566007c6e005c66008b6e008b629a9355005b499ac34598d344009a59009a4956c159004949003945a6b055008849a8357c007b5c005b50008d7c005c7c008c74008b54005b48008b44a7f36c007b44a7d260 14 16383 6 63 11 2047 24 16777215
def cc_30_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x90023828e02245880620074510f13c1cf003a08e803a00e413318b0724208c123007c41a145c3140c4c10a2424107081c0040c1000400004 0xb84800c844abc26000396c00496000c86c00b860996344005d6e005d6dabe46dabd469abb465aba461ab936e00cb6dab935e005b5900cb52005b5100cb4a99534600ea6900ea6100396d003969003961004869003e7e004e7d004e7c003d7e28657d28457c005d6e005d6d003c7e008c7dad647c003c75003c72ad5470ad346dad1469acf465acc461003b7e00cb7d64b37caca36e00cb6daca35e005b5900cb52005b5100cb4a994346003a7e003a79003a72ac9271ac3270ac1269abf26100397e00397d00396e00396d00396c003969aa6162003961a9d160003872ab807001386200f860004a68003a64004a5000396c00c964004960006954ab515401085800396cab347cab2370003a7c004a70ab117c010870992464993454004a58003a54008964004958008954004a68003a6427e24400396c003968005964004960007944aa2274003a3c004a30aac134010838004a40004a38003a34a9c14c00393caa336c00396c013860aa036c00396c013860013850004e7c27f57caa947064837caa236caa8270aa717c00396c013860004b44aa335e00cb52004c6caa3360aa0260aa035e00cb5200cb4a991346 14 16383 6 63 11 2047 24 16777215
def cc_30_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xd50b540d5033c6ce07380ba5242a7b55a1368019046305689561130a4b052c045190c23b20d463500c832d14b012a0841a0f041890600006 0xb848014844add36cadc26000396c00496001486c00b86099c344005d6e005d6dadf46dade469adb465ada461ad936e00eb6dad935e005b5900eb52005b5100eb4a99b34600ea6900ea6100396d003965004961003869005e7e005e7daee57daed579aea575ae9571ae747eae847dae746e005c69a54462005c619ed45a99a456ae6379ae4371ae327e003a7dae227c003a75004a72004a71004a7000397600397500397400c96600496500c96400495a0089566a51460049456a2144ae013e00493200492e00492da6f07201087000481aad8018005d6e005d6d008c6d004c69008c65006c61008b6e008b6d008b5e005b59008b52005b51006b4e006b42ac2269ac026100396d00396900396101386200f860005d6e005d6dacb36e00cb6dacb35e005b5900cb52005b51009a69009a6100396e00396d00396c003969aa9162003961aa416001386200f860ad457c006c7cac8270abe070003b54008d7c008c7c003c74ad237cac7270004948003944abd07000f848006c6c011a6c4a0260abc060004e78003e7449f670006c6cad0270ac626000397c00497000f870abb060003c5c008d7cace47cacd37c999344ac5270aba070aa316000f86028257c004c7c008b7cacb370ac4270aa2160ab907000f8607b23780c3370004a7800397caa117000f87000494800394400f848009a6c4a026000396c00496000f860998344aa016000f860005d6e005d6dac846dac7469ac6465ac5461ac436e00cb6dac435e005b5900cb52005b5100cb4a997346004a690392650c326100396e00396d00396c003969aa8162003961a9f16001386200f86000f828ac257c009d705f047c7b2370004a7000492800392400e87000f828ac057c009d7064a47c0c3370011a7c00e870 14 16383 6 63 11 2047 24 16777215
def cc_30_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1b300cb0714697ba4078e0a38089160c68205f847915e4074150b23f0ce073608d022a28945220c7c31918601150c3c605281400014000 0xc3340004a3c0c414000392cafc12000e830afd12c004a38afc23400595c00a954a9c14c00393c00ad6f009d6bb05567009d6300ac6f005c6b005c63009c5f005c5b9ad457005c5394f36a8d93527c134a005a6b005a6a009a5fb0325b006a5ab02257006a56009a5300aa4b007a4a7b523d00a96f70216b64916700a96300995f57115b51d15700995300594f3a314b2801470059430c2131b0112f00392daff12b004929afe127003925afb123004921004d784e3574003d70006c740049580039544dd140ab147400f848ab567caf727000397c00497000f870008d74003c7c008c749a034400494800394400f870011a7400392c00492000f828af1378004a780c1130004928003924af1370004a70004a4c00aa4400f870004e7e003e7d004e7c005d7e005d7d003d6d004d69005d65003d61af947daf8479af6475af5471003c6d008c65af437e00cb7d003b6d004b6900cb65003b61af435e005b5900cb52005b5100cb4a99f346af3279af2271af0269003a61ae317a003979ae217800397600397500397400397100396600396570115a00395600394e4dc14200c93a00393600392e0c012201387200f870ace164004958adf018004a58003a54008964004958008954010858ade018003964add018006954adc018aec47caeb370003a7c004a7000c97c004978003974006954010870adb01899d46499e454004968ad4154ada01800c97400396400e81800c964003954ad9018004a38003a347a714c00393c01083800e818003a30004940ae513400e818004e7c003974aa716400c9546a4134013870003966004965a9e16400c95600495500c936004935ae112e00492200481a7a7378003a78ae117c004970010870 14 16383 6 63 11 2047 24 16777215
def cc_30_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xa51f394652846508422e881814246f47068d051612107408681010201f4435a4469486190c021803d1874185e30b0211142200383050806100a08005 0x5d6a007c66007b6e007b62007b5e006b5d009a59009a51008a4900395d004959003955004951b1f05200b850005d6e005d6d007b6e007b6d007b5e005b59007b52005b51009a6d009a69009a6100396d004969003965004961a79062a61060005d6e005d6d007b6e007b6d007b5e005b59007b52005b51009a69009a6100496d004969003965004961a78062010860005d6e005d6d003b6d003b69003b65003b61007a6e007a6d007a5e005a59007a52005a5100996900996101386200f860005d6e005d6d007b6e007b6d007b5e005b59007b52005b51009a69009a6100396d00496900396500496100b86200b86100b860005e7e005e7d007d66b2047eb1e47c007c6e007b7e007b7d007b6e005b69007b62005b61005b49005b489b43459a5344009a79009a71008a59009a49b1d24800397d004979003975004971004949b1c148003945b1b144a77072a60070b1a048005e7e005e7d005e7c005d6e005d6d005d6c008c7d008c75007c5d008c55005b6a005b69005b68005b62005b61005b60008b4e005b4a008b46005b4200aa7900aa7100aa59007a5100aa39005a3100397d00497900397500497100395d00495900395500495100593d3a4139281135005931a76072a5f070005d6f005d6e005d6d005c5f005c5e005c5d008b6f008b6b008b67008b63007b5f007b5b007b57007b53007b4f007b4d007b4b007b47008b45007b4300aa6b00aa63007a5b007a53007a4b007a43008a3b008a33af416fae716baca167aad16300795f00795b00795700795300794f00794b00794700794300893f00893b00893700893300a92f00a923a75062009a64006a58b1102800f818006a540108287bd67c7ba370006a54b1517cb1417000e870b0f0287a037000da6400aa447a426000f96c010960b1006c005d6e005d6db1146d009c69b0f465009c6100ab6e00ab6d00ab5e005b5900ab52005b5100eb4a9a334600f96d01096900f965010961005e7e005e7db1657d009d79b13575009d7100ac7e00ac7d00ac6e005c6900ac62005c619f145a9a2456b083727b537000da6600da6500da64008a5a008a5600aa4600aa4500aa44b0823daf317dae6179ac1175aab17100392d004929003925004921a74072a73070b1202ab0e028b043688dd350006a549ae67c8da370009a7cb0b17cb0a17000e87000db6400ab44a71070005e7e005e7db0c57d009d79b09575009d7100ac7e00ac7d00ac6e005c6900ac62005c619f045a9a1456b0837a7b537896736a8dc3527f034a005a6a008a5a008a56007a4ab0823daf217dae4179abf175aaa1710c513100392d004929003925004921a72072a70070006a34b06370009a7c005a78006a74009a70009b6c006b64b0424c8da3608db350006a58009a50af124c004a3cb00138003934afd124004a40b0023c004a30004940003934 15 32767 6 63 11 2047 24 16777215
def cc_30_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xd539a5171cbdf12b32d55464f749819205220a363c6c08d811b0236042917444e4119eaa92b41c27e14ee39d8132245c20b2196401dbc05d80028000 0x5e7e005e7db4157eb4057c008c76006c74a05466a02464008b7e008b7d008b6e005b69008b62005b61008b45008b44009a79009a71009a49af817daed179ad1175ab4171004949003945a95072a94070b3f048006d7c009d707ba3788da370a8f070005d6e005d6d008c6e006c6d006c6cb36462b31460008b6e008b6d008b5e005b59008b52005b51006b4a006b4683d2658da261af716daeb169ad0165ab2161a93062a8e060003d6a003d66003d62005c5e005c5d006b5d008a5e008a5d008a4e005a49008a42005a41006a3a006a36b15159b0b15101385200f850005d6e005d6d008c6e006c6d006c6cb35462b30460008b6e008b6d008b5e005b59008b52005b51006b4a006b46b14269b0a26100496d004965004961a92062010860005d6e005d6d006c6d008b6e008b6d008b5e005b59008b52005b51006b4a006b4600ea6900ea6100f96d01096900f965010961008d7e008d7d9b357c005d6e005d6d008c7e008c7d008c6e006c6d006c6cb34462b2f460008b7eb2837db2637c008b6e008b6d008b5e005b59008b52005b51006b4a006b46008a7e008a79008a72b3d271b3c270b13269b0926100897e00397db3b17c004979003975008972004971b3a170af616daea169acf165ab0161008872b39070a90062a8b060a8a050006c6ca89060006c6ca880609b057cb3747c006c6cb2737cb36270b35170a86060008d6e008d6d008c6eb3346c008b6eb3236d008a6e008a69008a62009a61b3126000896e004969008962004961b30160008862005e7e005e7db34576b2f574b29566008c7e006c7c007c6e005c66008b7e008b7d008b6e005b69008b62005b619af3559a4354005b49005b489b43459a5344009a79009a71009a59009a49af517dae9179acc175aaf171573159004949003945a85072a84070005c68007b7c005b48a83070007d6a007d66005c6a005c5a005c56007b6e007b62006b5a006b56006b4a005b49007b46005b41008a5900aa5100aa4900aa4100394d004949003945004941005e7e005e7db2d57e007d7db2c57c006c7d006c75007c6a007c66007c56008c55007b7e007b7d007b6e005b69007b62005b61006b5e007b5d007b5c005b59a08355006b52005b51005b50006b4a006b4600aa7900aa7100aa59007a51008a4900aa4100397d00497900397500497100395d004959003955004951a82072a68070005e7e005e7d008d7e008d7c007d6e005c7e005c7c008c76006c74008c66007b7e007b7d007b6e005b69007b62005b61008b55008b54005b49005b48008b45008b44009a79009a71008a4900397d004979003975004971004949003945a81072a67070006c6cb2737c007b44b24270a80060005e74005e70005d78006c6c005b58005b50a66060a7f050006d66005d61005c6a005c69a03466005c61005c5e005c5d006b6d006b65008b5e006b5d006b55b27352004959004951a7e052a65050006d7c008c547bf378b0637000da7c009a74009a70a64070006c6c007b44a7d060005d6e005d6d008c6e006c6d006c6c006c65b24462007c5e007c52007b6e007b6d007b5e005b59007b52005b51a0a34d006b4a006b46008b45008b44b2326d87c265009a6187725500396d004969003965004961a7c062a63060005e7a005e79005e78006e76008e75006e74005e71005d6e005d6d007c7e007c7d008c6e006c6d006c6c006c65b29462007c5e007c52008b7eb2837db2637c005b79008b75008b72005b71005b70007b6e007b6d007b5e005b59007b52005b51a0934d006b4a006b46008b45008b44008a7e008a79008a72b25271b222707be269b0526100397d00497900397500497100396d004969003965004961a7b062a62060005d68007b7c006b5ca7a07000b850 15 32767 6 63 11 2047 24 16777215
def cc_30_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x91f48d52898f860e7e2071b2718070066e866d846d026a0c68476744670166c16291543a50cd433742c14185366d273d25861932190014d106b9054503c6000f 0x7d7e007d7d007d6e007d62008c7e005c7db6347c005c79005c75005c72005c71005c70007c6e005c6d005c65005c62005c5d005c5a006c56005c55008c54005b7d005b7a005b79005b78006b76005b75006b74008b66005b65005b5d005b5a006b56005b55006b54005b4e005b4d008a7e008a79008a72b61271b5f270b49239005a3100397d00497900397500497100393d004939003935004931007d66006c6e007c6d005c65005c62007b66005b65007b4e005b4d009a69007a61008a59009a39005a3100393d004939003935004931007c6e005c6d005c65005c62007b66005b65005b4e005b4d009a39009a35005a3100393d004939003935004931007c6e005c6d005c65005c62007b66005b65005b4e005b4d009a39005a3100393d004939004935004931007e76007d7e007c7e005c7d005c75005c72005c59005c58005c55b5d454007b76005b75005b55b2c354005b4e005b4d009a79007a71008a69009a59b5c258009a39005a31004959b5b15800395500c95400393d00493900393500493100e858005d6f005d6e005d6d007c6f007c6b007c67007c63007c5f007c5d007c5b007c57008c55007c53005b67007b66005b65005b57007b56005b55a57354005b4f005b4b005b47005b43007a6b007a63007a5b007a53008a4b008a43005a3b005a3300796f00796b00796700796300795f00795b00795700795300894f00894b00894700894300593f00593b00593700593300a92f00a923008d7c006c74b58464008b44b5007000e848008d74006c7c008b54005b48007b44b4f07079037000aa4400e87000e82879037800e87000ab6a8e6352005b4a006a5a006a56005a4a79023d0ce13100392d00492900392500492100ca7c004a7000397400c96428e14401087000e818004a7800ca7400397c010870016844007b44008c6db50469008c65b4f461007b6e005b6d007b5e005b52005b51005b4a008b4600ea6900ea6100c96d01096900c965010961008c6f006c6db5746b008c67006c65b56463007c5f008c5b008c57007c53005b6f007b6e005b6d005b5f007b5e005b53005b52005b51005b4f005b4b005b4a005b47008b46005b43b5526b78f269b54263b5326100aa5b007a53008a4b8e4243005a3b005a3300c96f00396db5216b00496900c967003965b5116300496100795f70615b00c95700795300c94f00894b0089474e214300593f00593b00593700593300c92f0cc123b4e06200b860008b62006b5a005b4a008a6a008a66005a5a005a4e005a42006a3d00392d004929003925004921006d6f006d6b008d6a006d67006d66006c6f008c6a006c67006c66005c5f005c5e005c5d005b6f005b67005b63005b5b005b59005b57005b53005b51005b4b005b49005b47005b41008a6b008a63006a5b006a59006a53b4c251006a4b006a498e3241005a3b005a3300896f00896b00896700896300695f00395d00695b00495900695700395500695300495100694b00694700593f00593b00593700593300c92f0ca123005a34b4a370009a7c006a78006a74009a7000ad6f009d6bb49567009d63005c6f005c67005c63005c5f005c5b005c57005c5393f36a8e2352005b4200da6b78f26a009a5f00da5b006a5a00da57006a56009a53005a43005a42005a3d00a96f70516b00c96700a96300995f57715b00c95700995300594f00594b00594700594300c92f00392d00d92b00492900c92700392500d923004921b6556fb6456bb5e567b5a563005c6fb5946e005c6d005c67005c65005c63005c62005c5f005c5b005c5a005c579b5456005c53005b67b4d366005b65005b5f005b5b005b5a005b57b4b356005b53005b4f005b4e005b4d96826b92826390025b8e0253005a4b005a43005a3bb48239005a33005a3100c96f70416b00c9675cc16300c95f57415b00c9574e015300594f00594b00594700594300593f00393d00593b00493900593700393500593300493100c92f0c8123008c54b0437000da6400aa44a9807000b828005e7e005e7d005d6a005d66007d62b4147ab40478008c76006c75006c74008c6a008c66008c56008c55008b7e008b7d008b6e005b69008b62005b61006b5e007b5d007b5ca08355006b52005b51005b50a0c34d006b4a006b46008b45008b44b16279b0c271b46259008a51008a498df241af917daee179ad3175ab617100395d0049590039550049510089494df141a99072a97070009c5d006c55008b62006b5a7c534a008a6a008a66006a5a009a4a00aa46006a3d00392d004929003925004921b4402a00b828005d6b005d6a006d67005d66006d63006c6f008c6a006c67006c66006c57006c56006c55008b6f005b6b005b63006b5f006b5d006b579dc355005b53a0b34d005b4b006b47006b45008a6b008a63006a5bb43259006a53006a51006a4b006a498de2417f123b005a3300896f00896b00896700896300695f00395d00695b00495900695700395500695300495100694b0069490069474de14100593f3a513b28813700593311112f0c6123006c74a04464b37454008b44a96070008c66008c56b33454008b45009a49004949005d6e005d6d008b6e008b6d008b5e005b59008b52005b51009a69009a6100f96d01096900f965010961008869 16 65535 6 63 11 2047 24 16777215
def cc_30_91 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b1286927f5d7760721572007200720072007143714071407140710171007100700467e1597a4e2d4c0840ae3a982eb01ffb15a90d610a4c0944078706c3001b 0x7b5fb5b35bb1c357007b53009a5b007a53009a3b009a3300495f00495b00495700495300493f00493b00493700493300492f004923003b5f003b5b003b57003b53007a5f00ca5bb1b257007a53003a3f003a3b003a37003a3300995b00795300393b00393300992b009923007b5f00eb5bb1a357007b53009a5b007a53009a3b009a3300795f01095b00f95700795300e93f01093b00f93700e93300992f00992300785300b83f00b83b00b83700b83300982f00982300b81f00b81b00b81700b813bc7566bc646e007b6fb5a36bb19367007b63005b49bc5348bad345b80344009a6b007a63009a59009a49b7f248009a3b009a3300796f70816b65a167007963004949b7e148003945b7d14445e13f3aa13b2b413717d13300992f009923b7c048006d6e007d62009c5d006c55008b6a007b62006b5a79834a005b42007a6e007a62006a5a009a4a7f8246006a3d11413d0d313100392d004929003925004921b7814cb77140b76040b7203000796c006954b70144b6f018006c5f006c5e006c57007c52005b5b008b57005b53a1134d005b4b006b47006b45007a5f008a57007a53006a4b006a47005a3fb7923bb7523700795f00895b00895700795300694b00694700593f3a913b292137005933b7412fb7312bb71127b6e123005d6b005d69006d67006d63005d61006c6f006c6e006c6d006c5f006c5e006c57007c52006b6f9d836d005b6b006b67006b65005b5b008b5a008b57008b56005b53a1034d005b4b006b47006b45006a6e006a6b006a69006a63006a62b7a261b6d260008a5b007a53006a4b7f323b005a3300696f00396d00696b00496900696700396500696300496100795f00895b00895700795300694b00694700593f3a813b29113700593311312f0d1123007d6f008d6b008d67007d63005c6b00ac67005c63009c5f005c5b008c57005c53007b62008b5a79134a005a63005a62009a5f008a5b006a5a008a57006a56009a5300aa4b78f24a007a3d00796f00a96b00a96700796300995f00895b00895700995300594f3a714b28c14700594300a92f00392d00a92b00492900a92700392500a923004921003a7c004a7000597c00497800397400397028e144010870005e7e005e7d007d6d008d69008d65007d61007c7a005c79007c76005c71007c66b6a46500ab69007b61007a7e004a72007a6e003a6d007a6c003a65004a62004a61004a60004a5a008a56004a4a28b24600aa3e004a3200597e00497a00397600497200396600396500396400495a00895600394e00494a28d14600494200a93e00493200492e00492d005d6e005d6d007c5d008c59008c55007c51007b6a005b69007b66005b61007b5600cb5500aa59007a5100395d00395900395100c93a00393600392e00a92200786d00b865004859003e7e004e7a003e76005e72005d7e005d7d003d6e004d6d004d6c008c6d003c65007c5d008c59008c55007c51007b7a005b79007b76005b7100cb6d003b69003b65004b61007b5600cb55003a6900aa6100aa59007a5100397e00797200396e00396d00395e00395d00395c00395900795200395100795000894a00394600c93a00393600392e00a922003862b68060005d6f005d6e005d6d007c6f008c6b008c67007c63007c5f9db45d008c5b008c57b6c455007c53005b6bb5936a005b69b18367b17366005b63005b61b18357b17356b4d355a0d34f005b4b008b47005b4300aa6b007a6300aa5bb6b259007a5378c251008a4b8e72437f223b005a3300796f70716b64c16700796300795f00395db6915b004959b6715700395500795300495158a14f00894b0089474e414300593f3a613b28a13700593311212f0cf123007d7a007d76007d66008d65007c7e005c7d005c75005c72006c6e005c6d007c6c005c69005c65005c62005c61005c60005c5a006c56007b76005b75007b66005b65b1e364005b5a006b56005b4e005b4d00aa69007a61008a5900aa5100aa39005a3100396d00496900396500496100393d004939003935004931007e7e008d76007c7e005c7d005c75005c72005c65008c64005c59005c58005c55008c54008b76005b75005b65008b64005b59005b58005b55008b54005b4e005b4d009a79008a71008a59009a39005a3100495900395500393d004939003935004931005d69005d61006c6d005c65008b66005b65008b56005b55005b4a006b46004939004931005a3000393c00493000b830008d64006c64b4a348005b40005a4c009a48b6224400393c00493000b830007d6e007d62007c6e005c6d005c65005c62005c5d005c5a006c56005c55008c54008b66005b65005b5d005b5a006b56005b55006b54005b4e005b4d005a3d009a39b6023500393d004939003935004931 16 65535 6 63 11 2047 24 16777215
def cc_30_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd07340cd03340c912d5494864c1910a44090062867651cc36f11bc06d09b406c05a82565158056014c33f50fc03e04f803d04ad21750017 0xb9f03000795cb9d14cb9c144b9b018006b4f007b4b007b47007b43bac23fbab23bba6237ba223300794f00794b007947007943b9713fb9113bb88137b85133ba112fba012bb9e127b9a123008b5f006b5b006b57008b53006b4f007b4b007b47007b43008a5e006a5b008a59008a53008a52009a51b99250007a4b007a43009a3b009a3300895f00695b00695700895300794f00794b007947007943b9613fb9013bb87137b8413300992f009923b95038b97260b94038b95250b94456009a49b8f13a00393600392e009922b96566007b6e003b6a44b366003b62004b4e003b4d009a59009a39003a31b8e14a00394900394600394100393600393500392e00992200383ab9303800695c346154b8d018b9136000695c345154b8c018b83134b8f038b8d250b8c456009a49b90566009b59004a6a65d266b8e24e003a4d003a45004a4200796e00496a34416600496200394600394500993e00493200492e00492d00481ab8b018006c68b89460b88260b87566003c6e2ad46a003c66007c62003c59008c58003b4e004b4d009a59003a49009a4170d16a00396600394e00394d00393e003939b82132003931b85360b8314cb84566009b59003a4d004a4ab82246003a45009a3e004a3200796e00496a14816600496200394e00394d00993e00493200492e00492db98456007b5fb5d35b9a5357007b53009a5b007a53009a49009a3b009a3300795f70a15b65c157007953b9213fb8a13bb86137b8113300992f009923007b5fb5c35bb1d357007b53007a5f009a5b007a53009a3f009a3b009a37009a3300795f70915b65b15700795345f13f3ab13b2b513718113300992f00992b009927009923 14 16383 6 63 11 2047 24 16777215
def cc_30_93 : Nat → List (Nat × Nat) := unpackCursorV4 0x87021c087020c475397975a114c751094015001247480504741010013a182320800200080020008002000410100040010000100000000000 0x7a5cbbe128bbd124bbc028006c5e006c52007b5e007b5a007b56007b52bc423dbc3239bbf235bbb23146813d3b01392ba135187131008c6e008c62006c5e006c52008b6e006b6a006b66008b62007b5e007b5a007b56007b52008a6e008a69008a62009a61bba260009a39009a3146713d3af1392b91351861310109480039443ae138003934004c5c004b48bb61580039543ad138003934bb8048bb0144010848003b58bb625c004a5046524c004a40003954bb5144bb401800b838008d68004c5cbb235c00394cbaf14000393c184130bb014c004a58baf254004a482b724400395c00394cbb9566007c6f006c6e005c6b005c6a9b4467005c66007c63007c62007b6f007b6e005b6bb5d36a9b43679a5366005b63007b62009a6b007a63009a59009a4b009a49009a43009a41009a3b009a39005a33009a3100796f70e16b660167007963bb714f00394dbb314b004949bb1147003945bae14300494100593f46413d3b113b3ac1392bc1372b613500593318213100992f009923baa458ba914cba8140ba7040007a5cba5128ba4124ba3028 14 16383 6 63 11 2047 24 16777215
def cc_30_94 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e067419d026c29b026429416500930648191062c68a062418806182850614084060c18205f06655cfe616a4112040010004001000400004 0xbaa454bc2244bc1344bdc144bc0344bda044bde468bbf354bdd14cbdb140bd9040bbe344bbd344bbc344bbb454007a6cbd7254bd6128bd5124bd4028ba1454ba0454b9f344b9e454bd0030b9c344bcd344b9c344b9b344b9a45400796cbce154bcc14cbcb144bca018006c5e007b5f007b5b007b57007b53bba345b99344be023fbdf23bbd8237bd323300795f00795b00795700795346c13f3b413b2c113718b133bd212fbd112bbcf127bc9123008c6ebe246c006c5e008b6f006b6b006b67008b63007b5f007b5b007b57007b53bb9345b98344008a6e006a6b008a69008a63008a62009a61bc8260007a5b007a53009a3b009a3300896f00696b00696700896300795f00795b00795700795346b13f3b313b2c013718a13300992f009923006c66006c56007b6f007b6b007b67007b63006b5f006b5d006b5b005b59006b579dc355006b53005b51007a6b007a63006a5b009a59006a53006a51006a49009a3b009a3300796f00796b00796700796300695f00395d00695b00495900695700395500695300495146913f3b213b2be13718813300992f009923005b5f005b5b005b57005b53009a5b007a53005a3b005a3300795f71015b00c95700795300593f00593b00593700593300992f009923baa358bc213cbc1130bc0030 14 16383 6 63 11 2047 24 16777215
def cc_30_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf493d86684ccc19495270a2e8448588051001eecbd42780ac4b1764ac0b558aab01540a45948028f051c0a14942808308af6087601bc03000210001 0xc0d56ebc9562a2745d9b8455004a6a66826647224e004a42003a3d004a3ac0a236003a3500796e00496d00896c00496500496200495d00495a00695600495500695400594e00494dc0814c00494ac07146004945c0114400494200393e00393d00492e00492d00481abff018006c5fc3d45ebc8452008b5fb5f35bb22357008b53a2634d006b4b006b479b7345875257008a53006a4b006a47c3923fc3623bc27237c1c23300895f71215b66715700895300694b00694747113f3ba13b2c5137197133c1912fc1412bc0e127bfe123003e7c004e781ad674003e70005b78bfb37400496800396419613000b860005e7c004e78006e7400ce70bfb36c00cb60bf926cbf626000397c00b87000396c00b860004c69003c61003b6d006b65003a6d005a69bf9265003a6100396600396500894a00394600693a00393600392e195122bf3378003b70004a7800492800392400396c00b860004d69003d61003c6d006c65006c5e008c52003b6d005b69bf6365003b61a2534d006b45004a69009a65003a6100396600396500895a00395600694a00394600393e194132bf512a003926004b6c006b54bf3370004a70004a6c009a64006a54004e7e003e7d004e7c004d69003d61006c7e006c7d003c6d006c65006c5e008c52bfc37d006b79006b7500cb71003b6d005b69bfa365003b61a2434d006b45006a7ebf827c006a79006a72bf7271bf4270bf2269003a6100697a00397900697800397600397500397400397100396600396500895a00395600694a00394600393e193132004a78003a74004a4000397c00497848717400497000594cbea144006d64006c64004a50004a48003a4400595cbe915400394c0049482dd144004940004a38003a34be614c00494000393cbed030006d6e008d62a2245d006c55004a6a008a66004a5a006a5647024e004a42004a3abec23600396e00496200495a00695600594e00494abe814600494200393e00993600493200492e00492d004930004940004940003c7c005c78006c742dd470bea37cbe9370011a7cbe8270004940be6370003a70006d7e006d7d006d6e008d62bf047d006c79006c75bef471a2145d006c55006b7e011b7c006b79006b72bee371beb370003a7d004a7a004a79004a78006a76003a75006a74004a6a008a66004a5a006a5646f24e004a4200397e00397d00397c00396e00496200495a00695600594e00494abe7146004942be513e00493200492e00492d006c6fc9646ebc646d006c5fc9645ebc7452c9436fc8736d006b6b005b69006b679ca365c85363005b61008b5fb5e35bb21357008b53a2034d006b4b006b479b6345c8326e006a6b8f1269c7d263c61262c40261bfd26096925b008a53006a4b7f423b74f233bf116f00396d00696b004969006967003965be416300496100895f71115b66615700895300694b00694746e13f3b613b2c413718d13311512f0d4123008b5f008b5b008b57008b53007b4f007b4b007b47007b43008a5e008a5b008a53008a52007a4b007a43009a3b009a3300895f00895b00895700895300794f00794b00794700794346d13f3b513b2c313718c13300992f009923bc4454be1354bc3454 15 32767 6 63 11 2047 24 16777215
def cc_30_96 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c026047881e0076097985e017415b096c0455910143050814200e8822607451d00701190c64015103c60f003c00f003c00e0410a0400004 0xc1e45ebd4452005b4d005b45c2656ebd3562005c5d005c55005b4d005b4a005b46c24345007a6e005a6d008a6c005a65005a62005a5d005a5a006a56005a55006a54005a4e005a4d75523e005a3d00392d00592a004929c22128005926003925c1f12400492100582ac1d02800394c00b840c1b56ebd2562a2e45d9c0455007a6e003a62003a5a006a56005a4e003a4ac1a246003a42004a3e003a3d71416a00396600394e19a142c1713a003939003936003931003926003925c0c124003c6c00b860c1856ebd1562a2d45d9bf455004a4a2c6246c1723e003a3d003a35004a3200496ac1616600495a00695600594e00494ac1514600494200393600393500492e00492dc10030004a549be454c1045ebd0452a2c34d9bd3453be13a00393600392ec0b122c1356ebcf562a2b45d9bc455c1236a003b66006b5a003b56003b4ec1134a003b46005b42003a3e004a3d3bd14a00394600393e00393d00392e003929c0a122003921003832c0f03000796c00695cc0914cc06144c00018c03134c02144c0c13cc0b030c0945ebcc452005b4d005b45006c54a2935c9ba35400494047313c004930c03020c0645ebcb452c0534dc0434500495a66915647313e00493200492ac02126c0045ebca452a2834d9b9345 14 16383 6 63 11 2047 24 16777215
def cc_30_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xa015fa27e01f027a0985961018014b55203460918044091004010f823e00d883600d803408d002e1845d0c143000a0828006101800600006 0x7b5e007b52006b4e006b4dc3f042007b5f007b5b007b57007b53006b4f006b4d006b4b006b47c3e345006b43007a57007a53006a47006a43c3b23fc3823bc35237c2623300795f00795b00795700795300694f00694b00694700694347713f3bf13b2cc13719c133c1b12fc1812bc13127c0d123006b5cc3c354006c6c00b860c3b56ebe0562005c5d005c55005b6ac3a366005b5d005b5a006b56005b55006b54005b4e005b4d005a4ac37249005a46005a41005a3687023500594d2c914500393d004939003935004931c25244c3856ebdf562a3345d9c54557cc366005b4ec3734dc33345005b42007a6e007a62006a5a006a56870246c33245005a3e005a3d00392d004929003925004921c3114cc2e140c29040bde560005b54004b4cc2c040c3145ebdd452a3224d9c424500394cc2b040c2e45ebdb452a3134d9c334500494d00494500493d004935c2c14cc2b140c2945ebd9452a3034d9c234500b84d00b845c3556ebd8562c3446a87c466006c5a006c56a2f35d9c1355c3334e75534d876266005a4e005a4d005a3ec33239005a32c24231c3214e00394dc3014c004949003945c2f142004941c2d14047613d2c8135c2a042c28040007a6c006a5cc23128c21124c1e028c2524cc20124c2345ebd6452005b4d005b45c2145ebd5452005b4d005b45005a3dc20235 14 16383 6 63 11 2047 24 16777215
def cc_30_98 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0a2848a022808a0200a7d0de83770d8d46301842610184061017c25f0158952114414a1d1843e20f803b0cec03a04e023800bc900bc000 0x5b6c006b54c5f35c7f7354c5e24c005a3c006b58006b50800348756340005a5c7f7248c53240c5c15cc5b150c5a050004b4c9d514000f8409d424000394c0108409d324000f94c01094083046a006c5a7f734e78734d95726a9d2242006a40005a32c5814e00394d00394c004949003945c5714200494100494047b13d2ce135c5604200b840c5424cc50124005a4cc50244005b5cc53354008a7c006a64c5224c78723cc51128c4f124c4e028bf324c004a3cc4b138003934c4712411924c004a40c4b23c004a3000694c00494000393400393c0db13000392c010920003b4c006b40004a3c00394c0da14000392cc46120c49030c44144c4712c010820010810004928c44124004a38c4623400897c006964c4515cc43154be614c00393cc42018006d6f00ad6e009d62008c6fb6146bb25467008c63009c5d006c5b006c579c645595636a008b62006b5a7ff34a754342006a5b006a5ac6024f005a4ec5d24b7f524ac59247c55246c4d243005a42006a3d00896f71516b66b16700896300695b00695747914f3c014b2cd14719e14311813d0d9131c4c12f00392dc4a12b004929c48127003925c41123004921 14 16383 6 63 11 2047 24 16777215
def cc_30_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xdd1eee29e7609c8105e877809d827409cc17301cc0700dc007001b4364258c162058415a1d60252193c3481d1c146051413e1c2750120001 0x5c78c8037cc7f370006a4000394c00494000b840006d7e006d7d00ad7c006d6e008d62c8247d006c79006c75c81471009c5d006c55006b7a006b78008b6a008b62006b5a80234a757342006a5a005a4e7fc24ac7e246005a42006a3dbf717d006979006975bee17111a13d0dc13100392d004929003925004921005d69007d61006c6e006c6d006c6c006c65a35462006c5e008c52006b66006b65008b5a008b56a3534d006b4a006b46006b45006b44005a69009a65755261c7a23dc7723500396d0049690039650049613c31391a1131006d6e008d62005c6a008c66005c5d005c5a006c56005c55007b6e005b62005b5d005b5a006b56005b55006b54005b4e005b4d005a4dc76245755239009a35005a313c214900594100393d004939003935004931006b44c3b57cc7a47c005c70009b7c005b78006b74006b54c3857c7fe27cc74130c71030c73140c70040c3146cc2e46cc7436cc73360c2946cc7136cc70360c3557c005c78006c74009c70c7737cc76370c7514cc72140c6f040c2346cc2146cc1e46cc2657c75327c008a6c006a54c6d128c6c124c6b028c1b57c11727cc1857cbf527c004a7000997c004978003974c1046c00396cbed160c1357c004b78003b74009b7000397cbec170c67030c0946cc0646cc0046cc0d57c0d817c00896c006954c6514cc64144c63018006c6f006c6e006c6dc3d46c006c5f006c5e008c52006b6fc7c36d006b6b006b69006b67006b65006b63c7b361008b5f008b5b008b57008b53a3434d006b4b006b47006b45008a57008a53006a4b006a47c7923fc7823bc6e237c6a23300696fbf416d00696b006969006967006965006963beb16100895f00895b00895700895300694b00694747c13f3c113b2d01371a0133c6912fc6812bc66127c62123006c64801358005b50006b48005b40c5f258005a507f8244c54244 14 16383 6 63 11 2047 24 16777215
def cc_30_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xf381e01f7d164acb551506a9e0d0cc8b5b1115c383801699ad109982b2c1628cc20d763aec05c84b9016631f763d844bc0768046a050e04180410002 0x6c66007b6e007b62006b5e006b5d008a49c9e052006c66007c56be2454007b6f007b6b007b67007b63006b5f007b5d007b5b007b57c9d355006b53007a6b007a63007a5b006a53008a49009a3b009a3300796f00796b00796700796300695f00795b00795700695348813f3d013b2de1371af13300992f009923006c6e006c5e006b6f9d836d006b6b005b69006b67006b65006b63005b61007b5f008b5b008b57007b53006b45006a6e006a6b006a69006a63006a62009a61863260008a5b007a53009a3b009a3300696f00396d00696b00496900696700396500696300496100795f00895b00895700795348613f3cf13b2dc1371ac13300992f009923008c6f005c6e008c6b008c6a008c67006c66005c63005c62008b6f005b6b008b6a008b67008b66005b63008a6b008a63008a4b008a49008a43009a41009a3b005a3300896f00896b00896700896300894f00394d00894b00494900894700394500894300494100593f3ce13b2db13700593300992f009923c9c56ec9b466008b6fb6436bb2a367008b639c7355005b49c9a345009a6b008a63009a49009a3b009a3300896f71816b66e16700896300494900394548513f3cd13b2da1371ab13300992f009923c3f260006b6e006b62007b5e007b52006b4e006b4d006a6e006a69006a6200aa61c3e260c98042006b6f006b6b006b67006b63007b5f007b5b007b57007b53006b4f006b4d006b4b006b47c97345006b43006a6e006a6b006a69006a63006a6200aa61c3d260007a5b007a53006a4b006a4300aa3b00aa3300696f00696b00696700696300795f00795b00795700795300694f00694b00694700694348313f3cc13b2d91371a913300a92f00a923c5e370005a70005a6c009a64006a54005e7e005e7d005e7c005d69007d61006c7e006c7d006c6e006c6d006c6c006c65a37462006c5e008c52006b7a005b79006b78006b76006b75006b74005b71006b66006b65008b5a008b56a3734d006b4a006b46006b45006b44006a7ec8427c006a79006a72c82271c7c270c952697fc261bfc17d006979006975bf017100396d0049690039650049613cb1391a81317f63707fa34a005a6e009a6a009a66005a62006a5a006a56006a4a7f623d00392d0049290039250049217f6378c80244004e7cbfb364c8f1780039741a6130c8b164c8f27c004a70004a4800397400494800494000396c0109603c9138004e7c006b7c004b7000396cc8a1603c8138c8d070c8b16c010860004a78c8a274004a4000397cbea144c89018005d6b005d69a1e567008d63005d61006c6f006c6d006c67006c65006c5f006b67006b66006b65008b5f005b5bb6335ab28357b26356005b53005b4b006b4a006b47006b46c9326bc92269c912637f526196a25b008a53006a4b80323b005a33c9016f00396dc8e16b004969c8c167003965c8816300496100895f71715b66c15700895300694b00694700593f3ca13b3c71392d41370059331a413111b12f0dd123c52370787270006d7e006d7d006d6e008d62005c7d005c7a005c79005c78006c76005c75006c74005c6a008c66005c5d005c5a006c56005c55006c54006b7e005b7d9d837c007b6e005b62005b5d005b5a006b56005b55006b54005b4e005b4d006a7e00da7c006a79006a72c81271c7b270c86239005a3100c97d006979006975bef1713c614900594100393d004939003935004931005c59007c51006b5d006b55006a56006a55008a4a008a46006a3a006a3600395d0049590039550049513c51291a3121006d6e86356c006b6f006b6e006b6d006b4f006b4e008b42006a6fc8426d006a6b006a69006a67006a65006a6300da61008a4f008a4b008a47008a43009a3d006a3b006a37006a3500696fbf816d00696b00696900696700696500696301196100894f00894b00894700894300693b00693747e12f3c412b2d21271a2123006d7c006c54c5e378755370005a78005a4cc80244006c64c52348005b40005a5cc7f25478724800493000b83000494000b840 15 32767 6 63 11 2047 24 16777215
def cc_30_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7096b0eb87d604ab835702a235383a70146228c05180a20540127e0cfc0952af0e9933b0485c12b8016c12bc742d47f18fe01d4a39845f506760033 0x80736000aa44cb0060cbf0288073688ec350caf06000ab6a80934a007a6e005a6a005a66007a62006a5a006a56006a4a80723d0e413100392d004929003925004921004d6ccba16800396400f860cb3154cba26c004a60003964ca8144010860cb901800395ccb415000f850004d6c006c6cca436ccb726000395ccb2150cb606000f850cb4250cb315c004a68cb226400396c010860017824005d6a00ed66007d62c9e46ac98466006c5d006c55007b6e007b62006b5e006b5d006b4a006b46cb0259caf2519032498eb24100f95d01095900f955010951005d6b005d6aa08567005d66007d63c9d46a006c67c97466006c5f006c5d006c57006c55007b6f007b6e005b6ba08367005b63007b62006b5f006b5e006b5d005b4b006b4a006b47006b4600aa6b007a63cbe25b805259cbd253cbc251006a4b9022498ea24180b23b005a3300796f71a16b670167007963cbb15f00395dcb815b004959cb5157003955cb115300495100694b00694700593f3d613b2e213700593311d12f0e2123cae05200b850006d67007c6f00ac6b00ac67007c63006c5b006c57007b62006b5a80a34a006a5b006a5a00aa4f005a4e00aa4b80524a00aa4700aa4600aa43005a42006a3d00796f00a96b00a96700796300695b00695748b14f3d514b2e11471b614300a92f00392d00a92b00492900a92700392500a923004921004a48003a4400595cca915400394c0049482bf144004940003a6c004a6046a16c00496800396400496000594cca8144010860004950010850006c6c2bf468003c64005c60006c58ca9368ca8364007d7a006d76006d66006d65006c6dcab469caa465006c6100ab69006b61006b5900ab51007a7e004a72006a6e003a6d006a6c003a65004a62004a61004a60004a5a006a56004a4a2e024600aa3e004a3200497a00397600396600396500396400495a00695600594e00494aca714600494200a93e00493200492e00492d005d6c004d6800cd64006d6000cb68ca4364003d6c004d68003d64189560ca435c005b5000396c00496000f860ca205000c85c00b850007c6a006c66006c56006c55006b5d00cb59ca2355006b5100aa59006a51006a4900aa4100395d0039590039513d413a00393600392e00a922004859004e7a003e76003d6e004d6d004d6c007c7a006c76006c6d003c65006c56006c55ca536d003b69003b65005b61006b5d00cb59ca3355006b51003a6900aa6100aa59006a51006a4900aa4100397e00797200396e00396d00395e00395d00395c00395900695200395100695000694a0039463d313a00393600392e00a922003862ca1060c9c46a006c67c96466006c57c96456c9b455007b6fb6536bb2b367007b63006b5f9db35dcc335b005b59cc0357cad355006b53005b51006b4b006b4700aa6b007a6300aa5bcac259006a538ee251006a4b9012498e924180423b75823300796f71916b66f16700796300695f00395dca615b004959ca015700395500695300495100694b00694748a13f3d113b2df1371b113311c12f0df123 15 32767 6 63 11 2047 24 16777215
def cc_30_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xf66e44a50029000 0x7d7a006d76006d66006d65007c7e005c72006c6e005c6d006c6c005c65005c62005c61005c60005c5a006c56005b7a007b76006b66005b659dc364005b5a006b56005b4e005b4d00aa69006a61006a5900aa5100aa39005a3100696dcab16900c96500696100393d004939003935004931005d6cc98454006b5c006b50007c6a006c66006c56006c55006b5d005b59005b5100aa59006a51006a4900aa4100695d01095900f955006951005859005e7a007e76005d6e005d6d005d6c007c7a006c76006c6d006c65006c56006c55c97454007b7e007b72006b6e006b6d006b5e006b5d006b5c005b59006b52005b51006b50006b4a006b4600aa6900aa6100aa59006a51006a4900aa4100396d00496900396500496100695dcaa159ca3155006951cc2062cc1060 12 4095 6 63 11 2047 24 16777215
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_102 (Nat.sub p 3264)) (cc_30_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_30_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_30_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_30_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_30_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_30_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_30_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_30_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_30_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_30_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_30_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_30_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_30_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_30_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_30_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_30_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_30_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_30_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_30_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_30_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_30_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_30_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_30_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_30_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_30_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_30_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_30_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_30_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_30_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_30_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_30_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_30_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_30_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_30_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_30_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_30_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_30_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_30_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_30_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_30_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_30_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_30_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_30_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_30_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_30_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_30_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_30_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_30_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_30_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_30_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_30_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_30_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_30_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_30_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_30_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_30_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_30_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_30_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_30_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_30_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_30_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_30_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_30_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_30_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_30_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_30_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_30_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_30_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_30_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_30_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_30_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_30_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_30_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_30_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_30_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_30_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_30_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_30_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_30_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_30_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0xca06b798218b30430650357cbf05195c96f2b929e57251cae2bf9729b32e40c65715bcb64c196c1832b8abe59a50cb32b99649932b8a9e57a59caf4a395c14b281aae50259ca78d394f1972a1b4654364ca728d94056f285b6e5235cca16ab944d57284306501570018bf93c14b275aae4d56ec9a8cd934d140062de4c042c9768b7c917b25534df236fc884d79109a722131e4416fc8f4f99105af23438644167c8b2d99129d32240c644163be46db90c8e6f91b1e4226dbe44dd8fd1f71fa38e3fb7cc7f6e18fc91af9131e3136dc626c38f51f31891fe3123bc6f6f98dedc31bca6639b6cc736c18de5031c1b6638360c6f0818c48df1ac94635924c6b0518c48cf18897e3112bc670618c449f18ca6631944c630318c448ef9131620a4fc5e6b98bc93310525e2d15cc5a2a18b414310523e2b14ec562858ac10b1052362a24cc4e6a989c93313894628244c4e24989c0a310521e2092fc4b4798824af12418620927c472598848d3108ae622124c422a988406310491df2261c3f08587cd16ffa2f61e354c3aadd874d9aff91fe1bd6ec3769b7fc8ef0a2b761446ac2847385053b0c62f61414cc2828585d17b0a0a061594cc2b28185010b0a62f614040bfe46f83b5bb0952660eb45c238bd83a4a30822f610235c1d24983d17b074145ff233c1aadd83491aff897e0ad6ec1547d82a59b054a35ff12bc0fadd81edab03da560845ec0f0617fc49effeb760593cc0b0617fe8db0262f5ff94cbff28d80517b009a6e01345c0304180449affca260045ebff0317fc48ef91305f937dbfb6d97e4d96fe532df927cbf24e37ead96fd4955f9270bf36e17e49a6f90b7df2c7dbe58e37cadc6fb4185f6236be56e17d0df2fa1b85f4270be528d7ccdc2f949f5f21630018af7911b2f85aa5e4a3fbc94777b31a2f64a65ee144bd92817b4112f64205e4a37bd44a97a84a2f50925ea028bc94677924bef2495de8030bc924f794552f35a25e514cbca289794062f2491de4260b7cacd6f91badf1a45dda3dbbb4737804f2f00985e0030bbb46b7784a2ef0925de028bbb463774982ebab35dc048bae29f768972ed0a25da018bae297764d72eb8a3dd814cbaf4a975c50edf1a2dcd23fb9a47774f162e9ca65d3940ba70817348dee8c945d1924ba30517348cee6897dcd12bb9f06173449ee6ca65cd944b9b03173448ee65285c0c56b974c172759ae55285ca456b930717024fee45b05c5d66b8f07171693ae35285c6456b8b0317024eee22305c4260b87acd7024dee15b05c1566b8329970491ae0499dbe344b7c4916f8522df0a25be0480018a76da986db91ddbb14cb762816ec102db91bdb712fb6e2576e40c2db893db7944b6f0316dc48edb5305b3c55b674b36d5196d9caddb4060b672ae002d7ed22b7da456bb5f8f96c4912d7d38db0235b5f4e169159ed6e2a5ada58b5b2b169158ed22375ac464b4e8d769d18ed3935da7263b4e4c369c5aed38b1da7c69b4f8c369c18ad21b35a6251b486ad694dc2d26b3da42390016b768c96697a37da202ab434b34bd1b6cfebf59fd7cb3f0914bd1aece538d9ca70b392f96725c2ce43852f467b358f966a9c2cd4b8597d76b308d9660db6cc130598160b2fae94bd18ecb2bf59657ca5e8bf4bd16ec8a3159137db276a5644df2c8938d91c62b234db6449c297a2bd8d47eb1f0a56351f2c692458d148b1a28963412297a29d2f35fa5e6bd61d5f6c50be58a170b0eaeb61c0aac3e36d8806cb0f8cb61c0a297935d8457db0a2f96145c2c22bad8423da5e4c760cdc2beeb3d8224cafb4b75f695ebec97d8023cafb2575f649ebf49657e234afb2474bc986bc23ed78479af74e15e11d6bc238d7835eaf04f35e09c6bc5b8578269a5e2df5b15f6b62bcd75c7caeb6e15b15d6b62b8d6c47dad88dd5b0de6b949a56c371ad84fd5b09f2b84be56c13ead98db5b31a6b71b656e260ad98cb5b3186b65af56c018a5e2d75711f2ae23856a57cab88db5a4df2ae234d68270ab88cb59b1f2b35be55c461acb6e1570d7aae138d6246dac48d3589196b1230d6235eab84e15855f2ae134d6057cab84c35731b6ae634d5e260ab98cb573186ae5af55c070a5e2cf5375f6ad4aa54dd79ab18f9562dc2ac4be54dd75a9bae35371f6a6e37556134a9b6f3536dc6a9e38553a70aa72f95369daa7ab6d4f460aa36c153cd7aa7930d5035ea9e4c153c5b2a6d3a54e370a9b27d4bc58e9aa37d4c259a6a8db52d5f29aa35d35469a914e15225c2a443e535467a8c4c3518982a3036d4606ca6a8cb50f1b2a1d30543960a870d950d5d29aa31d35461a83af94d517e9aa2dd3e460a7f6a14f8df29f63053e270a6a8af4f11f29e12453c148a6a8a74d4d7e9a9af53526ba6a4d34d498e9c51ed35261a6a2d74d458e9b6be53504fa6b8e14d411e9783152fc5fa5f8b74c6db698db6531a61a634c14bf15e9852452fc53a5f6bf4bc180005abd2e052a4f6dd4b056e960a9d2c052a4f6d94ab1f2954a252796ba538f949e58e941b752836ca4f0c547719a8edb751db5ca4b4a3476d5a91cadd23953a470a5486d5a90d21d2213ea43287476d528ed1cd1fa43a3f2474768e28ec9c51d934a3b070002d4e8863751c47ca216df46b1b28d5b6d10a62a274774605328c0a0518040a2746f44e4be89c95d16030a2724f4505528a0a2514018a272474429828953851096fa22af9444dc2884b1cfad669f58dd426dbe84cb7d0da7ca1b2c94265ae862be50c070a132cf42c5b28513a50a018a132c73eb19a84530507564a0fadd41d1d27d5b7cfcd7e9f9af94149c27e6b34fcc7ea07add3f31b27e633501c5ea036dd3f31927fabe4ff47c9fe8d93fd1927e4394fe2609faacd3f519a7e4384fab679f66bf3ecd5e7d424000b4f9e86dd3e49127a135cf42639ee8f93dc5127a0b5cf647c9e82c73d2dba7a5b64f40629df8cd3bedba77db34efb569df4733c096e784b34f01239df470002d2e774294ee355971add2e35aa76534ce5b6d9cb4c33988ee74ca64e99409d30813988de73097ce612b9cf06139849e734a24e61239cb4c12e359a725244b8d629718d536e9866e11dce114c9c22813841026e11bcdc12f9b825737ad226f4184dc1279b92b93725126e40c4dc1239b74c12e319a5c5b54d3d729a7ad13651ba69eb04d85689a78e535d9e269d38cd4d709a9ad13535826a6384d38729a70e12e2d9e626314c4b629a30513129ae62531cd04709892df3375c266e384ce46099b0313125ae656304cc4609954e132d182654384c4967990ae13211c2645304c82749892c731518a62a304c536298a4d3314986624314b8b669714a730cdc25ee33cbda6b97b4cf2f699a5ec97cc023c97b2572f649e5f4964be23497b2472e29465d930cbc3609764b32ec1625c4afcb93619736c12e44fa5c4a9800b4796c6dd2da5ae5b4b1cb63660016872d51f64aeb3c95c6b9646e52ccdc2590394b207092b8cf2c0d2258124cb024892b8b72b59e25753a4ad26195b4cb2b49824ae2bcab25695748d2ac9324ad2dcaa04a9536bb25695a529b54a524d94a49929c932528154a623c94b4b52940a24ad25ca46789476af25691a511aa4a234c93f6d5282d8a5052d49fa7493f49925690e4f52649bb6a9376b526e95a4e51e49c25a9370512564be4d5a649636a933699258d6a4b1a9497b6292f4b52585d24b52049615692b24600296e4a522482c6b9260e524c1c241633c9235d9054ad20a93e4802949005090548f22a53e4752e48a94b91b4a122a51e4612048c14c9174a922a50e45421482a4691308522491a4151ec85b5e90b6ad2189724312648624490b2ad20a4ae419ad4842489064ad20c0c241493800a539030a52051563bab747746b8fe0e51fc1c23ba33c774558fb0511e892e3e53a47a2438f70511e84be3d4ba47a1238ee6d51e491a3b9354780428ef48d1dc98800525c75b528eb0a51d5156036b747426480d8df1cadc23953e470c768e18c91c2d2238522406c6b8c9afd1935f2376be464b728da6ab1b48da325b8464a7e8d70c51929f235530464a768ccaf9198dc23313e46806c8cc4e919b1b2335304660248c90e519409232438406c678c28c9184d22309224611488c228918412203631c5a46a8be6e117c9f22d233c5cb628b94dd174d822e43145a4668b76b116857e2d4a645a15380d8ab16410a2c5a3406b628aeadd15c18a2adb2c560628ab6ab01a9ba135b7c26b6d8a68f914cd92135b5c50d7c8a12f91425c228438426b6789e6d913c5822663a44ca388992711324d22641c426b63897add09ad7624e3e449b6489347109ad6e239b644727088f6d911c1c2135abc4446e8886bd110d4a2213144406284d6ab106d56211294420528836a909ad161d9b6c3b36987d2d90fa5821f43043b3658792710f24d21e41c43b3618766ab0ec8da1353143223f8712990e25021c42043223786d2510da4921b41443223386425f0c84ae1a4184321278652990ca5121940c43212384d4c10c49c2134b7c2f37085e4f90bc592134b5c2ad7c8556f90aadc2161b642c3608554c10ac9821543842696784e6e10a2d82144b642727484f4c109c062134b1c06a6684b6c90271be126be409c6b8138d5086df210d3842197c8432e102719e0d2b741a46e8346dd068db60d13141e1608342dd0711b20e1b641c2608342c506adb20d53041a0628138cd064db20b6ba416b5c82d47105a4e20b49a409c6382a8f105519204db7c13b6682769d026daa08ebe411c688234e1026d9e0763740eb5981d6a303a98a07431409b6681329f032972064a240994b8176b902651e054a640a25481328701a91a039afc0786e80f0d901cd5e03414000a438058cb00ada202526402a6980647b00c0aa015343add6f7f58fafeadca00126c002457f56e0ffc9c1fd53f3faa727fa4a8ff4931fd538bfb2467f648afec8f5fd5383add677f3acaeb71bdfc2bebf837275b8cefd39e9fa73b3f63707e9aecfd31d9fa5b13adc577dcacefb919df973c3ee4577e24a8fc4931f712dbf02547dc25efba5d1f74aa3ee12375b6d4fb5155f2eb73ec2647cb8defab5f1f553e3e5c677d38ccf97155f31aebe63557cf6a8f98d15f31373e62627cb4cceb6d49d6d373e0c7a7c74e8f83189f11b03e23507c14ccf82935f05263ada6b7bf6e0f3f59def73c3cfc577b84a8f70931ee0943dc12479f4b6f3e95de7d1ebd92647b24a8f64931e7c97bd734c7af478f5c8f1e7c95bcf9277a7698f544b1e9d1a3d39547a7298f3e48de8d223d1a3c7a3048f40969e812b3d023d79f054eb69a9e75383ce45775b4ccf349d1e3e313cbb607976a0f1e999e55323c9b52793684f1e951e3d263c823d78f478eb698de35233ada6277f8f4efede9e1d2a3c3a4c787478efe9e9e11b43c226877f4ecefe935e01353c026677f498eb696dd6d2d3ada567708f4ee1189dc1bd3bc2547706e4ee0da9dcdb43b9a687734c0ee09d9dc5a83b826675b25eeb91e9d72313b634c75c6f4eb8dc9d71b53b2b68767478eca9a1d95303ae1767636a0eb8599d75b53aeb5275d684eba9a9d752d3ae15475b2460028edd653239fd6f7506e4eaad15d551f3a83707534e0ea09f9d45313a827c73facee7e9b9d0637ba5d7c74b4e0e8319dd26b73a0c5d7474e0e8315dd122f3a22627418aae825add04b1b9fa6673f4ac0028cdcf534b9d36d73b48ce74985c762ab9c57e71d6cee3ad55cd2b239a46471d69ee3a965ca232b97d6e72f6aae509d1cb5b6b942647298d0e53191ca5b239424671d486e4adc1c953838f56571e6d0e429d1c853238f35271e4d2e3c9a1c751d80095f71b2d8e351959eeb7b3dd6b7128fae2c4d1c49b8b89a3e71326ce24dc19eeb3b84c5870f2b8e13155c2d2338594e70b28ce13151c25ac33dd6367b8dee0b1d9c15a4b3dc6b703268e00dc5c013f38007267b8cedf91b1bf23237e34867b8c6df4dc1bd73b37ad766f74c0ded599bd4aa33dc5f6ef692de44f9bbda43782316ef288cf716dbb49a374b616ea4b2dd4169ba4b633dc576e68ecdcc5119ee29b3db6b6e16acdc4929b849a33db6367b6b6dbc5b1b62b2b6c3766db2b8db0d59b652536c13467b6a6da31e9b4631368b7a6d16ecda28f9b449f33db4b6ce6ecd9c4d19eda1b6635567b4dcd92925b242535f35d6c748cd7c945b162eb5f2416c16c0d82d41b053035f23b6bf4d8d7c8cd9ecab35e364690aded215adae23835c270690aced6ad51ad52c3485636b26a8d64961a422fb5756c6af8b8d5c8e1a422db5636c6908aed54d71aa6b23484536a769cd20da9a41b3b5196e6a30c4d20d99a41afb483576904d6d3a951a75223482636904b6d30971a612a34c2446904a6d2092da4121b49b626936b4d20905a45a834823b67b28cd1cdc19f2b3b4624867c8d6cf919da21a434424867c8b6d0ad81a153033e45767c6d4d03155a053333e35267d6d4cfad499f51eb3e24a67b27c00256d9e528b3ab5567648ccec0a99d52cae7c6d67368ace15f19c6b83383555cf8beb9f16d9b73c333b7d6674e2cd09b59a49a3341226674e0b9f15d99528331b556630a4cb71f19863832db4565d6dacbad859749d32db4465b490b9f14d962b632c35464f8dec9f1ad951be32a27064f8ceca11b1941a232824864f8c6b9edb5936be2e7b5f6476d8c951f191d38b2436c6472e4b9ed5d9153831e5666434c0c851998f23e31e46663f4c0c7b1998f5b331e37c5cf69ec749258deb831c27c6374a2b9ed1d8d5b8313d676336e0c4f19d8bdb0317a6c62f4c0c4f15d8b526313a5b6274aec4e92d89d23b1435662748cb9e98588e3eb122466236e0b9e96d87e3eb1037c61f48cb9e94d8763eae7a4b61b8aac075f180e3eb0c5706038aac2715584daab0a35461368cc06dc1841aab080526034f8c1cdb580d363062606034ccc0ed7581da2b03a626072c4c069918123e30247060348cb9e90d801b43002685ebafabd71f17f63e2f5b6a5f8af8bf11f17e5ae2fc2645eb6a4bec9517ad38af936a5f26a4be49157ad382f847c5eb4d4bdcdb17ad332f61445eb244b9e8ed7a5aaae845f5d08b6bc4db578930af21345e3244bc49817422baeeb455df274bbad11775242e84535d06beba0d5d765302ebd665d78ccba0d3d741a3ae825b5d04a6ba092d745332e82435cf0c000255d734a22c9c6b5cb0e4b2719d724252e41545938beb8c51164e29ae215c5c16acb849297049a2c9b535bf268b7b1896f49f2c9b4b5bb268b26d0d6dd2fadba575b70a4b6c5b164d332d9a495b3094b54d756a9a6ad82465aa4a2b5ad816b5302d523b5ab4d8b548cd64cab2ce45f59c8a6b38d7d68d2e2d1a545a3488b3894d67125ace24359c482b3cd416711dace16659328cb30d296651eacc24a59327cb28d5d651a7aca24359303000254d645aaabcc6e58d6deb1adb5635b3abcc6658b8c8af2dbd6123f2c247c5848ecb0cdf1612332c21725796ceb00db9605b62c016257daccafc5895f5b32bcb4557a6beaf4d5d5e42400094f575692aec8c55d4a2293c6b569ae4ae44d15a5b8ab497e56f4d2ad25f15a4bb2b557056a2f8ad45d15a439293c675672b8acad595949f293b6b55e8f4ac44d1579bd2b017c55e6ecabc4f949da5aae17c5596ecab49a95649a293b43557476a4e999554312aa3555272dcaa08ed5453a2a82335272cca751ad5351ca9d46a53a8cea8f5b951e312a3a615470c4a751995163429d36753a4d6a7492d4e921a9fa6a53f4cca749054f5a829d23b53b262a7459949ca329bb48537490a511ad4d1b829a2705288cea50d294c1a52982465284d4a589a94b13329623d528494a528e94a49d29416652727c00252d39eb52923454e7ac4a3b5e9476b929024951dae0a3c9b147538a73b6751b492a351a939daea89c6d5174e8a269854523028a36c51348c9ce9ad43db8287a7c50f4e0a0319d40535a862465014d4a0299d422b728436d5014cca0292d40523a8146a5028cca04d9940523273a514f0cf49e0de93ed3527da664fb48a9e0d813e53627827a4f7ae09e09d93d52a2782614f14d49e29993c522a782604e74769d0d753b4a62762464e84a29d2d813a53027423b4e72d400251d394b224846f4e32f89c31d9384a224846b4d3afc9a75f13763e269a7e4d32fc9a65f1365382699764d4af89a85f13553026a1744d30e492119d33a3226813e4ce69099c51124231a660624cb6aa9205b92edb7a5db6d4c68f898cd912edb5a61d7c4c34e0976d9d305b62604744bb6c697d1f12edada5e36c4bb6ae9205992e5b2248c6f4b7af89231ad24635259b7c4b34e092319d29eb7253c6e4a76dc94edb52b636253a624a74c095458129cb72542604a70c4923199295b6251d744a347092318d27e3c25026049f8c8922dbd271b324e34e4916d49335f126634248b674928dc924d65249a8a4916e4938d8924189245b3248146001286916d9923528a45b6448b4d27b15bd225b224367e4876f890d5d8f62b5a4235446fadc8dedf920534a37b7c47f4f88de9f91f5be237a7247a4a88f49111bd38a3c354472adc8e49151c91ca392354732888e44891bd3823827046f2e47b159d1b2be23627045fcec8d4d9117ebf234260465acc8cad39194a522fc544634c08c35991842522fb5445f4b07b158cf61b722346f45aaf88b519111a35a2bd7c4574e088d19d1523622a260453ae888d18d146be22345f4468b689c9c111a2ba2547c44a68889492111a29a2326b4464c688c984f61b32222513d86ac87d1d9105b621f26643f49887c924f6135a1947643b6d88649990c92aa1c34e4324a88649150c922219a544334888648f4f6131a18464428cfc8511d90a1bd2162444284f48529510a5222142723d84b684d1910473f211b704234f88231d90463220fb5441f688822dc9071ba20e3644114fc830df1061b220c2704114ec82ad99055a7208a544128d4825199045221ec25340e6d081c9a1012b7a05b7040b4e080959d011b5203d6e4074cc808d490151ea0226a3d8472804964f662f9ffd6e3ff8cc7b316cfd22f1fa26e3f44c47e8984fde2f1fc1343f72447e8980fd5301fa1623d98ae7e31b0fc5301f55663ea8dc7dc940fb22b1f613a3ea6887d4920f66299f42563d94b67ca958f951e9eca533e0adc7c0da8f81351f02623d94967b55b8f69b11ed26e3db4c07b4998f65219ec03800127e7a5194f49b49ea0603d24cc7a4598b9eb79e767e3ceaec79d154b9eb59dbd6e3b78fc76f1f4f24301e42663b78f876f1c8f15be1dbb7e3c28f87851c0eddb91dbb713bbadc77c0c0eed1b1dd93e3bb26c76edc0ee13e1dc2703b72fc5cf59ced2be1da3703abcec7575f8eae2a9d83603adacc75c0e0eb5271d5c543ab6b05cf58cea5b81d3d653a76d25cf1bce8ebe9d1c6e3a36e25cf19ce85b81cee7639dafc73b5d8e763f173c5f390cfc7219e8e623e1cc370390cec72cd60e43391c857a3936e07215d8e423b1c83612e78ae718d98e31ab1c613e2e76d670cd98e19ab1c334d38646c70c4d8b9db19bfe7e37faca6ff1e8e05aa1bfb7a37f6e45ced6cddb3f1bb5653768e46ecdf8de23e1bc3703766ec6ecd58b9da99b6d7e36dacc6db1e8dc6b21b6c6236d6f46dadc8db5b5173b4b36baf86a517cd4a2d9b3b7c3674e06a515cd8e3e1b1b443634906a514cd492d9a92533524966b89f0d71361ae2643524866a717cd4e2d9abb6c3574c06a715cd51a21aa2483538a66a4180b9d3317396e34faf867117cce22d9a5b7c34b4e067115cd25301a1d643438f868c940d162a1a1b4434349067114cce1309a03703384b667094cce12599cb703394f86729b0ce53219c2432e72cc66c944b9cab19956f3336e066559cb9c9f197b5532f4b25d117ccaeb7195c6632b68a5d116cc762f18eb6e31d6da63adb0c75b119226c31d4dc642db0c85b018ea6231d4c263d178c753017445731a8d8634980c4eb3189c6e31368a62c940c562b189b443134905d114cc45301884552e86be61b1b4c35af17435730b4c060f598c1e37183c663076dc5d0d3cbeeb717dd6a3026d8604980beeb31802482fbac45f71a8bf53017dc662fb6cc5d0d1cbe52b17425b2f64ac5ec8f4ba12997856e2f06d45e4910bc1351782622e84965d35b8ba5b1174a6e2ea6d85d4980ba5331742432e70300024ecb82351722392e08d05c0d94b813497016a1b8ade5b79f8b763816dd762db6aa3715acb16b7162c722d6adc5ac8e4b1638162b7d2d36e058a9f8b4638162a722ce4b859c910b153896356e2c649a58c904b191e9632352c729858c4a8b15380dc5672c1af85831c0b053815ae762bf8d056b5f8ad62c15ab552ba6c0574980adeb315c13c2b728456ad50ad52c0dc5632b34a0564d90a62b794c56b2af4e053159caae2a155b542ab4b053158caa22a1542582986be5471b0a8dba15235c2a3470530d6ca61ab95035c29e8c853cdd0a61a994c3472984765308e4a653a14c2331b88d4371188a551c8dc45a2928e05249c0a2eb2945c7a28b8f051cd90a2e35145a6928b2d4370dbca263413ed7d27d8e44fb1a8a15a293ec6827d8c0504da09f5b713ea7127e8d04fcdf09f4b90dc36727a8e04f49c09cf3b13c468273afc4ed1c09cebb139c7a2738d0370d7c97f3f12fe7a26f4e04bf9d89b22c13625825fce44bf5e89a23813427025faec4cc960991b613236025f8f44c4da097dbb12fa6125f2c4370d5c95ebd12e4602574cc4b29d09652612ba5125748c3709ac95522122d7a2538c048a9989152e922a5c24549a48a9189152292594224b08448a91092522122a3d24649848c910914950dc26323bcfc4775e88ee3291db7a23f4b84769e88f12e11e24423b4e437096c88f3f11bb482374884475e888e3291a3442236e44651a088d3f117c7022f4e04469d88a2b71144552286d4450d988a5221142622234b8446918891b511214222348837094c881341102641eaade438dc08713e10e2701eaace4349907aa3790c3701ea8ce3d515c845ab108b4d21168c422d148449d0f536220dadc41b154835b10f535a20b6e03d49bc821be10424c1ea4d6406d8880dad101a6620347a3d49a8802be1003601ea4ce3ed5b87da370fb4621f68ba3ed1547e5360fb2521f78b83ec9287a9330fa26c1ef6e83e49907bd320f7a4c1ef4783d498c7b5260f525b1eb6b03d495c6e1208ed57a1e76903b55a8769bd0f225c1da6c43c29a8785330ed3501da4f43bad40775220ed2721db6a03b49a86e11d8ec1641b9ade3735ac752380ea2701b9ace39f16073daa0e7a581cf2a837358c6e5b78dcb671cb2a8372d7c724b60dcb571b94d638a910714920dca631b94b6380970701220e01241b94a637c4d06f1b10de35a1b9482374d406e51d8dc16a00126e364da46c8b30d9a511b30a436459047eb78d81641accfc35b1f06b4be0d657611fad635455063ab70c747e1a72a834a9b8694b30c747c1a36f831cdf86863e0c737219f26831cdc4674aa0cc56e19b2483308f86609f0cc13618e6e0328df06513e0ca27018e4fc3229f0645380c717e18f4d231c5f047eb38c5d7c18b6e02fd9d8624b20bf57e1876c0307598614a60c1a4618329c2fd1505f9ac0c026017facc2fc55047eb18be16c17a6cc2f44f847db58bc16c1736cc2e6d345cc9b0ba36a17326823ed8c5c4b20b567e16a8f42dad505b49a0b537a16b2682d4dc847dad8b416415dcfc2cc510576390b216415d6fc2c11f0581b80b017c15d6ec2bc9a85749a08fb5311f2dc2611bc562be0ac4641308d62ab5f0555380984671528d82a4980546ba09846314faf826117c4c22d8a5b7c14b4e026115c51e3e0a3b4414749026114c4c1358982631304c2284dc04c12d898253130496274dc04e93e09d27413a4d82749904c121898c6d1318d2268db04d13009a06c1318ca264d104c63089806211f2cc25a9444b52088f95612a6d02549a0482b7893b701274e024159c481b5091d6e1234cc240d484851e89026a11f27c0024cc4763287356f1168fa22cdc84649508b3701174e022c9f839ab388a370113aca1cd1bc43abe88727e10e4ec21c5c839a33882e7a10b6e020b9d8425b8082d761058ec20a9b8414b10734571036aa1cc9b84053807dc570fb6da1fcdb03edab87e5700fb68e1cc9983e5ae8732560f4ade1eadf03d53807a5670e648c1e4dc03bab38774670ef2d81dd15c398b50761640e7ade1d31f03a5b8073d670e72cc1cc50800497871b600e32d81c1194385ae870164002ade1bc5d03563e86ab720db0601b48d8355b806c2700d52fc1acd94354be0015670d26e01a45f0342b28681640028de19adc0334be064c760cb2d8193198324a200146b0c72c81715f42e1b9061a360c326c170dc03053805c27e0b82fc1705f02f53005c1760b96e01725f02e4ba05c0720028ce16c5b02c63305a15e0b18c8162d202c4a20014630af2f81535d82a63b054b480aa8cc154da82a4a200145b096cf414adc0294be04b6760a36e012d5d8284a204b47a09f2f812d1d82593704b16e097acc13498025e3304bb6a0976cc12c5b000a2b849a700932f811315c2413804817c0896ae11d5c0225a3845a6008b2d811515c224300012660876c80f95bc2113804217c07cace1049881f1b303ec5f07e4c00fc5b01f62b83e03800249c0f41881e5aa80116e0558de0ed5f01563383a56e0558ba0e49c01562b837c5e06f4c40ab154155b782ab6d06a8f80d4d90155b5833d7c0678f80aad9c195b6031c740634700aad8c1863e02ab5b05e6d80bc9c0155ab82d37c05a6e80b48e0155a582b578056ae00ad190155a38011660530940a4d74008ab02746804e8c809cd9000eb782547c04a8e00949c000eb38243640038de08d5f000e35801c6a042af8084df000e3381a56e0348dc0691880d1b701a36d03a8d80751800d13101c3600342dc06b1b00d63001a0620038cc064db00baba01736402e6b805c8e000e318162380038b6054db000e2b813c780278c8006dbc08db3011b5602369c006da8082340102700036ce0331b4065ac80cb510194c40325b806431001b660138d402719804db3009b4e013470006d6800dab80456a008acc01c9800223300436a0086cc0148e0021a480415e0036ac008958016300022460032cc0045180049180003f 12 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 fullMask g_30 ep_30 3268 bds_30 (dagTraceF fullMask rootStock 10 f_30) (cur_30 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_57 : treeBlockF 1824 1856 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_58 : treeBlockF 1856 1888 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_59 : treeBlockF 1888 1920 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_60 : treeBlockF 1920 1952 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_61 : treeBlockF 1952 1984 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_62 : treeBlockF 1984 2016 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_63 : treeBlockF 2016 2048 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_64 : treeBlockF 2048 2080 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_65 : treeBlockF 2080 2112 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_66 : treeBlockF 2112 2144 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_67 : treeBlockF 2144 2176 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_68 : treeBlockF 2176 2208 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_69 : treeBlockF 2208 2240 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_70 : treeBlockF 2240 2272 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_71 : treeBlockF 2272 2304 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_72 : treeBlockF 2304 2336 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_73 : treeBlockF 2336 2368 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_74 : treeBlockF 2368 2400 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_75 : treeBlockF 2400 2432 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_76 : treeBlockF 2432 2464 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_77 : treeBlockF 2464 2496 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_78 : treeBlockF 2496 2528 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_79 : treeBlockF 2528 2560 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_80 : treeBlockF 2560 2592 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_81 : treeBlockF 2592 2624 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_82 : treeBlockF 2624 2656 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_83 : treeBlockF 2656 2688 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_84 : treeBlockF 2688 2720 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_85 : treeBlockF 2720 2752 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_86 : treeBlockF 2752 2784 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_87 : treeBlockF 2784 2816 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_88 : treeBlockF 2816 2848 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_89 : treeBlockF 2848 2880 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_90 : treeBlockF 2880 2912 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_91 : treeBlockF 2912 2944 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_92 : treeBlockF 2944 2976 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_93 : treeBlockF 2976 3008 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_94 : treeBlockF 3008 3040 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_95 : treeBlockF 3040 3072 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_96 : treeBlockF 3072 3104 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_97 : treeBlockF 3104 3136 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_98 : treeBlockF 3136 3168 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_99 : treeBlockF 3168 3200 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_100 : treeBlockF 3200 3232 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_101 : treeBlockF 3232 3264 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_102 : treeBlockF 3264 3268 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nj_30_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_22 (fun _ h1 h2 => treeBlockF_at nb_30_23 h1 h2)
theorem nj_30_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_23 (fun _ h1 h2 => treeBlockF_at nb_30_24 h1 h2)
theorem nj_30_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_24 (fun _ h1 h2 => treeBlockF_at nb_30_25 h1 h2)
theorem nj_30_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_25 (fun _ h1 h2 => treeBlockF_at nb_30_26 h1 h2)
theorem nj_30_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_26 (fun _ h1 h2 => treeBlockF_at nb_30_27 h1 h2)
theorem nj_30_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_27 (fun _ h1 h2 => treeBlockF_at nb_30_28 h1 h2)
theorem nj_30_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_28 (fun _ h1 h2 => treeBlockF_at nb_30_29 h1 h2)
theorem nj_30_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_29 (fun _ h1 h2 => treeBlockF_at nb_30_30 h1 h2)
theorem nj_30_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_30 (fun _ h1 h2 => treeBlockF_at nb_30_31 h1 h2)
theorem nj_30_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_31 (fun _ h1 h2 => treeBlockF_at nb_30_32 h1 h2)
theorem nj_30_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_32 (fun _ h1 h2 => treeBlockF_at nb_30_33 h1 h2)
theorem nj_30_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_33 (fun _ h1 h2 => treeBlockF_at nb_30_34 h1 h2)
theorem nj_30_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_34 (fun _ h1 h2 => treeBlockF_at nb_30_35 h1 h2)
theorem nj_30_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_35 (fun _ h1 h2 => treeBlockF_at nb_30_36 h1 h2)
theorem nj_30_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_36 (fun _ h1 h2 => treeBlockF_at nb_30_37 h1 h2)
theorem nj_30_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_37 (fun _ h1 h2 => treeBlockF_at nb_30_38 h1 h2)
theorem nj_30_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_38 (fun _ h1 h2 => treeBlockF_at nb_30_39 h1 h2)
theorem nj_30_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_39 (fun _ h1 h2 => treeBlockF_at nb_30_40 h1 h2)
theorem nj_30_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_40 (fun _ h1 h2 => treeBlockF_at nb_30_41 h1 h2)
theorem nj_30_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_41 (fun _ h1 h2 => treeBlockF_at nb_30_42 h1 h2)
theorem nj_30_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_42 (fun _ h1 h2 => treeBlockF_at nb_30_43 h1 h2)
theorem nj_30_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_43 (fun _ h1 h2 => treeBlockF_at nb_30_44 h1 h2)
theorem nj_30_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_44 (fun _ h1 h2 => treeBlockF_at nb_30_45 h1 h2)
theorem nj_30_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_45 (fun _ h1 h2 => treeBlockF_at nb_30_46 h1 h2)
theorem nj_30_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_46 (fun _ h1 h2 => treeBlockF_at nb_30_47 h1 h2)
theorem nj_30_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_47 (fun _ h1 h2 => treeBlockF_at nb_30_48 h1 h2)
theorem nj_30_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_48 (fun _ h1 h2 => treeBlockF_at nb_30_49 h1 h2)
theorem nj_30_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_49 (fun _ h1 h2 => treeBlockF_at nb_30_50 h1 h2)
theorem nj_30_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_50 (fun _ h1 h2 => treeBlockF_at nb_30_51 h1 h2)
theorem nj_30_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_51 (fun _ h1 h2 => treeBlockF_at nb_30_52 h1 h2)
theorem nj_30_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_52 (fun _ h1 h2 => treeBlockF_at nb_30_53 h1 h2)
theorem nj_30_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_53 (fun _ h1 h2 => treeBlockF_at nb_30_54 h1 h2)
theorem nj_30_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_54 (fun _ h1 h2 => treeBlockF_at nb_30_55 h1 h2)
theorem nj_30_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_55 (fun _ h1 h2 => treeBlockF_at nb_30_56 h1 h2)
theorem nj_30_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_56 (fun _ h1 h2 => treeBlockF_at nb_30_57 h1 h2)
theorem nj_30_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_57 (fun _ h1 h2 => treeBlockF_at nb_30_58 h1 h2)
theorem nj_30_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_58 (fun _ h1 h2 => treeBlockF_at nb_30_59 h1 h2)
theorem nj_30_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_59 (fun _ h1 h2 => treeBlockF_at nb_30_60 h1 h2)
theorem nj_30_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_60 (fun _ h1 h2 => treeBlockF_at nb_30_61 h1 h2)
theorem nj_30_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_61 (fun _ h1 h2 => treeBlockF_at nb_30_62 h1 h2)
theorem nj_30_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_62 (fun _ h1 h2 => treeBlockF_at nb_30_63 h1 h2)
theorem nj_30_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_63 (fun _ h1 h2 => treeBlockF_at nb_30_64 h1 h2)
theorem nj_30_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_64 (fun _ h1 h2 => treeBlockF_at nb_30_65 h1 h2)
theorem nj_30_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_65 (fun _ h1 h2 => treeBlockF_at nb_30_66 h1 h2)
theorem nj_30_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_66 (fun _ h1 h2 => treeBlockF_at nb_30_67 h1 h2)
theorem nj_30_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_67 (fun _ h1 h2 => treeBlockF_at nb_30_68 h1 h2)
theorem nj_30_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_68 (fun _ h1 h2 => treeBlockF_at nb_30_69 h1 h2)
theorem nj_30_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_69 (fun _ h1 h2 => treeBlockF_at nb_30_70 h1 h2)
theorem nj_30_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_70 (fun _ h1 h2 => treeBlockF_at nb_30_71 h1 h2)
theorem nj_30_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_71 (fun _ h1 h2 => treeBlockF_at nb_30_72 h1 h2)
theorem nj_30_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_72 (fun _ h1 h2 => treeBlockF_at nb_30_73 h1 h2)
theorem nj_30_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_73 (fun _ h1 h2 => treeBlockF_at nb_30_74 h1 h2)
theorem nj_30_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_74 (fun _ h1 h2 => treeBlockF_at nb_30_75 h1 h2)
theorem nj_30_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_75 (fun _ h1 h2 => treeBlockF_at nb_30_76 h1 h2)
theorem nj_30_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_76 (fun _ h1 h2 => treeBlockF_at nb_30_77 h1 h2)
theorem nj_30_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_77 (fun _ h1 h2 => treeBlockF_at nb_30_78 h1 h2)
theorem nj_30_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_78 (fun _ h1 h2 => treeBlockF_at nb_30_79 h1 h2)
theorem nj_30_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_79 (fun _ h1 h2 => treeBlockF_at nb_30_80 h1 h2)
theorem nj_30_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_80 (fun _ h1 h2 => treeBlockF_at nb_30_81 h1 h2)
theorem nj_30_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_81 (fun _ h1 h2 => treeBlockF_at nb_30_82 h1 h2)
theorem nj_30_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_82 (fun _ h1 h2 => treeBlockF_at nb_30_83 h1 h2)
theorem nj_30_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_83 (fun _ h1 h2 => treeBlockF_at nb_30_84 h1 h2)
theorem nj_30_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_84 (fun _ h1 h2 => treeBlockF_at nb_30_85 h1 h2)
theorem nj_30_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_85 (fun _ h1 h2 => treeBlockF_at nb_30_86 h1 h2)
theorem nj_30_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_86 (fun _ h1 h2 => treeBlockF_at nb_30_87 h1 h2)
theorem nj_30_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_87 (fun _ h1 h2 => treeBlockF_at nb_30_88 h1 h2)
theorem nj_30_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_88 (fun _ h1 h2 => treeBlockF_at nb_30_89 h1 h2)
theorem nj_30_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_89 (fun _ h1 h2 => treeBlockF_at nb_30_90 h1 h2)
theorem nj_30_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_90 (fun _ h1 h2 => treeBlockF_at nb_30_91 h1 h2)
theorem nj_30_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_91 (fun _ h1 h2 => treeBlockF_at nb_30_92 h1 h2)
theorem nj_30_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_92 (fun _ h1 h2 => treeBlockF_at nb_30_93 h1 h2)
theorem nj_30_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_93 (fun _ h1 h2 => treeBlockF_at nb_30_94 h1 h2)
theorem nj_30_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_94 (fun _ h1 h2 => treeBlockF_at nb_30_95 h1 h2)
theorem nj_30_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_95 (fun _ h1 h2 => treeBlockF_at nb_30_96 h1 h2)
theorem nj_30_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_96 (fun _ h1 h2 => treeBlockF_at nb_30_97 h1 h2)
theorem nj_30_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_97 (fun _ h1 h2 => treeBlockF_at nb_30_98 h1 h2)
theorem nj_30_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_98 (fun _ h1 h2 => treeBlockF_at nb_30_99 h1 h2)
theorem nj_30_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_99 (fun _ h1 h2 => treeBlockF_at nb_30_100 h1 h2)
theorem nj_30_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_100 (fun _ h1 h2 => treeBlockF_at nb_30_101 h1 h2)
theorem nj_30_102 : ∀ i, 0 ≤ i → i < 3268 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_101 (fun _ h1 h2 => treeBlockF_at nb_30_102 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 3268 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 3268 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := nj_30_102
theorem lb_30 : LowerBin fullMask rootStock g_30 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def wg : List Gate := [⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132936 * 2 ^ 32 + 3936936064)) (12 - 1) := by
  rw [show canon fullMask (3941132936 * 2 ^ 32 + 3936936064) = g_30 by decide]
  exact lb_30

end PEqualNP.Outside.L_meta_87731

theorem PEqualNP.Outside.L_meta_87731 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3936936064) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87731.table2_from_lowerBin (3941132936 * 2 ^ 32 + 3936936064) 12 PEqualNP.Outside.L_meta_87731.root_lb PEqualNP.Outside.L_meta_87731.wg 17 rfl PEqualNP.Outside.L_meta_87731.wfits PEqualNP.Outside.L_meta_87731.weval
