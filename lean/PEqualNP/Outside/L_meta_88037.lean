import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88037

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

def m_0 : Nat := 0x2200220022002200
def s_0 : List Nat := [0x200020002000200, 0x220000002200, 0x22002200]
def g_0 : Nat := 0x20002002200
def ep_0 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2200220022002200 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2200220022002200 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf0000000f000
def s_1 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_1 : Nat := 0x100000007000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_1 : ep_1 = edgePack 0xf0000000f000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x4444444400000000
def s_2 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_2 : Nat := 0x4044400000000
def ep_2 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x4444444400000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f0
def s_3 : List Nat := [0x500050, 0x300030, 0xf0]
def g_3 : Nat := 0x100070
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_3 : ep_3 = edgePack 0xf000f0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_8 : Nat := 0x2222222222222222
def s_8 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_8 : Nat := 0x2020202022222
def ep_8 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x2222222222222222 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x4444444444444444
def s_9 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_9 : Nat := 0x4044400044444
def ep_9 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x4444444444444444 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xaa00aa00aa00aa00
def s_10 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_10 : Nat := 0x20002002200
def ep_10 : Nat := 0x200200000000200000020000000000000000000000002000200000000000200020022000000000000000000
theorem epk_10 : ep_10 = edgePack 0xaa00aa00aa00aa00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x3300330033003300
def s_11 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_11 : Nat := 0x1100130013003300
def ep_11 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000001100100010000000
theorem epk_11 : ep_11 = edgePack 0x3300330033003300 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f0
def s_12 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_12 : Nat := 0x10005000100070
def ep_12 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f00
def s_13 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_13 : Nat := 0x100070003000700
def ep_13 : Nat := 0x200000000000600000004000000000000000000000000000000000001000200030002000100040000000400
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f000
def s_14 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_14 : Nat := 0x1000100010007000
def ep_14 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc0000cccc
def s_15 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_15 : Nat := 0x44c0000444c
def ep_15 : Nat := 0x400000000000000000000000004800000008000004080000000800000000000000000000044000004440
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0
def s_16 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_16 : Nat := 0x105000007070
def ep_16 : Nat := 0x602000000000000000000000004000000000000000000000000000001000000020200000105000004040
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff00
def s_17 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_17 : Nat := 0x170000007700
def ep_17 : Nat := 0x600000000000000000000000000000000000000006000000000000001200000022000000140000004400
theorem epk_17 : ep_17 = edgePack 0xff000000ff00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_7, s_7, 4, g_7)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_7
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x5555555500000000
def s_18 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_18 : Nat := 0x1115155500000000
def ep_18 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x5555555500000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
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
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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

def m_21 : Nat := 0xff00ff
def s_21 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_21 : Nat := 0x1f007f
def ep_21 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_21 : ep_21 = edgePack 0xff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00
def s_22 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_22 : Nat := 0x13007700
def ep_22 : Nat := 0x64000000000000000000000000000200000000000000130022000000000010004400
theorem epk_22 : ep_22 = edgePack 0xff00ff00 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff0000000000
def s_23 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_23 : Nat := 0x1100170000000000
def ep_23 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_23 : ep_23 = edgePack 0xff00ff0000000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff00000000
def s_24 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_24 : Nat := 0x175f00000000
def ep_24 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_24 : ep_24 = edgePack 0xffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x5555555555555555
def s_25 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_25 : Nat := 0x1115155511155555
def ep_25 : Nat := 0x400000000440000044400004004000040000000404000004000011101000111000000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555555555555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_18, s_18, 5, g_18), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_18
  · exact lb_2
theorem sub_25 : ∀ b ∈ bds_25, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xaaaaaaaaaaaaaaaa
def s_26 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_26 : Nat := 0xa020a020a222a
def ep_26 : Nat := 0x20020200000020000002020000a000800080008000a020a020a000800000200020022200000000000000000
theorem epk_26 : ep_26 = edgePack 0xaaaaaaaaaaaaaaaa g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_0
theorem sub_26 : ∀ b ∈ bds_26, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x1e13471141b24c68131904058101701854051203441140f24c38530d14028500b02c2409030201494020100c5002124808f9f13f744ed8137504cd303f440ecc037200cc701f1806c40170404c001f 10 1023 4 15 11 2047 18 262143
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_26_1 (Nat.sub p 32)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0xa3e093ff134093bcc50ca4cc84cc8400937a818b040a8140933083f9034083b6c506a4c694c69400837482c514048240833081f081b2a500817194011240813001f 5 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 33 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 33 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 33 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x3333333333333333
def s_27 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_27 : Nat := 0x1113131313133333
def ep_27 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000001110101010100000
theorem epk_27 : ep_27 = edgePack 0x3333333333333333 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_11
  · exact lb_0
theorem sub_27 : ∀ b ∈ bds_27, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccccccccccc
def s_28 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_28 : Nat := 0xc044c000c444c
def ep_28 : Nat := 0x40000000044000004440000c0048000c0008000c0408000c000800000000000000000000044000004440
theorem epk_28 : ep_28 = edgePack 0xcccccccccccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_19, s_19, 5, g_19)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_15
  · exact lb_19
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f
def s_29 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_29 : Nat := 0x10f070f030f070f
def ep_29 : Nat := 0x20000000000060000000400000e0008000c0008000000000000000001000200030002000100040000000400
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_20
  · exact lb_5
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f0
def s_30 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_30 : Nat := 0x1010105010107070
def ep_30 : Nat := 0x602000000040000060600000004000000000000000000000000010101000101020201010105010104040
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f0 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_3, s_3, 4, g_3), (m_14, s_14, 5, g_14)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_16
  · exact lb_3
  · exact lb_14
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7900f1c1e5062a0a140f1c193820710d3dda5a34716867908f1d001f 7 127 3 7 10 1023 15 32767
def f_30 : Nat → Nat × Nat := unpackForestF 0x74f3a5d5428a074749c20e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 9 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 9 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 9 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 9 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff
def s_31 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_31 : Nat := 0x1f005f001f007f
def ep_31 : Nat := 0x2000000040000000600000000000000000000e000a000e000800100000001000200010005000100040
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_21, s_21, 5, g_21), (m_3, s_3, 4, g_3)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_21
  · exact lb_3
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff00
def s_32 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_32 : Nat := 0x1100170013007700
def ep_32 : Nat := 0x200600000000600000064000000000000000000000006000200000011001200130022001100140010004400
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff00 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_0, s_0, 4, g_0)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_13
  · exact lb_14
  · exact lb_17
  · exact lb_22
  · exact lb_23
  · exact lb_0
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2e8a0cc01 0x7c5994ab2557ca77942727ce4cac0ee819b02ba046526f95af2ad2535c9f3932b03ba066c0ae811f696e92dd19a14b928f24fc899b92f7247a12ec23d83fd066e0bdc11d81f9037205f409801f 10 1023 5 31 11 2047 15 32767
def f_32 : Nat → Nat × Nat := unpackForestF 0x34bccc1f 1 9
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 3 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 3 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 3 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 3 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff
def s_33 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_33 : Nat := 0x175f0000777f
def ep_33 : Nat := 0x6020000000000000000000000048000000080000060a0000000800001200000022200000145000004440
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_24, s_24, 5, g_24)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_24
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_33 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 1 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 1 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x131f777f
def ep_34 : Nat := 0x646000000000000c000800000000020e000800000000131022200000000010104440
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21), (m_3, s_3, 4, g_3), (m_22, s_22, 5, g_22)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_21
  · exact lb_3
  · exact lb_22
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1e0f0783c1c2e07038193c86430371b85c2c3609248241209040a01008034c3801 0x320b98050b11a540e28068f040681a34111e2a8e04c60222c0d0e8b06450202e0c1504069b34fd1a5dcd1e6687204f8825c011d4086903f401d940dc2066001f 9 511 4 15 11 2047 17 131071
def f_34 : Nat → Nat × Nat := unpackForestF 0xb4f0b4bc05cc0500b47a234a038a0340b43084f084b08475954584c6844584458340843083f083b345834500837105c105410340833001f 5 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 28 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 28 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x111f175f00000000
def ep_35 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_23
  · exact lb_24
  · exact lb_5
  · exact lb_2
  · exact lb_6
  · exact lb_7
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 14 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 14 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def g_36 : Nat := 0x111f175f131f777f
def ep_36 : Nat := 0x20060200000064000006460000e0048000c0008000e060a020e000811101200131022201110145010104440
theorem epk_36 : ep_36 = edgePack fullMask g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 8, g_32), (m_35, s_35, 8, g_35), (m_26, s_26, 7, g_26), (m_33, s_33, 7, g_33), (m_30, s_30, 7, g_30), (m_27, s_27, 6, g_27), (m_34, s_34, 7, g_34), (m_28, s_28, 6, g_28), (m_31, s_31, 6, g_31), (m_29, s_29, 6, g_29), (m_25, s_25, 6, g_25), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_21, s_21, 5, g_21), (m_15, s_15, 5, g_15), (m_12, s_12, 5, g_12), (m_19, s_19, 5, g_19), (m_11, s_11, 5, g_11), (m_20, s_20, 5, g_20), (m_16, s_16, 5, g_16), (m_6, s_6, 4, g_6), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_24, s_24, 5, g_24), (m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_5, s_5, 4, g_5), (m_10, s_10, 5, g_10), (m_23, s_23, 5, g_23), (m_22, s_22, 5, g_22)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_32
  · exact lb_35
  · exact lb_26
  · exact lb_33
  · exact lb_30
  · exact lb_27
  · exact lb_34
  · exact lb_28
  · exact lb_31
  · exact lb_29
  · exact lb_25
  · exact lb_8
  · exact lb_9
  · exact lb_21
  · exact lb_15
  · exact lb_12
  · exact lb_19
  · exact lb_11
  · exact lb_20
  · exact lb_16
  · exact lb_6
  · exact lb_13
  · exact lb_18
  · exact lb_0
  · exact lb_1
  · exact lb_4
  · exact lb_24
  · exact lb_2
  · exact lb_7
  · exact lb_14
  · exact lb_17
  · exact lb_5
  · exact lb_10
  · exact lb_23
  · exact lb_22
theorem sub_36 : ∀ b ∈ bds_36, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xea9f704a3408586b3b36056272a121471397d7cbe025a0b270c8d4cc5035f860f48f6e97b0ad54b7491a8391f9c408e2006d8728dc14208a1004d0719d9854f401520001 0xbade0175ac056b5005d6700bacc01758c02e37805c6b00b8ce01718c02e2f805c5e00b8ba02edbc05db580bb670176c6016d7c04dae805b5b0096b2016d5c02daa805b530096a2016d3c02da5805b4700b68602e9bc05d33805a5f0114ba01695c02d2a805a4f01b49a01691c02d2280da3f01b46e00e5bc05cb58039670172c600e57c01cae80394f00b29601652402ca181494100727e0524ec01c9b81493301b25600e49c0343300585e0070b80161380a62f814c5b0298ae05314c04daf804b5b0136ae012d4c04da7804b4b01368e012d0c0452f808a5b0114ae02294c04527808a4b01148e02290c0351d806a3700946600e57c0a4ad8039570292a600e53c0a4a580394702928600e4fc04c9d80493300725e0224ac01c9380892300d0ac01a1380a6b7814d6b029ace05358c04e37809c6b0158d402719c04e33009c630138be01f17804e2d805c5a0138ae01715804e29807c520136de012dac04db3804b630136be012d6c04dab804b5300d69e01ad38035a680da6f01b4ce03697c06d2b809a4f01349c0229340e926009a4701148a0269080251f809a370072de0525ac01cb38149630072be05256c01cab81495300729e00e53401c9f80993b0132720124cc0a49880d92b00724e01a1980342f00684e0070980120f803413003816029ade0535ac0a6b3814d6301f8de03f1ac07e3380fc6301f8be03f16c07e2b80fc530116de022dac055b5008b670116cc022d8c045af807b5e0116b6016d68045ab805b560116a601ed48045a7804b4e011696026d28045a3808b46011686012d080452b006a3e0072de0525ac01cb38149630072be05256c01cab81495300729e03e52c01ca380f94301125201a1980342f02d56f029ad60ad59c0a6b182846f0338d609919c0ce31814c5f0338b609515c0a62980db6f01b6ce036d7c06dab80db4f01b68e00e9bc12135803a670464c600e97c0a52d803a570294a600e93c10925803a470334860368ec01d1b80696f00d2d601a5a8034b382016600d2c601a57c0f8af00695b00d2b401a55c0f0ab00695300d2a401a53c024a700694b00d29401a51c0e0a300694300928401a4ec0349d00693703626c01a1980342f00684e00d06c00e09801c0b00ed7901daca0131a40963280db650074d20329a001d32803a640074bc01696801d2c805a580074ac01e94801d2880ca5000749c02492801d23004a4200a47400e8d801cb480396500d08c00e0b801c0f00ed6901dac201e5a801cb300395e0072a401253804ca50099460092840224e80449b00392e00d08c00e0b80340f00ed6901dac202a9a801d33003a5e00b4b400e95803d29003a4e01049400e9180252100423a00746c00e4b80b49680684600705c01a0780773f00ee7d01dad203b5840963e804c790258ea0131c406dbe80db750074fc00e9f401d3e005a7a0074f20169e001d3b003a750074e805a9c801d388182700154d400e99801d2f005a5a0074ac01e94801d2700724a00748c0129080191d003a360072fc00e5f401cbe0039790072ea05a5c801cb881717000d0fc01a1f00342300382e00703c00e9f002d3c003a7402a4e001a1f003caf00595a00b2ac01e54801ca700994a00728c00e5080449d00893600d08c00e0b8076b48145650098f204b19406dba80db650074d204c9a001d32803a640074bc02e96801d2b00ca5200749c02692801d23004a4201f47400e8d801cb480396500d08c00e0b801c0f00496a0072cc01e57802cad00595600f2a400e53801ca100893a01126c00e4b80342300382e009cfc0139f40debe80ed79025aea03b5c402634804c610278b404b158095bf00db7d01b6f8036dd4095b900db6d01b6ca00e9f801d3e803a7c0134f400e9e404d3c003a760074ea00e9d009539003a710224e002a9a801d33003a5e0174b400e95806529003a4e01349400e9180252100fa3a00746c00e5f401cbc8039750072e201a11801c1700381e0152d402a59801caf00495a0072ac00e54801ca700794a00728c00e5080449d00893600725c01a11801c17016e7a025cec0135b8026b6813c7a0258ec03b1b80763680ec5e0098b203b1480262880db6d01b6ca036d7406daa80ca7a0074ec00e9b801d36803a6c00b4d400e9a402d34003a660074ca00e99009531003a6101e4c000e97802d2d003a5600f4a400e93804d25003a4600948403e8e801d1b00396d0072d200e59401cb080684600705c00e078056b580ad69015ace0335840563580ac670198be03316c0662b80cc530156ce032d7c065ab80db4f01b68e00e9b401d33803a650074be00e96c01d2b803a5300749e00e92c01d23803a4300747600e8dc01cb38039660072ca02a57c03caf00a95b00b2b402a55c02cab00a95300f2a402a53c024a700a94b01329402a51c04ca300a94300928402a4ec0449d00a93701126c01a11801c17005d6f00badc0175ac02eb3805d63017ac402f1bc05e3580bc670178c601717c02e2d805c5700b8a602edbc05db3805b5f00b6ae036d3c06da3803a6f0074d600e99c01d31803a5f0074ba00e95c01d2a803a5300749e00e92c01d23803a4300747600e8dc02cb780596b00b2d401659c054b30059630072ae00e55801caa80594f00929c01652c02ca500594701328c01650c024a100593b00b2740164dc0449b00392f00725c01f17c03e2d807c5700f8a6032d7c065ad80cb570196a601ed3c03da5807b4700f68602297c0452d808a570114a600e93c01d23803a4301147e0228ec0451b808a330072be00e56c01cab80395300729e00e52c01ca380393f00727600e4dc01c9980392f00725600e49c01c9180683600703c01f5bc066b7007d6b00face01f58c03eb100cc6f0198d603319c06631807c5f00f8b601f15c03e2980cb6f0196ce01ed7c03dab80db4f01b68e00e9bc01d35803a670074c600e97c01d2e803a5b0074ae00e95401d27803a4b00748e00e90c01d1d803a3700f2de01e5ac03cb50079670152cc01e58c01caf80395e0072ba01e53c024a700794b00f29401e51c04ca300794300928401e4f403c9d80793a00f26e0224d803c9a80b13400725e00e4b80342300382e0132d003259001d3e0082700272f80165e002cba00997000d0f80255bc076b580756701dac60271bc02635809c670098c602717c0262d809c570098a6036dbc06db380db5f01b6ae012d3c04da3803a6f0074d600e99c01d31803a5f0074b600e95c01d29803a4f00749a00e91c01d22803a4300747600e8dc04cb780996b0132d402659c054b30099630132be01e57804cad80595a0132ae01655804ca980795200728e00e51801ca280993b0112740264dc0449b00392f00725c0225a0064b2003a7c0084e00625f002cbc0059740112e001a1f002ab780ed6b006ace03b58c07e3780fc6b01f8ce03f18c0762f80fc5b01f8ae03b14c045a7003a6f0074d600e99c01d31803a5f0074b600e95c01d29803a4f00749600e91c01d21803a350112de0225ac044b50089670152cc02258c044af80795e0112b6016568044ab8059560112a601e548044a780494e011296022528044a380994601128601250801c9a80684600705c0655bc076b581656701dac60491bc09e358104670278c603b17c09e2d80e45701d8a6036dbc06db380db5f01b6ae036d3c06da3803a6f0074d60349a801d33803a660074c600e97c01d2f003a5b0184b400e95c01d2b003a530144a400e93c01d27003a4b00c49400e91c01d23003a4300948400e8ec0111d003a3700746c00e5bc01cb58039670072c600e57c01cad8039570072a600e53c01ca580394700728600e4ec01c9b80684600705c00e07a6ba2fccf45b8728af05514e041afc0135b7da6aef94d4ded9a7bd334b78068eee0d0dd212fb9d25772a49ede491dab11fb322376582bec2056d7e8abaec1535c029eb3852d5f0a3a5c14349027e80c4eceb89b96d13326225646449c8682f8ef0571ae09e34011c5781f85903705c04e06807c0080b80003f 17 131071 7 127 11 2047 23 8388607
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdbc06cc2722898f83bb595d016c8416283a4d951c165a692b839501ca6064a130a36761e37a6da82abb325c42ae0055438a902475a9d2d0c150502127418dac03b64003b 0x13160962a04b582b6a872960352a3e158272a81a15212b7c156b7eacef558c263784c6b098ce1318c262f84c5b098ae1314c25b784b6b096ce12d8c25af84b5b096b412d5cfdab04b530d4de1a9ac353386a630d4be1a96cfd2d06a570d4ac1a94c252584a4a0d4921291c252304a4309482128dc251b1396f762d64e59dc8b19395f6e2b64e55da8a98494f092961251c24a18493f09276124dc24998692f0d2561a4a43493869233f2421a198342f048460906c1a078e49e069340d038539e4a7388ac7a0d8ec1b1b85e3506c66198c413178e62d06c56098a46ed99d9af03a7d074ea5e9a8bd3303a4d0d4920e914e52083976072ea425b88cb511966212c41257894ad12956092a41a538b4a69c94c0d2941a52434a4069460d28a1a51034a10a941152801a1d83437068560d05c1a078340e0495c252a812530aca20681429cf21b1b85e3506c66198c413178e62d06c56098a42ed99c9af03a752f4dc5e9881d2686a490748a7290484b711966092bc4a55834a71c94c0d28c1a510449a1692e0d0dc1a1583417068140b270164c0340a0cc7a0d8ec1b1b82e3505c660f8c413178e62d06c56098a416d99b9af17a7a294ec429b81d3683a65214c40e934352483a4529482465e8a4bb03966072ca125788cad12956092a41a53874a68e94c0d294165242ca4069460d28a1a51034a1059410b280424b88496868760d0dc1a1583417068160d02812530aca21c93c0d2681a070663d06c760d8dc171a82e3307c62098bc73168362b04c52216ccd4d78a53f17a72074da429a8853303a650749a1a9241d2294a41212f45a5d81cb70396d092bc4256894ab049520d29c42534e4a60694a0d2921a52034a3069450d2881a5083ca0879402126a224d08c971092d0d0ec1a1b8342b0682e0d03c1a07064b40c9640d0c8228d03cae05924072d80e9f191383117c0b2f0165d0e4b80795c0b2a81a1f19ab794d6b60ace5358cfe378fc6b3f8ce3f18ca62f8fc5b3f8ae3f14cfda703a6f394d60e99ce53183a5f294b60e95ca52983a4f1f49c6292c1d238fa431f484725bce4b58a96a392ce2a598e4b19495f0f2bc7256c2cad1c9570b2ac5254c3ca90f94f0929c7252c4ca51c9471328c3e50c24a10692f0d25c1a4b434330685eb0adf5d5ae82b3ce5633f8de3f1acfe338fc633f8be3f16cfe2b8fc530d6de1adae69b506b670d6cc1ad8c35af86b5e0d6b730d6835ab86b560d6a72cd4835a784b4e0d69710d2835a386b460d68612d0a192b3c24e392dee85ace4b3b8163392bed856ce4abb41531f29e7e52ce4a38f9430d27e0e4f4349d869390d26e0e4d43499af1310d0cc1a17834230681e1daf253594263492c651b6ca529a41d32869690d2d01a59464b20795e0b2b41655834a90494e0d2945251824a10693a2926c1a190342f0684e0d06c0e0981c0b0ed691dac21a9a8553307a5e0b4b416958352904a4e0d49452918252106a3a2946c164b434330685e0d09c1a0d81c13068161dcfc3b9f476b48ed61258fa131e4963a84c711b6fa36dd4a53f03a7d074f8529e41d3a96a72294e2b09c0a4bf0697d292f8165e834bc859780b2ec1a5d42cba069720d2e21a5c034b50a9660f2bc165682cab069520929c1a528a4a3049420d274524d8343f0687c0d0cc1a1783427068360704c0e058a4be059780b2e81a5c0343e068141dad2a9594263c92c651b6ea36d95493483a650d2d21a5a034b294964192bc1a5685cab069520929c1a5284ca3049420d2743e4d834320685e0909c1a0d81c13038160d2581a050273f04e7d37afa3b5e496ba8ed71098d213184ce2d12c56256fc36df46dbe0db75256e436db46db283a7d254f20e9d539389297e0d2fa525f034bd069790d2f0265d834ba899740d2e41a5c434b80696a152cc3257834ad0b9560d2a41253834a509946092841a4e87c9b0687e0d0f81a198342f0484e0d06c0e0981c0b16e7a25cec135b826b699c7a258ec3b1b876368ec5e098b23b14826288db6d1b6ca36d746daa83a6d254d20e994a5308697a192ec4a5b834b69496c0b2d41a5a42cb4059660d2ca1659034b1069610d2c01e5782cad059560d2a41253834a509946092841a4e87c9b068760d0dc1a1b0342f0484e0d06c0e0981c0b0ee791dce20edf41dba94b6a076cc1a9f4553b06a75154e8329b835350ba660d4c412978352d14a56094a41a928a52303976072ea3a5b8a4b5149661d2c41257894ad12956092a4365286ca3068760d0dc1a1783423038360704c1a058340a0ee79076ea0edd01db714b62446b40ed58353a94a74194dc1a9a85d3306a62094bc1a968a52b04a520d4945291874b714966092bc4a5586ca30393e0d25c1a4b034370685e0d08c0e0d81c1306814296e84e9d0249203b7e446e452da81db303b5e076ba0ed5425a90db4a0768c1a9e8a53b0ea6e0d4d452998353104a5e0d4ba129704d2b06a55134a81294835250fa46252f44e5d874b71296a272cc3a5881cab039551b294365181c9f0493d0925c124b42496068760d0dc121783423038360704c1a058340a06d6f0dadc1b5b4563785c6d158d61f1a4563385c65158c61f184562d8ac57156de26db455b584b69156ce26d9455b184b61156b62ad5c65a78cb4b1968e32d0c553788a6d154ce22994552b8ca4f1948e368fc6d1b8a95b152b2525441ca78c94b0728e3250c1c9f9493b0726e524cc6c95839270d04c1f5bc3eb587d670fac61f1bc3e3587c6a0f8ce2b1983e3186c5f0d8bc1b17465b78cb6b196ce32d8c3daf87b5b0f6ae1ed4c3da787b4d0f69612d243da389b450f68612d0465378ca670f4be1e9743d2b8da550f49e1e9343d2388a451b47e368dc1cb78c96b072ce3258c3cad8e959072ae1e54c3ca8839470728a0e4fc749d839371d266364ac1c9386826 17 131071 7 127 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8c053a1a9d014a8894a1c2501f638e2326e45b7201b704db806d80b3e5d6d64ae114e91214c0d668513427c1934149a004889244011220536c05c8028080a1405000005 0x14a6c05a645e13c0792c068240481406a6803a645c2580796c05958149500686c068147956f14d6b7556714d6309c6f04c6b09c6704c6309c5f04c5b09c5704c530db6f0db670db5f0db5704b4f09b4703a6f7326e7226b03a67712636f26203a5f14a5b6e25a03a576b25614a5303a4f09a4b09a4a03a4709a460da3b03a376a16f6716b0a96a651670a9665f1631495f0795e5d15b0595a5b1570595614953079520394f0394e0d93b0893a0d937089360692f0692e0692d068660685e0484e06836038260681604814ae56fad56ba15679d56306c6f06c6b9b46a06c6706c6606c6306c5f06c5e06c5b9945a06c5706c5606c539845209b6f04b6b09b6704b6309b5f04b5b09b5704b530da6f0da670da5f0da5706a4f9124d06a4706a4504a3f09a378f16f8c16b8a167851638315f8115b7d1577a1530694f0394d0694b069490694703945069435a1410493f0993b09937049330d92b0d927068660685e0484e0483e068260681610d7911d6504c6912c6506b690cb6806b6506b6406b5e05b5a05b5607b5204b4e4a34a06b4604b4205a564224e1b969039650393d069390393533131068640685e068460681e10e7d10e7511d7610d7510c5d04c5912c5504c510ab7a06b7606b6e05b6a05b6607b6206b5e06b5d06b5c0bb5a06b590bb5806b5606b5506b5407b5206b5107b5004b4e4934a06b4604b420ba660ba5608a544124e14979149710395d1495903955109510393d069390393514931068760686e0685e0685c068460681e03a4c06a4803a44322401c94c06948069441c940089340682c0681c532340795c5312010d6910d610ab6a06b6606b5e05b5a05b5607b5204b4e4834a06b4604b4205a564024e5513d06939069355413152125068660685e068460681e10e7e10e7d10d6910d6112c7d04c7911c7504c7106b7e06b7d06b7c05b7a06b7905b7805b7606b7505b7411b7206b711cb700ab6a06b6606b5e05b5a05b5607b5204b4e4734a06b4604b4205a563f24e1197e0397d1c97c11979039751197256171511700393d0693903935301310687e0687c068660685e068460681e06b5e05b5a05b5607b5204b4e4634a06b4604b420ba563e24e0e93d0693906935149310685e068460681e10e7510d6e04c590fc5812c551fc5406b6e05b6a05b6607b6206b591cb5806b5506b5404b4e4534a06b4604b420ba6608a543d24e14979149594f158039551c9540393d0693903935149310686e06854068460681e0ad6b0ad670ac6b0ac670cc5f0cc5b0cc570cc530cb5606a6706a6606a650aa5f07a5e0aa5b05a5a0aa5705a560aa5307a520aa4f04a4e0aa4b09a4a0aa4709a460aa4304a420a96b0a9670c95f0c95b0c9570c9530f94f1c94b1c9470f9430a92f0392d0a92b1c9290a927039250a9230a921068460681e05d6f05d6b05d6705d630bc6f0bc6b0bc670bc6305c5f05c5b05c5705c531fb4e05a6f05a6b05a6a05a670aa6605a6305a5705a5605a5505a4f04a4e05a4b05a4a05a4709a4605a4304a420b96f0b96b0b9670b9630595f0595b05957059530f94f1c94b149470f9430592f0392d0592b1c92905927039250592305921068660585e07d6f07d6b07d6707d630cc6f0cc6b0cc670cc6307c5f07c5b07c5707c5307b5607a6f07a6b07a6a07a670aa6607a6306a5f06a5e06a5d07a4f04a4e07a4b07a4a07a4709a4607a4304a420c96f0c96b0c9670c9630795f0795b07957079530e94f0e94b0e9470e9430792f0392d0792b0e92907927039250792307921068460681e09a680ca640686407a5c09a580ba5407a500685c09c7c04c700fa7c05a7805a7409a701897c481700687c04c5809c5408b5409a580fa544615818954068544a56f4956b475674556309c6f04c6b09c6704c6309c5f04c5b09c5704c5304b4e09a6f09a6b09a6a09a670aa6609a6309a5f07a5e09a5b05a5a09a5705a5609a5307a5206a4706a4606a451896f1c96b189671c9631895f1c95b189571c9530494f0994b0994909947049430f9410992f0392d0992b0f92909927039250992309921068660685e05d6f08d6b05d6708d6305c6f0bc6b05c670bc630bb6f0fb6b0fb670bb6308b5f05b5b04b5905b5708b5304b510fb4f0fb4d05b4b05b470fb450fb4306a6f06a6b0ca6a06a6706a6606a6306a5f06a5e06a4f06a4e05a4b06a4906a4307a4206a4106a3f04a3e06a3b06a3706a3304a320b96f1b96b149670b9630895f0595b05957089531094f0594b05947109430f93f0f93b0f9370f9330692f0392d0692b069270392506923068660685e0684e068360681e0686404b580bb540ba5806a540685c06a7c1ca701397c401700687c 17 131071 7 127 11 2047 20 1048575
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e26e2e9ba2b29348f28c1510221824186782cee09b4a340a6020ba193ce1d2a341866087d40d881a04320850509820d181a002c2058009081200009 0xab6a0ab6606b5e05b5a05b5606b5203b4e08a3d08a350393d039390393503931068660685e0484e0483e068260381616e7a03e798067803e7603e717f67003d6e14d6d0cc7a06c7603c6e06c6d06c6c03c6a03c6903c6803c6603c6503c6403c6206c617e46006c5e05c5a05c5607c5209b6d03b6903b6504b610da6d03a6518a4d06a451b97a039760396e0396d0395e0395910952039510394e0394d0394c039490394506942039416b140068760386e0686c0685e0484e0483e06826038160894c079481594407940089340ab6a0ab6603b5e05b5a05b5603b5204b4e08a3d08a351496e1b9621095a109560393d059390393505931068660685e0cd7a06d7606d6e05d6a05d6607d627c35d06b5514a7e1ba7203a6d10a6a10a6603a6503a5d06a5903a5514a511097a169760396e0396d0695e1095d7b15c0695a06959069580695606955069540695207951079500494e1094d0494c0994a099461094509944049421093d0d93a0d936109350d9341492e1092d068760686e0485e0484e068360382606816068140a9740c9680c96406864048140a9640795c05924048140396c0686c07964089340481403a7c782707717c0597805974761700a9640795c059540687c048140385414c5509b55741550794e07942068540684e0483e06826038160a9740692c06920068240381404a5c09a540a9740a928069240383406824038140a9640794c0685c14d697025609a4609a44661650a9640795e0795206925069240685e0484e068360681603a5603a5509a4a09a460a96a0a9660795e1495d5c155079520692d0792a069260692506924068660685e0484e0683606826068160795e079520685e0483e06826038160385c03d6903d616d56003c5e14c5d09b5d03b550a96a0a9660395e6c15d0794e07942068660385e0685c0684e0483e0682603816691780a9640686406814641640a9646927c0aa746813c06824048140681406a70662600a9686316006874068146416c621546216406814632741496c611640495c0d9446013c0a92c0682404814 15 32767 6 63 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb10b1e5ad91a1329c148cbe7dfb7d037b867b807988798077886a75668f5e615d05594f4cf247d43bf03a853a41378b34cb2be425d8197217c60a7605540015 0x3c6906b5e05b5a05b5607b5203b4e03b4a03b4603b421893d069350685e038460483e0482e0681610e7510d6e06c6e05c6a06c690bc6805c6607c6206c6107c6006c59a045806c5506c5404b5904b5809b5509b540da550da549224d06a4514979149599f158039559e1540394d0694903945149410686e068540484e0483e06826068160aa6a0aa660ca5e0ca520696a069660795e0595a05956079520994a099460893a089360a92e0a92d068360ad6b0ad6709c6d09c6709c6509c5f04c5b09c5704c5306b6706b6606b650ab5f07b5e0ab5b05b5a0ab5705b560ab5307b520aa670ca5f0ca5704a4f09a470aa3f08a3d0aa3708a350a96b0a9670c95f0c95b0c9570c9530494f0994b09947049430a93f0393d0a93b9c1390a937039350a9330a9310d92b0d927068260ba6e0ba6205a5a05a560a96a0a9660395e0595a05956039520494e0994a09946049420893a089360592e0592d068660585e05d6f05d6e05d6b05d6705d630bd6209c6f04c6b09c6704c6305c5f09c5d05c5705c5504c5305b6f05b6b05b6a05b670ab6605b6305b5705b5605b5504b4f04b4e0ba6f0ba6705a5f05a5704a4f09a4705a3f05a3d05a3708a350b96f0b96b0b9670b9630595f0595b05957059530494f0994b09947049430593f0393d0593b9a139059370393505933059310d92b0d927068660585e058360483407d6f0cd6e07d6b07d6707d6307d6209c6f04c6b09c6704c6307c5f07c5d04c5b07c5709c5507b6f07b6b07b6a07b670ab6607b6306b5f06b5e06b5d04b4f04b4e0ca6f0ca6707a5f07a5704a4f09a4707a3f07a3d07a3708a350c96f0c96b0c9670c9630795f0795b07957079530494f0994b09947049430793f0393d0793b0e939079370393507933079310d92b0d9270682608b680cb640686407b5c08b580bb5407b5008a540685c15b7c05b7805b7408b7008a7c1897c951700687c04c5809c5408b5815b5408a549315818954068549756f9656b945679256309c6f04c6b09c6704c6309c5f04c5b09c5704c5308b6f08b6b08b6a08b670ab6608b6308b5f07b5e08b5b05b5a08b5705b5608b5307b5208a6e08a5608a4606a361896f8e16b18967891631895f8215b189577c1530494f0994b09947049430893f0393d0893b159390893703935089330893108929068660685e07b5e05b5a05b5607b5208a3d08a350393d0393903935039310685e0484e0483e068260381610d6914d6506c699046806c6506c6406c5e0bc5a06c560cc5204b6909b650da6518a4d06a4503979039650395e149520394e0394d0394c0394903945069420394173140068640685e0484e0483e06826038160894c0a94815944089400893403b6a03b6607b5e05b5a05b5607b5204b4e08a3d08a351b95a1b9560393d03935068660685e14e7914e710ad7a06d7606d6e0bd6a06d660cd628e35d06b5503a7d03a751ba6a1ba6603a5d06a5903a557225103976039751096e1696a1b966109620695e1695d8d15c0695a0695906958069560695506954069520a9510a9500494e0994a09946049420d93a0d936068760686e0485e0484e068360382606816068140ab6a06b6607b5e05b5a05b5607b5203b4e08a3d08a351495a039560393903931068660685e0484e0383603834068260381603e7e16e7d14d7d03d7903d7510d7103c7e06c7d06c7c03c7a03c7903c7803c7603c7503c7403c7206c718b4700ac6a06c6606c5e0bc5a06c560cc5209b7d03b7903b7504b710da7d03a7518a4d06a4503969039611495a039560394d0394903945039410387603874068660685e0484e0483e06826038160495c099540894c15944068140685c06c6c05c6805c648846006c5c05c54169600394c701400686c0685c07b5e05b5a05b5607b5208a3d08a350393d06939039350a9310682614e7906d6e0bd6a06d660cd628935d06b5503a751ba6e1ba6206a5e03a5d03a5c06a5903a5506a52712516f2501096e871660695e8615c06956069540494e0494c09946099440d9361692e0686e0485e0484e0683603826068140ab6a0ab6606b5e05b5a05b5607b5203b4e08a3d08a350396e1b9621095a039560393d039390393503931068660685e0484e0383603834068260381603d7a16d7610d6e03d6d0cc7a06c7606c6e05c6a05c6607c6203c5e03c5d03c5c03c5a06c598445803c5606c5506c5403c5203c5103c5003b5d04b5909b5503b5103a5d0da5518a4d06a450397e1b9721096a03969039660396103956039550394d039490394503941068760686e0385e0385c0484e0483e06826038160894c059480e9440594008938068140cd7a06d7606d6e05d6a05d6607d628235d06b551ba7a14a7610a6e03a6d03a6510a6206a5e03a5d03a5c06a5903a5506a5214a516e2501697a1497603966039650695e0e95d0e95c0695a05959059580695606955069540695205951059500494e0994a09946049420d93a0d9361092e1092d068760686e0485e0484e0683603826068160681406c6e05c6a05c6607c6206c5e0bc5a06c560ac5218a4d06a450394d0394903945039410686e0685e0484e0483e068260381606c6e05c6a05c6607c6218a4d06a450396e109620394e0394d0394c039490394506942039416d1400686e0484e0483e0682603816 16 65535 6 63 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9784978095c795c093c887727c2d7a0872dd67ad5ab45a0259c1580749ba3a7d329f26b0268022511dd21d811a8c1a801a80198419801980141607b203cf000f 0x7c5c0bc5808c5407c5008c7c05c7805c7418c701397cbd1700687c18c5808c5404b5812b5408a54bb1581395406854bf56fbe56bbc567ba56308c6f08c6b0ac6a08c6708c6608c6308c5f07c5e08c5b05c5a08c5705c5608c5307c5204b6f04b6b04b6704b6304b5f04b5b04b5704b5304a4e04a3e1396f1896b13967189631395f1895b13957189530894f0394d0894b08949089470394508943189410493f0493b0493704933048360681e14e7914e7104c7a0ac760cc6e04c6a0bc6604c6204b4d18b4503a7d03a751ba6a13a6603a4d13a4903a4504a4103976039751096e1696a1b966109620495e0495a04956049520494e0494d0494c0494a0a9490a9480494616945129440494204941049400d93a0d93604856048460682e12b6c04b6805b6404b600cb5c05b54169600686c14e790cc6e04c6a0bc6604c6204b4d18b4503a7513a6e1ba6203a4d13a4903a4504a411096eb71660495e0495c04956129540494e0494c04946129440d9361392e04856048460682e04c7a0cc7607c6e04c6a05c6604c6204b4d18b451ba7a13a7610a6e03a6d03a6510a6203a4d13a4903a4504a411697a1497603966039650495e0495a04956049520494e0494d0494c0494a0594905948049460e9450e9440494204941049400d93a0d9361092e1092d04856048460682e04c7a0cc7607c6e04c6a05c6604c6204b4d18b4513a7e1ba7203a6d10a6a10a6603a6503a4d13a4903a4504a411097a169760396e0396d0495e0495d0495c0495a049561095512954049520494e0494d0494c0494a07949079480494610945129440494204941049401093d0d93a0d936109350d9341392e1092d04856048460682e0c9680c9640492403a7cb22701397c0597805974129700687cb356f14d6bb156714d6304c6f04c6b04c6704c6304c5f04c5b04c5704c530db6f0db670db5f0db5704b4f04b4703a6f13a6b03a6713a6303a5f13a5b03a5713a5303a4f04a4e03a4704a4304a420da3b0da3a03a370da361296f1296b0a96a129670a966129631295f0795e1295b0595a1295705956129530795203947039460d93b0893a0d937089360492f0492e0492dcf56fce56bc8567c656304c6f04c6b04c6704c6304c5f04c5b04c5704c5304b6f04b6b04b6a04b67c436604b6304b5fc235e04b5b04b5a04b57c035604b5304b520da6f0da670da5f0da5704a4f04a4704a3f04a3d04a37b92351396fb816b13967b61631395fb515b13957b41530494f0494b04947049430493f0393d0493bb0139049370393504933049310d92b0d92704846048360681e10d7916d6506c690cc6806c6506c6406c5e05c5a06c5905c5805c5607c5206c510cc5004b6909b650da659724d06a451b969039650394d069490394579141068640685e0484e0483e068260681610e7d10e7516d7610d750ac7a06c7606c6e05c6a05c6607c6206c5e06c5d06c5c0bc5a06c590bc5806c5606c5506c5407c5206c5107c5009b5d04b5909b5504b510da5d0da559624d06a4514979149710395d1495903955109510394d069490394514941068760686e0685e0685c0484e0483e068260681607b6a06b6606b5e06b5204b4e08a3d08a350393dac1390393576131068660685e0484e0483e068260681603b6e03b6a03b6603b620ab5a06b5606b4e05b4a05b4607b421893d069350386e068560684e0483e0482e068160593803a5c06a5803a5478250a915c0695806954761500494c099440682406814079640795ca61340481410d6910d610ac6a06c6606c5e05c5a05c5607c529524d06a45a714d0694906945a5141a413da3135068660685e0484e0483e068260681610e7e10e7d10d6910d6106c7e06c7d06c7c05c7a06c7905c7805c7606c7505c7416c7206c71ab4700ac6a06c6606c5e05c5a05c5607c5209b7d04b7909b7504b710da7d0da759424d06a451697e0397daa17c169790397516972a8171a21700394d0694903945751410687e0687c068660685e0484e0483e068260681606b5e05b5a05b5607b5208a3d08a350393d1493903935149310685e0484e0483e068260681606c5e05c5a05c5607c529324d06a450e94d0694906945149410685e0484e0483e0682606816 16 65535 6 63 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa40fd007e409d2bfe900f38236a659540bdd9d9ea2927b3032891e3eeb5ba7ad1185dd5ad6316b00b5805a80aae4d285e8d8d3f0f9d448b56a46a8139f8784802740002 0x681405814de26803a64dd1680e9640cd6f07d6b0cd6707d63dc46f0cc6b0cc6719c6307c5f0ec5b0ec5707c530db6f0cb6707b5f0db570db4f0db4703a6f0ca6b0ca6a03a670ca660ea6303a5f07a5e03a5707a5307a5203a4f0ea4e0ea4b03a470ea4319a420da3b0da3a03a370da360e96f0c96b0a96a0c9670a9660e96303957039560e94f0494e0e94b0994a0e947099460e943049420d93b0893a0d937089360692f0692e0692d068360492403a7cda2701397c099780a974099700687c0681c06d7ad957606c5d04c5909c5504c5106b5d0fb5503a5d0ea5903a5506a5104a4e03a4d03a4504a420da3a0da360c97a0c9760796e0596a05966079620695e0695d0695c0695a099590995806956129551395406952069510695003946039450d93a0d9360492e0492d0687e068660685606846068360682e0681e0681c0cd6f07d6b0cd6707d6306c6f06c6b06c6a06c67ed46606c63e836f0cb6b0cb6719b6307b5f19b5be635707b5306b4f06b4d06b4b04b4906b47e534506b4304b410da6f0ca6707a5f0da5706a4f06a4d06a47e42450da3f0da370e96f0c96b0c967df1630795f0e95b0e957079530694f0394d0694bdb149069470394506943069410e93fd813b0e937199330d92b0d9270686e068560684606836068260681e05d6d05d6705d6505c6705c6605c650ab6b0ab670bb5f05b5b05b570bb530ab4f09b4d0ab4b04b490ab4709b450ab4304b410aa670ba5f05a570aa4f08a4d0aa4708a450da3f0da370a96b0a9690a9670b9610b95f0595b059570b9530a94f0394d0a94b0b9490a947039450a9430a9411493f1493b14937149330d92b0d92705c5f0bc5b05c570bc5308b5f08b5b08b5708b5304b4f05b4b05b4708b4309a5f04a5b09a5704a5304a4b05a4704a4306a3f04a3b05a370b95f1495b149570b9531094f0594b05947109430893f0893b08937089330492f0992b0992704923068560684e05d6f0bd6b05d670bd6309c6f09c6b09c6a09c670ac6609c6304c5f04c5e09b6f04b6b09b6704b6304b5b05b5a05b5705b5604b5305b4705b4605b450ba6f0da670da5f05a5709a4f08a4d09a4a09a4709a4608a45d524404a3f09a370b96f1496b149670b9631095f0595b05957109530994f0394d0994b14949099470394509943099410493f0993b09937049330d92b0d927068660685e05d6f0bd6b05d670bd6308c6f08c6b08c6a08c670ac6608c630bb6f0fb6b0fb670bb630fb5f05b5b05b570fb5308b4f08b4d08b4b04b4908b4709b4508b4304b4105a5605a460b96f1496b149670b9631095f0595b05957109530894f0394d0894b11949089470394508943089410f93f0f93b0f9370f933068660685e05d6f0bd6b05d670bd630bc6f19c6b1bc670bc630ec5f05c5b05c570ec530bb6f0db670db5f05b570db4f0db4703a6f0ba6e14a6b03a670ba630ba6203a5f05a5b05a5a03a5705a5603a4f14a4b03a4714a430da3b03a370b96f1096b0a96a109670a9660b9630395f0395e1094f0494e1094b0994a109470994610943049420d93b0893a0d937089360592f0592e0592d068660685e14e7a06e7609c6d04c6906c6504c610fb6d06b6503a6d06a6903a6514a6104a4e03a4d03a4504a420da3a0da360c97a0c9760696e1296d1096c0596a06969059680596606965059640696209961099600795e0595a059560795203946039450d93a0d9360492e0492d068760686e0685e05d6f06d6bd656a05d6706d6606d6305c6f0bc6b05c670bc630bb6f19b6b1bb670bb6306b5fd435d05b5b04b5905b5706b5506b5304b5110b4f05b4b05b4710b430ba6f0da6706a5fd325d05a5706a550da4f05a470da3f0da370b96f1b96b149670b9630695f0395d0595b06959059570395506953d21511094f0594b05947109431493fd113b14937199330d92b0d927068660685e0684e10d7916d6504c6904c6504b6904b6804b650cb6407b5e04b5a05b5604b520da6504a3dbf2351b969039650393db3139039350493104846048360681e10e7d10e7516d7610d7504c5d04c5904c5504c5104b7a0ab7607b6e04b6a05b6604b6207b5e04b5d07b5c04b5a04b5904b580bb5604b550bb5404b5204b5104b500da5d0da5504a3dbe23514979149710395d1495903955109510393d14939039350493104846048360681e03a4cb224803a4404a400495c099540494c1294812944049400682c0681c0684c10d6910d6104b6a0ab6607b5e04b5a05b5604b5204a3dbd2350494dcc1450493dcb139ca1350493104846048360681e10e7e10e7d10d6910d6104c7d04c7904c7504c7116b7e04b7d12b7c04b7a04b7904b7805b7604b7505b7404b7204b7104b7004b6a0ab6607b5e04b5a05b5604b520da7d0da7504a3dbc2351697e0397d1397c169790397516972cd171c91700393db113903935049310687e0687c04846048360681e07b5e04b5a05b5604b5204a3dbb2350493d149390e9350493104846048360681e10e7510d6e04c5904c5804c5512c5407b6e04b6a05b6604b6204b5904b5804b5512b540da550da5404a3dba2351497914959c715803955139540393d1493903935049310685404846048360681e0aa6a0aa660ca5e0ca5204a4a04a460496a049660795e0595a05956079520494e049420893a089360a92e0a92d04d6f04d6e04d6d0ac6f05c6d0ac6b07c690ac6705c650ac6307c610ac5b0ac5704b5b04b5904b5104b4f04b4b04b4704b430aa6f08a6d0aa6708a650da5d0aa570aa550ca4f0ca4704a3f04a370a96f0396d0a96b0a9690a967039650a963c51610a95b0a9570c94f0c94b0c9470c9430493f0493b04937049330d92b0d927048360681e07c5f07c5b07c5707c5308b5f08b5b08b5708b5304b4f04b4704b4304a5f04a5b04a5704a5304a4b04a4704a4304a3f04a3b04a3704a330c95f0c95b0c9570c9530794f0794b07947079430893f0893b08937089330492f0492b0492704923048260681e07d6f07d6b07d6707d6307c6f07c6b07c6a07c670ac6607c6304c5f04c5e04c5d04b6f04b6b04b6704b6304b5b04b5904b5704b5304b5104b4704b450ca6f0ca6707a5f07a5d07a570da5507a4f07a4d07a4a07a4707a4608a45c324404a3f04a370c96f0c96b0c9670c9630795f0795b07957079530794f0394d0794b0e949079470394507943079410493f0493b04937049330d92b0d927048360681e0ba6e0ba6205a5a05a560a96a0a9660395e0495a04956039520494e0494a04946049420893a089360592e0592d05d6f05d6b0ad6a05d6705d6605d6305c6f05c6b05c6705c6304c5f04c5e04c5d04b6f04b6b04b6704b6304b5f04b5d04b4f04b4b04b4904b4304b410ba6f0ba6705a5f08a5d05a5705a5505a4f0da4d05a4705a4504a3f04a370b96f0b96b0b9670b9630595f0395d0595b05959059570395505953c11510594f0594b05947059430493f0493b04937049330d92b0d9270cc6808c64 17 131071 7 127 11 2047 20 1048575
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc304c108c004be08aff9aec4a1769b5899c68cb58b0689477cf277566a355bf9569548f748c0454e454043873cdb37d42d6a1ebb11750fc60fc00c0f07d1001f 0x6536016990192780792c0573c00e9b00d4c00ca5003cb6016560192a00686c0cd2e026950332780492c06dae00e9700d4a019a40024ae026520332800685c056b582b59c158d60ac670662f86716dfe8ae0cc53055b3832d7c1b6ae0db4f06da382a9ac154d403a670553300e97c194bc14a5b01d2b83294c194a403a4f0cd273cc92c0748e19a430cd210368ec1b47403a3706d1b03257c0f2bcfe15b02cad3f455c0b2ac0c95303ca906653c0929cfc14b04ca53ec51c1328c19943024a10364ec112740d9370449b01a4bc0d25c0692d0341b0265b00b2d00e96402cb001b5f80bafa05d7c036bc8175d40dae407d71076b83e51f4098f206c750263885edf40d6ea03a7d0353c80e9d4294e20aa6a0553302e978074ba03a5505d2901a5f8172fa0e97c034bd0165e40b2f006976034ba81a5d00d2e40597102cb802a5a8152cc0395601caa8125381729412946024a102e4e81b26c0c92e05c968161580d08c06836034170160780d03806c5e02e2d0171580d8a409b4d025a4826d140968208a4d0452282a5a8072cc0395e01cac82e548072a20394d01ca480e51407282058560341b01a0980703c0ad7801eb60675a007ac809d600342e00f5f807afa03d7c036bd00f5e40daf003d7601eba80f5d00dae403d717bab802b5a807ad20ad6801eb300f5840b8fa06c7902e3a81f1c4078bc0bc5d7b1be812de40d6ea04b71095ae80ed64076aa04b510bd3e81a9d41b4ba03a5501cbe80e5e4072ea03971054b500e598072bc0395d01ca700e524172840394101c2f01a1700b08c068360341300e0780b2d809968064b2016580192b8059540251e012570132a80692c024940124900d240f457d036bc81b5d41dae209c7d0263c81b1d4098e20fb7d035ba80e9f40d4f203a75799388129380749a03a45025210368e81b46c0697e094be84e5f00d2f406979034bc01a5d80d2ea06974034b90265c4132e00a96a054b3032578172b40b956064a900e5180728a0d93a06c9b0124b80925a068560342301a0d80d05c0681e0340e01ed780b6b405b5603da9012d381369406b46025a10228f41146a0394e024a100e4f4072720393501c988364a80724c068560342301a0980703c14d7d036bc81b5d41dae203c7e01e3e80f1f00d8f403c790363c00f1d8078ea03c740363900f1c5e28e00ac6a01e3300f178178b403c5606629026df4096f206b75025b880ed382569a0fa7d0353a80e9381b49a0da4c01d2280e908072fa0397901cba80e5c40729c0394d01c9f00e4e4092640393106c9500e4980d0ac0384e0342601a0d80d04c0381e03637c311b40d8d606c690363381b1940d8c70a4610562d82b15c0d6df0936d035b5812da40d6ce06b65035b1812d84156b60ab57065a7866d2e0868e0cb4303537c0c9b40d4ce06a650552b83293c1b48e0da3f06d1b81a5bc072da0696b034b481a59c072ca069637d0b082a56c152ae0c94f7c0a5bd451c192861993f7909dbc04dc332660d92b06c9381a1180d06c068260340f01f5a40fac20aa6a0553301e9780f4a4da24a0752301a5a80d2cc0795e03ca90125381329409946024a10224e81126c0a92e0549681a0d80dade06d6e036b681f16c0f8b207c51055b7826db4156d604b69055b3826d94156c604b61055ad82ad5c0f69e0bb4b05da381ed0c154de08a6d05533822994154ae07a4f05d238368fc1b46e0a96f01cb682a5ac152d20a96701cb282a58ddc2c20a95b054ab81e53c172960b94703ca183a4fdb22760e9370cc998364ac1b24e0686e0343601a1180d06c068260340f01adb4096d209b65025b08229b4114ca0396d6e8b480e595d82c2068460341b01a0980d03cde25801d2a01a571ba2b0ea154034a801a0500fad205d650363481b1a00d8caeb464025bc832d940d69a04b4904da2812d04194ea0da650352683e915d22d20396501ca6b705240728a069410342b01a1180d06c068260340f02f1a8178cc05c5e02e2902ada8156cc04b4e0451e8228d40727a0e93901c9a83a4c40d0dc05856034230160d809068068260340f02f9e80bcec04d6e026b681b1e8178ec05c6e03636b9d1b0176f40bb7602db701edb40b6bc04b5902da9012d440d69a04b49025a08369b40b4ca07a5d02d2a81a9341f48a0396d02cb480e5941d2c20394d074a480e5140d2820687e02c330161900b0ac058460341b01a0980d03c09d6f04eb582b5a813ace09d6604eb18331bc0f8d60cc6703e3181317c098ba09b6f025b5832da8136ce09b66025b181ad7c0d6bc06b5d03da781ed380969604b4303da10369bc194ce09a5f0452e82695c114aa07a4f06d238128fc1346e0e96f064b583259dc62c60995f01cae82656c132b20995701caa82654c332a20794f074a583a51c0f2860493f04c9d8264dc092660d92b06c9381a09811ade08d6b056b502359c11acc08d630663781f1ac198ce07c6307db7832dac196ce0fb63045af826d74116b604b59045ab822d54116a604b5103da783ed2c1f68e07b430453301a9780f49c08a3e074b78325ac192ce17963044af80e574112b608959044ab80e554112a61995103ca783a52c1d28e079430749f83e4ec1d26e0f9330449281a0d80d03c1996c04cb201e571c42a80494c04ca20175a40b8bc06c5d035a6b88d140d49a11a4502caf0165481d2920694102c2301a0d80d04c0681e03e34826d74096b209b55025a8822974114aa0395d054ac80e5540d2a20794e03ca101a1180d06c068260340f01f9e40d8ba04c5971a2a8131440d6ba17b5501d3a81e9b80f4c403a5d0752c80e9540d4a20796e03cb6016599c22c80695e034ae01a559c02a80494e094a30364d81925c068660342b01a1180d06c0682e 16 65535 6 63 11 2047 21 2097151
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6ebe36031b018b05b8d9d48fe7e4d390c9254c68560858f1266e54b6815b106ca9c5d10ab469227080a1306011ccc8e003a991d400dc1c3a6805af02410120008020008 0xbade08d6b02eb382358c0b8de0bc6b02e3382f18c176de0fb6b07db382ed8c116be05b5b02dab822d4c1d69e0eb4d02da5816d1c1f68a0eb4301d3780e9ac194d403a6701d3300e98c074be03a5e01d2d80e964074ae03a530452900e9463e4a003a4f01d2700e92c0749203a4701d2181e9080748203a3f01d1f00e8ec0746e03a330251900e5bc072d60396701cb180e57c072bc0395b01cac80e55c072a60895201ca880e53c072960394701ca180e4fc072760f93a01c9b80e4d8072660b86f06c3382217c0b0ae0d84f02c238360fc1b06e0382f0341680e09c0704a0381f01c0b80edf2386e01397c04cb80361f23aade0ed6b8dab383b58c138de04c6b04e3381318c138be04c5b04e2b81314c076de03b6b01db380ed8c076be03b5b01dab80ed4c0769e03b4e01da380ed0c096840fa5601d1f04e5bc132d61396704cb183a57c132b61395704ca980e51c0728c0394501c9f80e4f82727a0d86f06c3383617c1b0ae0484f04c2380e0fc0706e0981f06c0bcc15bc1dad72d567076b1cad1bc1f8d72946707e3183b17c1f8b7274570762980edbc076d72636a01db380ed98076c603b5f01daf00ed6e4a6b403b5701dab00ed4e486a403b4f01da700ed2e4069403b4701da300ed0c096851e25601d1f00e5bc072d60396701cb180e57c072b60395701ca980e53c072971a14a01ca380e518072860392906c3783619c1b0be0d85706c2783611c0707e0683d01c1b80e0d40703e0381703daf81ed6c0f6ae07b5303da781ed340f69604b4903da3826d140f68604b4103d2f81e95c0f49e07a4d03d238229141b47e0da3703caf81e56c0f2ae0795303ca780e5340f2960b94903ca380e5140f286079410749f83a4ec1d26e0e93306c9583649c0b4b405a5601caf0125381329409946024a10224e81126c0592e02c968161780b6de09b6d02db5812da40b6ce05b6502db1812d840b69e05b4b02da3816d0c0b4de08a6d02d338169940b49e05a4706d1f8368dc0b2de0396d02cb58165a40b2ce0396502cb1c5c5840b29e0594b02ca381650c2927f1113b0a49b8664cc1b2560d92702c3701a1b00b09c08b5f045ad822d5c116a609a3f0251d8268dc094660895f044ad82255c112a61b93f05c9d82e4dc372660492f04c9582649c092460683e04e378171b4138d607c6904e33817194138c607c6104da7812d2c1769409b4704da3012d0c134de09a6e04536c549b0134ce08a6504d3103693c1748e04a3f04d1b8265bc072da0996b04cb482659c072ca099630ccb086e53c172960b9470dca18124fc1327609937024998364ac1b24e0684e046378171b4118d607c6904633817194118c607c61045b7826db4116d604b69045b3822d94116c604b6107da782ed2c1768e0fb43045230225bc072da0896b044b482259c072ca089630bcb085e53c172960b9470bca183e4fc1f2760f93707c9981a138298be0bc5b05e2b85314c1b6be0bb5706da7836d1c074be0ba5b05d2d00e95c174ac14a5301d27c4092c0748e19a4306d1d80e8dc292be0795e05cad816568172ae059560a4a981e5482d29e0494e0b4a58265282d28e099460b4a18125081b2760893a06c9b8224d80d0bc1397c02cbc0165d0132e00687c024ae026550092500ed6988ab28131a4138ca0fb658813480e9940949c03a4d01d228129081b4740da3604cb48265a0252ca13964064af02e568172ac0c95201ca300e5141b2740d936024970124b40d0bc0ed690a6b280f1a42d8d003c6501e3200f178178b403c5606629012da4136ca03b4e095a683e9940749c0da4d06d2600e914074840396901cb280e5380729a0393e01c9c8124c8072620d92a01c9301a1780709c0684c8c22cc59154096b3143550dda782ed2c1768e19b438992a83693c1748e0da3f06d1bc48564072aa1b94f05ca582e51c372861993f8789dc384dc332660d92b06c9381a1380b8d60ac6a02e338171980b8ae05c5602e2a82adac156ce05b5f02dae816d6c096b205b5704daa816d4c096a205b4f02da5816d240b68e05b43065a082a99c0b4be05a5d02d2b8229540b49e0ca4d02d238169141b47e0da37054b582a59c0b2be0395d02cad8325640b2ae0395502ca98165440b29e0594b02ca481651c0b2860c9410a49fbd04ec2926e1993306c9583649c0f8b607c57045ad822d5c0d69e06b47035a182a96c154ae07a4f03d2581e91c0f48608a3f0451d8228dc114660a95b054ab81e53c0f2960794703ca18224fc11276089370449983a4bc1d2560e9270749181a0980d03c07d6b03eb501f59c15acc06c5f0362f01b174156d60ab6703daf81ed6c336b207b5703da981ed440f69e07b4d03da5812d240f68e09b4503da1812d04154ce07a5f03d2e81e95c1b4aa07a4f03d2681e9280f48e07a4604522c2c9101b47e0da37054b582a59c0f2be0795b074ac81e55c0f2a60795103ca780e5340f2960e94903ca380e5140f286079410749f83a4ec1d26e0e93306c9583649c0d0ac068460341b01a0980d03c0ac6b0563382717c0b8ba09c5b03e2c82715c0b8aa09c5303e28812dac156d409b6704db301ad5c0d6ac06b5504da7812d2c1368e04b430553382697c114ba09a570452a83293c1b48e04a3f04d1b82a5ac152ce0995f01cae82656c332b20995701caa82654c132a20c94f7c8a5bd851c192860493f04c9d8264dc092660d92b06c9381a0980d8bc04c5a0262b01b148156d40ab66025ac812d440f69a04b49035a2812d04194ba0ba55045268229140729b0814901ca2c005040b0ac068460341b01a0980d03c03a7c811384185f00d2f006974800b801a0500dafc05d7d02ebe01b5e80daf206d78036bb0175d40bae806d7205eb8c1d5c015ad40ad6602e3e81b1e40b8ea07c710262f013174136fa04b79035ba812dc4156d40ab6605daf032d741769c04b4905da1012d041f4fa06a7506d2e82e9541949a0ba4501cbe81a5e4072eaff17101cae82e564072ab0515102c2b01a1500b08c068360341301a078158d60ac670462f817174118b607c590462b817154118a607c51055b582ad9c116be08b5d045ad812d64116ae09b55045a9812d441969e0fb4b07da3832d0c114cc06a560451f02a5ac152ce0895f01cae82256c332b20895701caa82254c112a20c94f0bca585e51c192860f93f07c9d83e4dc1f266068360340f0164900d0280794401d36408982022d80596802cb24005800929809944 17 131071 7 127 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc744c701c547c540c348b539b443b305b2c1b04ab001adc99ebd8eff885a84507f5472f26f4e68da64d0583352d546f039f42bf81d3b1c041c0019c90afc002b 0x795c044ac02e5500f2a00592401d3e4f49c0312f80597802cba0225c01b0f804c5804e2a022d52764b003a54044ac0625501b0a93f56f9f2b5cf159e74ac609c6f0263582719c098c609c5f0262d82715c098a604b4e01d378629ac074ce18a6301d2f86296c074ae18a5301d2780e91c094860896f044b58225a8112ce0a966044b182257c0f2bc0895b02cad02255c0b2ac0895303ca902251c1328c089450449a8224bc3125c0892d06c3783619c1b0be0d8570242782611c1b05e038270440f81a0741102e06815066340271900749807c5c05e2c0271500f8a003a4c01d260271f00b8f005c7407e38026df0096e003a4c01cbe4d85c01b0f803a4c07e2c027150096b009b540452a00e932682b00395406c2a4e15be6ead73556799ab18271bc138d60ac6a04e33827198138c609c5f03e2f02716c0b8b409c5702e2b02714c0f8a409b6f025b5826d9c096c609b5f025ad826d5c096a608b4f045a7022d341349c03a4c0251f00e5bc312d6039670c4b180e57c312b6039570c4a980e53c0729a0393f04c9d8264e4092660f93106c3783619c1b0be0d85704c2781a1341308e068450241f8360f41306e0983506c0f80e05ed6adf6a56bb32b3d8d58ec48de0fc6bb0a3383f18ebc8be0fc5baea2b83f14eac69c03a6faa13580e99ea64c603a5fa912d80e95ea04a603a4f0c525d2c9280748f4724607d2180e8d4312de0896ba30b506259e8a2cc089630c4afd10578112b74215a0c4abd04558112a74015207ca7812538112973914a07ca3cc8518112860494201c9a8361bc1b0ce0d85f06c2b83613c1b08e0d82f01c1382207c0d03a0d8170340a83b5e41daca04c690ae3280eda4196d003b6501db200ed780b6b403b5603da900ed3a4669403b46025a10169580747c0396901cb2c745280728c039290343281a0f40706a0ed69076b0816d580f4d403a6601d2f00e9480949c09a4a04d2301290a382940394601c9481a0b40d04a0ed69076b082ada8076cc03b5e02dad00ed580f6a403b4e911a500ed180968405a5601d1f0265281328c0393e08c9e81a0f40706a0ee7e0773e83b5a41dac215c7d0263c8471d4098e203b7e01dbe80edf00b6f403b7902dbc00edd8076ea03b7408db900edc65e6e00ab6a01db300ed780b6b403b5603da900ed3a4269403b46025a10169580747c0397e01cbe80e5f0072f20397508cb900e5c65c2e11b14a01ca300e4a4230fc0687d06c3e01a1d4230e40683d01c1a82ed580f4bc05a5a02d2b01e9480749c09a4a01d2300e908132940394601c9c81a0b40d04a0ed6908eb28131e41f8ca03b69961b400ed94076c803b5e05dad00ed58196a403b4e04da500ed18096840ba5601d1f00e5a4072ca0994a01ca300e4a40d0ca0683d01c1a83ed58094d403a6603d2f0169680b4ac07a5201d2700e9081f4720994a01ca300e4e4072520682d034128139f809cfa11d7d076bc8475d41dae204c690263083f1682b8ac03b7e01dbe80edf0136f403b7904dbc00edd8076ea03b740adb900edc6546e00ab6a01db300ed78176b403b56065a900ed381369403b4904da400ed180968403b41025a003e9f8114f80fa5601d1f00e5f4072f20397501cb88265280728c039290343e81a1d40d07a0383507e350571981d8bc0ec5202dab02a9a8154cc03a5e0252d00e958074a403a4e03d2500e918074840994a01ca300e4e4072520682d0341285f9e823cec04d6e026b683f1e82b8ec0ec6e0763683b178098b20ec5202628832de8076ec03b6e01db680edb00b6d403b6902db400ed98076ca03b6408db100ed86506c003b5e02dad00ed580f6a403b4e04da500ed180968405a5607d2a00e8f8072da0396901cb280e584132940394601c9481a1b40d0ca0683d01c1a82b5ac15ad20ad67066b082b1ac158ce0cc5f0662d83315c198a60cb5601d3380e998074ca0aa5f03d2f02a96c0b4b40aa5702d2b02a94c0f4a40aa4f0252702a92c134940aa4704d2302a90c094840396d01cb380e594072be0395b01cab80e54c0729e0394b01ca380e50c150ce0c85f0642b83613c1b08e0a82f0341682a09c0d04a0381f01c0b8175bc0bad605d6702eb182f1bc178d60bc6705e3181717c0b8b605c5702e298169bc0b4d605a6a02d3382a9980b4c603a5701d2b00e9540b49e04a4e02d258169280b48e09a4602d21812908072de0396b01cb380e58c072be0395d01cab80e554072a60394f01ca580e51c072860392b01c9482e1bc170ce0585f02c2b83613c1b08e0582f02c1681609c0d04a0381f01c0b81f5bc0fad607d6703eb18331bc198d60cc670663181f17c0f8b607c5703e2981ed580f4de07a6b03d3501e99c154cc07a6301d2f80e978074ba07a4f0252701e92c0f49407a4704d2301e90c0948407a358f91a00e5bc072d60396701cb180e57c072ba0395b01cab80e5540729e0394b01ca380e50c07256039290643783219c0f0be0785706c2783611c0f05e0682d03c1381a0940703e0381702634027190134d00ca6404e3e0131c01f4f805a7802d3a0269c0072f92217006c3e48d5bc1dad721567076b18271bc098d60fc6a04e33827198098c609c5f04e2f01316c138ae04c53076290269bc134d609a6a04d3382a998134c609a5f03d2f02696c0b4b409a5702d2b02694c0f4a403a4701d2300e914072de0396b01cb380e58c072be0395b01cab80e54c0729e0394d01ca380e514072860392b01c948361bc1b0ce0d85f06c2b81213c1308e0982f0341682609c0d04a0381f01c0b81717c0f8b605c5703e2982ed7c196b60cb5705da981ed3c0b69605b4703da182297c114b608a570452980e93c1147e08a3b0451b8228cc072be0395b01cab80e54c0729e0394b01ca380e4fc072760393701c9980e4ac170be0c85703c2781611c1b07e0d8370441782209c0703e03817 16 65535 6 63 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5d7dccc6e5037103b840db61ada03680a9f69cf806554f1b9e8315c0e15db58ed8076c03ac15ce10ccb5664033201940aaf364ad99f4c4c27059101e1d076f402720002 0x1daf55f576026b70135b41d8d404c69076330131841d8ac0fc55075ab022d500969c03a5d0752c80e9541d4a209a4a04d2300e8d4192f40c97603cb70165a80b2cc0796203caf03a5740f2b80e95a044ac8225601d2ac0f9550c4aa01e548112a207950024a70265281328c0494201c9a81a1740d0aa0681d0340a85f9e823cec04d6e026b683f1e82b8ec0ec6e0763683b178098b20ec520262883edb8116d804b4e01d368469a4074ca18a6104d250269180746a0c97a064bb0465b81f2da1896c02cb50225a40b2d00596607cb28165901f2c408961044b001e5780b2b40595603ca90125381329409946024a100e4d40d0da068650340e81a054072680895805caa00e4d00746803a7cad1380625f0112e00393406c3e00e8d0098b015c54025ac056d52b04b003a54044ac062550072680d854ae2b7d6d5aeb2acf57563026378131ac098ce04c630262f81316c098ae04c53025b7812dac096ce04b63025af812d6c096ae04b5301d3784e9ac074ce13a6301d2f84e96c074ae13a5301d2781292c0949403a470252301290c0747e03a3d0251d8128e80746e04a3601d1a8128cc112de0896b044b382258c112be0895b044ad02255c312ac08953024a7812534092960494a024a38125181128a0494301c9f80e4f4092760493a0249b8124d80726a03934024998361bc1b0ce0d85f06c2b81213c0908e0483f0241b8360bc0704e0881f0340e82205c0d02a0aa740773c83b9c4278bc03b7d01dba85eda8076cc18b5a01dab00ed14314fa0aa760c53a82a9d0194dc0ba6a05d33032988094bc18a5a0c52b0129480748a0397601cba83a5b8232d411966074b10125782b2b415956024a9554514112880682d0341281a0740d02a0ee7909e2f00edd4076dc17b620c5ad00ed580768a18a750c53a0329b8174d40ba6606531012978314b418a560252900e9141d2dc11966024af056558112880393e044970224b00d05a068250340a84f1782f6f403b7601db700edb4076ca0eb620c5ad00ed580768a0ca7a0653b01e9b81d4da0ea6c02d330469940b4c807a620252f062968314ac04a5201d228465e81d2ec0396601cb2812578232b40e956024a903a514112880393e0749e8224b80f25a0792c0341681a0940d03a0681508d3805e5f00b2f00a974044b804f178076fc17b7201db683ada8076cc03b6501db2062d68076ac03b450653d0329d80f4dc0ea6d03d360169a80b4cc18a650c532012978314b418a560252900e9141d2f55117601cb700e5b4092bc0e95a0acab0125481d28a0894401c9f03a4f41125c0592d02c9601a0b40d04a0681d0340a8629f0114e01397c04cb80361f0098b009c54045aa022960314a80995809caa0361529eadf4e56ba6ab3d3158c138de04c6b04e3381318c138be04c5b04e2b81314c0969c0fa6f0453583e99c114c60fa5f0452d83e95c114a604a4f0252703e9341348e0fa45025218129080746a1396f04cb584e59c132c61395f04cad84e55c132a60394701ca300e5141f26a0492f024968361bc1b0ce0d85f06c2b81213c1308e0882f06c1382607c1b02e03c7ca4a380625f0112e00d87ca52b783b5ae90ace0ed6301e3780f1ac078ce03c6301e2f80f16c078ae03c5304db7812dac136ce04b6304daf812d6c136ae04b5301da780ed381f69a03a4e0251f03e5bc112d60f967044b183a57c112b60f957044a980e53c0729c0f94d0249f8124f811276049330249900e4941b0de0d86706c2f83615c0709e0384e01c2380e1080907e098370440f83605c15ad60ad670563582b19c198be0cc5b0662b83314c074ce03a5f0652d80e95c194a603a4f07d2580e91c1f48608967054b3022594112be0795e044ad816568112ae05956044a981e5481129e0494e044a58225281128e09946044a18125081126a0892f0bc970224b4150ce0c85f0642b83613c1b08e0d82f01c1382207c0d03a088170340a8235bc11adc08d6d056378171b4158d607c6905633817194158c607c610562d82b15c156de09b6d055b5812da4156ce09b65055b1812d84156b60ab57065a7832d2c1968e0cb43054ad82a564312a20394f064a580e51c192860393f0c49d80e4dc1f2660a86f0343682a19c0d0ca0a8570642783211c1b07e0d83706c0f80e05c0fade07d6b03eb381f58c0f8de07c6b03e3501f19c158cc07c6303e2f81f1780f8ba0cb6f065b5832d9c196c607b5f03dad81ed5c0f6a607b4f03da681ed2c0969207b4704da281ed0c096820396f064b580e59c192c60795b074ac80e55c0f2a60795101ca380e5140727e0e93b01c9b83a4cc190de0c86703c2f81e15c0f09e0684d03c2381a1141b07e0d83706c0f80e05c1169c03a6e05d3100e9580746a0a96a054b300e5780929c0994a04ca30125080726a039340340e81a0540bade05d6b02eb381758c178de0bc6b05e3382f18c0b8be05c5b02e2b81714c1169c03a6f05d3580e99c174c603a5f01d2b81694c0749e0fa4b01d2383e90c0746a0596f02cb58165a80b2ce0a96602cb181655c0b2ac0595502ca78125380b2960594a02ca38265180b2860494202c9a8164be8625c0592d05c3782e19c0b0be0585706c2783611c1b05e0382702c0f8160740b02e0681502eb78175ac15ad405d6702eb301758c0b8de05c6b02e3381718c0b8be05c5e02e2e82edbc176d60bb6705db1816d7c136ba05b5b025ac816d5c0b6aa05b53025a8816d3c0b69605b4702da18628f8072de0b96b01cb382e58c072be0395d01ca781652c0b292059430c4a080e4fc312760393707c9980e494170de0b86702c2f8161780d0ba0685c02c2b8161540b0a40584f02c238360fc1b06e0d81f01c0b81f5bc0fad607d6703eb18331bc198d60cc670663181f17c0f8b607c5703e2980e9bc194d603a670653180e97c0f4b603a5701d2783a92c0748e0ea4303cb781e5ac0f2d407967054b301e58c0f2be0795e03cae81e53c0929c0794b03ca501e51c1328c07943024a101e4d63e2680792f0749701e4b4190de0c86703c2f81e15c1b09e0d84706c1780e09c0f03e0681d03c0b81a054112d00c964 17 131071 7 127 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8109c0605ed2cf6807a81bce0dd622eb0075803a60dba32dc816e4037005b800cd9d5ad82412d1f02829a36169aa0cd500609423d91003c711e28210d4d80cbc06000006 0x3b5941d8bc04b49025a4012d17026880da4506d2203a5a41d2938014801ca280e5100d0b20685103424dfc1200d08a0684401eb403b5a41dac203a6d01d32ddc968074ac0396601cb283a57aea2b57d156074a90125380929404946024a10364e81b26c0681d0340c81a0540d023721500342e5ec1401347c09a320340883b5a4074ca03a5eb99290129280748c0e95ebd0ab0125380929804946bc8a20364d80725c068210340c81a056e4259760180340a5dc9a8074cc03a5e01d2e80e9541d4a404a4a01d235d45a81d2cc0395601caa8125380929404946024a10364e81b26c0392e0749681a0840d03a068190340a81a046e42497216001d375cc988074ba0ea5a01d2b00e9541d2d57116601caf00e5740929c0494d024a60125280928c0e945b80a20125081d27a0d93a06c9b03a4d41b2680392e0749681a0740d0320681503408e3d17f188b782457bf229812d7c096b604b57025a9812d3c0969604b47025a183697c1b4ae0da4f06d238128fc0946e0395fbe0ad80e55ef02a60394fba0a580e51ede2860393f0249d80e4dc092660d92b01c9381a17c0d0b6068570342981a13c0d096068470342180e0fc0906e048330341581a09c0d03e0381703409f555bfa4ad7ba567da2b18131bc098d604c670263181317c098b604c570262983edbc1f6ce0fb5f07dab812d3c0968e03a6fd813580e99f584c603a5fd492d80e95f464a603a4f01d2681292c0949403a470252300e9141f47603a37024b78125ac092d404967d00b301258c092bf9f15e024ad812568092af9c156024a98125480729e0394e01ca68124ec0927404937ca89b0124bf2225c0492d0cc3786619c330be198570242781211c1f06e1982f01c1381207c0903a0481a0240b8120580d02b6e014044a203b5e423aca04c690ae32d70d3ad84d203a65a79255289180746a08969044b4062594192c80795e02cad0165580f2a40494e9f8a54e051809284039350343281a0740d02a0ee7d0773a8475d81daea0ec5d0262c857154098a35b34e0753c83a9c4074ba0ea5901d2a83a9469c4940ea4601d1a82a5e8152ec0796e02cb50165980f2c40795e074ae81e570172b408959044ac02e5582f2aa0b95403ca90225440f2a00494e9f0a54dc51809284039350342e81a1540d03a0681501da20225100b2580ed69076b0d68d38154d40aa6603d2f0169680b4ac07a52025274f492a6c48c04a4201d1a8265281328d6813502c9681a0b40d04a0ee7e0773e83b5a41dac215c7d0263c8471d4098e35934e08d3f00e9f4074f811a7901d3a8469cad24e367270a69255209180746a1197e0c4be8625f00b2f40897902cbc0165d8232ea0597408cb90225c4112e00a96a054b301e5780b2b40595603ca901253a7829535146024a100e4d4230fc0687d06c3e01a1d4230e40681d0340a856d381349409a4601d1a81e5780b2b40595603ca905653813294099460aca100e4d40d03a06815ac1a701e9780b4b405a5603d2901293a76495342460252100e8d413294099460749a81a0b40d04a0ee75076b70131641f8b015c55b2a2a022d52ae69c0ea790752cd90960074aa03a54a612503a9180746a0796e02cb50165980f2c408959044ac062554312a80494e9d0a54cc51809284039350342a8361500d03a06815076b4847594098f20fc65045b2012d38314d203a6504d250269180746a08969044b403e594312c80c95e05cad02e558192a40494e04ca502651809284039350343281a0740d02a04e7e0273e8475f41daf211d75076b88131a4098c20fc5a0ae2b03edf8116f804b4e01d3e8569e4074ea18a7104d250269180746a1597e07cbe8625f0132f408979044bc0265d81f2ea0997407cb90225c4112e00a96a054b3032578172b40b956064a90125381329409946024a100e4d40d0fa068750340e81a054074f9602700c4be0225e0152e808970 17 131071 7 127 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xab16a38f7ad2790376857680728872806e8850bc4f824f014b8726ca2680210b21001f04151413831184108210800e840e800e800d030d00001a000000000000 0x1d3702e9880b4b403a560252500e918152d40a96601caf012568072ac0395201ca70125280728c039420449d0224d80725c0592d0340e81a054074ba03a5505cb502e5980b2bc0e95d024a70125081d27a0e93a07c9b03a4d41f2680392e02c968175bc0bad60ad6a02eb38175980bac605c6f02e3582f1a80b8ce05c6602e3181317c098bc04c5d025b7812dac096ce04b63025af812d74076b603b59025ab812d54096a603b51025a7812d2c0969204b47025a1812d04174de0ba6702d2f8229740b4ae05a5502d2783e9340b48e05a450251f8128dc072de0b96b01cb382e58c072be0395d02cad816564072ae0395502ca9e785440729e0594b02ca480e51c0b2879d14101c9f8124ec0726e0493307c9580e49c170de0b86702c2f81a1740b0ae0585502c2781611c0907e0483707c1385207c0702e0cb68045b20229900f6b80bb58045aa01ed40114a808b7c02dbc016dd0316e008a7401cbe6645c01b0f804c580ae2a062d60116a808a54cb8ac00e5501b0a99b56fcd2b5e6159f2cac604c6f0263581319c098c604c5f0262d81315c098a608b6f045b582ada8116ce08b66045b1822d7c0f6bc08b5b02dad022d5c0b6ac08b5303da900ed3c0769c08a660452b0129380947c0396f0c4b580e59c312c60395f0c4ad80e55c312a60394f024a58125280728e049460449d8224e4112520d86f06c3383617c1b0ae0484f024238220fc0d07a088370341a83607c0702e09968064b2012490074f99327009cbe0165e00b2e8099700cc3e6515bc1dad792567076b18131bc098d604c670263181317c098b604c570262983edbc1f6ce0eb5f07dab812d3c0968e03a6f01d3580e99c074c603a5f01d2d80e95c074a603a4f01d2700e9340748e03a4501d21812908074760fa3a01d1b80e8d8132de0996b04cb502659c152cc0996304caf81e578132b60595a04cab816558132a60795201ca380e5180728a0993b0449d0264dc1126c0392f01c970124b4250de128670742f84a15c0909e0484707c1b80e0bc0704e0981f0340e82605c0d02a0ec69c6a2a812d64096aa0da55c80ac80e5540d0b2068550342481a104072d972160034366381801dada0ed65c6a3303b1940969a04b49025a2812d041b49a0da45074b483a5840729a0e94901ca283a5040d09a068490342281a106e4ad80686cc303003b5b0072d80686cc2830012530132880ec59076288124f71026b8616cc28b001a1b01dadc0ed6d0762c83b144096da04b69025b2812d841b4da0da65c58b700e5b4072d97516901cb2e2858b122c3871600343701a1b40d0d80686903432e101880d0c383060 16 65535 7 127 11 2047 21 2097151
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa78153c029a09478b941fc7a4e2a2715008a8042a55ef4cf48679423b629a46ed181664531045624caf04548622af50f0c858442c020424f31e59c0290793030528c0052 0x1cb601a1b0292d9bd16003436012180294f9bf270df0be0125e00b2e804970054b20325700b2a80687cde00a03b9f81dcfa0ed69076b08131f4098f204c750263883edf41f6ebd127e01d3e80e9f3544f203a75e813973c9c7984e003a4d025250129180748bca17e024bef105f0092f404979024bc0165d8092ea05974024b90125c4092e00496d024b502a598092ca0a96403caf012574192b80495a02cab0125540b2a80495201ca700e5340927598136c90970124b7800fc0687d0cc3e01a1d7760e40481d0240d0120580d02b8201401d268269281348c03a4503caf0125680b2ac0495204ca7012534092741593604c970124b40903a0481a0240b01a0570202804a4d025250129181d48a0795e024ad016558092a40394e01ca68124eb2e26c0e92e0249681207409034048160340ae000501daca07c5e0262d013158098a403b4a01da48229341148a0e969db8a50265240727a0493a0249b00e4d40d09a1484adb02301a1140d0880ee75076b7013164098b004c55dca2a03ed541f6a80ea790752cee0960074aa03a5401d268129280948c03a4503cb70125a80b2cc04962024ac812560092abb515401ca700e5340927596136074970124b40d0aa198540240e8120680902c06815bf00a00f9e0152e80c96c02cb2012582fa02804a5c054ba0264b00924003a4d01d228125a8152cc0994e024a680e4b80925a0481a0240b03b9e41dce203b7d01dbaeacda8076cc03b5d025ad00ed58076aa03a7601d3a83a9bb544d5b326607531012978094ba04a5c0252d01295b644abb12540252903e9281f48c0497d024bd02a5d8092ea0a974064b70125a8172cc0496201caf00e574092941894601c9f0124f41525c0492d04c9601249409244049210249001a0b40d04a0481d0240d0120580d02b7c0140342e69c980192e9af16c024b4016590092c00c95c02caa01a1b2f402809b4e04da100e9340748a0495a05cab0265380929a0493a0ac9b00e4b80925a0481d0240d0120580d02b790140773c80edd4076dda836201dae812d68076ac03b55075376b8998094bc04a5c0252b6b49501f48c03a3e024bae845d0192dc0496a05cb3012588072bc0395d024a50625180727c0493d024948124a00924ba21240341281207409034048160340ade0050152e8059640649a5dc050094b809a54d391e02a5d0192d80596402c960124a01324804920034125d4053566f403b7601db700edb4076ca0eb6201dae812d68076ac03b55d513d03a9d8074cc03a650252f012974094b804a5a0252b03a9541d4a804a5207d2503a9180747c0ea3d024bd0325d80f2dc0496d074b60125a80b2cc0496502cb2012588072bc0395d024a50625180727c0493d02c970124b40b2580492a024948124a01d24c049250749201248809242049200341681a0940903a0481a0240b01a056e8029a7234064ba01e5b0192680b924b980a02a5900f2b805924b900a69c9c34c2f804978054ba0125c0152c80795c05caa5c40500749a03a45024b50325980f2bc0495204ca70125340725c0492d0240e8120680902c06815b800a00edfb506e403b6d075b500ed98076ca03b5d025ad00ed58076aa0ea7ad293b00e9b8074da04a5e0252e812970094b404a560752ae90950094a40ea4d0752503e9181d48a0fa4401d1f03a8f4092f40c97603cb70125b40f2d80496a02cb30125973a2c80496201caf00e574092941894601c9f0124f40f25c0492d03c960124a80925204928074930124973c24804922024908124800d05a068250240e8120680902c06815b780a00e978194a404a4a01d2301e5780b2b40595603ca900e538112740893601c970264b40d03a0681503eb481f584154d403a5e065290129280748c0a96e064ab0125381f26c0392e026b78135b809ada0ac6f02e3682b1ac0f8d20ac6702e3282b18c0f8c20cc5d0562d82b15c158aa03b6b01db4812d9c096c603b61025ad812d64096ae04b51025a7812d2c0968e04b43055378229b4154ce08a6507d2e82a95c154aa0ca4f065238128fc0946e0a96b04cb480e59c152c7a2161054ad82a564072afa115101ca783252c0728e0c94301c9f8124ec0726e0493307c9580e49c150de0686d0543381a194150ae0c84f064238120fc0906e0f8270b40f80e05c0fade07d6b03eb501f59c19acc07d6303e3781f1ac0f8d407c670563301f18c098be04c5e0262e812dbc096d604b67025b1812d7c096b604b59025ab812d4c096a204b4f025a6812d2c0769204b47025a280ed0c076820ca6f0653381e97c0f4ba07a5707d2a81e93c0f49a07a47045228128fc0946e0396f064b580e59c192c60395f03cad83a564072ae0795303ca880e53c0729a0794b074a480e51c0728a0794303ca080e4fc09276039370249983a4ac0724e0c86f0643381e17c0f0ae0784f0342681e11c0d08a0483f0241b83e09c1d03e03817 17 131071 7 127 11 2047 21 2097151
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe719cf30ca89c884c782ba9aa2b07ad0780567a16682610b45b7400b398d338c33013300222220041b891a821a011a00198118820c980b8209050802028b0005 0xed6e03b5b40ec5903b14409b6d012da409b65012d8415a6d0229a415a650229840396e00e5b40396c00e5a40396578858803961784581df06e01a1b40d86c01a1941486278d17c0ec5b77915c0ec53026d7c04b5b026d5c04b53026d3c04b4b026d1c04b4305697c08a5b05695c08a5303a93c08a4b05691c08a430228ec09a370128cc0395f00e56c0395700e54c0394f00e52c0394700e50c0393f00e4ec0393700e4cc0392f00e49c0392303617c0d85703613c0d8470120fc098370220bc0d82700e07c0381703b1a40ec5501ad6406b5501296409a550365540385900e1540ed6c052db006b6000e1b00ec5903b1440ed6e03b5b40ec5903b14414b6e01adb412b6c01ada406b6501ad8806b6101ad8009a6d0129a409a650129840d96d0365940386e00e1b40386c00e1a40386576c18803861768181dc45f03b16dd945703b14c06b5f01ad6c06b5701ad4c06b4f01ad2c06b4701ad0c09a5f01296c09a5701294c09a4f01292c09a4701290c06a3f01a8dc04a3303657c0d95703653c0d94701a4fc069370124bc0992700e17c0385b00e15c0385300e13c0384b00e11c0384300e0fc0383700e0cc0382f00e0ac0382700e08c0381b00e05e0256f03b5adf556703b58c03c6f00f1adf446a00f19c03c6600f18c03c5f00f17803c5b7cd16803c5700f15803c537c914809b6f012dac09b67012d8c09b5f012d6c09b57012d4c03b4f00ed399134d7b49bdeb26703a97de825700e93c03a4e790935dd24c00e91c03a4500e90804a3f0268dc0396f00e5ac0396700e58c0395f00e56c0395700e54c0394f00e5380394d00e4fc0393e00e4ec0393900e4cc0493200e4c40392b51c4a80392700e4990e06f3c019c0e85f05215c0384f00e1380684d7601300384700e114038420120fc0983707209c0381f00e05c04a5c0269500c9740264b19001403b5e5d35650131a404c6503ed95d626900e99403a4d01292804a4600e914049750325d0049690125a0049650325900795e012568059560125480394e00e5340493a66c4d99412e0124b4068650120740481a0120580681563c0500396c01a1b003a7c69c9c1d417c0125e0059740125c00a96401e5700595401a1f18d01403b9f40ee7574d5d80ed7501317404c5901315404c5103ad740fb5503a9e40ea7100e9740ea5900e9540ea5100e93404a4a01291803a450125e80a97601e5b80496d01e5b00496a0165980496502e5900496201e5780495d01e5700495a0125640495802e5580495502e550049520125440495000e5380394d0124e99a13603a4b80492d01a174068550120740481a01205806815630051a767c7245f0049780165d00497002a5500c94c016511c307c0521c18b01403b9f003a7c72c5f0049780165d00497002a5900c95c016550059247081f1bf07062805003b5c01297009a5402a5d00c96c0165919313c0264b004928016490049206240518801403b5a40ed6101293404a4a012919ce2450125b40496a02a5980496502a5900795e0125740c95c012568059560125540495200e5380394d0124e9991367344b80492d0124a805926012494059240124880481d0120680481601a0558701401f5b004c6000e5b00686c0139f007d6c013181c917c72c5c00396c7041f1be07001a1b1c706c0521800396c71c1b01496c01a1b007d6d01359404c6901318404b6d00eda404b6500ed8408a6d022995c916e00e5b40396c0265a403965720588099610124e8049367181b80686d01a1b0068657141880686c05a1900686c05a1900a854032130058140135800385c70c5f1c21707041f0048780161d00487001a1b01686402a1500c84c0161100a96403257005954016491bd014 16 65535 7 127 11 2047 22 4194303
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa48e52206871543809b4d4d60a68072f89908ec0af5c188b8d048682400520008b8942869d480e21058322a439245c5c6c2c8316400a024117e040901020040802000002 0x3b5a40ed6101eda803b6600ed7803b52012d3809b4a026d1804b420228f408a3500e5380494200e4f80393d00e4e4039357f44c8039310164c14912a00e499ff03e01a0f40683c01a0d41483201a0f00ee7c00f1f005c7800f1d1fd4707889300397c7e01f01487076c1300ed6903b5840ac6a00f19803c5e01716803c5601f14803b4e64cd3403a4e798935e124c00e91403a4200e539fb14d0124f8049320224a80892600e1380684d7681300384500e10803a6001608016b6801ad81e013c00edf005b7800edd1f937005ada006b6077c4f00387c7e01c003b6e01ada803b6905ada003b6601ad8803b6101ad800ab5a00ed5803b4e016d2803b4601ed0803a3e0668f40393e0364f40d93c00e4d40393200e0f80383d00e0b803829012088038210360680381603b9f80ee7d03b5a40ed6100f1f803c7d00f1f005c7a00f1e405c7800f1d803c7500f1d20147200f1c5fe47002b1a803c6600f17805c5a00f15807c52026df404b79026dd404b7100ed399234d03e9f40fa7500e939e524d77893003a4500e9080397e00e5f40397c00e5e4039757f05c8039717e85c00394e00e5340393e00e4e40493200e4c54812a00e499f707e01a1f5f607c01a1d41487200e1380684d7641300384500e1080ad6b02b5a40ad6703358409c6d0131ac09c6702719409c5f01316c09c5701314c03b6700ed9803b6502ad7c07b5e02ad6c05b5a02ad5c05b5602ad4c07b52026d2c09b4a026d1c09b46012d0c0aa6703297c0ca5701293c09a4702a8fc08a3d02a8dc08a3500e5b40396b00e59c0396500e57c0395b00e55c0395300e53c0394b00e51c0394300e4fc0393d00e4dc0393500e4cc0392b00e49c0a86703217c0c85701213c0984702a0fc0683d02a0dc0683505a09c0381f00e05c05d6f0175b805d6b01759c05d6302f58809c6f0131ac09c6701318c05c5f02717404c5b01715c05c5501314c05b6f016dac05b6a016d9c0ab66016d8c03b5700ed5803b55012d3c04b4e016d2c05b4a016d1c09b46012d0c04b4202e9bc0ba6701697c05a5701293c09a470168fc05a3d0168dc08a3500e5bc0396b00e59c0396300e57c0395d00e56c0395700e5540395300e53c0394b00e51c0394300e4fc0393d00e4ec0393900e4dc0393500e4cc0393100e4ac0392702e1bc0b86701617c0585701213c098470160fc0583d0160dc0683504609c0381f00e05c07d6f0335b807d6b01f59c07d6301f58809c6f0131ac09c6701318c07c5f01f17404c5b01f15c09c5501314c07b6f01edac07b6a01ed9c0ab6601ed8c03b5f00ed7803b5d012d3c04b4e01ed2c07b4a01ed1c09b46012d0c04b420329bc0ca6701e97c07a5701293c09a4701e8fc07a3d01e8dc08a3500e5bc0396b00e59c0396300e57c0395d00e56c0395700e5540395300e53c0394b00e51c0394300e4fc0393d00e4ec0393900e4dc0393500e4cc0393100e4ac039270321bc0c86701e17c0785701213c0984701e0fc0683d01e0dc0683504209c0381f00e05c0683c00f1f005c7800f1d1f14700229300397c7c05c00687c03613009c6501ed7805b5a016d5807b52026d2804a4e03e8f80394900e5040393d01a0f40683503b5a5ef56500f1a5ee46800f19403c6400f1780bc5a00f1580cc52026dd404b69026d9403b4e03ed3403a4e02293004a3e00e5a40396500e5380394d00e4f8039390124c80393101a1940384e01a1340d84c00e1140384200f1b00cc6800f19005c600171600cc500229300d84c7b15f40ed7903f5d40ed7100f1f803c7d00f1f008c7a00f1e408c7800f1d803c7500f1d00fc7200f1c417c7002b1a803c6600f1780bc5a00f1580cc52026df404b79026dd404b71026db409b6500ed380fb4d03e95803a4e0229300397d00e5e40397500e5c40394e00e5340393e00e4e40493200e4c40687d01a1d40384e01a1340d84c00e1140384202b1e003c5c02f16003c5402b14008a4c03613009c5d0271540ab6a02ad9803b5e012d3809b4a026d1804b4203e9980ea5e0129380ea3e00e5240394100e4f40393900e4d40393100e4940683d01a0d40f8257a99e80fe760331e803c7600f1b803c6d00f1b005c6a00f1a405c6800f19803c6500f1900fc6200f185e946000f17805c5a00f15807c52026db404b69026d9404b61026d7409b5500ed380fb4d03e9d80ea6e03a97803a4e02293004a3e00e5b40396900e5940396100e5380394d00e4f8039390124c80393100e4940392401a1b40686500e1380684d0361300384500e1080f825022da00cb6402299015b7c016de005b74022dc008a7c0229d00397c7985c00d87c79d5bc0ed6b79559c0ed630271bc04c6b02719c04c6302717c04c5b02715c04c53022dbc08b6b022da808b6702ad9808b63022d7c07b5e022d6c05b5a022d5c05b56022d4c07b52022d2c08b4a0229b808a6602297808a5601293808a4600e8d80396f00e5ac0396700e58c0395f00e56c0395700e54c0394f00e52c0394300e4fc0393d00e4a4039250361bc0d86703617c0d85701213c098470220fc0683d0220dc068350220940381f00e05c0ec6903b15404b59026d5408a590569540395900e5540685503b5b00396c7801b01486003b1640ec5100e1b1e0060 17 131071 7 127 11 2047 22 4194303
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xde546ec0f6e11983ecbc0e4c2726018f87c7c063a0b0335623fa753cc0f61e84e84e642027f45105e66c332c118c14c6005f082f8016c207b7618ca02540022001000001 0xee7900edd403b7400edba1936200ed7803b5d00ed5404b52062d2803b4604e9d413a740329b80ba6a02e9980ca6200e95803a5506292813a4600e8f804a3d03a5ba1f1660125780495c0265580995403e5180393e0264b80992c012498049240880f40383501a0b40682501a0540ab74016d9004a340125700995464c4f00992c0124a00492401648006814874de803b7600edb803b6d00ed940eb6200ed7803b5d00ed5404b52062d2803b460329e80ca7601e9b80ea6d03a9b005a6a01699813a6501699007a6200e95803a5506292813a4600e8f804a3d8705e80e97600e598039650125780e95d0125700995a0265580e9550265500495203e5280e94600e4f80e93d0264b80792d01e4b00492a0124a4049280124980e92501249009922016484059200520f40383501a0b40682501a074068158584d00cb7401edb00bb6486899004a348605d2151440124d19312464c9c21826004e5f00597802a5d00997002a5a21615401249003a6e8549880ea5a00e95803a4e00e93403a4501290808a3a00e8d80c96a0325980795e0165680595601e5480394600e5140f93e0164e80893603e4c80392e0124b40681d01a05403b7e864dc803b6d03ada803b6600ed9403b5e00ed7403b55012d4818b4a00ed180ca7a0329d807a6e03a9b407a6c0169a805a6604e99413a6401e98803a5600e95418a4a04e91803a3e0128f40e97a85c5d80396e00e5b40495e03a5740495c0265680995603a554099540125480e94d03a5280f94603a5161414400e4f80e93d0264b80592d0164b00492a0124a4049280124980e9250124900992201e4840792001a0b40682501a0740681502b16c0ac57012d6c09b57026d3c04b4b026d1c04b4302296c08a5702293c08a4b02291c08a430128fc08a3b0228dc0a95b00e55c0394f03252c0394703250c0393f0264ec039370124cc0892b00e49c0892302a15c0c84f03211c0483f0260dc0882f02209c0d81f00e05c0ad6b02b59c04c6b02719c09c5f01316c09c5701314c0ab67032d7c0cb57012d3c09b4702a9ac03a6700e97c0ca5b00e95c0ca5300e93c09a4b00e91c04a430568ec03a3702659c0a9660265940995f01e5780995b016568099570165580995301e54809947026518099450264f40993b0224e8099370224d8099358484d00992f6884b80992d02a19c0c85f03215c0484f02611c1283704a0bc0382702607c0681d02605c068150275bc09d6e0275b40ac6f0171b40ac6b01f1a40ac670171940ac6301f1840ac5b02b15c09b6f00edb404b6b00ed9c03b65026d7404b5b026d5c09b55026d3c04b4b026d1c04b4302a9bc08a6d02a99c08a6502a95c0ca4f03291c04a3f0268dc0496b0125a40396702a58c0496102a56c0a95900e55c1395100e53c0c94b00e51c0c94300e4fc0993b00e4dc0493304e4ac0392702a1bc0686d02a19c0686502a15c0c84f03211c0483f0260dc1682704e07c0381701f5bc07d6b01f59c07d6301f1bc07c6b01f1a807c6702b19807c6301f17c07c5e01f17409b6f012dac09b67012d8c07b5f01ed7404b5b01ed5c09b55012d4c03b4f00ed3404b4b012d2407b4700ed1404b43012d040ca6f03299c07a5f01e95c07a4f01e93407a4702291404a3f0268dc0396f0325ac0396703258c0395f01e56c0e95900e55c0795301e5440394f00e5340794b0125240394700e514049430125040393f0264ec039370124cc0e92b00e49c0c86f03219c0785f01e15c0784f01a1340784701a1140483f0260dc1082703a07c038170175bc05d6b01759c05d630271bc04c6b02719c04c6301717c04c5b01715c04c5302edbc0bb67016d7c05b57012d3c09b4700e9bc0ba6b00e99c0ba6300e97c05a5b00e95c05a5300e93c09a4b00e91c04a430468ec03a370165bc0596b0165a80596702a5980596301655c0595601655405947026518059450164ec0593a0164dc089360164bd9e12e0164b40b86f02e19c0585f01615c0484f02611c1183704a0bc0382701607c0581d01605c068150175bc05d6b02b5a805d6701759805d630171bc05c6b01719c05c6301717c05c5e01717409b6f012dac09b67012d8c05b5f00ed7404b5b012d6403b5700ed5404b53012d4405b4f026d3404b4b016d1c05b45012d0c0ba6f02e99c05a5f02297405a5701695405a4f01691c04a3f0268dc0396f02e5ac0396702e58c0395f00e5740495b0125640395700e554059530125440394f01652c0594900e51c0594304e5040393f0264ec039370124cc1192b00e49c0b86f02e19c0585f0161780685d01a170058570161540585201613c058470120fc0983704609c1381f00e05c07c5f01f16c07c5701f14c09b5f012d6c09b57012d4c07b4f012d2c07b47012d0c08a5f02296c08a5702294c07a4f01e91c07a430128fc08a3b0228dc0395f03256c0395703254c0394f01e52c0394701e50c0393f0264ec039370124cc0892b00e49c0892303217c0c85701e13c078470120fc098370220bc0882703607c0381701f5bc07d6b01f59c07d630271bc04c6b02719c04c6301f17c04c5b01f15c04c53032dbc0cb6701ed7c07b57012d3c09b4700e9bc0ca6b00e99c0ca6300e97c07a5b00e95c07a5300e93c09a4b00e91c04a4303a8ec03a3701e5bc0796b01e5a80796702a5980796301e57c0795e01e574079470265180794501e4f40793b01e4e8079370224d8079358304d00792f03a4b80792d0321bc0c86701e17c0785701213c098470420dc0e82f00e09c0781f01a0740781701a0540cb68022d9007b5c02ed6008b5401ed4008a54022df005b78016dd015b700229f00397c8205c00d87c01316009c54056d6008b540229520615800e5500d8548295be0956b81d59e055630271bc04c6b02719c04c6302717c04c5b02715c04c53022dbc08b6b02ada808b67022d9808b63022d7c07b5e022d6c05b5a022d5c05b56022d4c07b5200ed1c03b460229b808a5602291808a3e00e5bc1396b00e59c1396300e57c1395b00e55c1395300e53c0394701250c0493b0124e4089290361bc0d86703617c0d85701213c098470220fc0683d0220dc068350220940d81f00e05e4656f9155ae315678b558c09c6f0131ac09c6701318c09c5f01316c09c5701314e2a36f8a0d9e2535f88cd5c04b4f026d1c03a6f8809ac03a6787898c03a5f86c96c03a5784c94c03a4f01293803a4d00e91c03a4501290c04a420628ed4b23a00e8dd1a23604e5bc0996b8445a8139678405980996304e57e0f15e02656e0e15a04e55e0d15602654e0b15200e51c0394600e5140993b4e44e8139378104d80492f0124b80492d43c1bcf206736017cd105701213c0984707e0dc2102f00e09c0981f01a0741281701a0540ed7903b59403c690331a003c6500f19003c5e01716803c5901716003c5601f14803c5103314004b69026d9403b4e650d340fa6500e939e724d78c93003a4500e9080396900e5940394e00e5340393e00e4e40493200e4c54a12a00e4980686500e1380684d7701300384500e1080ee7c00edf00397c7f45c0059307e41f01487001a0f200030 17 131071 7 127 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb03d01ba0072c5e581ca07920f240e18dad5b580eac1d20f6ddeb2a51d299a90e961a0c148733ee2116b6ad01570c82b0fc211f721883f1013b0009 0x396c0279f01397c8f85c00396c8e01f2330708f09f1cd27004e5f23707c04a1c00481400e1723a17c8e45c23807c0161e0058748dc1c00493e00e4f4039350124c80d92a0364980686e01a1a80686601a1880a85a02a1580784e0161280584601e1080383600e0d40d82a0360980481e0120740492400e5b014a7c8d09c23317c0165e00597404a5c00687c03b9f80ee7d03b5a40ed610271f404c790271d404c7103edf40fb759109f803a7d00e9f21c27900e9d6432729089c63f27001293803a4d00e91404a425348e91b2368f45f81397d04e5f00597a0265e4059780165d8139750165d23b1720265c40997002a5a80a96601e5780595a0165580795200e518039454f04ea071360124b80492d8d81f80687d8d41f0068758c81c80681d01a05408a4a02291804a3e00e8f403a350128c80795e0165680595601e5480f94e0225280894603e5080393600e4d40492e0124b40681d01a05407a5e01696805a5601e94803a4600e9153b23a8188d80494e03a5340e9450125080893a0224d80492a0124a40682d01a0940493e00e4f4039350124c80d92a0364980785e0161680585601e1480684e01a1280684601a1080383600e0d40d82a0360980481e0120740ee7503b5b804c5901316009c550271500fb558c0d500ea7903a9662f25800e95403a5401293803a4d00e91404a425308e80ea3601e5b80596a016598079620265640995804e5541395400e518039454e84ea051360124b80492d01a1562e05401a0740681501249003a7c8b09c01397c0165e0059740265c00893401a1f00ed698ad59409c750131a404c6802719409c64012d3818a6900e99404a4e00e93403a45012908099690265a01396504e5900c95e02e5680b9560325480394600e5140f9350224d00492e0124b40686501a074068150165b009968032590059608a55f40ed7903f5d40ed710271f404c790271d404c710271b409c6503ed5803a7d03e9e403a750629c404a4e00e93403a450129080f97e04e5f41397c0225e8099790225e00897603e5d40897403e5c8099710265c00a96a02a5980c95e02e5680b9560325480394600e5140492e0124b40687d01a1d40681d01a0540492400e9f22727004e5f00997802a5d00997003b5ea265760271b409c6502717404c5902715404c5103ad980eb5600e9740ea5900e9540ea5101293803a4d00e91404a420325e80c97601e5b80596a0165980796201e5780e95d01e5700e95a0265640995803a55813955046550079520265440795000e518039450124b80492d01a1740685501a0740681502a5700995802e550099508919e80fe7603f1b809c6d0271b004c690271940fc6201318404c6002717409c5503edd80eb6e03ad7804b4e00e9b40fa6900e99418a6101293803a4d00e91404a4200e8d40fa340325e80c97603e5b81396d04e5b00596a0265a4059680165980f9650165900f9620265840996001e5780595a0165580795200e5180394503e4d4089340124b80492d01a1b40686503e0d40681d01a05403e780325b0059640265800aa74012570049280264800ee7903b9c403b7d00edd61d36a00ed9803b5e00ed7403b55012d4818b4a00ed1813a7d02a9e80aa7604e9d40aa740329b80ba6a02e9980ca6200e95803a5506292813a4600e8f804a3d00e5d80397503a5ba1c16a8885980e9620125781395d0125700995a02655a211550265500495203e5280f9460124a8049290124a0049260264880a9210264800682d01a0940681d01a055932608689401396c0165a005964026580059580325400686c 15 32767 6 63 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd225616f6be9b511ca6c3d085e84013e089ec0cd24a68033400988345ad5e590da315869a23410f048780420399ce886904183194f066c82c0e118906c4036001b00001b 0x175bc05d6b01759c05d6302f1bc0bc6b02f19c0bc6301717c05c5b01715c05c5302edbc0bb67016d7c05b57046d3c11b4700e9bc03a6b02e9a803a6700e99803a6300e97c03a5e00e97403a5700e95403a5301694803a4f00e92c03a4700e90c03a3b00e8dc0596f0165ac0596a01659c0a96601658c0395700e5580395501653c0494e01652c0594a01651c0994601650c049420164ec0593a0164dc0893600e4bc0392e0164b40b86f02e19c0585f01615c1384f05211c1183700e0bc0382701607c0581d01605c068150175bc05d6b01759c05d6302f1bc0bc6b02f19c0bc6301717c05c5b01715c05c5302edbc0bb67016d7c05b57046d3c11b470169bc05a6b01699c05a6300e95c03a5600e95405a4f01692c05a4701690c05a3b0168dc0796f01e5ac0796a01e59c0b96601e58c0395f00e5780395d01e53c0794b01e51c0794301e4f40793b01e4dc0793500e49c0392602e1bc0b86701617c0585704213c108470420dc0582f01609c0781f01e05c0cd6f01f5ac0cd6701f58ebb46f0331ac0cc67ae118c07c5fad516eb445701f14eb036f032d9c07b5fab8d5ea934faa0d1c03a6fa989b80ca6b00e99ea1263a8098803a5f00e9740ea5b97496803a57a7495803a5500e93e1324b00e91da32435408ec03a370325bc0796ba645a80c967a245980796300e57c0395e00e5768814f0125380794b82c52a86147a085180794301250a8113d01e4ed4013a9ec4de7a1369ac4d65f13403a4be5e12e9744b41b86f03219c0785f04215cb404f1e811c340370520bc0382701e07c0681d04205c0681503b5e40ed650131a404c6500eda403b6800ed940cb6401ed7803b5a016d5803b52012d3803b4d03e99403a3d9308d40396900e5940494a00e5240394600e5040393600e4d40686500e0f40683500f9f00ed7c00e5f2581700165825407c0521c007d6d00f59403c6900f1840ec5903b14404b6d012da404b65012d8408a6d0229940396e00e5b40396900e5965816200e584059600124e80393601a1b40686503b9f25837c00ede005b7400edc00397c94c1f01487001a1300ed6903b58403b6a02ad9807b5e00ed6805b5600ed4804b4e00ed3403a3d92c8d40494a012518039369584d40383d01a0d4058509509f003a780169d003a7000e1f25307003b9f80ee7d03b5a40ed610131f404c790131d404c71968df803b7d964df003b7a00ede403b78016dd803b75016dd003b7200edc403b7000eda80ab6601ed7803b5a016d5803b52012d3803b4d03e9f40fa7500e8f64a23500e5f80397d00e5f00397900e5d65717200e5c6551700125280394900e5180394100e4d8039359481f80687d0661f0068750521c80383d01a0d403d6f00f5b803d6d02b1bc05c6d02b1ac07c6902b19c05c6502b18c07c6102b16c0ac5902b15c0cc51012dac04b69012d9c04b63012d8404b5b012d6404b57012d4404b4f012d2c04b47012d0c0aa6f0229b40aa670229940fa5d02a95c0aa5503293c0ca470128fc04a3700e5bc0396d00e5ac0396700e5940395d00e56c0395700e5540394f00e52c0394700e50c0393f00e4ec0393700e4cc0392b00e49c0a86f01a1b40a86701a1941685d02a15c0a85503213c0c8470120fc0483703e09c0381f00e05c07c5f01f16c07c5701f14c08b5f022d6c08b57022d4c03b4f00ed1c03b4301297c04a5b01295c04a5301293c04a4b01291c04a430128fc04a3b0128dc04a3300e57c0395b00e55c0395300e53c0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392b00e49c0392303217c0c85701e13c078470220fc088370120bc0482700e07c0381701f5bc07d6b01f59c07d6301f1bc07c6b01f1a807c6702b19807c6300f17c03c5e00f17404b6f012dac04b67012d8c04b5f012d6c04b59012d5c04b53012d4404b4f012d3404b4b012d2404b47012d1404b43012d040ca6f03299c07a5f01e97407a5703e95407a4f01e93407a4a01e91c07a460229164f2440128fc04a3700e5bc0396b00e59c0396300e57c0395d00e56c0395700e5540395300e53c0394d00e52c0394900e51c0394500e50c0394100e4fc0393b00e4dc0393300e4ac039270321bc0c86701e17c0785701e13c0684d01e11c068450120fc0483703e09c0381f00e05c05d6f0175ac0ad6a01759c05d6601758c05c6f0171ac05c6701718c03c5f00f17803c5d012dbc04b6b012d9c04b63012d7c04b5d012d6c04b59012d5c04b55012d4c04b51012d3c04b4b012d2404b47012d0c04b4102e9bc0ba6701697c08a5d01695c05a5501693c0ea4d01691c05a450128fc04a3700e5bc0396b00e59c0396300e57c0395d00e56c0395900e55c0395500e54c0395100e53c0394d00e52c0394700e5140394300e4fc0393b00e4dc0393300e4ac0392702e1bc0b86701617c0685d01615c0585501613c058470120fc0483703e09c0381f00e05c0cc6802319008c7c0171e005c740631c00397c92c5c00d87c9315bc0ed6b92959c0ed630231bc08c6b02b1a808c6702319808c6302317c07c5e02316c05c5a02315c05c5602314c07c52012dbc04b6b012d9c04b63012d7c04b5b012d5c04b53012d2c04b4900e93804a3e00e5bc0396b00e59c0396300e57c0395b00e55c0395300e51c0394500e4ec0493a00e4dc0393600e4cc039250361bc0d86703617c0d85702213c0684d02211c068450120fc0483700e07c0381796d5bc0ed6b94559c0ed630131bc04c6b01319c04c6301317c04c5b01315c04c5300edbc03b6b00eda803b67940d9803b6300ed7e4e35e00ed6c03b5a00ed5e4d35600ed4c03b5200ed3c04b4e00ed340fa6f03e99c0ea5f03e95c04a4f01291c03a3f00e8f403a379248d40396f00e5ac0396700e58c0395f00e56c0395700e54c0394b0125280394900e51c0394600e50c0394100e4dc0393600e4d40392b00e49c1986f06619c0e85f05215c0484f01211c0383f00e0f40383701a0d40f82700e07c03817012570099540124a00ed7964959404c690271940fb6591c9a403a6501293803a4d00e91404a4253c8e91d2360265a40996804e5940c96401e5780595a0165580795200e518039454fc4ea0a1360124b80492d01a1940681d01a0540ee7d03b9d59257603b5d409c5d01316409c550131440eb5d03ed540ea7903a9c403a5d03a96403a5503a94404a4e00e93403a450129094e23a03a8d80a97a02a5d80796e0165a80596601e5880795e03a5740795c02e568099590265600b95604e5540b95401e5480995101e5400394600e5153e13a8244d80492e0124b40685d01a1540681d01a0559367c04e5f0059780165d23c1708e81f01487003b9f23e27c0169e005a747349c00397c0124923907c8d01c003b540128f00495c0265500592c0124a0049240264800ed6903b5840aa6a02a99807a5e01696805a5601e94803a4600e9153d23a8208d80494e904536401450125080893a0224d80592d0124a80492901249805925012491cd12101a0b406825 17 131071 7 127 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc105be85bc05a72a87bf87808701848584018400838182827d8a7d807d807d807d807b846b2143cf43803e8a321932002d0a2a062a0029022900211018120030 0x7b48012530079489e451004940012d401895c01e5600895401e54004b5c026d2004b4002297008a540331e80cc7600f1b804c5ea0116a7f4560131480cb7e032dd807b6e01ed9a7e35e9f4d5807b4e0329f80ca7200e9b407a6a01e99803a650169240ea3900e8d40c97e01e5e80c97601e5c80396e00e5b40f95e01e56a7c15601e5480793901e4e00e92e01e4b40684d01a1141083501e0740d8150335bc07d6b03359c07d6303f1bc0cc6b03319c0fc6301f17c0fc5b03f15c07c53022dbc08b6b02ada808b67022d9808b6300ed7c03b5e022d3c04b4e022d2c09b4a022d1c08b46022d0c04b420229b808a6601e97808a5602293808a4601e8f80396f0325ac0396705e58c0395f03a56c0395700e53c0f94b00e51c0f9430224ec059390224a4039250361bc0c86701e17c0d85703613c0d8470220fc0683d0220dc068350220940d81f00e05e7914403e572701540124e00f93401e4c01895c9bc5100484c9b81127537c032dd007b6c9d08e00495c9b4550079389c44d0049309cc0d00ca6401e9726f1289b80900cc6a03319803c5e01316805c5600f1480cb6a032d9807b5e01ed4807b4e01ed3404a4d022916712419c08e66d2310325b80c96200e5740795a01e5580395500e5340594900e5140e94103a4e40e93101a134068450420f41083501f5bc07d6b01f59c07d630331bc0cc6b03319c0cc6301f17c07c5b01f15c07c53032dbc0cb6b032d9c0cb6300ed7c07b5701ed4e7834f9dcd2e763479c8d0c03a6f0329b80ca6b00e99c0ca6303298803a5f00e97407a5b01e96803a5701e95803a5500e93c0ea4b00e91c0ea4303a8ec03a3703a8cc0796f0325b80796b01e5a8079670325980796301e5880395f00e5780395d01e53c0f94e01e52c0794a01e51e6c14601e50c0794201e4bc0e92e01e4b40c86f03219c0785f01e15c1084f04211c1083f0420dc0e82f00e09c0781f01e0740781703605407c5901715404b69032d5408a6503e96408a559a85640395501a1540bd6a01759804c5e0131740bb6a02ed9805b5e01ed7405b4e012d2405b42012d0408a5d0169540fa5100e93405a4500e5740595900e5540e95100e5340394501a17405855022d9408b4e03ed0807a5e0129380fa460228fa6712901a0940d8240171640394e8584e803936016138058420229326424001f5a403a6500e97a1524a00e9180ba3201e5780795c01655a6515401253a631469884f80893600e4b806815022d380fb4200e9b80ba6201696803a560168e80c96a0325980395e0125380f94a03e5180494200e4b80592d01a0740681503317c07c5b03315c07c539a4d7c0cb5b032d5c0fb5301ed3c0fb4b9a0d1c07b4302297c0ca5b02295e6625300e93c08a4701e90c08a3f03e8ec08a3703e8cc0395f03256c0395798454c0394f03a52c0394701e50c0393f8504ec0393703e4cc0892b00e49e6012303617c0c85701e13c0d8470360fc0d8370360bc0882703607c03817 16 65535 7 127 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a94c491a1f0b0d057cd3b68fdb400d48b6883b3a15862ec300618030c018404c200610030011692eb4805785a2928dc706d02289c14400a2004d08122900f04020a0002 0xbc5f02f16c0bc5702f14c05b5f016d6c05b57016d4c03b4f00ed2c03b4700ed0c0ba5f02e96c0ba5702e94c0ea4f03a92c0ea4703a90c05a3f0168ec05a370168cc0b95f02e55c0e94f03a51c0593f0164dc1192f04649c0b85f02e15c0e84f03a11c0583f0160dc1082f04209c1081700f5bc03d6b00f5a403d6700f58c03d61a7d58005c6f0171ac05c6701718c03c5f00f17805c5d02edbc0bb6b02ed9c0bb6300ed7c03b5b00ed5c03b53016d3c05b4b016d1c05b4302e9bc0ba6700e97c03a5701693c07a4d01691c05a450468fc11a3701e5bc0796b01e5a80796702e5980796300e57c0395e01e5769e15c00e53c0394e00e5340793f01e4ec0793701e4cc0792d01e4ac0792701e4940b86f02e19c0385f00e1780385700e1480584f01611c1083f0420dc1082701e07c0781701253007948056510049400224d01895c01e5600895401e5400893401f16c07c5702ad6c0ab5701ed3c07b4b01ed1c07b4302296c08a5701e93c07a4701e90c08a3f0228ec08a370228cc0a95b00e55c0394f01e52c0394701e50c0393f03a4ec0393703a4cc0892b00e49c0892302a15c0784f01e11c0d83f0360dc0882f02209c0d81f00e05c07d6b01f59c0ac6b02b19c07c5f01f16c07c5701f14c0ab6701ed7c07b57a70d3e9b34702a9ac03a6700e97c07a5b01e96803a5701e95807a5300e93c0ea4b00e91c0ea4303a8ec03a3701e59c0a96601e5940795f01e5780795d01e53c0494e01e52c0794a01e51c0994601e50c0494201e4f40793b01e4e8079370224d807935a684d00792f02e4b80792d02a19c0785f01e15c1084f04211c1083703a0bc0382701e07c0681d01e05c0681502b5b807c59012da404b6102ad5408a6d0229969815902e5280b94601a15415b7c012de00ab74012dc00ab640229f0119700231f00ac780231d018c700465c005d6900e97805a5a00e95803a4e64c92803a4669c90811a3a00e8d80395e0125380994a026518049420224e80893600e4b80592d0520b40382501a07406815a489329104c01e5900795ca3c4d28e01401716405b4f016d2c05b47016d0c05a4f01691c11a3f0468dc0394fa4c4fdcd13ba404de8d1330464ac1192701613c0584705a0fc1683704609c1681f05a05c03d6900e97a1824a00e9180a96e01e57a8b14600e4b81482d00e0940681501f5bc07d6e01f5b403c6b00f1a40ac6701f18c03c6101f16c07c5902b15c07c5102adbc09b6d02adac04b6902ad9c09b6502ad8c04b61a5cd740ab5b02ad5c0ab5501ed3c0bb4b02ed1c07b4302a9bc08a6d02a99c08a6502a95c07a4f02e91e9623fa548dc0a96b0165a40396702a58c0a962a505868c16002a56c0a95900e55e8a15100e53c0b94b02e5280394702e5180794300e4fe1713b00e4dda51335444ac0392702a1bc0686d02a19c0686505a1740a85702a1540784f02e11c1683f05a0dc1682705207c038170135e80cd7601f5b804d620131e80cc7600f1b804c6a01719803c6201317804c5d012d3418b450329f80ca7200e9b407a6a01e99803a6503a96404a5100e9340ea4900e91404a410325f80797a0325d80797200e5b80396d0125680795901e56004956012548049510125400494601e5140994401e4f41893c01e4e80f93601e4d40f93403a4b80792d012174108550121340684501e07410815012530089340335e80cd7600f5b804d6a01759803d620331e80cc7601f1b807c6201f17807c5da1cd767f3550329f80ca7200e9b407a6a01e99803a6500e97405a5900e9540ea5103a9240ea410325f80797a0325d80797200e5b80396d0125780495d0125700494e01e5280794901e5200494201e5040794001e4f41593c01e4ea7c13601e4d66c13403a4b80792d01a174068550421341084501e0741081500e9d00ba5001e5b285164a1057009954012530099440335bc07d6b03359c07d630271bc09c6b02b1a809c6702719809c6300f17c03c5e01316c04c5a02715c04c5601f14c03c52026dbc04b6b032da809b67026d9804b6301ed7c07b5e012d6c09b57012d4c07b5201ed3c07b4e01ed3415a6f03299c07a5f05695c09a4f02293409a4702291404a3f0268dc0396f0325ac03967a0c58c0395f03a56c0395701e54c0394f00e5340994b0165240394700e514099436785040393f0264ec0993900e4dc049336904c41592b00e49c1286f03219c0785f04215c0984f01a1340984701a1140483f04a0f4098370260d41282704a07c0381701f5bc07d6b01f59c07d630331bc0cc6b03319c0cc6301f17c07c5b01f15c07c5300e9bc0ca6e0329ac03a6703298c0ca6200e97c03a5d01e96c07a5a00e95c07a5600e95403a4f03a92c03a4703a90c0796f0325b80796b01e5a8079670325980796301e5880395f00e5780395d01e53c1894e01e52c0794a01e51c1594601e50c0794201e4d51f13401e4bc0e92e01e4b40c86f03219c0785f01e15c1084f04211c0e82f00e09c0781f01e0740781704205407b4403e570099540225100493806257008934 17 131071 7 127 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa28d441a96193a229947ca05630410b1a7f8c396cd9b60c9886382b0235643aae084bd6a5c052a08928548c11e2c8c35c5696240e8ee6475043a011a85076bc1c3e001c 0x3d6f00f5aecd56a00f5a6cc56800f59c03d6600f58c03d61b2d58005c6f02f1ac05c6702f18c03c5f00f17a5e45d02edbc13b6bb20d9c0bb6300ed7ec735d00ed6c03b5900ed5c03b5500ed4c04b5103ad3c05b4b016d1c0eb4302e9bc17a6700e97ec625d00e95c03a5503a93c05a4704e8fc18a3700e5bc0396bb045a80396700e5980396300e57c0395e00e5740394f00e5380394b00e52403943a745080394100e4fc0393b00e4dc0393300e4ac0392702e1bcf506700e17c0385e01a176bf05c00e15c0385500e1480e84f01611c1383f1f40dc1c82700e07c0381701e9b005a64a605d26a14402e4f00592c00f16409b5d012d6409b55012d4408a5d0229540595902e5280b94601a1740685501f5a405d650131e40cc65032dd417b65af49a403a6500e9740ba5a02e95803a550325d69717401e5a407968032596bc16400e5780395d0125380994a026518049420324f40c93a03e4d80c9359a44d00b92e02e4b40686501a0740681501319403b5e012d3804b4a012d1804b420228f408a3500e5740b95a02e558039550164e40683d01a0d40395d02e5680b95600e5540385e00e1740484e012128048460121080683e01a0e80683601a0c80c82d0320a80d8260320940d82402e0780b81d0135d407c6e01719804c5e05ed1403a6d02e9a80ba6600e99413a4900e9140396e00e5b40495e012568049560125480794901e5200c945ae85100c93d0324e80f9360324d40f93402e4b80b92d01a116b904401a074068150131a80bc6601717804c5202ada80ab6600ed7804b5a012d5803b5200ed3804b4a012d1803b420228f408a3502e5b80b9620165680595600e4f40593900e4d40493101a0f40683502e5b80b96200e5740595a0165580395501e1a80b86600e1780385d0121380484a0121180484201a0f80683a01a0d80782d01e0a80d82601e0940d8240160780581d0179f807e720135e80bd760175b804d6d01359404d620131e80bc7601719804c6501317804c5d012d3411b4502e9f80ba7200e9b405a6a01699803a6500e9340ea4900e91404a4101e5e80b97600e5b80396d0125780495a0125580495201251807945adc5100793d01e4e80f93601e4d40f9340164b80592d0121340484a01211806845ad81100681d01a0540be7a0179d804d6e0135b40bc7a02f1d805c6e01f1b405c5e01316405c5201314411b6d016d9407b5d016d540ba7e02e9c803a6d0169a403a6503a98403a5d01696805a5600e9540797a02e5d80596e01e5b41396c00e5780395d0125380794a0265180494201e4f40793a03e4d8079359a04d00592e0164b40686d0161940681d01a0540cb7c03e5f0079780265d007970012530099440224d007a6c0169900894402e4f00592c00f1640cb65026d7404b59026d5404b5103295aad23e0165640b94a02e5180685d01a15407d690175940cc750131a6b3465ab0d3ab226900e99403a5d02e9680ba5600e9540796901e5a00c965ac45900395e00e5740494e032528159460125080c9350224d00b92e02e4b40686501a0740681501ed500995c0125600f95401e5400494c0265100893402f9e805e760175f807d72abd1b404c6901719404c6101f17405c5502edd805b6e016d7aab34e02e9f80ba7200e9b405a6900e99403a5d01696805a5600e95405a5400e8d40797a02e5d80596e01e5b41896c00e5780395d0125380794a0565180494201e4d4089340164b80592d01a1b4058650420d40681d01a0540ca54032d92ad1640124f01593401edb005a540625b00493c0564d00494c9e44d004c7a0331d807c6e0131a805c6601318aac37eaacd9804b56012d1813a7e05e9c803a6d0469a811a6600e99403a4d04e92403a4501290413a39a705ea9617600e5b80396d0125780495a012558049520125380494d0125300494a01e5240794801251aaa14505651004942012504049409f84d4089340464b81192d012134068450d40d40681d01a0540cd7a0335d807d6e0175a805d6601f58804b5e012d3817a7e05e9c803a6d0469a811a6600e99403a5d06296403a550629469b17aa545d80396e00e5b41895e0625741895c0225680795901e560089569fc554089540625480795101e5400494e0265280994601250a7d1350224d01192e0464b40685d01a1540681d01a05403b4b03a93c0ea4b03a91c0ea4301e8fc0ba3b02e8dc07a3303a53c0e94701e4fc0b93704e4bc1792703a13c0e84701e0fc0b83704e0bc1482705205c05c5501ed3c0bb4b02ed1c07b4301e93c0ba4704e8fc17a37032556a715400e53c0394e00e5340c93f01e4ec0c93701e4cc0c92d01e4ac0c9270324940784f02e11c1383f0520dc1482701e07c0c8170175a403a5e00e97403a5586892803a460468e803a360165780c95d03252a851460324f40c93a0464d80c9359944d00392e0164b40585e0161481482d00e0940681d01a0540893c0564d008a4ca90d700ca50a2c5d2a315c01e5600995401e5400494c0265126313401f9e403b7500edd003b6e00edb403b6c02eda803b6600ed9403b5e864d6803b566a0d4817b4a00ed1807a6e01e9b005a66a9499004a5ea8895817a4600e8f80c975a285d00396e00e5b40495e03256a831560125480c94d032528179460325166114400e4f80b93d01e4a407928032496941240520f40383501a0940681d01a05407d6901f17c0bc5b02f15c07c5301ed7c0bb5705ed3c17b470169580c96500e57c0395e00e5740c94f01e52c0c94701e50c0c93d01e4ec0c9370324d40c925a304900785f02e15c1b84f06e11c1783701e07c0c817016d7c05b5b016d5c05b5301697c07a5d01695c05a550468fc11a3700e57c0395e00e5740793f01e4ec0793701e4cc0792d01e4ac0792701e4940585f01615c1083f0420dc1082701e07c07817 17 131071 7 127 11 2047 22 4194303
def cc_36_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb385aca87ab4ee94329f8b27c83976fa3fbc894d606bd79b01c5c26b4c584d15a2e1424d47528f64e386a4d41b31478b71c262f471ce154e455001540054021089024bb060640030 0x2a9680aa5602e93803a4d00e9140ba420225b80b96a0565980896202a5680a95600e518039450124f80993a0264d8049320324b80b92d01a074068150328f00796c0165900592c01e4a00792401648004e7e0139f40bd7e0175f405d7c01f5e405d750335c807d7103b5c004c6901318405c5a0171580cb7e05edf6de37c032dd40cb7202edb40cb6500e9f40ca7900e9d6dd27102a9a80aa6602e97803a5d00e9540ba520325f80b97d03a5f00997a0165e4059780265d80b9750265d00b9720165c40597002a5a80a96600e558039550125380994a0265180494202e4e80f9360324b80b92d01a1f40687501a074068150131e80cc7601f1b804c6a01719804c6202edf805b66012d5804b4605e9e813a760469b803a6d00e99411a6200e93413a4900e91404a4104e8e41197a05e5d80396600e5940495e012568049560125480494e0125340494c012528059490165200494603a5140e94401250804941012500059390224e01392e0464b40484d01a1143703501a074068150335e80cd7601f5b805d6a01759807d62012d7804b4e05e9e817a760469b803a6d00e99411a6200e97418a5900e95418a510465e81797600e598039650625780e95d03a5700895a016564059580225580e95502255011952016544059500125380994a026518049420624b81192d01a1740685501a0740681503a570099540165400be7902f9c403b7d00edd803b7500edd003b6e00edb403b6600ed9403b6402ed8803b5e874d6803b566acd4817b4a00ed180ba7d02a9e80aa7602e9d40aa7400e99803a650129780ba5a03a95804a5202e9280ea4600e8f80ba3d00e5d80397501e5b80c96d03a5b00596a0165980b965016590079620125780c95ab64558049520325281794601e4a80a92901e4a00b9260164880a9210164801483d00e0d40682d01a0940681d01a0540ad6b02f5a405d6702f5840ac6b02b19c0bc5f01716c05c5702f14c0ab6702ed7c05b5705ed3c17b4702e9b405a6b02a99c0ba6500e95c03a5600e9540ba4f01692c0ba4701690c05a3b02e8dc0396700e5980396502e57c0795e0325740595b01655c0b95502a54c0795203253c0a94b03251c0a94302a4ec0c93702a4ac0792a02e49c0b92601648c0a86702e17c0585706e13c1b84705e0dc0582f02e09c0a81f03205c03d6f00f5b80bd6d00f1bc03c6b00f1a403c6700f18c07c6102b16c05c5700edbc03b6b00ed9c03b6302ad6c0ab5702ed3c05b4b016d1c0bb4300e9bc03a6702a95c0ba4f01691c13a3f05e8dc0396f00e5b80b96da9c5b00595b02a55c0394700e5180394502e4fc0593b02e4dc059330164ac0b92700e1bc0386702a15c0b84f01611c1383f0520dc1482701607c0b8170175bc05d6b01759c05d6300f1bc03c6b00f1a803c6702f19803c6300f17c05c5e00f1740bb6f02edac0bb6702ed8c05b5f016d6c05b57016d4c03b4f00ed2c03b4700ed0c0ba6f02e99c05a5f01695c03a4f00e91c11a3f0468dc0596f0165ac0596701658c0395700e5580395500e51c039460165169e1440164fc0593b0164dc059330164ac0592702e1bc0b86701617c0585700e13c038470420fc1083704209c0581f01605c05d6b0175a405d670175840ac6b02b19c05c5f01716c05c5701714c0ab67016d7c05b57046d3c11b4702a9ac03a6700e97c05a5b00e95c05a5300e93e1c24b00e91daa2430468ec03a3701659c0a966016594059570165580595501653c0494e01652c0594a01651c0994601650c049420164ec0593a0164dc089360164be9412e0164b68c12c02a19c0585f01615c1684f05a11c118370520bc0382701607c0581d016068058170160580681501a05005d6f0175b805d6d0171bc03c6d02b1ac03c6700f19405c5d02b16c05c570171540ab6f026db40ab6b012da40ab67026d940ab63012d840ab5b02ad5c0bb4f016d2c05b4702ed0c0aa6f0229b40aa670229940aa5702e93c05a4705e8fc17a3702a5ac0796900e59c0a96302e5840a95b02a5640395702e5440394f01652c0394702e50c0393f03a4ec0393703a4cc0e92b00e49c0a86f01a1b40a86701a1940a85702e13c058470520fc1483705209c0e81f00e05c05c5f02f16c05c5702f14c09b5f012d6c09b57012d4c09b4f012d2c05b47012d0c08a5f02296c08a5702294c08a4f01692c05a4701290c05a3b0228dc04a3300e57c0e95b00e55c0b95300e53c0594b00e51c0e94300e4fc0993b00e4dc0493300e4bc0892b00e49c0892302e17c0d85703613c058470120fc098370220bc0882703607c038170175bc0bd6b01759c0bd630271bc09c6b02b1a809c6702719809c6302717c04c5e01716c03c5a00f15c03c5601314c04c52026dbc04b6b026d9c04b63026d7c04b5b016d6805b57016d5804b53016d3c05b4e016d340ba6f05699c0ea5f01695c09a4f02693808a4db4893009a4702291409a420128fc09a3700e5bc0e96b00e59c0b96300e57c0595b00e55c0e95300e53c0394d02652c0794900e51c0394502650c0e94100e4fc0993b0264e4039370124cc0e93103a4ac0392702e1bc1286703a17c0585702613c0684d02611c068450120fc0983704a09c0e81f00e05c05d6f02f5ac05d6702f58c0bc6f03f1ac0fc6702f18c0ec5f01716c05c5703b14c08b6f022dac0ab6a022d9c08b66022d8c03b5700ed5808b4f012d3808b4b026d2808b47022d1808b43012d0805a560168f80396f03a5ac0396702e58c0395f00e55c0e95300e53c0e94b00e51c0e9430224ec079390224a40b86f03619c0d85f01615c0d84f03611c0883f01a0f40883701a0d40d81f00e05c05d6f01f5ac05d6701f58c0bc6f0331ac0cc6702f18c07c5f01716c05c5701f14c0bb6f032d9c07b5f016d5c13b4f062d1c03a6f00e9b803a6b00e99c03a6302e98803a5f00e97403a5b01696803a5700e95803a5500e93c03a4b00e91c03a4300e8ec03a3701e5bc0796b01e5a80796702a5980796300e57c0395e00e5740794f0125380794b01e52807947026518079430125080793d01e4ec0793a01e4dc0893601e4d51f13400e4bc0392e0164b40b86f03219c0785f01615c1084f04211c1083700e0bc0382701e07c0681d01e05c068150175bc0bd6b01759c0bd6302f1bedf46bb7119c0bc6303b17c05c5b01715c0ec5302edbc17b6703ad7c05b57b6cd3eda34700e9bed826bb5c9a803a67b589980ba6300e97ed525e00e97403a5700e9540ea5397494803a4f86c92c03a476a490d5223b00e8dc0b96f0165aed416a02e59ed316601658c0395700e5580395503a53c0494e01652e0e14a03a51ed114601650c049420164ed4213a03a4ded013603a4becf12e9744b40b86f3e019c0e85f01615cb504f20411c360370520bc0382701607c0681d03a05c068150175b40ad6b02b5a405d670175940bd6100f19c03c6600f19405c5b01716805c570171580ac5302edb40ab6b02ada40ab6702ad940bb6102ed7c05b5b016d5c0bb5302ad3c09b4d02ad2c04b4902ad1c09b4502ad0c04b4102e9b40aa6702a9940ba5f01695c0aa4f0229340aa4702291413a3f05e8dc0396d00e5ac0396900e59c0396500e5840395f00e56c0395700e54c0394f00e5340394700e5140394300e4fc0393b00e4dc0393300e4ac0392702e1b40a86702a1940b85f01615c0a84f01a1340a84701a1141383f05a0dc1682700e07c0381702f17c05c5b01715c0ac53032d7c05b5b016d5c0cb5302ad3c0bb4b02ed1c0ab4303297c05a5702a93c0ba4704e8fc18a3700e57c0395b00e55c0395300e53c0394b00e51c0394300e4fc0393b00e4dc0393300e4ac0392703217c0585702a13c0b84704e0fc8003707209c0381f00e05c0eb5f016d6c05b5703ad4c0ea5f01695c13a3f0628dc0395f00e5780395b00e55c03953a7c5480393f00e4ec0393700e4cc0392b00e49c0e85f01615c1383f1fc0dc1c82700e07c038170131a804c6900f19803c6101f17805c5a01715807c52012da404b61016d6805b5600ed2403b4102e9b40ca6502293408a4502a5a80396600e5780395902e5480395100e5340394900e5140394101a1340684500f1b815c6a00f19808c6202b16803c5902b16003c5600f14403b4e02ed3409a4d00e92403a450129040a95a00e5580394e00e5340393e00e4e40b93200e4c40384e01a1340d84c00e114038420139f804e7d00f5f803d7d00f5f009d7a00f5e409d7800f5d803d7500f5d00cd7200f5c6ca57002b5a803d6902b5a003d6600f58405c7d01f1e405c7501f1c403c5e02f17404b69012d8409b5d00ed6403b55012d4405b4a016d180ca7e05e9f6c927c0329d40ca7202e9b40ca6503e97403a5500e5f40397900e5d40397102a5a80396600e5780395d00e5380394902e5080394101a1f40687500e1780685db001700385500e14805d6f02f5ac05d6702f58c09c6f0271ac09c6a02719c0ac6602718c04c5f01317805c5b01716805c5701715809c5301314809b6f012dac09b67012d8c09b5f012d6c05b5a016d5c05b56012d4c03b4700ed1803b4502e9bc15a6703a97c05a5702693c08a4d02691c08a450128fc09a3700e5bc0396b00e59c0396300e57c0395b00e55c0395300e53c0394d00e52c0394900e51c0394500e50c0394100e4fc0393d00e4ec0393700e4d40393300e4ac0392702e1bc1286703a17c0585702613c0684d02611c068450120fc0983704a09c0381f00e05c05d6f02f5ac05d6702f58c08c6f0231ac08c6a02319c0ac6602318c05c5b0171680bb6f03edac0fb6702ed8c0eb5f016d6c05b5703ad4c08b4f022d3408b4b012d2408b47026d1408b43012d0405a5600e91808a3e00e5bc0396b00e59c0396300e57c0395b00e54c0394f00e5340393f00e4ec0393700e4cc0392502e1bc0d86703617c0585702213c0684d02211c068450360fc0d83700e07c0381702b5a2c415c00f16c03c5900f15c03c5102ad6c0bb59016d5c0bb5102ad2c05b4702ed0c0aa5b02a95ec524f04e92ec324704e90c0ba3f0168ec05a3702e8cc0a95705e53c1794702e4fc0593704e4bc1792702a15c1b84f06e11c0b83f0160dc1382f06e09c1781700f5ac03d6900f59c03d6102b1ac0bc6901719c0bc6100f17c03c5e02f1740ab6b02ad9c03b5f00ed6c03b5700ed4c0bb4f016d2c05b4702ed0c0aa6700e97c03a5702e93c05a4704e8fc17a3700e59c0396600e5940395f00e5780c95db085700b94f01e5380594b01651c0a94301e5080c93f02a4ec0c93702a4cc0a92b03249c0a86700e17c0385e00e15c0385202e13c0584704e0fc1b83705e09c0a81f03205c04d6e0135b406c6d01b1a406c6501b18405b6d01eda405b6501ed8404a5901294405a3a0168d80c96e0365b40d96c0325940c96202e5740c95500e1b40386900e1940386101b17c06c5b01b15c06c53016d7c0bb5b016d5c0bb53016d3c05b4701ad0c0ba5f04e96ec025702e94c06a4f01a92c06a4701a90c0ea3f0168ec05a3703a8cc0b95f03655c0694f01a51c0d93f0164dc0d92f03649c0385f00e16c0385700e14c0384f00e11c0384300e0fc0383b00e0dc0383300e0bc0382b00e09c0382300e06c03817 18 262143 7 127 11 2047 22 4194303
def cc_36_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x978da3ebf89eba208e8604605267f049ec9f7747dce9d6c8e5af856925983435d471573c504b1263645090f1463ac30dc9d314bc9d5025e2c8a1b200506a2c132ec3e1d065280032 0xf9f80be7d00f5f805d7d0175f003d7a00f5e403d7800f5d803d7500f5d003d7202f5c70057002b5a80ad6600f1f805c7d0171f003c7900f1d403c7201f1c6ff470056df403b7900edd404b71062d7404b5902ed5404b51032d340bb4500e9d803a7402a9980ba5e02e93813a3e00e5a40396100e5740395900e554039510165280394600e4940687d00e1d40685d01a1541482500f5bc03d6ebb55b403c6fc1d1b403c6b00f1a403c6700f19403c63c151840ac5b02b15c03b6fc10db403b6b00eda403b6700ed9403b63012d840ab5b02ad5c0cb4f04ed2f02347032d0c03a6fc049b403a6700e9940aa5703293efe24704e8fc18a3700e56c0395900e5440394f00e52ed614a00e51c0394600e50c0393f00e4ec0393700e4cc0392b00e49c0386f01a1b40386700e1940a85703213c1484704e0fc8a03707209c0381f00e05c07c6f02f1ac0bc6701f18c07c5f02f16c0bc5701f14c07b6f02ed9c07b5f02ed5c17b4f05ed1c03a6f01e9b80ba6b00e99c07a6301e98803a5f01e97803a5d02e96c03a5700e95407a5301e94803a4f03a92c03a4703a90c0ea3b00e8dc0596602e5580a92e01e1bc0b86701e17c0b85705213c148470520dc0e82f00e09c07d6900e99407a5e01e9480795e01e57005956bcc5501594e0225180493e0264d80c92e01a05407d690131780bb5a02ed5805b450329740ba5502293408a4501e5780795200e5340a94900e5140a94101a1340684501f9e404d6e0135b40bc6a0131a40bc660131840bc5602f1540cb6d02ed940cb5d032d680cb5605ed56fb35400e9d407a6e01e98803a5d03a96403a550329440796e01e5b005966bc85900795e01e5700c956be85500494e0265180f9360324b80685d01a1540681501f5a404c5d0131680bc5601315407b5e012d3808a3d0228d40396501e5780795200e4f40a93900e4d40493101a0f40683501f9e404d6d0135a80bd660135940bc6e0131b404c5e01317404b4d05ed1403a7501e9b807a6200e9340ea4900e91404a4101e5b805966012578049560125380494c01251af814403e4d80c92e0121340684501a05417e790331b804c6a02f19804c6202ed9804b56012d1803a7504e9b817a6200e93413a4900e91404a4104e8e41796e0465980495e012570049560565500494e012530049460565101392e012134068450e40d40681505f9e40cd6e02f5a80bd6603358804b5e012d3803a7505e9b817a6200e97418a5900e95418a5105e5b8119660625781895c022558089540125380494c026518099440224d01892e01a1740685501a05407b5f01ed7407b5b01ed5c0bb5501ed4c07b4f01ed3407b4b012d2407b47026d1407b43012d0407a5f01e97407a5702e95407a4f01e93407a4702291417a3f05e8dc0395f01e56c0b95900e55c0795301e5440394f00e5340794b02e5240394700e5140794301e5040393f03a4ec0393703a4cc0e92b00e49c0785f01e1740785702e1540784f01a1340784701a1141083f0420dc1082703a07c038170171640594e0165080584e01610805d690171780cc5d012d6404b51016d1805b4502297405a550329340ca4a03291811a45bcc9100595e0165480e9490325040585e0161480684d01a11405d690171a405b5f026d7405b5b012d6405b57016d5405b53012d4405b4fbc8d3405b4b016d1c05b45016d0c05a5f02297405a5701695405a4f04693405a4701691411a3f0468dc0395f0165780395d01656c0595900e55c0395501654c05952a505468c15000e53c0594e01652c0594900e51c0594301650aa514100e4fe1f13b00e4ddae1330464ac0392701617c0585e01a1740685c01615c058550161480584f38413405847016114b703f21c0dc1182705207c03817026d3c04b4b026d1c04b4302293c08a4b02291c08a4300e53c0b94b00e51ea414300e4fc0993b00e4dc0493300e4bc0892b00e49c0892303613c0b8470120fc098370220bc0882703607c0381702717c07c5e02716c05c5a02715c05c5602714c07c52026d7c04b5b02ed6809b57026d5804b5305697c0ba5702693c09a4e022936f024c02691c08a4502690804a3f0568f409a370268d40395f02e56c03957a8854c0394f00e5340994b0265240394700e514099436885040393f0264ec0993900e4dc049336b44c41592b00e49c1285f02e15c0984f01a1340984701a1140483f04a0f4098370260d41282704a07c0381703f17c0bc5b02f15c0fc53022d7c07b5e022d6c05b5a022d5c05b56022d4c07b52022d3c04b4e022d2c09b4a022d1c08b46022d0c04b4202295808a4600e57c0b95b00e55c1795300e53c0f94b00e51c0f9430224ec089390224a40d85f02e15c0d84f03611c0883f01a0f40883701a0d40882503607c0381702b5a40cc5f02f16c0bc5703314c0cb5f02ed5c13b4f062d1c03a6500e97c03a5b02e96803a5700e95803a5300e93c03a4b00e91c03a4300e8ec03a3700e5940a95f01e5780a95b0165680a9570165580a95301e5480a94f0125380a94b0265280a9470265180a9430125080a93b0224e80a9370224d80c85f02e15c1384f05a11c1683700e0bc0382702a07c0681d02a05c06815bf15a6f945f02f16c0bc57bdd14c17b5f02ed5ef634fbd4d1c03a6500e97ee125e02e96c03a57a8494ea025200e93e1e24b00e91dac24354c8ec03a37bd057af115601253aef146bb84daed12e37c17c0b8572d813c850470e00dc2302f00e09c0681500f5bc03d6e00f5b407c6b01f1a40ac6701f18c07c6101f16c07c5902b15c07c5102adbc09b6d02adac04b6902ad9c09b6502ad8c04b6102ad6c0ab5701ed3c0bb4b02ed1c07b4302a9bc08a6d02a99c08a6502a95c07a4f02e91c13a3f0628dc0396f00e5b80396d00e5b00396b00e59c0396500e5740395b00e55c0395500e53c0394b02e5280394700e5180394300e4fc0393b00e4dc0393300e4ac0392702a1bc0686d02a19c0686502a15c0784f02e11c1383f05a0dc1682700e07c0381701f1a403b6d00eda409b6500ed8408a6d0229940396502e5280394601a1b40686501f5a405d6500f1a403c6800f196ea46402f17803c5d012de40cb6500ed3404b49026d1403b410329d417a6500e9340fa4500e5a40396502e5680395900e5580395100e5180394501a1940384d01a1140be7a0179d807d7a0175d804d6e0135b403c7a02f1d805c6e00f1b6b746c01717803c5d02ede80bb76016db807b6d016d7804b59016d4804b5100ed3404b49026d1403b410469b405a6501e97405a5500e9340fa4500e5f80b97200e5b40396900e594039610165680395900e5580395100e5180394501a1b40586500e134068450275bc09d6b02b5a809d6702759809d630331bc07c6b03319c07c6301317c04c5d01f16c07c5902715c04c5501f14c07c51026dbc04b6b032da809b67026d9804b6300ed7c03b5e00ed7407b4f01ed3804b4b026d1c04b4301ed0815a6f03299c09a5f02297409a5702295407a4f05691c04a3f0268dc0396f00e5ac0396700e58c0395f00e5740395b00e5640395700e5540395300e5440394f00e52c0394700e50c0393f00e4f40393b00e4dc0393500e4cc0392b00e49c1286f03219c0985f01a1740985701a1540784f04211c0483f0260dc1282700e07c0381701f1a409b6d012da409b65012d8413a3e00e5940b94a00e5180686d01a19407d6901759403c6900f1a003c65b991900bc5e00f1740cb75012da418b6500ed3404b49056d1403b4104e8f80396900e5940b95a00e5640395600e5440394600e5140686500e1340684502ed9805b5e04ed380aa6a02a99804a4e02692809a4601290803a3500e8d00396e02e5880595a00e5580393500e4a41083501a0b40682502f9e805e7601f5e805d7600f1e80bc760171b803c6db911b005c5e00f17418b6d012da405b65012d8407b5d016d5403b4d012d2415b4500ed040ba760169b805a5e00e93803a4c04e8f80397e02e5c80396900e594039610165680395900e5580395100e5180394500e4940686d0161940384d01a114108250235bc08d6b02b5a808d6702359808d630331bc07c6b03319c07c6301f16c07c5903edbc0cb6b032d9c0fb63022d7c09b5d022d6c04b59022d5c08b55022d4c04b5101ed3c0fb4b03ed1c07b4302299803a5e01e93808a3e00e5bc0396b00e59c0396300e55c0395500e52c0394700e50c0393f00e4ec0393700e4cc039250361bc0c86702217c0685d02215c0685501e13c0d8470360fc0d8370220940381f00e05c07d6900f1a403c5f02f17803c5d01ed7c0bb5b02ed5c07b5300ed3c03b4b00ed1c03b4301e97c0ba5700e93c03a4704e8fc17a3701655803946b085100785f02e15c0384f00e11c1383f06e0dc178270335bc07d6b03359c07d6300f1bc03c6b00f1a803c67bad19803c6300f17ecf45e00f176e936f032dac0cb6704ed8c07b5f04ed6ee835701ed4c03b4f00ed3403b4b012d2403b47b9cd1403b4300ed06e526f03299c07a5fb8c95c03a4f00e93403a47b8891413a3f0628dc0396f00e5b80396b00e59c03963b845880395bb545680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392b00e49c1b86f03219c0785f04215c0384f00e1340384701a1141383f20c0dc1c82700e07c038170135f404d750135a805d6602f1d804c7501f1b804c6a01719804c62012d3417b4502a9e80aa7602e9b803a6d00e9940ba6200e93413a4900e91404a4102a5e80a97600e598039650125780495a012558049520125380494d0125300494a016524059480125180b94503a510049420125040494002e4e80f9360324b80b92d0121340684501a07406815 18 262143 7 127 11 2047 22 4194303
def cc_36_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf700fb803d70beb01e958f4807a303bbacdc82edc13298b71c6add656a0a8959244191024860640071e0486123cacda482afc54dd41d338a882471a169a050c814280014 0x3a64032db31d16c0165900493c0564d00494cc7d9e71e6710131e80ac760331b804c6a02f19804c62c70d9804b56012d1803a7d00e9d417a6a04e99803a4d04e92403a4501290413a3900e5d803975c585b81196a04659a9c1620125780495a012558049520125380494d0125300494a02a5240a94801251b1b1450565100494201250404940c304d408934012134068450ec0d40681d01a0540396400e99319679c619c40ad7a02b5d80cd6e02f5a80bd6603358804b5e012d3803a7d00e9d417a6a05e99803a5d06296403a550629440397600e5d71516e0465a811966a6c5881895e0625741895c0225680a95902256008956c34554089540625480a95102a5400494e026528099460125080685d01a1540681d01a05407b5c012d6015b54012d4008a5401f17018c5802315007c5001f5ac07d6a01f59c0ad6600f1ac03c6a01f19c03c6601f17c07c5e01f1740ab6b02ad9c07b5f01ed6c07b5701ed4c07b4f01ed3407b4b012d2407b47026d1407b43012d040aa6701e97c07a5701e93c07a4d01e91c08a45c588ff1523702a5ac0396700e57c0795b01e5680e95900e55c0795601e54c0795100e53c0394d01e52c0794a00e51c0794600e5140393f03a4ec0393703a4cc0e92b00e49c0a86701e17c0785701e13c0684d01e11c068450420fc1083704209c0e81f00e05c05d6b00f5a805d6900f5a003d6700f59805d610171ac0ac6a0171a405c6701719805c6101717c05c5e0171740ab6b02ad9c05b5f026d7405b5b012d6405b57016d5405b53012d4405b4f016d2c05b47016d0c0aa6701697c08a5d01695c05a5501693c05a470468fc11a3702a5ac0396700e57c0395d00e55c0395501654c0394f01652c0594900e51c059430325040393f8884ec039376cc4cc1192b00e49c0a86701617c0685d01615c0585501613c0584706e0fc1b83704609c1481f00e05c0ae790339c404d7a02b5d803c7a00f1d80cc6e0131a80bc6601318804c5e01317404b4d062d1403a7d00e9d40ca6a03299813a5901294403a4d00e9140397600e5d40c96e02a5a80c96602a5880495a02a5640a95801255804952012544049500125180a9450265100a93a03e4d80484d01a1140a81d05a0540494c0224d00ae790339c403d7a00f5d80cd6e02f5a80bd660335880ac7a02b1d80ac5e02b1771135dc34d5403a7d00e9d40ca6a03299803a5d00e956212496c89040397600e5d40c96e02a5a80c96602a5880495e0125740495c0125380994a02a524099480125080a94102a5000a93ac2c4d80685d01a1540a81d05a0540ad6b02b59c09c6b00f1a803c6700f19809c5f01f17809c5b01716809c5701715809c5301f14804b6b02ada809b67026d9809b5f012d6c09b57012d4c09b4f026d3809b4d02a99c0ca5f05695c09a4f02293409a4702291404a3f0268dc0a96b00e59c0395fb6456c0395703254c0394f00e5340394700e5140994300e4fc0993b0264e4039370124cdb11310564ac0392702a19c0c85f04a15c0984f01a1340984701a1140483f0260dc1282704a07c0381702ad100f95c026550049380625700ab4802a52004940012d7009b48012d0008a5c02b9e40ce7100f1d80cc6e02f1a80bc6603318804c5ec3916b0d4560131480ab76032d9b0c35e02ad3803a7d00e9d40ca6a0329995523900e5d8039750325b80a96a0325980a96203e5780a95ac2c5580a95202a4e40893801a1340684502a0740d81502b5ac0ad6702b1ac0ac6703317c0fc5b03f15c0cc5300ed9c03b66022d7c07b5e022d6c05b5a022d5c05b56022d4c07b52022d3c04b4e022d2c09b4a022d1c08b46022d0c04b4202299808a5602293808a3e00e59c0395f05e56c0395703254c0394f03e52c0394703e50c0892902a19c0c85f03615c0d84f03611c0883f01a0f40883701a0d40d81f00e05c0ad6bcad5a40ad67ca95840ac6b02b19c0cc5fc9d16f2445703314c0ab67032d7f20357c68d3f1734700e9b403a6700e99403a5fb6096ed725a00e95ec125603294c03a4f88092c03a476c090d5423b00e8dc0396700e5980396503257f1415e02a56ed415a03255f1315602a54e99152c4853c0494e02a52e1114ac4051f0f14602a50c0494202a4ed4613ac284df0913602a19c0c85f06e15cb804f23011c3a0370900bc0382702a07c0681d05a05c068150175ac05d6a01759c0ad660171ac0ac6a01719c05c6600f15c03c5600f1540ab6b02ad9c05b5f016d7405b5b012d6405b57026d5405b53012d4405b4f016d2c05b49016d1c05b43032d040aa6701697c05a5d01695c08a5501693c0ca4d01691c05a450468fc11a3700e5ac0396700e56c0395900e55c0395300e5440394f00e5340394b00e51c0394500e50c0393f00e4ec0393700e4cc0392b00e49c0a86701617c0585d01615c0685501613c0584704e0fc1483704609c0381f00e05c07c5b01f15c08b5b022d5c03b4f00ed1c03b4302a96c0aa5701e93c07a4b01e91c07a430228fc08a3b0228dc08a3300e56c0395700e53c0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392b00e49c0392302a15c0784f01e11c0883f0220dc0d82f03609c0381f00e05c07d6b01f5a807d6702b59807c6b01f1a807c6702b19803c5f00f17803c5d02adac0ab6701ed7c07b5b04ed6407b5701ed4c07b5101ed3c07b4d01ed2c04b4901ed1c09b4501ed0c04b4102a99c07a5f01e97407a57bfc95407a4f01e93407a4a01e91c07a460229170624404e8fc18a3700e5ac0396900e59c0396100e57c0395d00e56c0795a00e55c0395600e5540395300e52c0794a00e5240394700e5180394300e5040393f00e4ec0393700e4cc0392b00e49c0a86701e17c0785701e13c0684d01e11c068450420fc1083704209c0381f00e05c09d6b0275a809d6702b5980ac6b02b19c09c5f01717409c5b01f16409c5701715409c5301f14404b6b02ada809b67026d9803b5700ed5803b55026d3c04b4b026d1c04b4302a99c09a5f02297409a570229540ca4f05691c04a3f0268dc0396b00e59c0395b00e5640395700e54c0395100e53c0394b00e51c0394300e4fc0393d00e4ec0393700e4d40393300e4ac0392702a19c0985f01a1740985701a1540c84f04a11c0483f0260dc1282700e07c0381702b1a80ac6600f17804c5a00f15803c5202ada80ab66012d6404b5101ed3403b4900ed1403b410329740ba5502293408a4500e5a4039610165680395600e5240394101a1340684500f9f80be7d00f5f805d7d0175f003d7a00f5e403d7800f5d803d7500f5d003d7202f5c70357002b5a80ad660171f403c7900f1d407c7101317804c5d026df403b7900edd404b7102ada80ab6602ed780cb5d02ed3804b4902ed0804b4103e9f403a7505e9740ba550329340ba4500e5a40396100e5740395900e554039510165280394601a1f40387501a174068550235ac08d6a02b1ac0ac6702317c05c5d02316c07c5902315c05c5502314c07c5102adac0ab67022d7c08b5d022d6c04b59022d5c09b55022d4c04b51032d3c0fb4b03ed1c0cb4302299803a560228f80396b00e53c0394b00e51c0394300e4fc0393b00e4dc0393300e4940a86702217c0685d02215c0685503213c0d8470360fc0d83700e07c0381702b1a80ac6600f17809b4d012d2409b45012d040aa6600e91803a4404e8f80396900e5840595a00e5580394900e5040392501a1340684502b5a80ad6602f17807c5d012d6404b5101ed3409b4502a99807a5e00e91813a3e00e5a40396100e574039550165280394600e49410825 17 131071 7 127 11 2047 22 4194303
def cc_36_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24aea0e718718b02c40361c0b0d038209c10060802fc1161b9a1de4a6d21b70f3356ed5b387d78489a4441d69e650dd2c51ba2801918505372260711c28703c016e0001 0x12d380ba6e02e98805a5a01695809a4a0269180a96a02a5980395e0165680595600e5480394e0265280994600e5080592e0164b40681d01a05405d6f0175ac0ad6a01759c05d6601758c05c6f0171ac05c6701718c05c5f01717805c5d026dbc04b6b026d9c04b63016d7c05b5e026d7405b4f012d2c04b4301697804a3e02e5bc0b96b02e59c0b96301657c0395d01656c0595901655c0395501654f3e15101653c0594b01651c059430124fc0993b0264dc0493302e1bc0b86701617c0685d01615c0585501613c058470120fc0983703607c0d81701f5bc07d6b01f59c07d630271bc04c6b02719c04c6301f17c07c5d01316c07c5702715407b6f01edac07b6a01ed9c0ab6601ed8c07b5f01ed7807b5d012d3c04b4e0325bc0c96b03259c0c96301e57c0795b01e55c0795301253c0994b02651c0494301e4fc0393d01e4ec0e93901e4dc0393501e4cc079310321bc0c86701e17c0785701213c0984701e0fc0683d01e0dc0683503607c0d8170325a00c96401e5b00596401e5700b95802e5500795001e5700592400e5b003a7cce49c33817c0165e0059740625c00795c0165500d87c01316009c54022d533625800e95018958cd45500d854ced5bf3a56bcdd59f345630271bc04c6b02719c04c6302717c04c5b02715c04c53012d3803a6f0629ac03a6706298c03a5f06296c03a5706294c03a4f02692c09a4a00e91c09a460625bc1896b02a5a81896702a5981896306257c0795e06256c0595a06255c0595606254c0795200e53c0394e0224bc0892e0224b40d86f03619c0d85f03615c0484f02611c0d82f00e09c0d81f01a0740d81701a0575456fd4d5af4b567d1958c08c6f0631af4546a02319f4246606318c08c5fd0117818c5bcfd16808c57cf515818c53cf114809b6f012dac09b67012d8c09b5f012d6c09b57012d4c04a4e0128f81896fc5c5ac18967bd458c1895fb6856c18957aa054c1894f00e5340894b4e45240894700e51418943ccc5040493f0264ec099370124cc0d86f03619c0d85f03615c0d84f01a1340884701a1140483f0260dc0d81f03605c07b5f01ed6c07b5701ed4c07b4f01ed3407b4b012d2407b47026d1407b43012d0407a5f01e95c07a4f01e93407a4702291413a3f05e8dc0396900e57c0395d00e56c0395700e5540395300e53c0394d00e52c0394900e51c0394500e50c0394100e4fc0393b00e4dc0393300e4ac0392701e17c0785701e13c0684d01e11c068450420fc1083704209c0381f00e05c05b6f026db405b6b012da405b67016d9405b63012d8405b4f016d2c05b47016d0c05a6f0229b405a6701699405a4f01691c11a3f0468dc0396f00e5b80396d00e5b00396b00e5a40396700e594039630165880396100e53c0394e00e5340394b00e51c0394500e50c0594200e4fc0393b00e4dc0393300e4ac039270161bc0686d01619c0586501613c0584704e0fc1483704609c0381f00e05c09c6f0171b409c6b01f1a409c6701719409c6301f18409b4f012d2c0bb4a026d1c09b46012d0c09a6f0229b409a670229940ea4f02e91c04a3f0268dc0396f00e5b40396b00e5a40396700e5940396300e5840394f00e52c0394700e50c0393f00e4f40393b00e4dc0393500e4cc0392b00e49c0986f01a1b40986701a1940e84f02e11c0483f0260dc1282700e07c038170231bc05c6d0231ac07c6902319c05c6502318c07c61022dbc09b6d022dac04b69022d9c08b65022d8c04b6103ad3c0bb4b02ed1c0eb4302291808a3e00e59c0396500e53c0394b00e51c0394300e4fc0393b00e4dc0393300e4940886f01a1b40886701a1940d84f02e11c0d83f0360dc0381f00e05c06b4f01ad2c06b4701ad0c06a4f01a92c06a4701a90c0ea3f02e8ec0ba3703a8cc0694f01a51c0d93f02e4dc0d92f03649c0384f00e12c0384700e0fc0383b00e0dc0383300e0bc0382b00e09c0382300e06c03817cc516730455012d672f35503ad3c0bb4b02ed1c0eb43cb89540ea4f02e91c13a3f0628dc0396900e5540394f00e5380394b00e51c03943a985080393f00e4ec0393700e4cc0392b00e49c06855cb41500e84f02e11c1383f23c0dc1c82700e07c0381701f1bc0bc6b02f19c07c6301f17c0ac5b02b15c07c5301edbc0bb6701ed7c0ab57c7cd3f1934700e9bc0ba6b02e9a803a6702e99807a6300e97c03a5d02a96c0aa5a00e95c0aa5600e95407a5300e93c0ea4b00e91c0ea4303a8ec03a3701e5bc0a96d02a5ac0596a02a59c0596602a5940796300e57c0395d02a56c0595a02a55c0a95600e5540395401e54c0a94f02a52c0a94702a50c0a93b02a4dc0786f02e19c0785f02a15c1484f05211c1483703a0bc0382702a07c0a81702b5b807c6f02f1ac0bc6701f18c07b6f02ed9f1e34fc60d1c03a6f02e9ac0ba6a00e99c0ba6601e98c03a5500e95003a4f03a92c03a4703a90c0ea3b00e8dc0796f02a5ac0596a02e59c0596601e58c0c95503253c0a94b03251c0a94302a4ec0c93701e1bc0b86705213c148470520dc0e82f00e09c0a81f03205c04c6a02b19803b6a00ed9807b5e016d6805b5601ed4804b4e012d2804b46012d0808a3d0228d40595a0165580393d00e4d40683d01a0d40bd6902f5840396d00e5940595a0165580386600e1940785e0161680585601e1480484e012128048460121080683e01a0e80683601a0c80c82a0360980be7902f9c404d7a02b5d80bd6e0135b404d6501358804c7d0131e80ac760131d40ac7402f19804c6501317804c5d012d3417b4500e9f403a750169a805a6600e93413a4900e91404a4100e5d80397501e5b80596a016598079620125780495a012558049520125380494d0125300494a02a5240a9480125180c945ca451004942012504049400324e80f9360121340484a01211806845ca01100681d01a0540a9740164b00a92000f5a803d6601317407c5901315407c5102ada80ab6601ed7404b5901ed5404b5102297408a5500e574039550165280594601a1740685502b9e80be7902b9e00ae7602f9c40bd7902f5c404d6e0135b40ac7a02b1d80bc6e0331b40bc5e0131640bc5201314417b6d02ed940cb5d02ed5403a7d00e9d403a6d02e9a403a65c9898405a5a0169580397600e5d40b96e0325b72516c0165a80a9690165a00596602e5940596402e5880a96102a5800795e0165680595601e5480494e026528099460125080c93a03e4d80686d01a1940681d01a0540cb540265700a95803e55009950012530099440229100a97400e5100592c02a48003d6a00f59807c59026d7404b59026d5404b5102a99b1d23e00e574039550165280594601a1740685502b9e80be7902b9e00ae7602f9c40bd7902f5c72346d0131a40bc650131840cc5d02f1540ab7602edb80bb5ec70d3803a7d00e9d403a6d02e9a403a65c8898405a5a01695803a3500e5d80397502e5b80c96dc845b00596a02a5a4059680165980b9650165900b96202a5840a96001e5780595a016558079520125380c94a056518049420324d40893401a1b40686506e0d40681d01a05403964 17 131071 7 127 11 2047 22 4194303
def cc_36_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3ecd1a0a89094401a043d0202791120b880603fa11e62ede2a6cc4b6601b300d8826bc135c059d22b72f59842cc016600ad0c4f0f216c4e8466a14281a0eaac3c72003c 0x175bc08d6b01759c08d630171bc0bc6b01719c0bc63012dbc04b6b012d9c04b63012d7c08b5e012d7404b5b012d5c04b55012d4c04b52012d3c04b4d012d2c04b47012d1404b430129bc04a6b0129a804a6703299804a6301297c08a5e0129774125c01296c04a5701295404a5301294804a4f01e93804a4d01292c04a4701291404a430129080b96fc705ac1396702e58c0895f01656c0895901655c08953d7c5441394f01652c05947aac50c0493f0124ec049370124cc0492f00e4b40492b01249c0392501248c0b86f03619c0885f01a1740585701a1540d84f01611c0483f0120dc0482f0120b40482701a0940d81f03605c0c9680325900795c02e5600b95401e5400492400e9f35b27004e5f0059780165d0159700361f004c5805715008b54d6496003a54056560139540361535d56fd715af5a567d6158c04c6f0131ac04c6701318c04c5f01316c04c5701314c03a6f04e9ac03a6704e98c03a5f04e96c03a5704e94c03a4f01293803a4701290c04a4204e5bc1396b02a5a81396702a5981396304e57c0795e04e56c0595a04e55c0595604e54c0795200e51c039460124bc0492e0124b40d86f03619c0d85f03615c0484f01211c0d82f00e09c0d81f01a0740d81701a0577756fdd95af70567dad58c04c6f0131ac04c6701318c04c5f01316c04c5701314c04b6f012dac04b6a012d9f69366012d8c04b5fda0d7804b5b012d6804b57d94d5804b53012d4b6126ed7895804a460128d81396fc685ac13967bd858c1395fb6c56c13957aa454c0494f01252c0494701250c0493f00e4f40493bd5c4e40493700e4d4049330124c5561290361bc0d86703617c0d85701213c048470120fc0483d0120dc068350f00940d81f03605c1895c0225600895403254011d7904759418c690331a008c6502319007c5e01716805c5601f14804b69026d9404a4e0128fb5516900e5940394d4fc52403945cec5040686501a134068450479f411e750475d811d7502b1e80ac7601f1b805c6a01719807c6201f17808c5d01f1700bc5a05f1640bc5802f15808c5502315007c5206314407c50026d7404b59026d5404b5101293804a3ec645e41797100e5741795900e5569b15100e5353e14900e5173a14101a1740685501a1340684500e9713d25800e9533925006257008958022550189500224d29224c01a1300795c0124d004a400475a411d6102b1a80ac6601f17805c5a01715807c5201293804a3ed4453750149d3c5174e141d344940684d01a11411e7e05f9f411d6904758411c7e0231f408c7c0171e811c790171e005c760231d405c740471c818c710631c00ac6a02b19807c5e01716805c5601f14809b7d012de409b75012dc404a4e0128f81197e00e5f41897c0465e4039750465cb52171d305c00394d4f052403945cdc5041187e01a1f40d87c01a1d41187201a1340684500e9713b25800e9533625003a570089580225501895001f17805c5a01715807c5201293804a3e03a5374914903a5174814101a134068450479d417d6e01f1b805c6a01719807c6206316418c5802315408c54012d6404b58026d5409b5402295004a4e0128fb18179d285674715800e5541895400e5353a14900e5173414101a1540d85401a1340684502b5ac0ad670271b409c6702719409c5f01316c09c5701314c08b67022d9808b6502ad7c07b5e02ad6c05b5a02ad5c05b5602ad4c07b5202a5ac0a96703257c0c95b03255c0c95301253c0994b02651c0494302a4fc0393d02a4ec1893902a4dc0393502a4cc0a93102a19c0c85f03215c0484f02611c0a83f01a0f40a83701a0d40d81f03605c04c5f022d7c08b5b022d5c08b5302ad2c0ab4701292c09a3f0128ec09a370128cc0895f02256c0895702254c0a94b02a51c0c93f0324ec0c9370324cc0492f0264ac0992701248c0885f02215c0a8470320fc0c8370120bc0982703607c0d81702a9a80aa660329780ca5202692809a4602a5a80a96601e5780595a0165580795200e5380994a026518039420224b80892d01a074068150235bc08d6e02b5b408c6f0171b408c6b01f1a408c6701719408c6301f1840ac5b02b15c08b6f022db809b6d012d6c09b4f012d2c09b47012d0c08a6ed109b00896f00e5b40896b0225a40896700e59408963d0c5840a95b02a55c0c94f03252c0c94703250c0493f0264ec099370124cc0886f01a1b40886701a1940a85703213c0c8470120fc0983703607c0d81701f17c07c5b01f15c07c53022d7c08b5b022d5c08b53012d3c09a5f01296c09a5701294c04a4b01e91c04a430228dc0c95f03256c0c95703254c0794f01e52c0794701e50c0893f0224ec089370224cc0492f0264ac0992701248c0c85f03215c0784f01e11c0883f0220dc0482f02609c0d81f03605c07d6f01f5ac07d6701f58c07c6f01f1ac07c6a01f19c0ac6601f18c07c5f01f17807c5d026dbc04b6b026d9c04b63012d6c07b57012d4c07b4701ed1809b4501e91b412440325bc0c96b03259c0c96301e57c0795b01e55c0795301e53c0394d01e52c0e94901e51c0394501e50c079410124fc0993b0264dc049330321bc0c86701e17c0785701e13c0684d01e11c068450120fc0983703607c0d8170175bc05d6b01759c05d630271bc04c6b02719c04c6301717c09c5d01715c05c5501314c05b6f016dac05b6a016d9c0ab66016d8c05b57016d5805b55012d3c04b4e0129380b96f02e5ac0b96702e58c0595f01656c0595701654c0494f02652c0994701250c0593f00e4f40593b0624e40593700e4d4059330164c40b86f02e19c0585f01615c0484f02611c0583f0160f40583a0160dc0583601a0d40683403607c0d817 17 131071 7 127 11 2047 22 4194303
def cc_36_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa182d02167b0d3b058e1f3ed09f10aeb9a6a17b3c299e00ce0266c0b104d5468a50a5280292053a1e8ca141c91a6d098764c0020ca894e449021f0b0d050209010000010 0xba7c02a9d00ca440225100b93c0169c00ba6002a5a00b9600324d00fa5c0269500fa440225100f93c0124b008b5c0125700994803e5000f9340175bc0bd6b01759c0bd6302f1bc0fc6bdfd19c0bc6303b17c05c5b01715c0ec53d7cd3803a6f02e9bb2226b00e99c0ba6302e98803a5f01696c05a5a00e95c05a5600e93c18a4b00e91c0fa4300e8d40b96fdf85ac0a96adf459c0a96602e58c0395f00e5780f94f01253b7c14b02652b7b1470265180f94301250a6013547c4d00592f0164b80592d02e1bc0d86703617c0585703613c0d8470360bc0382703607c0681d03605c068150175bc0bd6be515a805d67e415980bd630171bc0bc6b01719c0bc6302edbc0fb6be2cd9c0bb6303ed7f8a35d016d6c04b59016d5f3d35503ed4c04b51e24d3f8834d016d2c05b47e1cd140fb43e1899b8525ee1493b5e23e02e5bf2016bbf859c0b963e1057c0395d01656d4215901655c03955e0c54f7a151b8c53c0594b01651eae14303e4fe2313b7a04dc0f9334784940b86f03619c0d85f01a1740585701a1540d84f01611c0d83f0360dc4302503607c0d8170125300c948056510049400224d011d7904759404c6901319404b69012da004b65032d9007b5e012d6805b56012d4805a5601291804a36de05a40396500e4f75d13900e4d4049315704a4068650120f40683510809411e7d0479d411d760475d404c5d01316404c5501314404b7a02add807b6e012da805b66012d8807b5e012d7407b5c012d6804b59012d600bb56012d540bb54012d4804b51012d400ba6602e95808a5401291804a36c7c5e41797100e5741795900e5569c15100e4f75c13900e4d40493156c4a40685d01a1540483d01a0d44102500e9335b24800e91004a405688e00494c0565201594401250008938a488f00683ca484d011d6904758404b6a02ad9807b5e012d6805b56012d4805a5601291804a360124f774139dcc4d404931dc84a40483d01a0d4400250479f817e7d0475a411d610131f404c790131d404c71046df804b7d056df004b7a012de404b78016dd804b75016dd004b72012dc404b70012da80ab6601ed7804b5a016d5804b520469f808a7c01695804a460128d81197e00e5f41397c0465e4039750465cb75171dc45c00393dd684e4039350124c5591290461f80687d0361f0068750461c80483d01a0d43f02500e9335924800e91004a405608e00494c0565200e9440125000893803a4d007b5e012d6805b56012d480ba5601291804a360124f76e13903a4d404931db44a40483d01a0d43e0250479d417d6e01316404c5801315415c5401edb804b6a016d9804b62012d6404b58012d5415b5402e99808a5401291804a36c785e76f159db05600395504e5500393dd604e4039350124c55712901a1540d8540120f4068350f40940aa6a02a9980ca5e03294804a4a0129180496a0125980795e0165680595601e5480494e0125080a92e02a4b40681d01a05404d6f0135b804d6d02b1bc05c6d02b1ac07c6902b19c05c6502b18c07c6102b16c0ac57012d6c04b59012d4404b4f012d2c04b47012d0c0aa6ed109b00ca4602a5bc0396d02a5ac0a96902a59c0396502a58f6a16102a56c0a95703253c0c94b03251c0c9430124fc0493b0124dc0493302a1bc0686d02a19c0686502a15c0c84f03211c0483f0120dc0d81f03605c07d6f01f5ac07d6701f58c07c6f01f1ac07c6a01f19c0ac6601f18c04c5f01317804c5d012dbc04b6b012d9c04b63012d6c04b59012d5c04b53012d4404b47012d1407a5601e91b412440325bc0c96b03259c0c96301e57c0795b01e55c0795301e53c0394d01e52c0e94901e51c0394501e50c079410124fc0493b0124dc049330321bc0c86701e17c0785701e13c0684d01e11c068450120fc0483703607c0d81702e9b80ba6201696805a5601292804a4602a5a80a96600e5780495a012558039520125380494a01251804942d9c4d40592e0164b40681d01a05405d6f0175ac0ad6a01759c05d6601758c05c6f0171ac05c6701718c04c5f01317804c5d012dbc04b6b012d9c04b63012d7c04b5d012d3c04b4b012d2404b43012d040b96f02e5ac0b96702e58c0595f00e5740595b0165640595700e55405953d985440594f01652c0594701650c0493f0124ec049370124cc0b86f02e19c0585f01a174058570161540584f01611c0483f0120dc1f82503607c0d8170564d004b6d012d9404a6d01299405969d905840586e01a1b40686c0161940586202e9680ba5601656805956012528049460124e80493601a07406815d8d15404b65012d5404b4f012d2c04b47012d0c04a650129574425401293c04a4b01291c04a43d885641394f02e52c0b947ab050c0493f0124ec049370124cc0492f0124ac0492701248c0685503613c0b8470120fc048370120bc0482703607c0d81702e9b80ba6201696805a5600e8f403a35012528049460124f40493a0124db601350164b80592d01a07406815 17 131071 7 127 11 2047 22 4194303
def cc_36_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x970d24038898d21c1480cc9e93473cd1b23a654e9763e572cd509850e693798462f91880438550e0042624efb433d04b5b3268dc7d3a16520364607cb8082e01e0407010160c000b 0x2b5ac0ad6702b1ac0ac6703317c0fc5b05f15c0cc5302a9ac0aa6a00e99c0aa6600e97c0ca5e05e96c03a5703294c0ca5200e93c18a4b00e91c0fa4303257c0795e05e56c0595a05e55c0595603254c0795203e53c0494e05e52c0994a05e51c0994603e50c049420224bc0892e0224b40a86703217c0d85703613c0d8470360bc0382703607c0681d03605c068150331bfa346d0231af9c46902319f9046503318fa246102b16c0ac5703edbfa136d022dac04b69022d9f4236503ed8c04b61e80d740ab5b02ad5f9f355032d3c0fb4b05ed1c0cb43e189181796f00e5b40896b5185a40896700e59417963e785840a95b02a55c0c94f05e52c1794703250c0f93f8a04edeb13703e4cc0d86f01a1b40886701a1940a85703213c0d8470360fc0d83703607c0d81701f59c07c6702b19807c6501f17c07c5e01f1740ab6b02ad9c07b5f01ed6c07b5701ed4c07b4f01ed3407b4b012d2407b47026d1407b43012d0407a5601e9180a96b02a59c0795f01e56c0795701e54c0794f00e5340794b03a5240794700e5140794301e5040e93f03a4ec0e93703a4cc0a86701e17c0785701e13c0684d01e11c068450360fc0d83703607c0d81701f5a407d6102a9a80aa6601e97807a5289c9280ea4601e5a80796601e578079520125380994a0265180494202a4b80a92d01a0740681501f5bc07d6e01f5b407c5b01f16407c5102adbc09b6d02adac04b6902ad9c09b6502ad8c04b6102ad6c0ab5701ed3c0bb4b02ed1c07b4302e9180a96f00e5b40a96b02a5a40a96700e5940a963e6c5840a95b02a55c0794f02e52c0b94701e50c0e93f8984ec0e93703e4cc0a86f01a1b40a86701a1940a85701e13c0b8470360fc0d83703607c0d81701f5bc07d6b01f59c07d6301f1bc07c6b01f19c07c6301317c04c5d026dbc04b6b026d9c04b63012d6c07b5a012d6407b5701ed5804b53012d4407b4701ed180fb4501e95807a460325bc0c96b03259c0c96301e57c0795b01e55c0795301e53c0794b01e51c079430124fc0993b0264dc049330321bc0c86701e17c0785701e13c078470120fc0983703607c0d8170175bc0bd6b01759c0bd6302f1bc07c6b03319c07c6303f17c11c5e03f17409b6f012dac0cb6a026d9c0cb66012d8c07b5f01ed7807b5d01ed3c04b4b012d2404b43012d0405a4602e5bc0c96b03259c0b96303a57c0595b01655c1195301e53c0e94b03a51c079430124fc0993b0264dc0493302e1bc0c86703617c0585701e13c0d8470120fc0983703607c0d8170275bc09d6b02b5a809d6702759809d630331bc07c6b03319c07c6301317c04c5d026dbc04b6b032da809b67026d9804b6301ed7c07b5e01ed7407b4f01ed3804b4b012d0c07b4203a5bc0c96b03259c1796302657c0395d02656c0995902655c0395502654c0f95101e53c0e94b03a51c079430124fc0993b0264dc049330361bc0c86702617c0685d02615c0685501e13c0d8470120fc0983703607c0d8170335bc07d6b03359c07d6305f1bc0cc6b03319c0fc6301f17c0ec5b03b15c07c5300e9bc0ca6b0329a803a670329980ea6300e97c07a5e00e95c07a5301e94803a4f03a92c03a4703a90c0e96f0325ac0a96a03259c0a96603a58c0395700e5580e94f0125380e94b0265280e9470265180e9430125080792f01e4b80792d0361bc0c86701e17c0d85703613c0d8470360bc0382703607c0681d03605c068150335bc07d6b03359c07d630331bc07c6be711a80cc67e6919807c6305edbc0cb6b032d9c0fb6301ed7f9935d03ed6c11b57e60d5407b5301ed3f4034d03ed2c04b4903ed1f9734501ed0c04b41e1495b8524603a5bc0c96b03259c1796301e57c0e95b03a55c0795301e53c0394d03a52f9614903a51c0394501e50d4014103a4fe2513b03a4dc0f9330361bc0c86701e17c0d85701e13c0684d03611c068450360fc0d83703607c0d8170175b405d6701759405c6701719805c6502adac0ab6702ed7c05b5b016d5c0bb5302ad3c09b4d02ad2c04b4902ad1c09b4502ad0c04b4102a5ac0a96902a59c0b96102e57c0595b01655c0b95302a53c0394d02a52c0b94902a51c0394502a50c0a94103e4fe2413b7a84dc0f93302a19c0b85f01615c0a84f01a1340a84701a1140d83f0360dc0d81f03605c09c5f02715c05b5f016d6c05b57016d4c05b4b02657c0995b02655c0995302a52c0a9470164fc0593b0164dc0593302617c0985702a11c0583f0160dc0d81f03605c0aa6a02a99805a5e01696805a560169480fa4e03e9280fa4603e9080a96a02a5980395e0165680595600e5480494e026528099460125080592e0164b40d82d0360940681d01a05405c5b02ad6c0ab57016d3c05b4b016d1c05b4302a56c0a95701653c0594b01651c0594303e4fc0f93b03e4dc0f93302a15c0584f01611c0d83f0360dc0d81f03605c05d6f0175b80ad6d0171bc05c6e0171b405c5b016dbc05b6e026db79336c016dac04b69016d9c05b65016d8c05b62012d8404b6002ad6c0ab57016d3c05b4b016d1c05b430169b80596f0165b80396d00e5b00596b0165a40596700e5940596301658b92161e445800a95b02a55c0594f01652c0594701650c0f93f03e4ec0f93703e4cc0586f0161b80686d01a1b0058670161940586202a15c0584f01611c0d83f0360dc0d81f03605c04c6a01319807c5e026d7405b5a016d5809b55012d2404b4102a9980ba5e03293804a3e00e5378f14900e5178014103e4940684d01a1140f82500e9b382260e345b0059680165938016001e570059540224d004e7e0139f40bd7e0175f405d7c0275e80bd790275e009d760175d405d740335c80bd71e395c00ad6a02b59805c7d01f1e405c7501f1c404b69012d8409b5d012d6409b55012d4409b4d016d2805b46026d140bb440329f808a7c02a9980ca6402e9780ba4e0128f80397d0325e403975e305c40395d02e56403955dfc5440f92501a1f40687501a1740685503e09405d6f02f5ac05d6702f58c09c6f0271ac09c6a02719c0ac6602718c04c5f01317809b6f026db804b6b026d9c04b6302ed8804b5b016d6805b57016d5804b53016d1c05b46016d1409a46d0491004a3e02e5bf2316b06259c0b96306257c0595b01655eaf15302653c0394d02652c0f94902651c0394502650c099410124fc0993b0264e4099370124cc0f93102e1bc0d86703617c0585702613c0684d02611c068450120fc0d83d0260dc0983503607c0d81702f9e805e760175f807d7a0175d807d7201f1e80bc760171b807c6d0631b004c5e01317404b69016d9404b61016d6804b59016d5805b55016d5004b51016d1805b4502e9d805a6e01697807a5c01e91808a440128f80396d0165a40396503a5840795d0165640595501e5440394d03a5240394501e5040e92501a1b40586501e1740585501a1340684503e09405d6f02f5ac05d6702f58c0bc6f01f1ac0cc6701f18c0fc5f03f17815c5d026dbc04b6b026d9c04b63012d6c04b59016d5c04b53012d4405b47016d1805b4503299807a5e03e91804a3e02e5bc0c96b03259c0b96303a57c0595b01655c0f95301e53c0e94b03a51c079430124fc0993b0264dc0493303a4940b86f03219c0d85f01615c0784f03611c0483f0260dc0f82503607c0d8170175bc05d6b01759c05d630171bc05c6b01719c05c6301317c04c5e026dbc04b6b02eda809b6702ed9804b63016d7c05b5e03ed7405b4f016d3804b4b012d2404b43016d0804b4102e99805a5e01693804a3e02e5bc0b96b02e59c0b96301657c0595b01655c0595301653c0594b01651c059430124fc0993b0264dc0493303e4940b86f02e19c0585f01615c0584f01611c0483f0260dc0f82503607c0d8170231ac07c6901719c08c6302318408c5b02316405c5702314405b6f022db808b6b01eda405b67022d8c08b6201ed840ab5b016d5c08a6f0229ac04a6902299c08a630129840ba5d02a96c0aa5703295408a4f01692c05a4702290c0ba3f0328f405a3b0168dc0ba3502e8cc0896f00e5b40896b02259c0396502258c0a95b02a55c0894f01652c0594702250c0b93f0164ec0593702e4cc0f92f03e4ac0f92703e48c0886f01a1b40886701a1940a85702213c0584702e0fc058370360bc0d82703607c0d8170175bc05d6b01759c05d630171bc05c6b01719c05c6301edbc07b6b01eda807b6702ed9807b6302e9bc0ba6b02e99c0ba6301697c05a5b01695c05a5301693c07a4d01692c05a4701691405a4301e8fc07a3b0128e407a3701e8cc04a3102e5bc0b96b02e59c0b96301657c0595b01655c0595301653c0594b01651c0594301e4fc0393d01e4ec0793700e4d40793303a4bc0e92b03a49c0e92302e1bc0b86701617c0585701613c0584701e0fc0683d01e0dc068350360bc0d82703607c0d8170179f80be7a0179d80be7200f5e80bd760175b803d6d50d5b005c5903edb405b69016d940fb6100ed7404b5903ed5403b5103ad3405b450229d805a6e00e97803a5c01693808a3e00e5f80b9720165a8039690165a00396600e5940396400e5840395600e5540594a00e5180392500e4900d86d0161940385d01a154088250179f80be7a0179d80be7203f1b405c690171940fc6103f17405c55022dd805b6e016d7808b4e02e9f80ba7200e9b405a6a0169a405a6801699803a6501699005a5a01695803a350228d00b97a02e5d80396e00e5b40396c00e5780494e03e5280f946012508089350224d00592e0164b40d86d0161940883501a0740681501649008a6c0125900793401a05008b7c00e9f382270e045f0099780265d38017002a5900494c0265100c934 18 262143 7 127 11 2047 22 4194303
def cc_36_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xeddef3c67549583cdb29eced522e91042682003f23dcf54d6a25f97afc01711ab684540eaa0014f02a7805203a86153e0a9c854d42218a4f1365fb222da0aed033480033 0x175bc05d6b01759c05d630171bc05c6b01719c05c6301317c04c5e01317404b6f012dac04b6a012d9c0bb66012d8c04b5f016d7804b5defcd7004b4f016d3804b4d02e9bc0ba6701697c05a5701693c05a470128fc04a3702e5bc0b96b02e59c0b96301657c0595b01655c0595301653c0594b01651c059430124fc0493b0124dc0493303a4ac0e92702e1bc0b86701617c0585701613c058470120fc0483703e09c0e81f03a05c07d6901f58403a6d02a9a80aa6600e99407a5e01e94804a4a0129180396d0125a8049660125940496401e57807952012538049420224e80893602a4b80a92d01a074068150135bc04d6e0135b407c6b01f1a40ac6701f18c07c6101f16c07c5902b15c07c51012dac04b69012d9c04b63012d8404b5b012d6404b57012d4404b4f012d2c04b4a012d1c0bb46012d0c0aa6f0229b40aa670229940fa5d02a95c0aa5501e93c0ba470128fc04a3702a5bc0396d02a5ac0a96902a59c0396502a58fbd16103a5740a95b02a55c0a95501e53c0b94b02e51c079430124fc0493b0124dc0493303e4ac0e92702a1bc0686d02a19c0686505a1740a85702a1540784f02e11c0483f0120dc0f82705207c0e8170175bc07d6b01759c07d6301f1bc07c6b01f1a807c6702b19807c6301317c04c5e01317404b6f012dac04b67012d8c04b5b012d6804b59012d5c05b56012d4c04b51012d1c05b46012d140ba6f03299c07a5f01e97405a5703e95407a4f01e93407a4a01e91c07a46022917412440128fc04a3702e5bc0c96b03259c0b96301e57c0595b01655c0795301e53c0394d01e52c0e94901e51c0394501e50c079410124fc0493b0124dc0493303a4ac0e92702e1bc0c86701e17c0585701e13c0684d01e11c068450120fc0483703e09c0e81f03a05c0cd6f01f5ac0cd6701f58c04c6f0131ac04c6701318c04c5f01317404c5b01315c04c55022dbc08b6b02ada808b67022d9808b6301ed7c07b5e012d3c04b4e02299807a5e01293804a3e03a5bc0c96b03259c1796301e57c0e95b03a55c0795301253c0494b01251c049430224fc0393d0224ec089390224dc039350224cc189310224940d86f03219c0785f03615c0484f01211c0883f01a0f40883701a0d40882503607c0d8170335bc07d6b03359c07d630131bc04c6b01319c04c6301317c04c5b01315c04c5303edbc0cb6701ed7c0eb57012d3c04b4700e9bc0ca6b0329a803a670329980ea6300e97c07a5e03a96c03a5701e94c07a5200e93c04a4e01292c03a4701290c04a4203a8ec0fa3a00e8dc0ea3603a5bc0c96b02a5a80c96702a5980e96301e57c0795e03a56c0395a00e55c0395601e54c0795201253c0494e01252c0394a00e51c0394601250c0494203a4ec0893a03a4dc089360124bc0492e0124b41486f03219c0785f03a15c0484f01211c0f83703a0bc1482d00e09c0e82503a07c0681d03a05c068150335bc07d6b03359c07d630131bc04c6b01319c04c6301317c04c5d01316c04c5a01315fbe45601315404b6f012dac04b6a012d9fbc366012d8c04b5feecd7804b5d012d3c04b4e012d340fa6f03299c07a5f03e95c04a4f01291c04a3f0128f404a37ee88d40e96f0325ac0c967bdc58c0795f03a56c0e95701e54c0494f01252c0494701250c0493f00e4f40493bee44e40493700e4d4049330124c40f92b03a49c1986f03219c0785f04215c0484f01211c0483f0120f40483701a0d40f82705207c0e81701ed7c07b5b01ed5c07b5301ed3c07b4d01ed2c04b4901ed1c09b4501ed0c04b4101e57c0795b01e55c0795301e53c0394d01e52c0b94901e51c0394501e50c0794103a4fc0e93b03a4dc0e93301e17c0785701e13c0684d01e11c068450360fc0d83703607c0d817d90d3805a5a01695a2c24a7c09180395e0125380994a02651804942ed84d40592e0164b40681d01a05405b6f026db405b6b012da405b67016d9405b63012d8405b4f016d2c05b47016d0f6323e0165bc0396d0165ac0596901659c0396501658fb516101653c0594b01651c0594303e4fe2b13b7bc4dc0f9330161bc0586e01a1b40686c01619c058650161880584f01611c0d83f0360dc0d81f03605c15d6e02f1bc09c6b02719c0cc63012d6409b4f012d2c0bb4a026d1c0bb46012d0c0fa6e0128f81596f0265ac0996705658c0c94f02e52c0b94703250c0493f0264ec099370124cc0d86f02619c0c84f02e11c0483f0260dc0d81f03605c09c6f0171b409c6b01f1a409c6701719409c6301f18409b4f012d2c0bb4a026d1c09b46012d0c09a6ed109b004a3e0265bc0396d0265ac0996902659c0396502658c0f96106253c0b94b02e51eb31430124fc0993b0264e4099370124cc0f9310261bc0686d02619c0686503613c0b8470120fc0d83d0260dc0983503607c0d8170131a405b65026d540bb4a02ed180ca660128f80396deb05a403965ec45840686d01a197ad26800e993ac16803a59007d6901759407c6901f1a00cc65ec119004c5e01317409b75012da409b6502ed6804b5902ed5804b5102ed180bb4503291808a440128fbaa16900e5940394debc524039450325040686501a1340684501a05008b54eb496003a5401e573ac158eac5500795002e9a003a5402e5a00796001655007a6c02e9900894402e4f00592c03e97009a540225100f93c0124b008b5c0125700994803e503aa45f02f16c0bc5703f14f6234e00e97c0ba5b02e96803a5702e95ab225300e93c18a4b00e91c0fa43ea457c0795e02e56c0595a02e55c05956ea054c0795203e53c0494ee9c52c0994ae9851c0994603e50c0494203617c0b85703613c0d8470360bc0382703607c0681d03605c06815edd167b4455eccd9404b59ec8d57ae34f02ed2c0bb4703ed0f6123ee9456403955b9453c0b94b02e51eb014303e4fe2a13b7b44dc0f93301a1540d84f02e11c0d83f0360dc0d81f03605c05c6b02b1a805c6701719805c5701715805c5502adac0ab67016d7c05b5d016d6c04b59016d5c09b55016d4c04b51016d3c05b4b016d1c05b4302a5ac0a96701657c0395d01656c0c95901655c0395501654c0595101653c0594b01651c0594303e4fe2913b7b04dc0f93302a19c0585f0161740585701a1540584f01611c0d83f0360dc0d81f03605c07d6b01f5a807d6702b59807c5f01f17807c5d02adac0ab6701ed7c07b5b01ed5c07b5301ed3c07b4d01ed2c04b4901ed1c09b4501ed0c04b4101e95807a4602a5ac0a96701e57c0795b01e55c0795301e53c0394d01e52c0e94901e51c0394501e50c0794103a4fc0e93b03a4dc0e93302a19c0785f01e15c0784f01a1340784701a1140d83f0360dc0d81f03605c0ac6b02b19c09c5f01717409c5b01f16409c5701715409c5301f14404b6b02ada809b67026d9808b57022d5808b55026d3c09b4e012d2c09b47012d0c0cb4202a5ac0a96702657c0395d02656c0f95902655c0395502654c0995103253c1794b05e51c0c9430124fc0993b0264dc0493302a19c0985f01a1740985701a1540c84f03611c0483f0260dc0d81f03605c0fd6e02f1bc08c6b02319c0cc63012dac04b69022d9c04b63012d840ab55026d3c04b4b026d1c04b4302e9180f96f0225ac0896703e58c0c94f02e52c0b94703250c0493f0264ec099370124cc0d86f02219c0c84f02e11c0483f0260dc0d81f03605c04d6f0135b80ac6f0271ac09c6702b18c0ac5f02316c08c5702b14c09b5f02ad7804b5b012d6404b5302ad4804b51026d3c04b4b032d2809b47032d1804b4302a9b80ca4602a5bc0996b02659c0a96302a57c0895b02255c0a95303253c0c94b03251c0c9430124fc0993b0264dc0493302a1bc0986702a17c0885703213c0c8470120fc0983703607c0d817 17 131071 7 127 11 2047 22 4194303
def cc_36_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf4fee530af54296cd9e6ea59418d91a104c7cce9ca526c8c18bcd5a711562751c7936a145310f9b636700babe274ec83341a4d0678319610648219004630218a043ad0053300029 0xcd6f01f5ac0cd6701f58c08c6f0231ac0ac6a02319c08c6602318c04c5f01317809b6f012dac09b67012d8c04b5b026d5c04b53022d1c05b450229b808a6601e97808a5601e93804a3e0228d80e96f0325ac0c96705e58c0795f03a56c0e95701e54c0894f00e5340894b0225240894700e514089430565040493f0264ec099370124cc089290224940d86f03219c0785f03615c0884f01a1340884701a1140483f0260dc0882503607c0d81703317c07c5b03315c07c53022d7c0cb5b022d5c15b53012d3c08b4701ed0c09a5f01296c09a5701294c07a4f01292c09a4701290c09a3f0128ec08a3703a57c0c95b03255efb15301e53c0e94b03a51c0794303a4fc0893b0224dc159330124bc0992b02649c0492303617c0c85701e13c0d8470360fc088370120bc0982703607c0d8170335bc07d6b03359c07d630271bc04c6b02719c04c6301f17c04c5b02715c04c53ebcdbc0cb6701ed7c0eb57012d3c09b4700e9bc0ca6b0329a803a670329980ea6300e97c07a5e03a96c03a5701e94c07a5200e93c09a4b02692803a4702691804a4303a8ec03a3703a5bc0c96b02a5a80c96702a5980e96301e57c0495e03a56c0395a00e55c0395601254c0495200e53c0394e02652c0594a02651c0994601250c0394203a4ec0893a03a4dc0893601e4bc0792e01e4b41486f03219c0785f03a15c0484f02611c1483703a0bc0382703a07c0681d03a05c068150335bc07d6b03359c07d630331bc07c6bf8d1a80cc67f8519807c6301317c04c5e01317409b6f012dac09b67012d8c04b5bf64d6804b59026d5fcb356012d4c04b51026d1fcb346f5cd17ae26f03299c07a5fe6497789257e2095407a4fd00937e024a05691fdf246f78917dd2440128fc09a3703a5bc0c96b03259ef916301e57c0e95b03a55c0795301e53c0394d03a52fdc14903a51c0394501e50e0b1410124fc0993b0264dc049335784ac0e92706e1bc0c86701e17c1085701e13c0684d04211c068450120fc0983707e09c1481f03a05c04d6f0135b804d6d0171bc09c6b01f1a405c6702f18c07c6102b16c05c57012dbc0cb6e012db404b5b012d5c04b47026d1804b450329bc0ca6e02699c0ca6202e9740aa570329540ba4f01691c04a3f0128dc0c96f0265ac0996703258c0a95b02a55c0b94f01652c0594702e50c0493f0124ec049370124cc0f92b03e49c0c86f02619c0a85702e13c058470120fc0483a0120dc0483603e09c1981f04e05c05d6f0175ac05d6701758c07c6f01f1ac07c6a01f19c0bc6601f18c04c5f01317804c5d012dbc04b6b012d9c04b63012d5c05b56012d5404b4701ed1804b45efcd100ba6f02e99c05a5f01695c07a4f01e92807a4701e91804a3f0128dc0b96f02e5ac0b96702e58c0595f01656c0595701654c0794f01e52c0794701e50c0493f0124ec049370124cc0e92b03a49c0b86f02e19c0585f01615c0784f01e11c0483f0120e8048370120d80f82703a07c0e8170135bc04d6e0135b405c6f0171b40ac6b01719c05c650171740ac5b01715c05c55012dac04b69012d9c04b63012d8404b5b012d6404b57012d4404b4f012d2c04b47012d0c0aa6f0229b40aa670229940ba5d02a95c0aa5502e93c05a470128fc04a3702a5bc0396d02a5ac0a96902a59c0396502a58c0b96102a56c0a95902a55c0b95102e53c0594b01651c0b9430124fc0493b0124dc0493303e4ac0f92702a1bc0686d02a19c0686502a15c0b84f01611c0483f0120dc0f82705a07c138170175bc05d6b02b5a805d6701759805d630171bc05c6b01719c05c6301317c04c5e01317404b6f012dac04b6a012d9c09b66012d8c04b5f016d7804b5d012d3c05b4e012d2c04b49012d0c04b42012d040ba6f02e99c05a5f02297405a5701695405a4f03e93405a4701691404a3f0128dc0b96f02e5ac0b96702e58c0595f00e5740595b0165640595700e554059536785440594f01652c0594701650c0493f0124ec049370124cc0f92b03a49c0b86f02e19c0585f01a174058570161540584f01611c0483f0120dc0f82704a07c0e8170175bc0bd6b01759c0bd630131bc04c6b01319c04c6301317c04c5d01315c04c5501314c08b6f022dac0ab6a022d9c08b66022d8c05b57016d5804b4f012d3805a5601293804a3e02e5bc1796b04e59c0b96304657c0595b01655c1195301253c0494b01251c049430224fc0393d0224ec089390224dc039350224cc1193102e1bc0d86703617c0585701213c048470220fc0683d0220dc0683503607c0d8170175bc0bd6b01759c0bd630131bc04c6b01319c04c6301317c04c5b01315c04c5302edbc0fb6703ad7c05b57012d3c04b4700e9bc0ba6e04e9ac03a6702e98c0ba6200e97c05a5b01696803a570169580ea5300e93c04a4e01292c03a4701290c04a4203e8ec0fa3a00e8dc0fa3602e5bc1396b02a5a81396702a5980b96300e57c0395e01656c0595a01655c0595603a54c0395201253c0494e01252c0394a00e51c0394601250c0494203e4ec0893a03e4dc089360124bc0492e0124b40b86f06619c0e85f01615c0484f01211c0f83704e0bc0382704e07c0681d04e05c0681501717c0bc5b01715c0bc53012d7c04b5b012d5c04b53012d3c04b4b012d1c04b4301a97c06a5b01a95c06a5301a93c05a4b01691c04a3f0128dc04a3302e57c0d95703653c059470124fc0493701a4bc0692702e17f2805b04e15c0b85304e13c0584b01611eb60430120fc0483b0120dc0483301a0bc0682b01a09c0682303606c0d8170175bc0bd6b01759c0bd630131bc04c6b0131a804c67f6919804c6301317fd945e01317404c5701315404c5301314804b6f012dac04b6a012d9fd8366012d8c04b57f5cd5804b55012d3c04b4e012d340ba6f03e99c0fa5f01695c04a4f01291c04a3f0128f404a37f588d40b96fc9c5ac1396702e58c1395f01656c05957ad454c0494f01252c0494701250c0493f00e4f40493bf544e40493700e4d4049330124c40f92b03e49c0b86f06619c1985f01615c0484f01211c0483f0120f40483a0120dc0483601a0d7d403403e09c1981f04e05c05d6d02b5ac05d6701759405c6701719805c6501316c04c5a01715c04c5602b14c09b6d012dac09b67026d9409b5f012d6c05b57012d4c09b4f01ed3409b47026d1404b4302a99c0ba5f01695c0aa4f0229340aa4702291404a3f0268dc0a96b02a5a40a96702e5840b95f01656c0595702e54c0a94f00e5340a94b02e5240a94700e5140a94302a5040493f0264ec099370124cc1792b05e49c0a86702e17c0585702a13c0684d02a11c068450120fc0983705a09c1681f05a05c08c5f02315c05b5f016d5c05b53016d2c05b4702297c08a5701294c04a4b02691c05a3f0128ec05a370128cc0895f02256c0895702254c0a94b02a51c0593f0164ec059370164cc0492f0264ac0992701248c0885f02215c0a8470160fc058370120bc0982703607c0d81702a9a80aa6601697805a5a01695805a5201293809a4a02691804a420468e811a3602a5a80a96600e5780595a0165580395200e5380994a026518039420224e8089360164b80592d04a0b41282501a0740681501716c05c57012d6c09b57016d3c04b4b016d1c04b4302a95c05a4f01691c04a3f0268dc0a95b02a55c0594f01652c0594701650c0493f0264ec099370124cc1192b04649c0a85701613c058470120fc0983704609c1281f04a05c05d6f0175b80ad6d0171bc05c6e0171b405c5b01715c05b6f016db809b6d012d6c09b57016d3c04b4b016d1c04b430169bc05a6e0229b7d126c01699c05a650169880aa5701693c05a470128fc09a370165bc0596e00e5b40396c0165ac0596901659c0396501658c05962f40587cf16002a56c0a95701653c0594b01651c059430124fc0993b0264dc049330464ac119270161bc0586e01a1b40686c01619c058650161880a85701613c058470120fc0983704609c1281f04a05c0ad6b01759c0ac6b01719c04c5f01317804c5d012d9c09b66012d9404b5f02ed7804b5d012d3c07b4e012d2c04b47012d0c04b4202a99c0ba5f01695c0ba4f03293405a4702e91404a3f0128dc0a96b02a59c0b95f01656c0595702e54c0b94f01652c0594702e50c0493f0124ec049370124cc0f92b03e49c0a86702e17c0585702e13c058470120fc0483703e09c1981f04e05c04d6f0135b804d6d0271ac07c6901719c09c6302718409c5b02716405c5702714405b6f026db809b6b01eda405b67026d8c09b6201ed840ab5b016d5c04b4f012d3804b4d0269bc09a6e02699c09a6202e9740aa5703295409a4f01691c0ba3f0328f405a3702e8d40996f0265ac0996702658c0a95b02a55c0994f01652c0594702650c0b93f0164ec0593702e4cc1592b05649c0986f02619c0a85702613c0584702e0fc0583704a09c1281f04a05c05d6f0175ac05d6701758c05c6f0171ac05c6701718c04c5f01317804c5d01edbc07b6b01eda807b6702ed9807b63012d7c04b4f012d3804b4d02e9bc0ba6701697c05a5701693c07a4d01691c05a4501e8fc07a3a01e8dc07a3602e5bc0b96b02e59c0b96301657c0595b01655c0595301653c0594b01651c0594301e4fc0793b01e4dc0793303a4ac0e92702e1bc0b86701617c0585701613c0584701e0fc0783704209c0e81f03a05c08d6f0235ac08d6a02359c0ad6602358c05c6f02f1ac05c6702f18c04c5f01317409b6f012dac09b67012d8c08b5f01ed7409b4f012d2c04b430229b805a5601691808a3602e5bc1796b05e59c0b96302257c0395d02256c1195902255c0395502254c0895104653c0594b01651c119430124fc0993b0264dc049330224a40b86f03619c0885f01a1740885701a1540d84f01611c0483f0260dc0882503607c0d8170179f80be7a0179d80be7200f5e80bd760175b803d6d6795b004c6e0131b403c5d01716404c5500f1440bb7a026dd805b6e026db403b5d012d6409b5500ed4405b4e012d2405b42012d0411a6d01699403a5d03e9540ea4d0169140397e02e5c80596a00e5a40596800e5980396500e5900396100e55803955016528039460264e80393604a1b40586500e174068550179f80be7a0179d80be720135b804d6d02f1e809c760171b809c6d01717804c5901714804c51046db405b65046d7405b5502e9f80ba7200e9b405a6a0169a405a6801699803a6501699005a5a01695809a4a0269180b97a02e5d80396e00e5b40396c00e5780495a0125580595200e5380794a0265180494203e4e80f9360164b80592d04a1b40586501a0740681502e9f00aa7402e4f005a7002e9800a96802e58008a440464f00893804a4f00682401a07005d6f02f5ac05d6702f58c09c6f0131ac09c6701318c09c5f01316c05c5701314c0bb6f05ed9c0eb5f016d5c04b4f026d1c03a6f02e9bb2626b00e99c0ba6302e98803a5f01696c05a5a00e95c05a5603a94c03a4f02692c09a4a00e91c09a4601290c18a3b00e8dc0b96ff1c5ac0a96af1859c0a96602e58c0395f00e5780495b012568059570125580e95300e5480394f00e5380994b01e528099470265180494300e50bc513b0224ebc41370224d80592f0164b80592d02e1bd0506703a17c0585701213c0984707e0dc1482f00e09fc301f01a077c201701a05405d6f02f5afd256a01759fce56602f58c05c6f02f1ac05c6702f18c04c5f01317804c5d026dbc04b6bf34da809b67f30d9804b63026d7fcb35eeecd7409b4ff2cd3804b4b012d2404b43ef8d0804b4102e9bc17a6704697fca25d01695f3d25504693f9824d01691f872450128fc09a3702e5bf2416bc0859c0b963f2457c0395d01656e0e15901655c03955f2054fc1151ba053c0594b01651eb41430124fc0993b0264dc049335744ad2712702e1bd0406704a17c0685d01615c0685539813c058470120fc0983707e09c2501f03805c0bc5f02f16c0bc5702f14c05b5f016d6c05b57016d4c04b4f012d2c04b47012d0c0ba5f02e95c0fa4f03e91c05a3f0168dc0b95f02e56c0b95702e54c0e94f03a52c0e94703a50c0593f0164ec059370164cc0e92b03a49c0b85f02e15c1084f04211c0583f0160dc0f82703a07c0e817 18 262143 7 127 11 2047 22 4194303
def cc_36_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x88f0e08377d29dda3573a5db5b26a85da112620c986046180182086040980815fe097f015770d3bc4480dd200045654fa37390b0c8b72e47ca8222529c753f1a460474409efc004f 0x2637804c6e0098da01317c0262f00ac5701f8a4026dbc065b6809b6b0136d2026d9c04db2809b630196c2032d7c065ad80cb570196a602ad2c055a3809a570094a601292c02524804a4101347e0128ec0651d009a3701346c0128cc04cb7bfa16d0132d60265a404cb38099650132c6fe058407caf81595b02b2ae03e54c054a580a94701927e0324ec0649b80c93300925e0264ac04c938049230130de0361b404c3380986501f0be04a15c0542380c83f01906e0120bc04c1381281f02502e0135bc026b6808c6f00b8da0231ac03e34808c6700b8ca02318c03e3080ac5b0158ae012d6c04da7804b4b01368e012d0c04533008a5601149c0229180251f008a360112de00e5b4044b58159690112ce00e594044b18089610152b602a55c064a781794b02f28e03250c0249f80993b01326e0124cc044948089250110de01a1b4044338068650150ae03213c06c2380483f01306e02209406c0f80d8170098be02b15c045af80cb5b02b6ae022d4c055a580ab470134ae01294c02525809a4701347e0128ec04d1b804a330112be05656c0acab80895301529602a51c0649fade13b59226e0324cc0249780992b01324e01248c0442f80d85701508e0320fc06c1b80482f01304e03607c06c0b804d6f009adc0135b404e3780cc6d0138d60271a404e33809c650138c60331840562d80ac570096b6012d64025a8809b4f009696032d2804da3809b460096860269b9a213600996f0312da0265ac04cb48099670132ca02658dfb8b080a95b0152ae03253c064a580c9470192860124fc04c9d8099370092660261bc094368098670130ca02a15c0642780c84700907e0260dc0940f812817011ad205759401eb0803c6d0098ca00edb4065b480bb650076c20129a401d308039660072ca05656801cab00a94a00728c00e4f80649900992a00724c00e1b403432809e7e007cfa6899f0026bf004d7d007ada0135940663e809c790138ea0331c401e3680cc690178ca00f184025b4803b610096b2012d44065a5009b460134fc0569f5fd13e009a750134e40629c001d3680fa6502b4ba02a95404cbd0039790132f000e5d801cba8039740072e200e59801cb280a95a0072ac00e538064a100993a00726c04a1f404c3a80386d00d0ca0569a80ad3300aa5a0154ac03293806521009a3a01346c00e5b80acb30089620092b4012558064a700b94a01728c03250801c9f00493201325c0264b40340e8068150154d402a9980652f00ca52013494026918024b50049660192bc02e56805cab00c95200729c01250804c9700992d00d03a01a0540273f004e7d019afa0275e404eba80cd710098d20131840662d009c560136fc056df5fc1be009b750136e4fdcdc00adb680ab650074fa0269e804d3c809a780134ec00e9d404d3a00aa6a0154cc03297806529009a4a01348c00e5f801cbe80397c0092d4012598064af00b95a0172ac03254801ca700494201f27403e4d804c9700992d0250fa0261d40340e8068150194d80169900649e00792c015cf000e9b004d3000ca5000f2d8016560064a83f406c0114880564f00449c01293c00d04801a070056b580ad670098d602719c04e2f804c5b0138ae01314c055b380cb5f7186ae012d3c04da380aa6b0154d400e99c05533003a5f0194bcb7496c01d2b80ca530194a400e93c04d25809a4a00748e02691802521818a3b00746e0125ac024b500a9670092cc03257c03caf3f515b00b2b4fcc55c02cab00c95300f2a400e53c01ca700994700928600e509f909d80893a7e226e0224d804c9780992e01325a02a19c0642f81b85700909e02611c0fc1b82702f00704efc007c0340ebef01700d02a0135bc026b7004d6d0198df0011b404e35be34690138cef3919406631bff4610158b602b15c025ad804b590096a2026d3c025a5bda34a01368ef30d18025a1815a6f7fc4dcff49b5fe136009a676844cafec989d992e80aa5773e4aa03293dc5923804a3f01346efe45bc01cb680996b4222d202659c01cb2bf61637dc2c202a56c054ab80c94f5b8296b2051c064a180493f0132760264dc0249996112b25224e04a1bc0343680986700d0ca02a15c0642781b84700907e0260dc0fc1382601f02002e012d7c025ad804b590096ae012d4c025a8804b4f00969a012d2c025a4804b4700968a012d0c025a0807a5f00f4ba01e95c05d2a807a4f00f49a01e91c04522804a3f00946e01e57c03cae80795b00f2ae02e55403ca980794f00729a01e52c05ca480794700728a01e50c03ca080493f0092760124dc0249980e92b01d24e01e17c03c2b80784f00d09a01e11c0342280483f00906e03e09c0740f80e8170074ba01696802d2b003a5500949401291801caf00395d00929c012528024a300494202327a0224e80449b3eb1350112680164b802c9680681d00d02a012d7c025ae804b5b0096b2012d5c025aa804b530096a2012d3c025a5804b4900968e012d0c025a0805a5f0114ba01695c02d2a805a4f01f49a01691c02d22804a3f00946e01657c01cae80595b00b2b201655c01caa8059537d42a201653c09ca680594b00b28e01651402ca180493f0092760124dc0249980f92b01f24e01617c0342e80585700b0aa01613c02c2380483f00906e03e09c0cc0f8138170098ca01317c0262d804c570098a6022d7c03daf008b5b00b6b4022d5c02dab008b5300f6a4012d3c025a7008a5600949c04e57c05cad80b95702f2a601253c024a58049470092860224fc01c9e80893b0112720224dc01c9a80893302f26202249406c2f80b85700909e01211c0441f80683d01106e01a0d406c0f80d8170098be01316c0262b804c5301f6be02ed5c025a7804b470074be02e96c05d2d003a570174ac04e94c01d27804a4e00949600e91c02521804a4201f47603e8e801d1b80fa360272be01e57805cad80595a0172ae01655809ca980795200929e012538024a580394a00728e00e518024a180494201f2760224e807c9b8089360330be02e15c0242780484701f06e04e0bc01c1381381f00d03a04e05c0340a804b4f009696012d1c025a1806a4f00d49601a91c03521804a3f00946e0128cc06ca780b94700927e0124dc0349780692702709e02e12c05c23ab904300907e0120ec0241b80483300d05e01a0ac0341380682301b03603605c02632804c5f0098b601315c02629bec35e7d26ac012d3807d2f80ba5700949e01291df411a81395f0172b602e55d5c0a980494f00929601251c024a1be713900726a03e4ac07c9381985f0170ae01213c024238068357cc06803e09c0cc0f81381700f8b601f15c045ad808b5700f69e01ed1c03da1804a5b0134ae01e93c02525807a470094860228fc0251d808a370152b602a55c03ca780794b00f28e01e50c0449f80893b01126e0224cc0249780992b01324e01248c0542b80784f00f08e0220fc0441b80482f01304e03607c06c0b807d6b00face01f19c05633007c6500f8be01f17803e2e804b6b0136ce01ed7c025ad807b5a00f6ae01ed58025a9807b4700f68c026d1405533807a5f00f4ae01e93c03d26807a4a00f48e01e91804522be424400947e0268dc054b580a96700f2be01e56c03cab80795300f29e00e53403ca580e94900f28e00e51403ca180794100927e0264ec04c9b80493301d25603a49c0543380785f00f0ae01e13c0342680784700d08a0120fc04c1b81082701d03e03a05c03eb4807d610154d402a99803d2f007a5200949c012908b011d00ea3600f2d401e59803caf0079520132940265180449d00893601525c02a4b40a41680e82500d03a01a05403eb7807d6e00fada0131ac0263480ac6700f8c601318403e2d807c590158ae01f14404db7809b6d0096d6026d9c02db2809b5d0096b6026d5c04daa807b4f00969602ed2804da380bb4600968602a9bc0453680aa670114ca02a95c03d2780ba4700947e0268dc054b780396d0152d602a5a4054b38039650152c6f88584054ad80a95700f29e02e52c05ca380794300927e0264ec04c9b8049332be25603a49c0543780686d0150ce01a1940542b80784f01708e0120fc04c1b81682702903e03a05c03eb7807d6b00face01f58c03e3780cc6e00f8d601f1a803e3380cc6600f8c601f1880262f804c5e0098ba026dbc025b5809b670096c6012d6c03dad004b5900f6ae01ed58025a9804b5100f68e01ed1804da2807a466824880325bc064b580c9670192c601e57c03cad80795700f2a601e53c03ca680794b01d29201e51c074a280794300f2820124fc04c9d8099370092660321bc0643380785f00f0ae01e13c03c2680784702108a0120fc04c1b80e81f01d02e01f5bc03eb5807d6700fac60331bc0663580cc670198c601317c0262e807c5701f8aa01f14c03db780cb6e00f6d601eda803db380cb6600f6c601ed88025af804b5e0096ba0269bc02535809a670094c601296c03d2d004a5900f4ae01e95802529804a5101349e01292c04d23807a3700f46c0268d4064b780c96b0192ce03258c03caf80795b00f2ae01e54c074a780e94b01d28e03a50c03c9f80793d00f27603a4e403c9b80e93500f26601e4c40249780992b01324e01248c0643780c86700f0be01e15c0842780f84700f07e01e0f403c1b80d83500905e02609c0740f80e817 18 262143 7 127 11 2047 23 8388607
def cc_36_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xf7007b803c927e480f200f723fa033c31ad9cfe7ea30c677d91b15b532b2940b4a00a3835180a8b034482a200ca6d63144fc39741430d29438688333263914fc47860047 0x949a0129280252300ea4500f2bc01256802cab00495200929c0125340249d41e13601d25c0124b40240e80481a00902c01a0560e80a00ea4c6da69d06c9280752300ea3500f2bc01656802cab00795200929cd2452a0d0a300494201d26a01a0740340a807b4f01769602ed1c03da1807a4f01748edb08fda391b80794f01729602e51c03ca180e93f83e27603a4de0e099c1912b01d24e01e13c05c238c703f13e06e13c09c0a40f80e8170076b200ed3c01da5803b4700768601e93c05d2580ba4700f48600e8fc01d1d803a3700746601e53c05ca380393f00726e04e4bc0c49380784f01708e00e0fc01c1b81382f13c04e07205c035a7806b4700d68601e93c05d2580ba4700f48601a8fc0351d806a3700d46601e53c05ca380693f00d26e0364bc06c9380784f01709602e11c03c2180683f00d07601a0dc0341980e82f45c05603a09c0cc1180d81b01b02f0b55961622f007b5f0176b602ed5c03da9804b498566910a0d16121a2007a5f0174af08c9161112236b23f68c46eca85a403caf80b95b0172ae01e54e108a4c1814800728b05c5100749fa2d13b01d26e6d04ccb189580e92700f0be02e15c03422c1604418c07e2740dc2701381481f01d02e01ed7c03dae804b5b00f6ae026d54025a9807b4f00f69a012d2c025a4807b4701368a012d0c025a0807a5f00f4ae01e93c03d26807a4701148a0128fc04d1b80795f00f2b601e55c03ca980794f00729a01e52c05ca480794700728a01e50c03ca080493f0132760264dc0249980e92b01d24e01e17c03c2b80784f00d09a01e11c0342280483f01306e04209c0740f80e81700b4b401695802527004a420234740468d801caf00494e013294026518024a100893a01126c0164b802c9680681d00d02a016dbc04db6804b6b0096d2016d9c02db2804b630096c2016d3c04da6804b4b00b68e016d14025a1805a6f0114da01699c02d32805a4f00b48e0128fc04d1b80596f0072da0165ac02cb48059670072ca01658e098b080594f00b29601651c02ca180493f0132760264dc0249981192b02324e0161bc02c3700686d00d0d801619c02c3280586200b09e01611c0241f80983702304e0a807c0a00b808c5f00b8ba02316c03e2c808c5700b8aa02314c03e28808b570116aa026d3c025a5809b470096860229180451b00895f0072ba02256c044ac8089570072aa02254c0aca881794f01729602e51c0bca180493f0132760264dc024998089290110be01a1740442b80685501b09e02e11c0241f80983701104a03607c06c0b80ba680074a802e5a003cb000595400f4d802e9914c0ba40f1440172780164b00452201593c01127004a4f00341200681c0138be01316c04e2b804c5302f6be02ed5c025a7809b470074be02e96c05d2d003a570174acaf494c01d27809a4b01349400e91c04d23004a4303147600e8de080af80795e0172b601656805cab80595681c2a601e54801ca780394e01329602652804ca380994600928600e50a0689d80893a81826e0224d87482f80b85700909e02611c0fc1b82902f00704f02c07c0340ec0a01700d02b0511660922a804b6980e6aa026d3c025a5809b47009686e809960892a817a4f01748e0128fc04d1bc091590072aaba453c05ca580b9475762860124fc04c9d8099370092665884ac958938068551d009e02e11c0241f80983703f04e0a007c0900b804d6e0138de0171b404e35807c690138ce01719404e31807c610096b2012d3c025a5804b4a00968e026d18025a1809a6f0134dc0229b5a2136009a670114ca0269880552a80ca4f01748e0128fc0251b80996f0072da0265ac04cb48099670072ca02658cd10b080c94f01729602e51c064a180493f0092760124dc0249980f92b01f24e0261bc0343680986700d0ca03213c05c2380483f00906e03e09c0940f81281700f8b601f15c045ad808b5700969e012d1c025a1804a5b0094ae01293c02525804a470094860128fc0251d804a3700946602a56c054ab80794f00f29601e51c03ca180893f0112760224dc0449980492f00925601249c0249180a85700f09e01e11c0441f80883700905e01209c06c0f80d81700fad601f5a803eb380ad6600f8d601f1a803e3380ac660098be0131780262e804b6b0096ce012d7c025ad804b5a0096b2012d5c03dab004b530096a2012d3c025a6804b4b009694012d1c03da3004b450154ce01e97c03d2e807a5701f4aa01e93c03d26807a4a00f48e01e91804522c0624400947e0128dc054b580a96700f2be01e56c03cab80795300f29e00e53403ca580e94900f28e00e51403ca180794100927e0124ec0249b80493301d25603a49c0543380785f00f0ae01e13c0342680784700d08a0120fc0241b80f82701d03e03a05c02eb580ad6a00bace01759802e3580ac6a00b8ce0171980262f804c5e0098ba012dac025b3804b5f0096ba012d5c025aa804b5300969e012d2c025a4804b47009686012d0405533805a5f0114ba01695c02d2a805a4f01949a01691c02d22804a3f00946e02a5ac054b380595f0072ba01656c02cac8059570072aa01654c064a880594f00b29601651c02ca180493f0092760124dc0249980f92b01f24e02a19c02c2f80685d00b0ae01615402c2780584700907e0120dc07c1381981f02702e02b5ac056b3804c6d0098ce0131940262f804c5b0098ae01314c045b3808b660116be01ed78045ad805b5a0116ae016d58045a9807b520114cc0129380251f00a96b0152ce03257c0bcad8139570192a601253c024a58049470092860224fc01c9e80893b0112720224dc01c9a80893303126202a19c0642f80d85700909e01211c0441f80683d01106e01a0d406c0f80d817015ad602b59c02635804c670098be01316c0262b804c530156ce032d7c07dab804b4f00968e02a9ac05535003a670154cc00e97c0652f013a5b0074ae03294c06529003a4f00949c01292c01d23804a4300948403e8ec07d1d003a3701f46c02a5ac04cb500a9670152cc03257c03caf01395b00b2b404e55c02cab00c95300f2a401253c024a580394a00728e00e51807c9d80893a01f26e0224d80249780492e00925a02a19c0642f81985700909e01211c07c1b81382f03305a00e09c09c1281381f00d03a04e05c0340a80ad6b015ace0131b402633804c650098be01316c0262d004c5779a8ac01314c025b3c073660096ca012d7e029af004b5b0096b4012d5e021ab004b530096a402a99c0652f80fa5700949e01291c0251f804a3d00946f00c8d4054b580a9670192beb7c56c09cab80c95300929e01252c024a380494300927e00e4f40249dc0213900926e00e4d40249980493101f25603e49c0543380c85f0330ae01213c0242380483f00907a0120dc0341a80f82703303e04e05c026b5804d6a00bace01359802e3580ac6a00b8ce01719802e2b805c5600b8aa012dac04db3804b5b0096b2016d5c025a9804b5100b69e026d34025a5805b4700b68a012d0c05533805a5f00b4ba01695c0452a805a4f00b48e0128fc04d1b80a96b0152ce01657c01cae80595b0192b201655c01caa80595300b2a201653c02ca580594900b28e01650c064a080493f0132760264dc0249981192b02324e02a19c02c2f80585d00b0ae01a15402c2780584700907e0260dc08c1381b81f03702e01f5ac03eb5007d67015acc0131ac02635007c670098cc01f17c03e2f007c5d0096d6026d9c03daf807b5d0096b601ed6803dab807b560136aa012d4c025a5807b4a00969201ed1c03da3004b4300968202a99c03d2f807a5700f49e01e93403d23808a4500947e0268dc054b580a96700f2be01e56c074ac80795700f2a601e54403ca780394d00f29603a52403ca380394500f28601e5040249f80993b01326e0124cc0749580e9270150ce01e17c03c2b80784f00d09a01e11c0342280483f01306e04209c0740f80e817 17 131071 7 127 11 2047 23 8388607
def cc_36_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d414ea0271092c19885bbbb11b452da006d0036801b400d8046c0036001b000d604654baccbd32688c99464020c4cc97a6480324016c4c9d32372f13cf824f412000012 0x11009321f82600a9640192b90f44d0c280a005c5b00b8b2017144055ad80ab5700b69e016d2c02da3805b430154ae01693c02d23811a3f02346e02a56c054ab80594f00b28e01650e2109fc4113b87c26f0f04cc08c9581192700bade0175b8056b6805c5b00b8b201714402db7812b6d00b6d6016da402db3805b6500b6c7114d84055ad80ab5700b69e016d2c02da3805b4300b4de0469b402d33805a650154ae01693c02d23811a3f02346e0165bc02cb701496d8882d80165ac02cb480596700b2ca01658c02cb14431618762c002a56c054ab80594f00b29601651c02ca181493f4642760524dcdd89981192b02324e0161b80343600ad6f99cadd0b15b40562dcce45985a8a3330dbe649b6805b6b0096d2016d9de71b2cc73630096c202ad6c055ab80cb4f00b696016d1c065a1811a6f98c4da01699dc813280aa5701949e01691db811fb4b2379842df2e45b801cb6cb816c00b2d6b505a402cb38039659642c727c58a460b0c591600152b602a55c064a780594b00b28e03250d2889fa3113b3ea26e6e84ccb309592d12702d0df1201b803436c4706c00b0ce01a1961d03100a85701909e01611c6401f8a10370a004e0ac07c0b00b80bb5f0176b602ed5c05da9805b4f00b696016d1c02da180ba5f0174ae01693c02d23811a3f02346e02e57c05caf00b95b0172ae02e54c05ca900594f00b29601651c02ca180e93f01d27603a4dc0749980e92b01d24e02e17c05c2f00b8570170a401613c02c2381083f02106e04209c0740f80e81700b8d001f1821a92643404c00f2d90c85521889a43001400b8bc016d7c02dad805b5700b6a601697c02d2b811a3f02346e01657e1b89fc3613b86626f0bc4cc08c9581192700b0be01615c0841f81083702104e04207c0840b805c6e8708d801717802db7805b6b00b6ce016d8c02daf805b5b00b6ae016d4c02d37805a6700b4be01695c08d1f811a3700b2de0165b802cb580596900b2ce01658c02cb100e96185c2c001657c02cad80595700b2a603a4fc0749d80e93701d26603a4ac0749380586f00b0dc01619c02c3100585f00b0ae0420fc0841b81082701d03e03a05c02eb2805c6500f6be016d6c02dab807b5300f69e01ed3403da5804b4900f68e026d1403da1804b4100f4be01695c03d27807a4d00f48e0229140bd1f817a370152d201e57c02cad80595700f2a601e53c01ca680794b01729201e51c01ca280794300f28203a4fc0749d80e93701d26603a4ac0749380785f00b0ae01e13c0342680784700d08a0420fc0841b81082701d03e03a05c025a7804b4b00968e012d0c03d2780ba4700947e0128dc03ca780b94b01728e01e50c0249f80493b00926e0124cc07c9580e92700f09e02e11c0241f80483701f04e05207c0740b803a4d01349402691801d2280795e0092b401255803ca900394e00729a0224e80449b00992e01325a01a0740940d42a01600d02a01a05003e2f807c5e0098b601316804e2b804c5600f8a601f14803daf807b5e0096b602ed6804dab809b560096a601ed4803d2f80ba5701349e02293404d23808a4500947e0568f404d1b809a3500f2be02e56c05cab80795301329e00e53404ca580994901328e00e51404ca1c2914100927e03a4f404c9d80993901326e0264d4024999b913102b25603a49c03c2f80b85701309e01a13404c2380684500907e04a0f404c1b80983502504e04a07c0740b803a4d01349402691801d2280795e0092b401655803ca900394e00729a0564e80ac9b00992e01325a01a0740940d42701600d02b09805003da780bb4b01368e01ed0c03d2780ba4702b47e0268dc03ca780b94b01728e01e50c0749f80993b01326f0944ccb289580e92700f09e02e11c0941f80983703f04e05207c0740b807c5f00f8bc01ed7c05dad80bb5700f6a6022d3c04da6808b4b009692022d1c045a2808b4300968201e9780452b008a3e01146c01e57c05cad80b95700f2a602253c01ca680894b01129202251c01ca280894302f28203a4fc07c9d80e93701f2660224a40449280785f0170ae02213c0342680884700d08a0360fc06c1b80882501b03e03605c03da7808b4700f68601e93c05d2580ba4700f48603e8fc0451d808a3701f46601e53c05ca580b94700f28603a4fc0449d80893702f26603a4bd1809580e92701f24601e13c05c2380d83f01106e0360bc06c1380d81f01b02e01f17c05e2d80bc5700f8a601ed7c05dabb6f34f69468e00e97c03d2f00ba5b0174b400e95c05d2b007a5300f4a400e93c0752700ea4b45e49400e91c0752300ea4337048403a8ecb211d003a3701d46c01e57c03caf00b95b0072b400e55c01cab00795300f2a403a53c024a700e94b01329403a51c04ca300e94300928403a4ec0449d00e93701126c01e17c05c2b81484f02908e0520dc0741781482d00704e03a0940740f80681d01d02e01a0540252700ea4d01d48a01290a0d91d00ea3600f2bc01656802cab00795201d28c03a515a489d42013600925c0124b40340e806815 17 131071 7 127 11 2047 23 8388607
def cc_36_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xd100c812c800c800bf91aea2ad82a315a281931f920292007fa57d846d216d006d006d006b836b80690555a7344320a7208018900d17001a0000000000000000 0x86b4810d6100d2d402a59803caf00695200929c01a52a2f8a300494200d2751784d80343300685e00d09c01a0d803413006816021ad204358405535006a660074bc01696802d2b007a5200949d17092803523004a428b647401a8d80342300682e00d03c02b16e45a2c805c5785c8a202ad6c055ab80cb4f00b696016d1c065a180aa5701949e01691db891fb4c2370152b602a55c064a78059470192872204fe4209dc741378d42671984ae3089380a85701909e01611c6481f8a20370a204f17407e2d00b80686c0290c80135b80b6b3006d6200f8ba02b154025ac805b5102d4d405a99802d2b005a5501549402a91802d1d005a3601b2ba03655401c2ec580590070aa8dc14401c36006d6e02dacc00f58801e2e80ac5500b6b200ed4401d2e804a598ac4aa00e94401cae80d9550070dc05a1a801c330068620070ac00e1540542500384600707c0160e801c1b00583200705c8e80a801c131c302202303400e058034b601696400d8be05b15c01e29806b5f0156ae00ed3c055a3805a5700b4a601692c02d23803a4300b4760168dc034af81695b02d2ae01a54c01ca7c5414b8a628e00e50c0549d80a93700b25e0164ac02c9380592300d0be04615c01c2781184701506e0160bc02c1381181f02302e05ada0035b000d93c00b06001716402e2880696e02d2d405a598034b100a95a0152ac01653802ca500594600b28494c4f91c89d1f81363842640464a808c9300386e02d0cc01a18803c2d00a85600709c0161080241f23703a8a206c0120c806c1500d82600b03c0160740b5b4006b6089a27801a1b00b43200a85401909912c0900362f80ac5700b6ae016d4c02da5805b4900b68e016d040352f816a5b02d4ae01a94c0552580aa4700b47e0168ec02d1b805a3300d2be04655c054a380593f00b26e0464bc08c9380685f02d0ae01a14c0542580a84700b07e0160dc02c19c4f02f89c05713009e2501181181b02302e0171bc02e3700ac6d00d8be02b15c02dab805b5300b696016d2402da0805a6f8ae4da0169ac02d34805a6700b4ca01698c0cd30806a5f02d4b605a95c0352980aa4b01548e0168fc02d1d805a3700b4660165bc06cb680596700b2ca01a57c08cab80a94700b27e0164dc08c9781192700b0de0161ba2a836c5206c00b0d60161a402c3380586500b0c601618a28030c4906000d0be05a16c0b42b80685301509602a11c02c1f80583b00b06e0160cd29017a3602b3ee04e70008c08c0d81181700d8be01b15c02dab806b53015696016d1c0352f806a5b00d4ae01a94c0552580aa4701947e0168ec02d1b80ca3300d2be01a55c054a380c93f00b26e0364bc06c9380685f00d0b601a15c0342980a84b01508e0320fc02c1d8058370190660660bd1a8159f602703304603606c06c0b804c6a0158cc01316802e2b004b6a0156cc016d78025a9004b4e00969a0128f408d1a80393d88c27200e4d402498803c5f0158ae016d6c02dab803b5300b69600e97c0a52d814a570074a602a92c05523805a3f00b4760168dc02d1980395f0232ae02a51c02c9f80593702325e04649c02eb4805d610154d402a99802d2f005a5a00b4ac0169480a52723424a02948c6fc90808d1d011a3600f2d402a59801caf00595200929c04a528094a30049420232740464d802c9700592d 16 65535 7 127 11 2047 23 8388607
def cc_36_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43f40f40f40f02f00ec2ec0ec0e63abea24a209e29e09e09649609608e453e5205205012f12e02e02e02e0055040002 0x29224c8f60991d81023e0a647b1408f28b30d11463b92647624000d09920d5a619ab080ac6a0158cc00f17802e2d005c5600f8a51f4d38e69a6c8224e90249b1fc931a7922c7e24200929c0125340249f47d1390092651c44c6340954631268f409c01a1363c0260068458ea0843300f45181a80796c00f2b91bc4d23680a47214c8d80291bd16618a2880493a00926d1b51661822880493d8d826b1cd5a617ab0804a4d00949401291a3892280496d0092d402a598024b280a96400f2bc012574064ae0049550092a4012538024a680493d0092751c04d80249ac6e13439a25c0124b40240e80481a00902c01a0563580a29224c023ad2047585b91a746924a8d048d1888d403cb500a96600f2bc01e548024a735014a8ce28c01250a3109a80681d00d02a0475a408eb080ab6a0156cc00ed7802dad005b5600f6a4012d3a329a534f346009684016959a692346223e8c829518c51a3109480683d00d06a1480963012600684c 12 4095 5 31 11 2047 23 8388607
def cc_36_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb1394071c1e184c3018602e05dc00b6056c02d805b00b4055822a815383a407420d52698a3310062006cb0d801a02340018a0202020404000800002 0x4824b001294001d26005a480074880129024e8ac00495001328925c51005532004a5c00d04927497004d2a49c13c009259268d7001d2e005a580074a8016941201241ce2400092b80265224b0a049905c92e29924c050024a64931440094b9258950054ba00c96c92a2892504f004c964920140114880464f002d2416823801127005a4f00341a00682400b47801a0f00340e00ad6b01dad201759c076b080ac6b0158ce03317c02e2d805c570198a602ad9c065af805b576ea69ed48d1c0553580aa6a0074ce02a99801d2f80ca5e00b4b601696801d2b805a560194a603294801d27a5524e4844968fc92801d239fa24639e486730908b491d96723a00746e4b88d8054b580796a0152ce02a59801caf80395e00b2ae03254c01ca949e14f00929d26c52c04ca549814701328d24450c024a149013b01127523c4dc0449b00592f00b25c0164b40543380c85f00b0ae33413c5402385603702905e0b00b401c1381702591c03e01a0764680b80681500b6be016d6c02dab805b5300f69e01ed2c03da3807b4300b4be01695c03d27807a4702347e0468dc02caf80595700b2a601e53c03ca380794391427f21c4ee4189bc7313302325604649c02c2f80585700f09e01e11c0841f81083702104e04207c0840bc8a56986eac2012da8055b3007b5e0096b4016d5801da9004b4e00969a0128f64491a80494a90c292012518024a080493652026a0121345202280483d00d06b1c851243ab4c3656100949d2189363e922804a428d24751908d803cb500a96600f2bc01e549480a347d1456a02752144d80249700492d00d03a01a0564012647904c8f80991dc1024022cc35451 15 32767 7 127 11 2047 23 8388607
def cc_36_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8018d0f006e000bb933bf2370444a839507020623d8d5ef2a75922b24013a387400d45194532806500c2218402f065e00b42138c250846107a4803d 0x97cad801a5b0c30b04c067c97e6f8012dc0e493e004a7800b4e80129c00552a00ca4c00b4891501f00a4384bd024009cf88f19e002f3a013e7095ead92ec9b009d3045306c0290c00175bc02eb74ae56d518ad80171bc02e3700ac6d0078be02b15c02dad805b570076a6016d2c02da4805b4100b4df3049b402d35805a6900b4ce01699402d31813a610074bf2f096e5d12b803a5301549602a91c02d1f805a3b00b46e0168cc02cb781196d00b2ce01659401caf81195701528e0164fc02c9b81192f02324e0161bc02c3701686d8a40d801619c02c328058628880c000e17c0a42b80a84700b07e0160dc0b41781682702302e00f17c01e2b803b5b0076ae00ed4c055a5805b470074be00e96c01d2b803a5301549602a91c0651f805a3b00b46e0328cc01caf80395701528e0324fc02c9b81392f03124e00e17c01c2b80a84701907e0160dc09c178aa02703902e00e9f24e13c003a7439a4e000e5f0024bc00e9740132e001253004ca2003a4c92849000e9100252000495c96a2a800e53004ca400e94400928129c5b1490b000d86c0250c000f1f00263c005c7401d8e0026df25a9b84b424c94c2f8a405c002ca045107c0250e001a13002f3f00ae7d01dcf80175a402eb0cb747d00b8f20171d65b238811b7d00b6ea0169f801d3ecae27c00b4f40169e402d3c005a760074ea0169d00553500aa6600b4bc01696802d2b005a524ae49c90c928fe1231d02420234740468d801cbf00397d0072f801e5a8054b300395e00b2a40125391d8a54b31460092840464e808c9b00592e00b25a0161f80b43ec5007c00b0ea0161ca2183801682d02d04a01a0740340a807d6d015aca0131a402e30805c5900b8a2016d9802db280ab5a0156ac016d2802da3011a6d0234ca00e5b4024b4a5816539a2c32b44f65509a80686d00d0ca0175a402eb0804c6a0158cc01316802e2b004b6a0156cc016d78025a9004b4e00969a0128f408d1a80494d95228a00e4f4e689c9fd1350092620120f40341a80596c007ada02b59402e34803c6100b8b201714401db6804b6995e6ca00ed8401d36811a650072cc02a56801cab00394e00728c00e50809c9f23c13a94c26c04e4c808c950119260070da01a1940a40e814815914cf92b51f00263825837c0096f0016dd001db801397c89e0f91081c243b3e23c27c47c2f91381f22083848056c94e2d91341b220030005b6894e2792940f23cab6014b6c00d6c12941b241b3e003c7c0098f00171d0fea384aa37c9526e12a0932530be44c07c87c0e129013237ab601396c8960d90f418236ab601396c00d0d861418239b3e013a7c3962f802a590064ae4a21348940f90f01c25080a005d6f00badc02b5b645ab6005c5b00b8b201714402db7cb136d00b6d6016da402db3805b6500b6c72c0d84055ad80ab5700b69e016d2c02da3805b4300b4de0469b402d33805a650154ae01693c02d23811a3f02346e0165bc02cb74ae16d0072d802a56c054ab80594f00b28e01650e5609fcab13b94626f2804cc08c9581192700b0de0161b80b436c4906c00b0ce01619402c3143b0600150ae01613c02c2381683f02d06e04609c0b40f816817 15 32767 6 63 11 2047 23 8388607
def cc_36_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x3d939e50fe51b6d6a737698b21bb54d66ea9f292f419388434d1d982cd3f589c2ac3126609300444a9a104c8104c3019990ca045b14280b061c0085000080000 0x5b4f011696016d1c025a1809a3f0094760168dc0251980894f01129602251c044a180c93f00b2760164dc0649980492f01325602649c0249180884f01108e0320fc02c1b80482f01304e03607c06c0b80ca5e0194a402692804d2300495e00b2b4016558024a900394e0112740224d804c9700992d00d03a01a05402e2f805c5d0138b601316402e2b805c550098a601314404da7804b4b00b694016d1c02da3004b430134be0269780452ecdc25c0134ae02295404d2900ca4f00b48e0128fc04d1b80995f0072ba02656c04cac8099570072aa02654e6d8a880c94f00b29601651c064a180493f0132760264dc0249981592b02b24e02617c0342e80985700d0aa03213c02c2380483f01306e04a09c0940f81281700b8ae017154045af809b5d0116b6012d64045ab808b550116a6012d44065a7805b4b00b68e032d0c02d2300895f0072ba02256c044ac8089570072aa02254c08ca880c94f00b29601651c064a180f93f01f27603e4dc07c9980885f00d0ba02215c0342a80c84f00b08e0360fc06c1b80d81f01b02e0335a40662f805c5b00b8ae03314c065af805b576f069ed54d1c01d2f805a5b00b4b400e95c02d2b00ca5300749e91c92c01d239d62432d847600e8dc01caf80395e00b2b601656802cab8059560192a600e548064a780494e019296026528064a38099460192860125080649d80893a01926e0224d80642f80585703709e06e11c0dc1b81482f00704e03207c0340e80c81700d02b3591a66aa2a804b599b46aa032d3c02da5805b4701968736495406527805a476ee47ed508de6c0ac80395501929e01652c02ca380c9434b627e9184ed0109b9d51332d62564c049c0342a80c84f00b08e33c0fc5701b85802705a03e06405c02eb2807c658708c8016d7c02dad805b5700b6a601ed3c03da5807b4700f68601697c02d2b807a4f00f48e0468fc08d1b80c96900b2be01656c02cab80595300f29e01e52c03ca380794301d27e03a4ec0749b80e93301d25603a49c02c2f80585700f09e01e11c0841f81083702104e03a07c0740b805d6e00b8b2016dbc04db6805b6b0096d2016d9c02db2805b630096c2016d3c02da5805b4700b6860169bc04536805a6700b4ca01693c02d23811a3f02346e0165bc02cb700396d0072d80165ac02cb48059670072ca01658c02cb12941615182c001653c02ca580594700b28603a4fcc909d80e9373a62660464ac0749380586f00b0dc01a1b40343600586700b0ca01618802c2780584702d07e05a0dc08c1381481f01d02e02e96805d2b009a4a01348c02a5a8054b300795e0092b401255803ca900394e00f29401e51801ca100893a01126c0264b804c9680681d00d02a01f5ac056b3809c6b0158d402719c02e33004c5b0098b402715c0262b007c530096d602ada804db3809b6600f6be01ed78025ad809b570096a601ed4803da7807b4e00f69a02a99c03d2f80ba5701349e02293404d23808a4500947e0268dc054b580a96700f2be02e56c05cab80795301329e00e53404ca580994901328e00e51404ca1cd414100927e0264ec04c9b80493302b25603a49c0543380785f0170ae02613c0342680984700d08a0120fc04c1b81282702503e03a05c045a700ba5a0174ac00e8d4054b300795e00929c02652804ca300494201126a01e4d00449700892d00d03a01a054056b3808c6700b8cc02adac055b3807b5f0176b602ed5c03da9808b4f01369a022d2c025a4808b4701168a022d0c025a0808a6600f4bc01e9380451f00a96b0152ce01e57c05cad80b95700f2a602253c01ca680894b01129202251c01ca28089439a428203a4fc07c9d80e93701f2660224940543380785f0170ae02213c0342680884700d08a0360fc06c1b80882501b03e03605c03eb580ad670158d602b19c03e2f80bc5b0178ae01f14c055b3807b5f0176ae05ed3c0bda380aa6b0154d400e99c05533003a5f00f4bc02e96c01d2b807a5300f4a400e93c07525803a4701d48603a8ec01d1b80a96b00b2d402a59c054b300795f0172b600e56801cab80395601729e01253805ca580994a01728e02651805ca18049420172760224e805c9b80893600f25e01e4b803c9680a86700f0be02e15c0a42781484702906e03a0bc01c1380b81f00d03a02e05c0340acd656d015acf33959405633cd546699c8ca02adac055b3807b5f0176b602ed5c03da9807b4f7c669a02ed2c025a480bb479a668a01ed0c025a080aa6700f4be02e95c03d27b9c24d01748f344915bb11fb532370152d6cac5a4054b3afc16100f2be02e56c05cab80795300f29e00e53405ca5cd014901728e00e51403ca1a9914101d27e9144ec0749b9d21332d425603a49c0543380785f0170ae01e13c0342680b84700d08a3380fc5681b85702702903e03a05c02db7805b6b00b6ce016d8c02daf805b5b00b6ae016d4c03da7807b4b00f68e01ed0c02d37805a6700b4be01695c03d27807a4702347e0468dc02cb780596e00b2d60165a402cb380596300b2c403a586458b000595f00b2b601655c02ca980794f00f29601e51c03ca180e93f01d27603a4dc0749980e92b01d24e0161bc02c3700586700b0c401617c02c2b80784f00f08e0420fc0841b81082701d03e03a05e6293e49c2703a82f80165e001cba0049700152c801257002caa45807c0250e001a0500273f004e7d009cf80175f8056be807d6d015aca0131a402e30805c5900b8a2016de8025bc805b7800b6ec016dd402dba004b7100b6cc016d94055ad00ab5600b694016d1808d3e805a750234da04699402cbf4c417d9822f80165e402cba80597296e2e32c45c001cb6ccd1690072ca8ec58402c3f01687d8ae0f80161d402c3901287000d0da01a19404d25009a460152d402a598024af00595a00b2ac01254801ca700594a00b28c00e5080449d00893601325c0264b40340e81281a99602c01a0540340a009d6f00fada02759c056b2804c6b0098d201719c04e31804c610158b601715c02db3805b6600b6ca012d6c055ad009b570136ac026d3c025a5805b4a00b68e016d18025a1809a6f0114da02699c0453280aa5701949e01691c0251f809a370132de00e5b404cb5cca1690132ce00e59404cb18099610152b602a55c064a780594b00b28e03250c0249f80993b01326e0124cc0ac958159270130de01a1b404c338068650150ae03213c02c2380483f01306e04a09c0940f8128170274f92509c009cbe0059780072e80265c00cc3e44607000bcfc02b9f402eb4805d610098fa0131e80263c804c7800b8ec0131d402e3a004c6a0158cc01316802e2b005b7e0096fa026df0025b500ab6600b6bc012d48025a7004b4d01f4fa0169d40251e811a3500b2fc04e5f409cbe00597900b2ea0165ca5b0b8cb017000727b3204e401c9a80493100b0fc05a1f40cc3e00587500b0e51141c00241e806835011ade01f5b40562d808b6f0116da022dac025b4808b670136ca022d8c025b080ab5b0156ae032d3c02da5805b470196860169980452b005a4601147c0225bc01cb680896b0232d202259c01cb28089630112c202a56c054ab80c94f00b29601651c064a180f93f01f27603e4dc07c9980886f00d0da02219c0343280a85701909e01611c06c1f80d83701b03e03605c0340a003e7c013cf07519d001f38004b780136e800e5b2628b40039644782c00139f004f3c005e74027ce0026db009db000397c0072d92bc5822b03601286000bcfc00f9f54a33e005d7e015afa00f5b4056b2805c690078c201716402e28cc437d00b6f2016dd409db8803b6d0096d330cd9401db0811a7d00b4ea00e9b408d3280597a0072f20165e001cbb0039750072e80165c801cb8cae1700072cc00e594054ad00395600729c01652801ca300594200727c9104e801c9b1d113202325400e49802c3f01487d8aa0f80161d402c390148700070da01a1940a40e803815007adc8f15a8e4ab3003d6200f8ba02b154025ac805b5197e4d52ec99802d2b005a5501549402a91802d1d005a360232ba0465540342e8068550156c8032d7002c9a4be034 17 131071 7 127 11 2047 23 8388607
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_38 (Nat.sub p 1216)) (cc_36_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_36_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_36_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_36_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_36_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_36_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_36_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_36_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_36_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_36_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_36_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_36_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_36_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_36_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_36_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_36_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_36_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x26da5c9b65466c3559b09566c15900317e6856d9a119a6a1419a0d16691419a09166814900316e1d45999a5a61d36f99605a65169874db664139874d8e1d26d98a5a261b7d986d961d16f9749b65ee7c97adf25f56c97a0925d25b9769b25d2578745ba1d16c9671f659c71968dc25a24c96651a1d163940db65036195ed965016d95b1f25013f9404ee5237c948dc25224c94e4f25217c94a1b25204c9404de509349420525013387458a4694f9389724e13c91a52e4cb5c9321724694792e532492549245124913c9265124901491a50e4693b91a4de4681f91a05e1d1618b516644d699128d62d13f90b5a642a4d90a4da2d13b8eb5a63aa4e8ea936404598ea9323aa428ea4e63d94c8f65023a84e8f31663a84c8ec9323b2408ea10a2d1378d75a63914c8d6916359368df166359348d9166361358d60522d1338ce92a33a468ce51a2d12b8c4d2a3114a8c451a311298b449e3024c8bc51a2f1368b407e2da4a8b68ea2d0178745822c0598929b62b2558921b62994b8a651e2486c8a20da248618940be2502b89a4f225027896092250238921821d06e8741b223139876d861d96c8765861e13f8784ee1fa4c87e1321e13787a4d21e1338765821d06200315e1746c85e4fe1793b8689321a04c85e4de181548604d21801485e4ce1716082d5960b45e82cd22150168525060b34584c05a1301484a4ce0b34482c9160b24482c526101368324ee0e93683a0520c93383492a0d1468324ae0b14882c5120b04400314e04c5982658604c558129560515f81e512051538144ee0513781407e0501781256400b5f804d9a03244804d7a013568048d601139002d6df746d7dd185f726e7dc9b5f726c7dc989fd27c7dc5bdfbb7c7eedc1f71637de56dfa06c7de55df793b7de4ddf781f7de05df7161002d5df335e7d64d5f51517ccd59f32357cc4e5f3034002d4df22447b91a9f11617b9199ee24a7b8919ee2457b8911ee149002d3dea4667a9179ea3667a8d59ea2357a84e5ea034002d2de0d6a79e9b1e796179e581e0d66782da9e0b66782d39e0a5d78257de09537845ade11677844ede113778407de101778254400b4777ed71dcc5677a585dcb66772d79dca357724e400b4374b165db13576a585d2c5574ad95d2b55762585d7c6475e525d2b4f756961d5958756551d345f74c57dd315374c52dd314774a56400a5f73d1b5cf46173cdb5cf35d73cd55cf16100295dcb46a736585cb46672cd75cb35572cd15cb14900293dbd56a722db1c8961722581bd56671e525c657071a5b1c61716f4d9dbd35d6f4d3dbd34d6f4d15bd2666f4939bd15f6f454dc02707005f1c01706f719dbd96b6f659dbd94b6f651dbd15100291dbc1696af5bdabd6b6e25c5b91396e44d5b91296e25c1abd676d8565b69396da4a5b61586af58db51616aed99abb5e6ce4d5b31516aed59b21616c5155b11596ae9b9b01356be545aba566b15bdac56b6b69c1ac5676b2961ac5636ae4e400a3f6aa5a599d6f6675ada617169a535a694969a515a694169a495a617066759da3959690525a414168e56199d636671a9a1a6c68658599c6668291199c5e6671699f15166715999c526695bd9a56b6709c19c17c66959d9aa5866a5519a56366650400a3765b16596c5565ad5596a5565a1500095f6135a584d616505119404461316d92a6164a5b184c576431b590a616425b184b576379e58de7163a5b18db6663651584b4f6319e58c671612d1d8aa3f62a8dd8495e6125598494f622d758494761251985c5a61715985b5e616559849376124d80095b5fd1b5832445fd1857f36d6075c17f3475fc9b57fd705ff1c17f24700255d76d695f4d517d1545db17d7c1445db14d76b4f5dad1d7695e5e69117934d5da5597824c5da519769365da4b8009535c3199754645c2dbd70b575c2d15734645c29bd7246c5c295d70a455c25880094f59f1ad6eb7c5ba9c567c6759ed3d67b475b255967a6b59e9a967a6659e9796796a59e5996924c59e5196793659e4b80094b57f5a95fd6857f58164d705929f15fb6757ed755fa5d58693d6215c58691d6115c57e5a96025757e170009475789a55e1644bb1bd5c9445721112ec6356c5115b0444bb16d2ec5756319558a695625912eb6f55f1b52eb5755a5915537e554d99551454bad3d2eb4754e5512ea6e54499151b5c546571512564ba98d2ea6253d5814f15c4ba9594d34f534d1d4d1344ba5a94c159514d754523f5148dd4516151a4fd48a4c5221314693751c4d14701451a4cd45160516519451514ba5992e94f50ed752e9475085914215c50658d2e9464ba4f53e45a4f91593e35e4f8d593e1564ba4dd2e9364f25113634f4d8d2d363474e6df139a384e60d1363434da90536a394dc4a1370244da8c5361464ba4d5351594c0d7d303474ce4a5302534c4551322404c45193113e4c054d301234ba4d12e92e4ba4b4009434935bd2937e4a4df12c37c4a45c92b1354a45c129a7c4a61c12907e49359d24b6649e91124b5e492d592556f4965c1255674928d40093f48e9a50256f4095ad1927e4649c919271480535201454649c11f1704645f91e27c4645c91b97c46e5c11b87c46e1c11907e4641f119a704665f11907240959d1735445c9611705440958d162704575950236f4535f50236744e9c113576408d7d1267a408d5d109664425550226b43e59902263438de90e17a40896d0d264428dc90c2604285d90b15442a9890a14440894d091344085a9021664085790215a4085590613440854902d6f40b5ad0417040b59d0315840b58d021360024ecec56f3ed1c9000303fe0f8fb4703fb1c0fb1723f6534fb1703f0dc0fc0703ec1f8fb07c3b159cec46a3b1168ec4523e11c0f81703dd594f74683b09bcf657d3b099cf4e7a3d3180ec2573cb5bcf31703cb59cec24d3bd17cef9623be580f00603be1b8ef4573b0930ecc5f3b4188ed0603b315cec04c0024dceb2692dd5bcea17c3a75d8b756b3769f8dda723769c4e6a4539a4b8dda703965c0dd97e38a5b8e296238e1b0e286e38a188dd97c3825f0e09703821f0dd87e3789c0de17c37a580de0143761c8b756736b150daa5836c528db04636a550b7563362998d8a55362950b726b35e5b0d6a6635a950b7263354de8d527a2dc96cd237234c9c0d317c3489d8d22542dc94cd0961342544b71662dc578ce95133a504b715632d5bccb56b3325c0cb56732e560cb5632dc4d8c956f3269c0c95672dc4b8c81592df17cc706031b198b7c5b3065b8c1962306584c4135306580c296c30a580c1862306180b7c572fed10bf9482fe120b7c532fa558b795b2f6140bc9562f2510b79532ea9a8bb0182ea5a8b794b2e0988b91602e0598b81442de50cb70140024ccb62692655bc9956b2ce9c4b41352ce9c0995672c9150b225826558c9946f26519cb02702bf5d89945f26515cabd6f2af5acad2702af59cac2582af58c9934e2aa5149926b26498c9925b2a25d8992532995bca656b29959ca6563264928a456f2931c0a45672649189916a2645989915e2864b89915a264558991522755bc9d56b27a9c09d5672769609d56326452899d6f2675ac9b17026759c9a15826758c991460024ac8d56f25cdc09717023559c963682351bc9537023519c9436023515c8d36a234d688d3522435bc9117024359c8d34a23e9408d2562375bc8e37023759c8d14a00249c8745922e5848745522a9b08735521c954871592215948826921c4ec8713700217c7846d216910784611e0db48414920b5c08317c20a544783471e09b4802602005b0801601f715c7d95b1f655c7d94b1f651c781611f31f47814b1ed5c07b37d1e051c79d7d1e69c47813b1e31c07813700215c771611b1198761611d3190751541d25a46c36f1cf1b06c3571b0d146c2451c1154713451c0590701541b058c6ea681ba5a06e46f1b05246d2701b35d86c13b00213c68d6a1aa91068b5d1a2974689511a24ec008471615bc5856b1925c4651451944e4651351925c05856718e5605856318a584583661869105835e182544583561755bc5d56b17a5c05d5671765605d5631608d45816b16e5985816316056c581531635bc5927016359c581390020fc2d56f0b55ac561391451c05117c15257051171146534531341465045193d1464d4511700b559c4f45813c5604f1540b558c4e1390b51a84d1390b51682d4521255bc4956b12a5c049567126560495630b4934484680b45bc46b5d11a5702d16b1171c02d16710cd744446010c5984315c0b458c424580b457c4135d0b456c3f6780fd9c03f4600b455c3db5d0f65702d1530b75bc3b2700ec5f03b1700b759c3a1550b69b82da6b0b698c382560b69882da5a0d95803615d0b69582d96f0d09f03413c0b65ac332600b659c3216c0c09d0311640c05903013c0b658c2f13c0b656c2e2580b655c2d1410020dc17d6f05f5ac289710a44f4291310a6480291250a25c017d6709e56017d6305eda817b5a05ed4822d6f08b5ac2417008b59c2315808b58c17b4a05e9581ed6f07b5ac2017007b59c1f15807b58c17a4e076d781796b072d781796306ed781795b06ad78179530615bc18a700625f01856705e4c4008270375bc1627003759c14d650529a40dc6f04e9c40dc6703715c0da6b03698c1137203692c0d9660365780d95603a9300d9460364d80081f0055bc0ba7002e5c00156702a9c009d650269a00146f0229c00146701e980014570049a80125a0164d00125200f5bc0427000f59c0124a0075bc0227000759c0123a00205c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 fullMask g_36 ep_36 1245 bds_36 (dagTraceF fullMask rootStock 10 f_36) (cur_36 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_38 : treeBlockF 1216 1245 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nj_36_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_21 (fun _ h1 h2 => treeBlockF_at nb_36_22 h1 h2)
theorem nj_36_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_22 (fun _ h1 h2 => treeBlockF_at nb_36_23 h1 h2)
theorem nj_36_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_23 (fun _ h1 h2 => treeBlockF_at nb_36_24 h1 h2)
theorem nj_36_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_24 (fun _ h1 h2 => treeBlockF_at nb_36_25 h1 h2)
theorem nj_36_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_25 (fun _ h1 h2 => treeBlockF_at nb_36_26 h1 h2)
theorem nj_36_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_26 (fun _ h1 h2 => treeBlockF_at nb_36_27 h1 h2)
theorem nj_36_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_27 (fun _ h1 h2 => treeBlockF_at nb_36_28 h1 h2)
theorem nj_36_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_28 (fun _ h1 h2 => treeBlockF_at nb_36_29 h1 h2)
theorem nj_36_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_29 (fun _ h1 h2 => treeBlockF_at nb_36_30 h1 h2)
theorem nj_36_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_30 (fun _ h1 h2 => treeBlockF_at nb_36_31 h1 h2)
theorem nj_36_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_31 (fun _ h1 h2 => treeBlockF_at nb_36_32 h1 h2)
theorem nj_36_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_32 (fun _ h1 h2 => treeBlockF_at nb_36_33 h1 h2)
theorem nj_36_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_33 (fun _ h1 h2 => treeBlockF_at nb_36_34 h1 h2)
theorem nj_36_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_34 (fun _ h1 h2 => treeBlockF_at nb_36_35 h1 h2)
theorem nj_36_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_35 (fun _ h1 h2 => treeBlockF_at nb_36_36 h1 h2)
theorem nj_36_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_36 (fun _ h1 h2 => treeBlockF_at nb_36_37 h1 h2)
theorem nj_36_38 : ∀ i, 0 ≤ i → i < 1245 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_37 (fun _ h1 h2 => treeBlockF_at nb_36_38 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 1245 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1245 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := nj_36_38
theorem lb_36 : LowerBin fullMask rootStock g_36 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def wg : List Gate := [⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [11, 1]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974137984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3974137984)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3974137984) = g_36 by decide]
  exact lb_36

end PEqualNP.Outside.L_meta_88037

theorem PEqualNP.Outside.L_meta_88037 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3974137984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974137984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88037.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3974137984) 12 PEqualNP.Outside.L_meta_88037.root_lb PEqualNP.Outside.L_meta_88037.wg 17 rfl PEqualNP.Outside.L_meta_88037.wfits PEqualNP.Outside.L_meta_88037.weval
