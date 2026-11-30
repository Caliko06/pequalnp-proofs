import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88281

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

def m_1 : Nat := 0xc0c0c0c00000000
def s_1 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_1 : Nat := 0x4040c00000000
def ep_1 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_1 : ep_1 = edgePack 0xc0c0c0c00000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa00aa00000000
def s_2 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_2 : Nat := 0x2002a00000000
def ep_2 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa00aa00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xcc00cc
def s_3 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_3 : Nat := 0x4004c
def ep_3 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_3 : ep_3 = edgePack 0xcc00cc g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_6 : Nat := 0x4444444444444444
def s_6 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_6 : Nat := 0x4040404044444
def ep_6 : Nat := 0x400404000000400000040400004000000000000000404040404000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xc0c0c0c0c0c0c0c
def s_7 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_7 : Nat := 0x4040c0404040c
def ep_7 : Nat := 0x400000000000408000000080004000800000008000000000000000000000000000000000004040004040400
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c0c0c0c0c g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaa00aa00aa00aa
def s_8 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_8 : Nat := 0x2002a0022002a
def ep_8 : Nat := 0x20000000000028000000080000000000000000000200080000000800020020002200200000000000000000
theorem epk_8 : ep_8 = edgePack 0xaa00aa00aa00aa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x5500550055005500
def s_9 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_9 : Nat := 0x1100150015005500
def ep_9 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x5500550055005500 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc
def s_10 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_10 : Nat := 0x4000c0004004c
def ep_10 : Nat := 0x40000000080000004800000000000000000004000c0004000800000000000000000004000000040040
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc00cc00cc00
def s_11 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_11 : Nat := 0x40004004400
def ep_11 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_11 : ep_11 = edgePack 0xcc00cc00cc00cc00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_12 : Nat := 0x10003000300070
def ep_12 : Nat := 0x20004000000020000000400000000000000000000000000000000000100030003000200010000000000040
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_12_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_12_2 (Nat.sub p 64)) (cc_12_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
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

def m_13 : Nat := 0xf0f00000f0f0000
def s_13 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_13 : Nat := 0x107000005070000
def ep_13 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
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
def g_15 : Nat := 0x2002a00000000
def ep_15 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaaaaaa00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc
def s_16 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_16 : Nat := 0x404444c
def ep_16 : Nat := 0x40480000000000000008000000000404000800000000000000000000000004044440
theorem epk_16 : ep_16 = edgePack 0xcccccccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcccccccc00000000
def s_17 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_17 : Nat := 0x4040c00000000
def ep_17 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_17 : ep_17 = edgePack 0xcccccccc00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_17 : ∀ b ∈ bds_17, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f00000000
def s_18 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_18 : Nat := 0x107050f00000000
def ep_18 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_4
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff
def s_19 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_19 : Nat := 0x37007f
def ep_19 : Nat := 0x480000000000000000000000000004000800000000003200200000000000040040
theorem epk_19 : ep_19 = edgePack 0xff00ff g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00000000
def s_20 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_20 : Nat := 0x17003f00000000
def ep_20 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_20 : ep_20 = edgePack 0xff00ff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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
def g_22 : Nat := 0x1115151515155555
def ep_22 : Nat := 0x400404000000400000040400004000000000000000404040404000011101010101000000000000000000000
theorem epk_22 : ep_22 = edgePack 0x5555555555555555 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_9
  · exact lb_0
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
def g_23 : Nat := 0x2002a0022002a
def ep_23 : Nat := 0x20000000000028000000080002002a0022002a000200080000000800020020002200200000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_15, s_15, 5, g_15), (m_2, s_2, 4, g_2)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_15
  · exact lb_2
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
def g_24 : Nat := 0x4040c0404444c
def ep_24 : Nat := 0x4004040000004080000404800040008000000080004040c0404000800000000000000000004040004044440
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_10, s_10, 5, g_10), (m_17, s_17, 5, g_17), (m_16, s_16, 5, g_16), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_11
  · exact lb_10
  · exact lb_17
  · exact lb_16
  · exact lb_0
  · exact lb_1
  · exact lb_3
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x935c88a44106e8114081fc4fe07e0bf01b24d616b03581ac0b705912c81640b01561298d4c0a413da9e80f407622b80c4c06e001 0x1ad08694f1a50c584f1a13848431a108581f1206c58171204c4838160d1745d74d2523410e9343a45708f86a325c545113e344c8584d121245845121046b5030940393c644d03a3c69145834e1ad09725d40938b2425c575614e24508693d0e4e83936544d439341607448191605448110e911335e48d48834d0e8f43a3544579015220504505e1e148583d120e45835120c4481912044c2501e140c4501613048400e4d0481816050481c39148d25e2c948824d28578915220534393a0e4d8305e1e148482912084581d1e068481912060701616054581412044584c101104b4d168ec5a330e4fc39370e4bc892e1a488583f160ec5837160cc502f0c08c381b0e05c7b410e8fc7a3e1a8c8793f1e4cc392b0e49c484d120fc4833120b4382b0e09c48251207c481b1205c481380d0c3a4f0e8fdf23e788c9b14f5050cf13f184cc392b0e49c584f08138484304108583f120cc382b0e09c581f1206c58171204c001f 13 8191 5 31 11 2047 18 262143
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x98118d47814 0x3c782c3c12180d9003c7a1e3568a89c505227b1139849a924c448a23c50161e890e4586a24310f278790dc29ec1430e97874ac3a4e1d2316279113848863c420e17870ac384e1c23160f8906c582e2413 11 2047 5 31 10 1023 17 131071
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_24_1 (Nat.sub p 32)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x424e6126a0b43051f028c9c692e23e04a7ab1459268ab4e54aeaa539526a094341af20d4902bc8152049f8f14874bc64501d290e57872a4394d1c0b024cc305e20440c11821381084001f 6 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 35 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 35 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 35 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 35 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 35 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 35 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f
def s_25 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_25 : Nat := 0x107050f0507050f
def ep_25 : Nat := 0x400000000000408000000080006000a0002000a000000000000000001020000000200000104050005040500
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_18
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
def g_26 : Nat := 0x1010103010305070
def ep_26 : Nat := 0x20404000000020000040400000002000200020000000000000000010101030103000201010100010005040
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

def m_27 : Nat := 0xff00ff00ff00ff
def s_27 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_27 : Nat := 0x17003f0037007f
def ep_27 : Nat := 0x200040000000280000004800000000000000000006000c0004000800120030003200200014000000040040
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 6, g_12), (m_10, s_10, 5, g_10), (m_8, s_8, 5, g_8), (m_20, s_20, 5, g_20), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_10
  · exact lb_8
  · exact lb_20
  · exact lb_14
  · exact lb_19
  · exact lb_3
  · exact lb_2
  · exact lb_5
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e64060244e4404403e33c11d002d001 0xa15d4959315549517145685e585d585c385958557852385138505845495038504c5e835d335573454949493a2136585d385958553851384938193811425c585c38503830545a34564b4e495a21564939684e584d584c38495845884238413840481d58159347494b6147493b1137384b5847383b5837481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_27 : Nat → Nat × Nat := unpackForestF 0x145745a3bb5d768a251ca2d225c28ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 11 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 11 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 11 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 11 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff00
def s_28 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_28 : Nat := 0x1100150015005500
def ep_28 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_11
  · exact lb_0
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff0000
def s_29 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_29 : Nat := 0x1117000015370000
def ep_29 : Nat := 0x420000000000000000000000006000000220000000600000404000011120000103200001114000015040000
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_21, s_21, 5, g_21), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_14
  · exact lb_21
  · exact lb_5
  · exact lb_4
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_7 (Nat.sub p 224)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 228 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 228 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 228 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_7
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff
def s_30 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_30 : Nat := 0x1537557f
def ep_30 : Nat := 0x4048000000000022002a000000000404000800000000103200200000000015045540
theorem epk_30 : ep_30 = edgePack 0xffffffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_19
  · exact lb_3
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x88220882117c9f07c1f07c1b46c1b0685a0681a0645725c1705c1704d1304c12144510404e207401 0xe034e85cd850ca44c128b828b02499487a34825c72506044583c5034482c20201834182421341044fa4ff24bd247aa43a14a904f884b68474043382f302b28270823001f 10 1023 4 15 10 1023 16 65535
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x8148 2 3 1 1 9 511 16 65535
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x8148064f064b6c5c70346c5006475a445928582858240643054a4d48044f044b3a5c3e343a5004472444243c2434242c0443042f042b042709340c2408440423001f 6 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 33 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 33 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := nj_30_1
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff00000000
def s_31 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_31 : Nat := 0x1117153f00000000
def ep_31 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_31 : ep_31 = edgePack 0xffffffff00000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_18
  · exact lb_20
  · exact lb_21
  · exact lb_2
  · exact lb_1
  · exact lb_4
  · exact lb_5
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c04b14a04a04a044344028e033001 0x6a596a51395d595939555951d05d4859305548516b4a6a4a6a46392d592939255921782d4829782548215a5a3a563a45595a59563945693e6932881d4819881548116b4a5a5a3a563a3d595a5956694a6946393d483138294821781d4819781548114c5e835d33557a597a51395d59593955595139454849483a2036782e4822381a38165250395c4150645a34564b4e6a496a41394d894939458941485a20564839881e4812c347b24b6a3b594b3947a13b3937392f9123484b7047483b1037782f4823881f381b38174813001f 12 4095 5 31 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 14 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 14 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def g_32 : Nat := 0x1117153f1537557f
def ep_32 : Nat := 0x420404000000428000040480006002a0022002a0006040c0404000811121030103200201114150015045540
theorem epk_32 : ep_32 = edgePack fullMask g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 8, g_24), (m_29, s_29, 8, g_29), (m_27, s_27, 8, g_27), (m_31, s_31, 8, g_31), (m_26, s_26, 7, g_26), (m_30, s_30, 7, g_30), (m_25, s_25, 6, g_25), (m_28, s_28, 6, g_28), (m_23, s_23, 6, g_23), (m_22, s_22, 6, g_22), (m_12, s_12, 6, g_12), (m_9, s_9, 5, g_9), (m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_8, s_8, 5, g_8), (m_18, s_18, 5, g_18), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_15, s_15, 5, g_15), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21), (m_10, s_10, 5, g_10), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5), (m_16, s_16, 5, g_16), (m_19, s_19, 5, g_19), (m_14, s_14, 5, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_29
  · exact lb_27
  · exact lb_31
  · exact lb_26
  · exact lb_30
  · exact lb_25
  · exact lb_28
  · exact lb_23
  · exact lb_22
  · exact lb_12
  · exact lb_9
  · exact lb_6
  · exact lb_7
  · exact lb_11
  · exact lb_8
  · exact lb_18
  · exact lb_13
  · exact lb_4
  · exact lb_15
  · exact lb_3
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_17
  · exact lb_21
  · exact lb_10
  · exact lb_20
  · exact lb_5
  · exact lb_16
  · exact lb_19
  · exact lb_14
theorem sub_32 : ∀ b ∈ bds_32, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c888c418a877c3a6ef56a13629e55b44b2a3db6322e320030c5300330002fc12f812d492d402c442c402ac62ac02a812a8028c7274625c6173b08ba00610001 0x85a201ca580094a003e92003d20004a3c00b4680160d001cb4005a7c0134f00169d00953801d17c00b0f800e1c0096bf004d72009ad404b5980f23d004c5a0276fc012de80e1bb004b720096d4052d98025a6805a7e0174f40169d807d39012a6a00b4cc0129780252d005a590394b001295802529004a510094a001690403d20004a3e00947a0128f00251d005a390254700128d802d1a805a340094640128c40251801496600725c0161f801c3900386a00b0cc00e1680242b00383d00707400e0e401c1c00483600706a0160d001c18803819013ade02759c04e37809c6b0138ce02718c0662d80cc570136d6026d8c05dad80bb4b01768603295802cb380596600b2ca02656c04cad0099570192ac02653c024a700994b00d29402651c034a30099430092840264fc03c9f00993300f26400e1bc02c3700386d0070ce00e19401c318038620070b600e16801c2b80585600709e00e12c01c2380384300707e00e0cc01c0d80381a0070320175b804637008c5e00d6ba012d64035aa804b5102568a01e96403d2880585e0070ba00e16401c2a8038520070a200e14001c1d0058360118be02315c045af808b5b0116ae022d4c075a580eb4700b4be01696c02d29807a4b00f48e01e8fc03d1d807a3700f46600e17c01c2d80385700709600e11c01c1f80383b00706e00e0cc01c1780382b00704e00e08c046b7808d670118de0231ac04633808c630258b604b15c045b5808b6301f6b603ed2c07da180596f00b2dc0165b4044ad80895a0112ae064558044a780494e01129601a528044a38069460112860125080449f80793e01127a0604f00449a80893300f26400e1bc01c3680386b0070ce00e19401c2d80385700709e00e12c01c2500384700b08c00e10c01c1f80383300703600e06409637812c6b0258ce04b18c0a5b5814b6302569604ad0c094b780896e0252d60265a8094b38099660252c602258802caa81294f00929c04a52c034a501294700d28c04a50c024a101293f00f27c04a4cc03c9900386f0070d600e19c01c3180385500709e00e12c01c2500384700b08c00e10c01c1f80383301bade03759c03637804c6b00d8ce01318c0262d806c570396d6072d8c06dad806b4b00d692012d0c0e5a080da5600d2de0225b8034b580696a00d2ce026598034b180696200d2b601a568034ab80d95600b28e01651802ca280693f00f27c01a4cc0349900386f00b0dc00e1ac01c338038630070c400e16c01c2d00385700b0ac00e13c01c2680384700708a00e10c01c1f80383300703600e06405eb780bd670178de02b1ac05e3380ac630158b603b15c03da100ea5600f2de0225b803cb580796a00f2ce02659803cb180796200f2b601e56803cab80e95600f29e01253803ca580694a00f28e01a51803ca180494200b27a00e1bc02c3700386b0070ce00e18c01c3100385b0070b400e15c02c2b00384f00709600e11c01c2180383d0268c800e5a002cb200386800b0c800e18001c240058440070a000e1400823e012b7c01e6e00389c002cbe00397000b0f800e1c001c2800c24802529001613001c20012c540146a804a4e002c9a00383800b06800e540041b600736400c6a804a4e002c9a00383800b068046d5001c9c0059340070c000e0e002c1a012c640258a80424e001c3000383800b0680495bc08ab580d567016ac604adbc049b5812b6700a6c604ad7c021ad812b570066a604ad140a535814a630294b605294c0951d814a3300b2de0165ac064b500596700b2cc01658c01cad80395900b2920164fc02c9d80d93a00b26e0164d802c9980592f00b25c01648c0749100386f00b0dc00e1ac01c338038630070c400e17c02c2f00385b0070b200e14c01c2900385100707e00e0ec01c1d00383700b06c00e0cc01c17803823054ade0a159c0963782646b0258ce08918c10a2d812c570406d607cd8c0a5ad812b4b0366860169bc02d37005a6b0344d401699c02d33005a6302e4c401696c0b12d005a5700b4ac01693c02527005a4b02a49401691c02d23005a430094840168fc02d1f005a3302846400855801c9700386f00b0dc00e1ac01c338038630070c400e16c01c2d00385700b0ac00e13c01c2580384a00708e01611801c2180383f00706600e06617a2fbfc4577d86bef7cd6dec9abbba353762696e54d1dc512db6e2536ba496d588ed9f919b0d15f5fc2ae6d451cd009f91f13721825e34c17c01c2d8c20570070a600e12c5202389003f0070760dc0dc01c1982b02f00704600e06c0080b80003f 16 65535 6 63 11 2047 23 8388607
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x88012200086e261b8086c0610957d4ddd2466e0d1924c5e0d15d36522a52f33462b516053f8c0f78d382b8c4b82b8b4ad0225cb093871e0dc730a1cc00679712ce42fb7056d0002b 0x1cb5c07b503b15c058343d25c05a5805a5407a5004a4c06a443a15c0382805824059340ac5a11c5608b6e08b6214b5a11b563b26a11a3a3a16a1c9660694a069460593a0586e038620385a058560381d0381a058160381505d7e0bd7a05d760fd7214d6a05d660ac6a11c6603c5e03c5d3e37a13a7e3c27a1ca7613a7214a6a14a6605a5e1ca5d1ca5c05a5a05a5905a5805a5605a5505a5405a5207a5107a5004a4e06a4a06a4604a421797e149660595e3915c0587e038720386a058660485e0385d0484e0384903842038410382d0382a0382903828058260382505824038218d56f8756705c6f05c6e05c6b8546a05c6705c6605c638046205c5b7f45a05c5705c5606b6f04b6b06b6704b6304b5b7e35a06b577d35603b4f03b4e03b4d7c26b7726314a5b05a4b05a4905a437624106a3b04a336d16f61167501570594f3f14d05947059450493f069373812f0386f0586e0386b0386703863038620385b0385a03857058560384f0484e0384d0383f0483e0383b038390383303832038310382f038230381b0381a03817058160fe7e0be7a0be760fe7204d6e0ac7a0bc7604c590eb7a0eb6207b6015a7e05a7a0ca7605a7210a6e05a6d17a6c05a6a05a6905a6806a6605a6506a6405a6205a6105a6004a4e05a4a05a4905a4806a4604a4205a4104a4003a3d1296d10965129550a94d109450592d129250587e038720386d0386903865038610384d03845038310bd6f09d670bc6f09c6b09c670ac630ac5b0ec5705b6f08b6e05b6d03b6b05b6705b6505b6305b6205b5b05b5a05b570eb5605b4f04b4e05b4b05b4705b4304b4207a5b07a5707a4f07a4b07a4707a4305a3f05a3d03a3b03a3a03a3703a3603a3503a3403a330b96f099670e9570a94f2f1470593f0593d05937179350792f079270386f0586e0386b0386703863038620385b0385a03857058560384f0384b03847038430382f0382b0382a03829038270582603823038210381b0381705d6f05d6e05d6d08c6f08c6708c5f08c5d08c570bc5508b6f08b6b08b6708b6308b5f06b5d08b5b04b5908b5706b5508b5304b510ab4b15b4708a6a03a5a03a580896f0896d089670b9650895f0895d089570b955159470a93f1c9370386f0386d0386b03867038650385b038590384b038470383f0383b03837038330381b0381705d6f05d6e05d6d09c6f0cc6d09c6709c6509c5f09c5709b6f06b6d09b6b04b6909b6706b6509b6304b6109b5f09b5b09b5709b530ab4b0cb470996f1c96d09967099650995f1795d09957099550c9470a93f1c9370386303862038610385f0585e0385d038570385503853038520384b0384a03847058460383f0383b03837038330381b038170ed6f08d6e0bd6b09d6a0bd6709d660ed6308d6205c5e15b6f0ab6b0bb670ab630eb5f06b5d0ab5b04b590eb5706b550ab5304b510ea6a1596f0b9670e95f0e95d0e957179550a93f169370386f0386b0386703863038450383f0383b03837038330381b038170dd6f0bd6706c6f06c6e06c6b09c6a06c6706c6606c6308c6206c5b0dc5a06c5706c5606b6f04b6b06b6704b6304b5b06b5705b4f05b4e05b4d1196f0b9670d9570694f1194d06947069450493f069370386f0586e0386b0386703863038620385b0385a038570585603843038410383f0383d0383703835038330381b038170fe7e0be7a0be760fe7210c6d04c6910c6504c6112c550eb7a0eb6207b6015a7e05a7a0ca7605a721ca6e05a6d17a6c05a6a05a6905a681ca6605a6517a6405a6205a6105a6004a4e05a4a0da4604a4203a3d0b976169460592e0592c0587e038720386d038690386503861038310381517b5c05b5003a340585c038500fd7e0bd7a0bd760fd7216d6a10d660ac6a10c662f37a1ca7e05a7a1ca7605a7205a6a16a6610a5e05a5d17a5c05a5a05a5905a5806a5605a5506a5405a5205a5105a5004a4e05a4a06a4604a4203a3d169660495e0494e0587e038720386a058660585e0385d0585c0385903855038520385103850038310eb6a08a6e09a6a09a6608a6217a5504a4e06a4a06a4604a420b966038250381515d6f0bd6712c6f0ac6b0bc670ac630ac5b12c5717b6f08b6e0bb6b09b6a0bb6709b6617b6308b6217b5b2d35a17b5717b560ab4f04b4e12b4b06b4a12b4706b460ab4304b4217a6a0b9660593e0386f0586e0386b0386703863038620385b0385a03857058560384f0384b03847038430381515d6f0bd6717c6f0ac6b0bc670ac630ac5b364573536a05a6f3426e05a6b05a6a05a673326605a6305a6205a5b05a5a05a573225605a4f04a4e05a4b05a4a05a473124605a4304a4203a3d1796f0b967301570a94f2e1470592f0592d059272c1250386f0586e0386b0386703863038620385b0385a03857058560384f0384b0384703843038310381b0381713d7613d6610c6d04c6910c6504c6114b6913b6114b5905a7e09a7a05a7608a7205a6e05a6d05a6c0ca6a05a690ca6805a6605a6505a6408a6205a6108a6004a4e0da4a05a4604a4205a3e0ba320392e0587e038720586e0386d0586c03869038650386203861038600384a05846038190597c0587c13d7e13d6e10c7d04c7910c7504c7114b7914b7105a7e05a7d05a7c09a7a05a7909a7805a7605a7505a742927205a7112a7005a6e09a6a05a6608a6204a4e0da4a05a4604a4205a3e0ba320392e0587e0387d0587c03879038750387203871038700586e038620384a058460381905a6c12a6805a640ca600a154038680586412d7e04d7d04d7504d7204d6a12d6610c7604c7504c6a2746604c5e04c5d0ab4904b4105a7e09a7a05a7608a7212a6a05a6604a5e04a5a04a5604a5204a4e04a4d04a4c04a4a05a4912a4804a4605a4505a4404a4204a4104a4005a3e0aa32091660392e0587e038720386a058660385a048560384d0384a0384903848048460384505844038410381905a6c12a6805a6412a6005a5407164061540386805864058542435a073560596e089621295a059560494e049420493e039390393203931039300586e038620385a058560384a048460583e03839038320383104d7d04d7a12d7604d7510c7e04c7d04c6a2546604c5e04c5d0ab5904b510ab4904b4105a7e09a7a05a7608a7212a6a05a6604a5e04a5a04a5604a5204a4e04a4d04a4c04a4a05a4912a4804a4605a4505a4404a4204a4104a4005a3e0aa320516604946231440392e0587e038720386a058660385a048560384d0384a0384903848048460384505844038410381904d7a12d7604d6513c7e04c7a16c7604c7204c650ab5904b510ab4904b4105a7e0ca7a05a7612a7204a5e04a5d04a5c04a5a04a5605a5505a5404a5204a4e04a4d04a4c04a4a05a490da4804a4605a4505a4404a4204a4104a4005a3e0aa320392e0587e038720385d0385a0485603855058540384d0384a0384903848048460384505844038410381913c7214c6a1e45214b6a14b6604b5e10b5a10b5604b5213b4d05a7e09a7a05a7608a7214a6a05a6604a5e1ca5a05a5604a5205a4d05a4c05a3e05a3d05a3c0fa3a05a390fa3805a3605a3505a3407a3205a3107a30149660392e0587e038720386a058660385a058560384d0383d0383a0383903838058360383505834038310381913c7a13b6a14b6604b5e10b5a10b5604b5213b4d05a7e09a7a05a7608a7214a6a05a6604a5e1ca5a05a5604a5205a3e05a3d05a3c13a3a05a3912a3805a3605a3505a3407a3205a3107a30149660392e0587e038720386a058660385a058560383d03839038350383103819 18 262143 7 127 11 2047 20 1048575
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x88851102104c20084010316040c0807c92f60de03355b6984cc1d2bba501468e8d01180a1473b9c6254b2496402c025314a6014c0290252006ed8037 0xed001c1805c7c138f0171d2f23806b7c096e1749c02c3e038700bac012d403d280585c070a016052db3c08e70b46d822da2c9b208b60b06a95c4d02c0a05b64236a8364d08e2a05b6c070d016190241a058140d8aa22db84db509b66116c412d381da503b46076841e8e43d18d21660d28c524b82c37038620909c0e1081c1e8383a07072160d81c1a84834070620e0542c0a06b6c0b0d816df02dba42358a46a01a9f08d220587c27cfd7d9eae33b13e720b8fc331e82e3b564720b8dc171b42e365546a0b8d3251a02e3305c650b8c9511882e30d34600d6da12da435b284b610d6aa46d501da703b4d294d2529842d248ea41a22ec165182ca2069362925c161f81c390386d070d40e1a41c3405866070ca161901c308484e0709a120f81c1c83832070620e0542c0a05a5c116d832da065b208b609e2c8161b01c3005a64236f826de04dba4d370982f8161f01c3809c6a138cc12d5425a687a490f4830c5982ca3049361525c161b81c310384d0702a1b15445b709b6a136cc22d888daa84b4e076940ed181da107a390f4630859834a30d9362925c0e0f41c1c83835070620e0543da00fa4c0f4903e9103d203b13c742580e0a02c12059388e4981e9208d2207a408c248229b08db706b6d0d6cb10d8a19a511b460b4dc169b42d3605a65114c4229788d2e91a55114a5089288d233a169822c2161b81c3683865070c4161781c290384a0b08d395be5ab386c6f098d61b19c263184c5b948b41b15c8e2b11b6f116dc46dac4db511b67136cc46d8c45b111b5b926b446d5c8dab03b4b07695209ae293194a5b0d4961290c8d1d87a39234661e8c600b3069460b26ce44b81c378586e070d60e19c1c3183862070b60e1681c2b858560709e0e12c1c218383f0707a0e0bc1c1183815 15 32767 6 63 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xeceba1e2cbe5901a8294f068e444766decdb01aa335015d34b9056a22d0158087bd4e449c0236085f34bc097802c0c521896392c0219008ec1000008 0x2e3785c6b198d41719c2e3305c63096de12dac25b384b63096aa12d3c2da704b4d154d62a98c2d2585a490b4862a904251d84a33dc2df9059c2ca7ca14d0b28e16514249f849371525e0e1bc2c370386b070ce0e18c1c310384f0909c0e1341c1f8483e070760e0e41c1983832070620e0bc1c118381b070340e05c2c0b06d6f0dad61b59c36b184c5e0b6de16dac65b505b670b6cc16d8c1dad83b590b692529aca53186a5e0d4b61a94c352905a3b0b472168cc75189196f232ce1a57c34ab919450b27e464f42c9b859352325e0e1bc2c370386b070ce0e18c1c310385f0b0bc0e16c1c2c83853070a40e1441c1f8483e0707a0e0bc1c118381b070340e05c2c0b05d7e13af4175d846b914d6a0bacc2b1a8a63303c5e078ba4edc8a5b505b520f6a012d08a53514a660b4bc3e9747d2e05a5a0b4b2169602d2b05a550b4a8169483d2887a500949c1a928352304a422747b205742caabe13d7825a5e4942c3f03872070d416198242f0385d0909c0e1241c21038410707a0e0b41c150382907050160981c1285824070420e0682c0b03830158b4531582db314b5a296ac12d381da503b46076844e9aa389efb1350b0dc0e1881c2d058560707a0e0e41c1a83831090491c9702d2c05a54f24a1185701c140582407030175f84ebd05d7611ae4535a82eb30ac6a298cc0f1781e2e93b7a274d4529982d2f13a5df44b8169682d2c85a580b4ac169542d2a05a520f4a21e940252706a4a0d48c129089d1ec515d0b2aa4e4b7c0928587e070e40e1a82c330485e070ba121381c2483842070820e0b41c150382907050160981c1285824070420e0682c0b0bd6f17ace1b1bc263586c67098c61316c562d06c571d8ac1eda835a507a6f114dc1e9ac3d3507a67134cc1e98c3d3107a5b0f4b41e95c752b03a4b07494168f45cb78b9671d2ae1253c34a38792f0f25a1e49ca4928386f0b0dc0e1ac1c3383863070c40e16c1c2d038570b0ac0e13c1c25838430707a0e0bc1c168381b0702e171f38a3c05c74ea8e0161f01c3805d68de8b4471582db37135ae66ac12d381da503b46076841e8e43d18939662f25c161b81c310385a0b0ac121381c210383d070740e0e42c1b03835090680e0c4241a08b6ce26d036d9045b004834de8d0171902c360386027adbd15942e3f09c7a0b8ec231c82e3705c6d0b8d84f1a82e34f24680b8cc171942e3208c620b8c223183822d05c560d6da12da435b284b61dc6b446d581da703b4d2f4d24e9842d248ba41272ec4e598bc970587e070e4161b81c368586c070d20e1941c3103861070c00e1682c2b0484e0709a120f81c1c8383207062171b0663405c64ce8c1a116035b604b600b0d80e1802dbe0893c0bac012d403d28038500b6dd9cd6b51ab04b4e076940ed181da107a390f4620e0f41c1c838350706216d5342be0db7c136f026dd339b84213c138f0171d035be4414c0b0f80e1c04e3c05c741b6f812dc218a60587c070e01ed43192e05a580b4a81e94208ae038280b049b15f6e2ba85c7e0b8fa171f04e3d05c79138f0171d82e3a85c74d68e4171c74a3805c6e138d41719846316645a0b8ac46df835be86b7c096f21add729b904b71096e190d688dab03b4e0769af09e7113885a49174824e5f89cb7511560b29d005302c3f0387d0b0f80e1e41c3a83872070e20e1c02c3703862070b41615824270384d0907c0e0e41c1903831138f16d1c02e2e604580b8a8271401c2c05854 15 32767 6 63 11 2047 19 524287
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf5466926ee8d5e32ae0250ec6810d283193024980243131f05821b3a8d19480ca0062c4ab0cd5408a8834ecb27405330e80b23a4c139349c00439521c00ee40318c0031 0x8c5f08c5703b5f04b5b04b5704b5304b4b04b4704a5f04a5b04a5307a4b07a4704a3f04a3b04a3704a330895f089570e9470493f049370792f079270385f0385b03857038530384b038470383f0383b03837038330382f0382b03827038230381b0381704d6f04d6e04d6d08c6f08c6708c5f08c5d08c5716c5503b6f04b6b04b6904b6704b6304b6103b5f03b5d03b5b03b5904b5704b5503b5303b5104b4b04b4708a6b08a6308a5b08a5a07a599e25808a5608a5307a510aa4b04a3b04a330896f089670895f0895d0895712955129470493f049370a92f0386f0386d0386b0386703865038630385f0385d0385b03859038570385503853038510384b038470383f0383b0383a0383704836038330382f038230381b0381704d6f04d6e04d6d09c6f0cc6d09c6709c6509c5f09c5704b6f04b6d03b6b03b6903b6703b6503b6303b6104b5f04b5b04b5903b5704b5304b5104b4b04b4a04b470cb4609a6b07a6909a6307a6109a5b09a530aa4b04a3b04a330996f1296d09967099650995f099570c9470493f049370a92f0386f0386d0386b03869038670386503863038610385f0385d0385b0385703855038530384b038470383f0383b03837038330382f038230381b0381710d6f08d6e10d6b09d6a10d6709d6610d6308d6204c5e04b6f04b6b04b6704b6303b5b03b5904b490aa6b0aa630aa5b07a590aa5307a5104a3b04a331296f129671095f1295d1095710955129450493f049370a92f0386f0386b03867038630385703855038450383b0383a0383704836038330382f038230381b0381710b7c04b7810b7404b7013d6d9a56504c6d04c6904c6504c6104c5a12c5608b7e04b7a09b7604b7208b6e04b6d08b6c04b6a04b6904b6812b6604b6510b6404b6204b6104b6004b5a12b5603b4e03b4d0aa690aa610aa3904a3113976139660a92e0386d0386a0386903868058660386505864038610384a038490484603841048360383506c6c04c6010b6c04b680cb6404b609857d9457512c7e04c7d10c7c04c7904c7504c7204c7104c7004c5a12c5612b7e04b7d10b7c04b7a04b7904b7809b7604b7509b7404b7204b7104b7008b6e04b6a09b6604b6204b5a12b5603b4e03b4d0aa790aa710aa3904a311397e1396e931560387d0387903875038710384a038490484603841048360383509b5c04b5810b5404b5006c7c04c7010b7c04b7809b7404b70952700587c038700db7c12b4410a7c09a7412a4413e7e9667a9467613e7204c6d04c6904c6504c6104c5512c5412b7e04b7a0cb7604b7212b6e04b6d10b6c04b6a04b6904b6812b6604b6510b6404b6204b6104b6004b5512b5403b4e03b4d0aa690aa610aa3904a31931760494604936169340a92e0586e0386d0586c03869038650386203861038600384a03849048460384104836038350381516d6f16d6710c6f08c6e10c6b09c6a10c6709c6610c6308c6210c5b16c5a10c5710c5604b6f04b6b04b6704b6304b5b04b5a04b5710b5603b4b03b490aa6b0aa630aa5b0aa4b07a490aa4307a4104a3b04a33169560494e0493e0386f0386b03867038630385b0385703847038450383b0383a0383704836038330382f0382303815a256fa056704c6f04c6b04c6704c6304c5b04c5a04c579f45604b6f9d36e04b6b04b6a04b679c36604b6304b6204b5b04b5a04b579b35603b4f03b4e03b4d0aa6b0aa630aa5b04a4b04a4304a3b0aa3904a3304a319916f97167921570494f049470493f0493d04937911350a92f0386f0386b03867038630385b038570384b0384a03849038470484603843038410383704836038350382f038230381b0381705c6c0cc6805c648f46006b6c04b604f14c0586c0386013d7613d6605c7e09c7a05c7608c7205c6e05c6d05c6c0cc6a05c690cc6805c6605c6505c6408c6205c6108c6006b6d04b6906b6504b6103b4e03b4d14a6913a6114a5905a490ba411396d8e1654e14d059450587e038720586e0386d0586c03869038650386203861038600484e0384d0483e0383903832038310381a0581605b7c0587c038700383004b4007a300383005b6e04b4e03b4a03b4603b4207a3907a314d13d8b1350586e038620484e038420483e0383d03839038350383203831038300381a058160483405c7c8947805c744d4704c14c0587c0387013d7e13d6e05c7e05c7d05c7c09c7a05c7909c7805c7605c7505c748c47205c718a47005c6e09c6a05c6608c6206b7d04b7906b7504b7103b4e03b4d14a7914a7105a490ba418817d5c1754b14d059450587e0387d0587c03879038750387203871038700586e038620484e0384d0483e0383903832038310381a058160cc5a0cc5605b660cb5a0cb5604b4e06b4a06b4604b4207a3907a31099660c9560494e0993e0b92e0586e038620385a058560383d03839038350383109d6f09d6706c6f06c6d03c6b06c6706c6504c6304c5b0cc5a06c570cc5605b6705b6605b6509b5b09b5a09b570cb5604b4f04b4e03b4b03b4a03b4703b4603b4303b4209a6b09a630ba5b06a4b04a4309a3b07a3909a3307a310996f099670c9570494f069470993f0993d09937861350b92f0386f0586e0386d0386b038670386503863038620385b0385a03857058560384f0384b03847038430383f0383d0383b0383a038390383705836038350483403833038310382f038230381b0381705d6e08c6e08c5e06b5d04b5906b5504b5107a5907a518415d59155581450585e0385d03859038550385203851038500381a0581605b6e8235a5935604b4e06b4a06b4604b4207a3907a310896e571560893e0383d03839038350383108d6f08d6706c6f06c6d04c6b06c6706c6503c6304c5b06c5705b6f05b6e05b6d08b5b08b5a08b578335604b4f04b4e03b4b03b4a03b4703b4603b4303b4208a6b08a630fa5b06a4b04a4308a3b07a3908a3307a310896f08967561570494f069470893f0893d08937811350f92f0386f0386d0386b0386703865038630385b038570384f0384b03847038430383f0383d0383b03839038370383503833038310382f038230381b0381a038170581606c6f04c6b06c6704c6306c550db6f08b6e0db6b09b6a0db6709b660db6308b6205b5503b4b03b4a14a6b14a6306a4b04a430da3b07a390da3307a317016f661670494f069470d93f4913d0d9370d9351492f0386f0386b0386703863038550384f0384b038430383f0383d0382f038230381b0381a0381705816 17 131071 7 127 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe9d1dabdd906cabac35dc148b1fea5b1a4459774974095c693c8886e7e297c866ff3642f58ae57455740570155c54b2b3f30342c257b23c6192b18040cae0032 0x5c6e06b4d04b4906b4504b4107a4907a410896e0894e169360384d0384903845038410383a058360381905c6f05c6e05c6d08b6f08b6b16b6908b6708b6308b6108b4f06b4d08b4b04b4908b4706b4508b4304b4108a6b08a6308a4b08a4a07a49bf24808a4608a4307a410fa3b0fa330896f089670894f0894d08947be1451693f169370f92f0386f0386d0386b0386a0386705866038650384b0384a038490383f0383b0383a0383705836038330382f0582e03823038220381b0381a038170581616b6c05b6805b6416b60038380583405e7e09e7a05e7909e7805e7608e7205e7116e7003d6e0cc7e04c7d04c7504c7204c6d04c6904c6504c610cb7604b7505b6e04b6d16b6c04b6a04b6904b6805b6604b6505b6404b6204b6104b6004b4e04b4d05a690aa610aa3904a311696d059650493dbc1350387a05876038590384a048460383d0383a0383903838048360383505834038310582e038220381a0581605c6e05c6908c6205c6104c5e03c5903c5203c5103c5004b6a0cb6604b4904b410aa3904a311694d059450386a058660585e0385903852038510383a048360582e038220381a0581616b6c05b6805b6416b600596403838058340581405e7e09e7a05e7916e7805e7608e7205e7108e7003d6e04c7d04c7a0cc7604c7504c6d04c6904c6504c610db7e04b7d05b6e04b6d16b6c04b6a04b6904b6805b6604b6505b6404b6204b6104b6004b55ba35404b4e04b4d05a690aa610aa4904a410aa3904a311696d059650493db91350387a05876038590384a048460383d0383a0383903838048360383505834038310582e038220381a0581606c6f08c6e06c6b06c6a06c6709c6606c6306c6206b6f04b6b06b6704b6305b4705b4605b45b626bb326306a4b07a4906a4306a4106a3b04a331196f119670694f0694d06947119450493f069371192f0386f0386b03867038630384b038490383f0383d0383703835038330382f038230381b0381a038170581607b5806a5c07a580fa5406a5005e7e09e7a05e7608e7203d6eb646d04c6905c6504c610cb7205b6a05b680eb4205a6e0ca6d0fa6c05a6a05a6905a6805a6605a6505a6405a6207a6107a6004a4e0ca4a0da4604a420ca3dab16d059650e93d0c92d179250387a05876038590384a058460383d0583c0582e0382d0582c03829038250382203821038200381a0581606a5c07a58b425406a50038280582416a6c05a6805a6416a60a916c03828058240381805e7e09e7a05e7608e7203d6eb346d04c6905c6504c610cb7a05a6e0ea6d16a6c05a6a05a6905a6805a6605a6505a6405a6207a6107a6004a4e0da4a0da4604a420ca3da816d059650e92db21250387a05876038590384a058460382d0382a0382903828058260382505824038210381a058160bc6f0ac6b0bc670ac6307b4207a6f08a6e07a6b07a6a07a6709a6607a6307a6207a4f04a4e07a4b06a4a07a4706a4607a4304a4205a3d0b96f0b9670a94f169470792f0792d07927149250386f0386b03867038630384f0384b03847038430383d0381b0381716a6c05a6805a6416a60038280582405e7e0be7a05e760fe7203d6e15c7e04c7204c6d04c6904c6504c610eb7a05b6207b6004b4a13a7e04a7a0ca7604a7205a6e04a6d16a6c04a6a04a6904a6805a6604a6505a6404a6204a6104a6004a3d1696d059650492daf1250387a05876038590384a048460382d0382a0382903828048260382505824038210381a0581605d7e09d7a05d7608d7205d6e05d6d05d6c13d6a05d6916d6805d6605d6505d6408d6205d6108d6003c5e0db6d04b690db6504b6111b5d04b5905b5504b510ea690ea6105a590ba510c9760c9661592e0387a058760386d0386a038690386805866038650586403861038490383a058360582e0382205d7e05d7d05d7c09d7a05d7909d7805d7605d7505d740cd7205d7116d7005d6e09d6a05d6608d6203c5e0db7d04b790cb7504b7111b5d04b5905b5504b510ca790ea7105a590ba510c97e0c96e0387d0387a0387903878058760387505874038710386a05866038490383a058360582e0382207b580fa5c07a580fa5407a500594816a5c07a58aa25407a50a912416c6f08c6e16c6b09c6a16c6709c6616c6308c6212b6f16b6b12b6716b6312b4f06b4d16b4b04b4912b4706b4516b4304b41ab26ba826316a4b07a4916a4307a4112a3b16a33059461693e0386f0386b03867038630383f0383b0383a0383705836038330382f038230381505e7e16e7a05e7616e7203d6e04c6d04c6904c6504c6112b7e04b7a0cb7604b7205b6e04b6d11b6c04b6a04b6904b6805b6604b6505b6404b6204b6104b6005a690aa610aa3904a310596e1696c04946049360387a05876038590384a048460383d0383a0383903838048360383505834038310582e0382205e7e0be7a05e760fe7203d6e11c6d04c6905c6504c610eb7a13a7e0ca7a0ca760ea7205a6e0ea6d16a6c05a6a05a6905a6805a6605a6505a6405a6207a6107a6004a4e0da4a0da4604a421597e0387a05876038590384a058460582e0382d0582c038290382503822038210382005d6f05d6e05d6bc056a05d6705d6605d63bd56203c5e16b6fbb36b16b67b836305b5fb735d05b5b04b5905b5705b5505b5304b51b526bb126305a5b05a5905a53b025116a3bae233ad16fac1670595fa715d0595705955a613f16937a512f0386f0386b0386a038670586603863038490383f0383b0383a0383705836038330382f0582e03823038220381b0381a038170581606c6c04c6010b6c04b680cb6404b6013d7613d6604c6d04c6904c6504c6108b7e04b7a09b7604b7208b6e04b6d08b6c04b6a04b6904b680cb6604b650cb6404b6204b6104b6003b4e03b4d0aa690aa610aa590aa3904a311396da31650493d169350386d0386903865038610384a038490484603841048360383510b7c04b7810b7404b7013d7e13d6e04c7d04c7904c7504c7116b7e04b7d10b7c04b7a04b7904b7809b7604b7509b7404b7204b7104b7008b6e04b6a09b6604b6203b4e03b4d0aa790aa710aa3904a31a117d941750493d169350587e0387d0587c03879038750387203871038700384a038490484603841048360383506d6f10d6b06d6710d6304c5e04b6f04b6b04b6a04b670cb6604b6304b5f10b5e04b5d0aa6b0aa630aa5e06a5b0aa5310a5204a3b0aa3904a3304a311296f129671095f06957129450493f0493d04937109350a92f0386f0386b03867038630385b038590385703853038510383704836038350382f038230381b03817 16 65535 6 63 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x80a6602807e649ddb876a19d0156d4d9a81a696158b355c6cd4fc44dec112ca3ded8daba304ccbb0c2e0189e34278009c832700484af20a106bae1a01c4eb30bb00278e03cc4001e 0x13ada03d6901eb280f585c08dc06b6d025b481ad94096c214a6e03d34b7c9880f4c207a600a4b70161b8070da0586c01c3480e194070c40386101c1d0160d80702a05c6e0462f023149ba6dc06a6d035328129240948212a3503cb481e584070ca0584e01c2680e114070840382a02c1300f9f807cfa08d7e04ebd0275d811ae405d6e02eb68175b00bad4e456971ab4017599c2acade56402eb10175840bac005b6d025b4836d94096c210b5d025ac842d54096a212b4507534816984174b20ba51064bb016599b82c8169360a49700e1e8070f20587601c38816198070ca0585e01c2e816170070b20385501c2900e144070a00383a02c1b0160b8070440381502c0a046df0096f011b74025b800e0e00b06812b6e025b6812d94096c404b4a095a30169b8094da05a6c02532812988114bc04a520252504a918070740483601c1680e0a80904c0382501f3f00f9f40badada565026368131a4098ca04c610262d04b158116fc04b7a04dbb012dc80b6dc04b6d02db6012da8096d204b6802db3012d94236c804b62025b0812d80096b412b56055348169841547204a3102cb33645900928c0493601c3d00e1e40b0ec0387102c3300e194070940484601c1e80e0e807072038380241b00e0d40b0680383102c1700e0882d8b410c5601db700eda80d6cc03b620b5ad05ad580969c07a3903d1885a5580929c0386a02c3300e1280b08c0383d01c1d00e0e40b06c0383502c1a00e0c40b05c0382203da803e9700d4b006a5403d2800f9f807cfa05d6d0b6b28231f8138f409c76046390171b80b8da05c6c02e350431a5ae8d005c660363281b1900b8c405c6102e3005b168218ac05b6d025b481ad94096c216b5a085ab3589a40b4c20ba4905d2085a5580929c0493e01c3d00e1e40b0ec0387102c3300e1940709a0384a01c2480e1200b08c0384502c2200e104070740583602c1700e08807cfc03e7d02eb68535940b8da04c6908e32813184176f405b6a03db40229f8134f409a76045390169b80b4da05a6c02d3501e9a40f4d005a6605d328729900b4c405a6102d3002e968294ac04a4e05d25042918094840897e0a4ab00e1e8070f20587601c38816198070ca0384a02c230160b80705a0582c01c1480e094070440382101c1000f5bc07adc03d6d04637c2919c0b8be05c5d02e2bc25154116df0736b829b3822d8c0b6be05b5d02dad812d640b6af0435502da9812d46066970034707d3582298c0b4b6ff25902d2981694429496fe23b7c9198225bdf02ce0595f02cae81655dca2aadb1476c09fb544dda825e0386b01c3500e1a4070ce0586601c3180e184070ae0585601c2a80e12c0708e0383f01c1d80e0e80706e0583601c1980e0bc0b05c0382301c1100e06c070340381702c0b00f5ac07ad409c6602e2b032dbc136d609b67065b1832d7c0d6ba0cb5b025ac832d5c0d6aa0cb53025a88269ac174c60ba5b03d2c82e94c0f4a20ba4905d1d82e8cc192de09967064af84e574192ae0c9556309f85a4dc1725e0386f01c3580e18c070be0385d01c2280e0fc070760383701c1980e0bc070460381b01c0b8135bc09adc03d6b01eb500f59c07acc03d6301eb10331bc138ce06c5f0362e81b15c1b8aa03b6f025b5826da80d6ce06b66025b1816d5c0b6ac05b55025a581ad1c134d60ba630352d81e9640d4a606a5105d2581a8ec0d47204a3305d188465bc132ce0695f034ae81a55c232aa0d9470249f81a4dc1725e0386f02c3700e1ac070ce0386301c3100e17c070ba0385b01c2c80e15c070aa0385301c2880e12c070940384702c2300e0fc0707a0383b01c1b80e0d4070660382f01c1180e06c0702e03e7e01f3e8131f4098f404c790263c0171d8098ea05c74026388131a8138cc04c5502dbf012df41b6f804b7a025bc812de00b6ec04b7502dba012dc8096e204b70045b7012da8136cc04b62025aa8169e4154e20aa490252082a8e409462cc17d02cba8125342d28a0493d0b49a8161f8070fa0586e01c3480e188070c20384d01c2280e0f4070720383501c1880f9f807cfa05d7e036be81b5f00baf405d7902ebc0175d80baea05d7402eb90435c427ae008d6e04eb502759811ac404c5e035be816de8096f204b7802dbb016dd40b6e804b7104db5026d980969205a7907538842978174b210a5205d2882e940174720ba31094be8165d4252ba10955094a284a4f42126a0587e01c3e8161b8070d20386201c3080e174070b20385501c2880e0f40706a0bd6f04eb382f1bc138d609c670563182b16c1d8ae07b6a01d3580e9a80f4b607a5a03d2b83a9580f49e04a4e03d2581a9280f48e06a4603d218129080b47a0b96f04cb383a55c1529ec414703c9781e4b40f24e1492501c378161b8070d60386301c3100e16c070b40385702c2b00e13c070960384701c2180e0f40705e0382d01c0d80e05c13ada13c6e035b6812da40d6ca04b6103d3481e984132ac0b92e01c3680e054098d006c6406db6012da01b6c804b6001eb580f5a8198de09c6709e2f84f174278aecd455095b7826dac136ce13b63095af81ad74276b604b59095ab81ad54276a604b51661a584ad1c134d60ba6305d2d81e964174a607a5105d2582e8ec174660996602cab02e4b8070de0586e01c3580e18c070c40385f01c2e80e12c070940384702c2300e0fc070760383701c1980e0bc070460381502eb2329190192c805c6c01f3f00f9f40bafcc957d09ebe0175e80baf205d7802ebb0175d40bae805d72642b884f5c011adc09d6a04eb30235881b6fa04b7902dba812dc4216ba04b59085aa812d442568a05a790753882e964174a20597602cba0265982d26c0b92e02c3f00e1f40b0dc0386901c3100e184070ba0385901c2a80e1440702a11b6c025b4032d90096c003e7e01f3eb195f40baea04c7d0263c8131d4098e204c5a0962b016df8096fa11b7c025bd012de4096f005b76025ba816dd0096e404b71025b8022db8096d409b66025b1012d68256ac05a790553882a8e409462049460249b0161f8070fa0586e01c3480e188070c20385a02c2b00e0f4070720383501c1881ed40294b806a580352a01e9400b0b80385001f3f00f9f42dafa05d7502e3f01b1f40d8f805c7a02e3c8171e00b8ec05c7502e3a0171c8218e213c70046370271a8138cc08c620b62d0431580d6fa04b7902dba812dc42d6b410b5602d3cb109c4174920ba410b4ab0125380927c0587e01c3e8161b8070d20386201c3080e1680b0ac0584e01c26816130070920384501c2100e1040708003d6f01eb700f5b40b8ded246d02e33817194198be09c5702db7b44db40b6d604b6902db3816d940b6c604b6109daf826d6c136ae13b53681a5b3cd1c0b4d605a6902d31b38984134b60ba5305d2582e8ec174660596f658b681659c0b2ca1395f04cabb1c51d8a27ec313705c9780e1bc0b0dc0386d01c2f816178070b60385901c2980e148070a20384b01c2500e11c0b08c0383f01c1d80e0dc070660382f01c1180e06c0702e05c66035a6812d240d68a04b4103d2481e904132cc0994e05c9700e134070920384501c2081719c0b8cc05c6504db7826dac136d209b6704db185ad841369e06b4d04da5812d241368e06b4504da1812d04134d609a6304d2581e9241348607a4105d1d82e8cc132de0996704ca78265341328ec11450b49f85a4dc1725e0386f01c3680e19c070ca0386301c2580e1240707e0383b01c1b80e0cc0705e0382301c0d80e05c116be08b5b045ab822d4c0b4be05a5b02d2981e8fc0f47607a3703d1982257c112ae1693f0b49b81e4bc0f24e0385f01c2d80e15c0707e0383b01c1b80e0cc0705e0382b01c1380e08c0703603817 18 262143 7 127 11 2047 21 2097151
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x88ed1005ecd3d417690b4e5174a2033e187c00ee29dc03a067304da319c633806310b0595822a825500aa01501268e1acc30102100400011c0200001 0x3e7e03e7d05d6d14d6508c7e08c7205c6d04c6906c6504c610ac5a10c5604b4208a7e09a7a09a7608a7205a6e05a6d05a6c05a6a06a6906a6805a660aa650aa6405a6205a6105a600ba5a0aa5604a3d0596d129650b92d0a9250387a03879058760387105866038650384a058460582e0382d0582c03829038250382203821038200381a058160386804d6d03d6903d6503d6114c6d14c6504b6d08b5e04b5204b4a14b46fd16de81650386d0386a03869038680586603865038610385a058560383a048360381a058160582407b6805a6cfb268e826405a60e7164038280582403e7e03e7d05d6d14d6508c7e04c7204c6d04c6904c6504c6104c5a14c560bb7a05b6a07b6804b4a08a7e04a7a09a7604a7205a6e04a6d05a6c04a6a04a6904a6805a6604a65fc26404a6204a6104a6004a5a14a5604a3d0596de61650492dfa1250387a03879058760387105866038650384a048460382d0382a0382903828048260382505824038210381a0581609d7e05d7d12d7c03d6e03d6d0cc7d09c7505c5d0cc5510b7d04b7909b7504b7105b5d04b5911b5504b5109a790ba710ba5905a510897e0896e0c9460387a0387903878058760387505874038710386a03869058660386105856038550383a058360582e03822e04740595cdd14408d6ee045606b5d04b5906b5504b5107a5907a51038550383a0583603815e046cf52701497c0587c0387016e7cf317c0387004b6012c7c04c7006b74f1134038380583404c7812c7406b7c0494c0493c0583410b74ee134038380583404c7806c740db7c04b780db7404b700494c0493c05844038380583407b700f92407b7804960e927c04a78e827404a70e7124038280582403d6b03d69f746ff646df4467de46508c5ff245712b6f06b6df036b04b6912b6706b65ef36304b6108b5fed35b12b5708b53ec34b12b47eb26b07a69ea26307a610fa5b08a5314a4b12a3be62330596e0895edc146d913e03867038650385b03857038530384b038470383f0383b0383a0383705836038330382f038230381505c6c0581403c6e03c6a09c6603c6206b4d04b4906b4504b4107a4907a410384d038490384503841038150581405d7ce247c0ea701497c0587c0585c038500586c 15 32767 6 63 11 2047 20 1048575
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x928b632af85ae201aa7acb5d3af6eec1a5ac64a997bae59aa94d33532054c015300148084f4592530432c50a843daa0db3736410bfb32bc8495b31c720514111e4c3b98065140032 0x4e7e0273e83f5b42baca0ac7a0263c82f1d8098e20bc660563282ede8176d407b680453f0269e8134ec08a720353702e9b40d4d80ba6a03d3481e9a01f4cc0ba650e53201a9880f4c206a6005d2d0569580949c06a4a03523012908112fc1595602c3680e1a40b0ca0386102c1680e0a40b04a0382107f3f02f9e817cec0fe72026b702b1e8178ec04c59075bd03ad880f6c015a7e0653d0329d81d4e411a6e075368729b00d4d407a690353401a9981d4ca06a640753101e9840f4c004a4e0352501e9240d49006a460252101e904094801597e870aa0161b4070d20586501c3082a1342308a0582d01c14816094070420bd6f04eb382f1bc138d609c670563182b16c1d8ae07b6f045b701edb40f6ce07b6503db181ed880f6b607b5a03dab83ad580f69e04b4e03da581ed1c0f68604b4203d2d81e95c0f49e07a4b03d2381e90c0f47e07a3d05cb703a5580f24c0b86f01c3582619c070c60385b0742b82a13c070963e04701c2181e0fc0b07a0383b03c1b8160d4070660782f01c1581e09c0704607d6f03eb701f5b4118de08c670462f823174118ae0bc55045b7822dac116ce08b63045af81ad74116b604b59045ab81ad54116a604b51055a5856d1c114d40886f01c3582219c070c60885f02c2e80e16c070b20885702c2a80e14c070a20384b09c2382a0fc070761383701c198275bc13ace09c6f04e3582719c138c60ac5b0662b81e99c134cc07a6503d2d81e9680f4ae0ca5603d278129380f49606a4a03d2381a9180f48604a4203d1e8265b8192ac0792604c3780e1ac130ce0386301c2d83215c1509e0384b1e02380e10c0f05e0582d01c1580e0a40f04e0582501c1180e0840fade07d6e03eb68271bc198da09c6704e3282717c138ae09b6f035b6826dac096d209b67035b2826d8c096c209b5f04dad826d5c136a60ab4b065a38265781928c0986f04c370161b40b0d80386b01c3482619c0b0ca0386304c3100e184070c00985f01c2d82615c070a60384b0642382a0fc070761c83701c198235bc11ace08c6f0463582319c118c60ac5b0762b81eda80f4de08a6e03d3681e96c0f4b407a570752b01e93c0949c07a4b0352501e91c0d48c07a430252101e8f40f24c0886f01c3582219c070c60385b0742b82a13c070961384701c2181e0bc0b05a0382b03c1500e0a4070500782703c130160940b0480382301c1082f1bc158d60bc670563181eda80f4de08a6e03d3581e9a80f4ce09a6603d3181e9880f4aa07a4f0252701e92c0d49407a470352301e90c0948407a3d03c9302e1bc070d60b86701c3182a13c070961484701c2181e0bc0b05a0382b03c1500e0a4070500782703c130160940b0480382301c1083b5bc11adc0bd6b04eb502f59c13acc0ed63046b101f1782b6de0ab6b05db382ad8c1d6be06b5d055ad812d641d6ae06b55055a9812d441d4d41486f01c3582e19c070c60e85f02c2e80e16c070b20e85702c2a80e14c070a20a83f01c1d8520dc070660bd6f05eb381b1bc098d606c670263181316c158b406c570362b01a9bc114dc06a6b0353501a99c134cc06a630353101a96c0d4b406a5706d2b01a91c0d48c06a450351e8365580d24c0b86f01c3582e19c070c60385b06c2b81213c070960684701c2181a0bc0b05a0382b01c1481a09c0b04a0382301c108375bc17ace06c6f0363701b1ac138d406c670363301b18c118c406c5b06e2d01b15c0d8ac06b6f025b581ad9c096c604b5b035ab81ad3c0d69c06b4d06cab0421bc070d60b86701c3180e16c1b0ae0684f02c2680e12c070920684702c2280e10c070820483f01c1d81a0dc0706608c6f05e3382317c1f8ba0fc570ae2a822dbc156d60bb67045b1822d7c156b60fb57045a982ad2c2b68e0ba6a05d2d0225bc172da0796b04cb502e59c132cc0b96503cad8265680f2960b9470549f81e4ec1726e079330443780e1ac170ce038630442f80e16c1f0ae0385301c2585611c1507e0383b0bc1b80e0cc0f03e0381b05c0b80e04c236a80ab6005f3c4459c2208d80ab5003d3001e580290d803860055b502ed982369c0ab420753503a9481d4840c96a064b30465781d2ba0e955074a901a4e80f272069380349b01e4c41507a1183502c0e8160542bade0fd6e05eb582f59c2bac60fd620adb782adac176ce0ab63891af82ad6e1e6ae0ab53871a283a9a81d4a40b96f03cb58325a8172ce0c96603cb183a5141527e0793b06c9d03a4dc1b26c079330a43780e1ac170ce038630a42f80e16c290ae038530541f80e0ec2906e0383303c0f816074070360e81702c0a80e04c2bade0bd678f23782b1ac178ce0ac630562dc7515e386d40ba6f8d93701e9ae344d40ba678c93301e98e304c407a5b8b92d03a95e2c4ac0aa4f0252701e92e2a4941ca478a12301e90c094851316e868ab3501bc070d60b86701c3180e16d4a0ae0a84f01c258e011c070860782f02c1680e0ac070521c82702c1280e08c0704216d7c798aa0161f0070e009d7e02ebe85b5f007adc03d6d0463f0231b8216fa04b7904dba812dc40b6ba04b5906daa812d44134f20ba7105d2c816946162fa0997502caebc8554070f20387501c3900e1c4070e00386a01c34816198070c20585601c2a80e0e80b06c0582e01c1100e0680b02c03d6b01eb48171b8118bc14b6f035b6852dac096d214b67035b2852d8c096c208b5f065ad832d5c116a614a6b03d3485298c0f4c20ca5b045298528ec294661496f0a4b685259dbc2ca0895f064abb684fc2d26e1492f01c3380e194070b60385a01c2b816158070a60384501c1f80e0ec070740383702c1b00e0cc0705e0582e01c1180e088070360381a01c0b816058216c8ee16401c1c0160d007cfc03e7d02eb6833594118fc04c7d0263a8131c8098da03c6902632813184098b40cc56045bb012dd40b6cc04b65085b2012d68196ac04b4e025a682a9a40b4c20aa39025188165b5da2ca0493d8409a80e1e8070f20587601c38816198070ca0384a0242300e0f4070740383901c1c0120d80706a0583401c188160b8070440381a02c0b0231b8118c40cc5a0662b00edb8076d403b6601db1032d68196ac04b4e01da500ed180768407a3903d1884a4f42526a0386a02c3300e1280b08c0383d01c1d00e0e40b06c038350241a00e0c40b05c0382201c0d01605809cfc04e7d04ebf0175f60caf803d6e01eb68331f4138ea05c5d0662a822df8116fa08b6e025b4822d88096c205b5d025ac80ed54096a20cb4a065a30269e4174e20ba5902d2884a5f4132ea0595d094aa80e1f4070f40387901c3c0161d8070ea0587401c3880e1a8070d20586601c30816158070aa0383a02c1b0160b8070440381a02c0b0135bc09ada03d6b01eb480f59c07aca03d6301eb081b1bc1b8da06c670363282317c1b8ae05b6f02db7016db40d6be06b5e025ad80ed5c096a608b52025a5836d280d68e06b460353581a9a40d4c607a6107d2d82294c1b49606a3b0251981a5bc232da06967034b282257c232ae0d9470249f81a4dc2325e0386f01c3680e1ac070d20386701c3280e18c070c20385f01c2d80e15c070a60384b01c2380e0fc0707a0383b01c1b80e0d4070660382f01c1180e06c070340381702c0b00f9f807cfa04c7a0663b0131b4098d404c6902634017198098ca0dc6402630813154116fc04b7a04dbb012dc80b6dc04b6d02db6012da8096d204b6802db3012d941b6c804b62025b0812d80096aa0aa6902d3082a924094820aa39025188165b5d82ca0494d0b4a28124f42d26a0387a01c3c8161d8070e20586601c3280e134070940484601c228161100707a0383a01c1c80e0e00906c0383502c1a00e0c40b05c0382201c0d016058078dc03c6a0363300f1880969207a4903d2084a5342528a0386901c3080e134070920384501c2080e0f4070740583601c1a80f5b807ada05b5d025ac81ad54096a205a5d03d2c82e9540b4a20595d094aa80e1a8070d20586601c30816158070aa0383a02c1b0160b8070440381a02c0b00f9f807cfa08d7e04ebd0275d811ae405d6e02eb68175b00bad410d69812b40175980daca06d6402eb10175840bac004c5e065bd032dd80b6da05b6a025b4812da00b6cc06b65035b2012d84096920ea6902d30842978174b210a5205d28c049402147214a3102cb684a594252ba10955094a284a4f42126a0387a01c3c8161d8070e20586601c32816178070ba0585c01c2c80e154070a40385101c2800e0f4070740583601c1a8160d00b05c0382201c0d01605811ade0bd670463782b1ac178ce08c630562d83b15c0f6c407b5a03da100e98c074c407a5b03d2d01e95c1d4ac07a4f0252701e92c0d49407a470352301e90c0948405a3d044b782e59c1d2ae0a94f6b0a381e4f40f25e0792d03c9383e494070d60386701c3180e16c070ae0384f01c2580e11c070860383d01c1780e0b40703603817 18 262143 7 127 11 2047 21 2097151
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe917a40e903a01da3b584d507540d503387ce03380cb0e672960e4848e123808d06301890e24088060c57d19f407b09c897105b8336e0036 0x196f1403489d9304c89527e2913c1489eab74ed588096b20db490352f0129741b47c04a3d054ac82a5442d0ba1685502415012098098b006c540252c01a950134d006c6c0263001a9b0094c1371609b03600e180194d1342389989c01b17c0d8b606c5703629ce4d7e706b735357991a9812d3c0969c06a5f0352d8329680d4ae06a56035298128ec094733015b970a981a5380d29606943034a14984ee442660692b0349481a48c1d2421085f01c2d84215c070a60684f01c2581a11c070861083f01c1d8420dc070660682f02c1680e0ac0d04e0582501c1184207c0702607a300349c01e4c2606a807a40034a401e5025a2992b1449489e01a4d25a4a804b40025a80129425648929344971aa4b05b2542c92814c034a20125700d2a80493c0349a00e0624a0280aa509292202ad824c6a81c954024a601a510092780693401c0c4900500f4600ab60911aa01e9028cadf4556ba0ab3cf958c0d6de0db6b065b501ad9c196cc0db63025ad812d641b69206a6f0253581a99c094c606a5f06d2f01296c094b204a539d1290129440d48b31244978b5c9c58e462b7211530349d8364e41b2660e9310349581248c2d0de0386b0b43380e18c2d0be0385b0b42b80e14c1b07e0583d01c1d81a0dc0b06a038330241780e0ac0d04e038230b40f80e04f3cadf9456703637e491bb1c8d78d46a03633e3119b108c78546206e2de111680d8af80456035b7812dac0d6ce04b63025addfcd680d6af7e356bc135d7c98ea64b606a4b8a924d2490e9048206a3b02519c805580929c0493e6a83780e1ad860ce0386301c2d85a15c2109e0584d01c2580e1240d08e0584501c2180e1040907e0383b0341b80e0cc5c05e03823 14 16383 6 63 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd02ec2b51ad40af1abc0ae06949a5028c29e15ea47611cc36f11b036c01b0067159c0650919f19b4601111c3c20e043410c040c90204002 0x14b5c03da802f1e0118e006c6c05e3401b190118c15b25c0352c01a9500f4a00382802c12012da00d8f809c780363a5651c0138d00fc60035be012dc2b02f804940024985589700d4b006a5403d28554492bccfc0dd7e05ebd02f5d81fae55d37aae13f5689eaae4ed5427206d2f052974294b806a5a03d2c81a9600d4ac0da550352a0369480f4a207a500252701a9280d48c04a42024af0125380b0ba0385902c2a80e1440b05a0382902c1280e0840f69008a7ca713a01e9200d6b006b540351a02f1e0118e006c640353403e97007050058240363e0271a29c8c006b7ca68be52c9700924806d7e05ebd01b5daa4ae40dd6a036b302b1a80d8cd5137a035ad01ad600d6955027ea793d5309da944e40da6a06d3301a8f41b2cc0495e024a7042174070b20685501c2880e0c40b05a0382902c1280e08417ade0bd67036378131ac0d8ce04c630262d82b1680d8ae0ec5603db501ad280f4de08a6e03d3581e9a80f4ce09a6603d3181e9880f4b607a5a03d2b83a9580d47a0e95605c3780e1ac170ce0386301c2d83a15c0909e0384b0342380e10c070620782f02c1680e0ac070520782702c1280e08c0704206a64a3a32012da00d6c804a68035324f49427248809b789c12a01a9726e48936134a223e01adf0096e006a7c025384d4912862e14207c01c384d0d12784a133244 14 16383 6 63 11 2047 21 2097151
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1a6f05b326bc4ab12a817eb1e457901bca6a15a4163198425f097815e01741513140150013434815200450d10142090023f04f812954029 0xdade06d6b036b381b58c098bc06b6f035b5832da80d6ce06b66035b181ad26f64d7742630352f01a96c0d4a606a520351d81a8e40d4660ea31034af4c45100927c1086f01c3584219c070c60685f01c2d81a15c070a60683f02c1e80e0ec0d06e0583501c198420bc0704607b4007d2601e9201b48807a4004f3c0239c00f6c00fa6c0353401a9900f4c00586c01c3001ed000d49007a40980aa01b1b01f8d006c640663001ed7011afc09d7a04ebb0235cafaad57c566056355ed19ad26e55d36aa89a901ed40096855a26abd1335e49781f4ba0fa5c0352d01e9640d4b006a5607d2a81a9529e4a407a5103d280129380d49406a46025215a48f65e2cc0495e024a7016174070b20585501c288bc0f40b05a0382902c1280e086dc49807a4806d2201e902ce24809e780473801ed82ec4d806a680353201e982cc2480586c01c305cc952de49806a44970aa5904925628806c6cb723401b1901d8c173354950b201ed700927806a44b511e4a45100dad00ac5ab7a2b01ad9adc6b56d356025a75a89aa502ac0583d01c1c8160d4070634b25cb512e01e942c624804a500252001e5600f2a16313c046b001e540070a004944b28a84ac5100928004930024980124b0118dc08c62b3a2d599158156b564356b193558856a542ac0494e03ca48125080f282049400249f5844e4092640a9310249800e1240708208d7e04ebd0275d811ae57756abaab302b1aae88cd6937aaa1355c899ae24bd7025db612e01a9680f4b206a580352b5ac9540d4a94a25203d2881e9400949c06a4a0352301290ad247b27166024af01253ad024d6012402c2e80e1640b0aa0385102c1680e0a40b04a03821 14 16383 6 63 11 2047 21 2097151
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d259d009c439a099a0099829806980096c593cc89e8829d7536744373446f50656857f64b724b404a4449c240e440813c12306f266821d21d5217970a360028 0x19d576ceab30231f8138f409c76046390231b80d8da06c6c066350371a4198d00cc660363281b190118c40dc610463001adb4096d206b65025b0e7c9a6a84c35e25905d2482e9040929c0493e02c3680e1a40b0ca0386102c2680e1240b08a03841035be65c1f02d0e006b6e025a701e8e40f4620494e02c1e80e0e40b06a03831024a00124c00f6a19a25c0352c01a9500f4a19912401f3e036df0136f009b74cb9b8016db80b6d405b6602db1022d78136b409b56045a902e4e4172620483e024176755fb3aadc0dc7e0363e81b1f0138f40dc7904e3c0271d80d8ea06c74ce2390371c7368e008c6e04e35027198118c406b7d025bc81add4096e35a279cc13882e924174820494e0249f6581f80b0fb9507c01c3c8161d42d0e40387101c38016134070920584501c2082317c118ae04b5b035ab812d4c0969606b4703d2f81e96c0f4a607a4b03d2381a8ec0d46e04a330442f80e16c110ae0385301c2583611c0907e0383b0341b80e0cc0f05e0382b03c1380e08c0dade08d6e036b68231bc118ce06c5f0362e81b15c1b8aa04b6b035b3812d8c0d6ae06b56035aa812d2c0d68e08a6b0453181a96c0d4b407a59c992c01a9580d4a606a5106d2581a8ec09466069560443780e1ac110ce038630342f816174070b60685a01c2c80e1600d0ae0685602c2a816150070a60385101c2583611c0907e0383b0341b80e0cc1f05e0382303da801e9401524806d7c036ba62c9700747806c6e0363362d1881b8b406c5606dad01ad580b49a03a4902d228169040d2920b94106c2b0121380907c06d7e036be81b5f00daec06d75036ba6295c81bad406d660363e81b1d41b8d406c66035bb01add41b6d40db66035af628d74116b804b4e0352c82e947224734f23106cb30125780929c1085d01c2c81a154070a20583d0841d00e0e4070719003602c1ae3c0d00706209d6f04eb381b1bc0d8da06c670363281318c098b60cc5a0362b8331580d6ce06b66035b2826d6c136b409b57065ab012d3c0969c09a6b04d3182e96c0d49604a4304d1d81e8e41346607a31064ab0261bc070d60986701c3180e16c190ae0484f01c2581a11c070860983f02c1e80e0ec130740383901c1c0260dc1306c0583502c1a00e0cc070620b82f01c1181b5bc0dadc09d6d036378331b40d8ce06c6504e2f82715c0d6de06b6e035b681ad7c096b604b53025a5832d280d68e06b460353581a9a40d4c607a6104d2d82694c1749606a3b0251981a5b81928c0686f02c3680e1ac070d20686702c3280e18c070c20985f01c2d82615c070a60384b064238120fc070760683701c1982e0bc0704606c74035be00e1231608807b5003d2801b5f80dafa06d7cc52bd01b5d80daea06d7406eb501b5980d8fa06c7506e3501b1980d6fc06b7d06db5036d980d6bd8a35d04dae012d380d4b352251c491cd288c41b2cc0495e024a7042174070b20685501c288160f4070720583501c1880f1700dadc08c6e0462f01ad74096b206b55025a881e9640f4a38705e02c2e816170070b20585509c2900e144070a013845046b782359c0d8de06c6d0263581b19c0d8ca04c5b0362b81adbc0d6dc06b6d045ad822d68116af86356025a7812d38114d608a6307d2d81a92c0948608a3b03d1c8228cc0f4620886f01c3582219c070c60385b09c2b81213c070960684701c218220fc0b07a0383b01c1c8220dc0b06a0383301c1883e0bc0704606c6f0263581b19c098c606c5506db7822db81b6d609b6a06db3826d981b6c608b62035aadf49aeee4c606a4b025218368ec0f4720da3303d1885a1bc070d61686701c3181213c070960684701c218360fc0b07a0383b01c1c8360dc0b06a0383301c1885a0bc0704606b4f025a581ad1c0968609a4b04d2181a8ec094660984f01c2582611c070860483f01c1d81a0dc070660b82f01c1181ad3c0969606b47025a182292c1148606a3b0251982213c070960884701c218120fc070760683701c1983e0bc0704606b5f025ad81ad5c096a607a5f03d2d81e95c0f4a606a3b0351b8128cc170be0385b05c2b80e14c0907e0383b0341b80e0cc0f05e0382b03c1380e08c0dade06d6e036b58275a80dad383568036b381b5980dac608d62036b0e095800d8bc06b6f025b581ad9c096c606b5f035af01ad76f84d7752630352f01a96c0d4b206a530352901e947024a006a3b0251981a578210de0386b0843380e18c0d0be0685e02c2e816170070b6038590342b816154070a60685201c2880e1400907e0383b0341b80e0cc2105e03823036378371ac198d406c670663303718c096de04b6b025b3812d8c096aa04b4f06da7012d34154d60aa630352582a924154860aa410251d8128cc0929c0493e0b43780e1ac2d0ce0386306c27816134070960684702c2280e10c0907e0383b0241b80e0cc1505e03823 16 65535 6 63 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x83cb83c083c0834281097fc57f817e0673aa66f35da55d805cc35b855b805b41580d580057c15646534c53015186472a3caa390e319e253218f10ea901750005 0x175f003d7800f5d003d700275a1c356004adf1c13706fc9c00587c00e1c1bd46c6f09200dc6c01318003b6c00eda005b6400ed801696c00e0e005834042db01696c05a510038380160d0038500275e016d700275a1b856004ad70038400179f80ce7a0179d9c66727155f9c457a6f95d9bb57200f5b803d6d00f5b005c6e04b1b00db6d012da405b65012d8412b5d6e8d6412b556e4d4412b450169a40ea6105296414a516dc5d80596e05a5b0169360524b80586e00e1b40585e00e1740585c00e1640385200e1440385000e0e805836bed5befa56ebcd5aef256abad59ee8566b5158ed2562b2cdbebb36bad8d9e9b363a24d7e8735d9e0d6c04b59954d5d803558ccd4c04b51888d161c26b83098e0125b45c965fc2537ec945fa23b7ac8cdd61664804d90d12e36c1bc0386b31c19c0386371c17c0585d00e16c038596d815c0585500e14c038512480fc0383b1400dc038330c00bc03823008055b35766cd59804c6d0131a404c6501318408b7e012de809b76012dc808b6e012db408b6c012da804b69012da00cb66012d940cb64012d8804b61012d800aa6902a9840aa5902a8e404a31012518049360161b403869016194038610120f4038390160d4038310139f1ad07c04a1c004a780269d009a646b01f1a90706c09b004b6d012da9af366012d9404a6d0129a809a6601299406a6401296809a5602a4a40492102655003e7c6b49f004a780269d004a706b01f005a6e0129a805a6601298808a5e01296809a560129480a9290124840483601209809a6404adf004b78026dd004b706a45f00587c6cd5f9b356e0131f404c790131d404c716c8df804b7d046df004b7a012de404b78026dd804b75026dd004b72012dc404b70022db804b6a026d9804b6202a9e40aa7102a8e404a316c45f9ae17c012518049366ac1f80587d6a81f0038790161d5a807200e1c4038700120f4038390160d40383101b5bc11d6b01b59c11d6301317804b6f012dac04b6a012d9c0cb66012d8c04b5f046d7804b5d012d240aa6b02a98c0aa5e01a96c0aa5304694804a3b02a8e404a330128c40493604a1bc0386b04a19c0386304217c0385b01a15c038530120fc0483d00e0ec048370160d40383302a0bc038230135a408c6e02317804b6d012da404b65012d8404b4501e9a407a610161b4038690161940386102317c08c57012d6c04b57012d4c04b4b012d1c04a5f01296c04a5301e92c07a470128fc04a3b0128dc04a3302217c0385b02215c0385300e12c0e8470120fc0383b0120dc0383301e0bc0382b01e09c038230135bc04d6e0135b408c6f02319c08c5f02317408c5769515404b6b012da404b67012d8c04b61012d5c04b55012d2c04b470229ac08a6302296c08a5a01e965a425802295808a5301e9440aa4b0128ec04a330221bc0386b02219c0386302217c0585d00e16c0385902215c0585500e14c0385100e12c128470120fc0383b0120dc0383302a0bc038230135bc04d6e0135b409c6f0331b409c6702719409c5f02715c04b6f012db404b5f012d6c04b59012d4c04b51012d2c04b4a012d1c0cb460269ac07a6902698c07a6102696c09a5302a92c04a3b0128cc0986f0161b40386b00e1a4098670161940386300e1840985f00e16c0985700e14c0384b03211c0483f00e0ec0483700e0cc0a82f00e08c11d6f0235b811d6b0275a811d6702759811d6302358804c5e012dbc04b6b012d9c04b63012d240aa6b02a98c0aa5b01e9640aa5301e94404a3b0128cc0493604a1bc0386b04a19c0386304617c0585d00e16c0385904615c0585500e14c038510120fc0383b0120dc0383302a0bc038236d15bda75670131bc04c6b01319c04c6301316c04c5a01315da6456012dbda336e012dac04b6a012d9da2366012d8c04b62012d6c04b5a012d5da135602a9ac0aa6302a96c04a4b01290c04a3b02a8e404a330128c4049460124d8d806f00e1acc506700e18c0385b29815c0484f00e12c0484700e10c0483f0120f40383b00e0e4048370160d40383300e0c40a82f00e08c07b5003e97006a5801a95007a50 16 65535 6 63 11 2047 22 4194303
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd007400ce0b206c803200c706b9977ddd81730dac86b01ac065199405c257005b054894f0d18945046ea102c208070410304000820200002 0x382806d367648d3bcac00db7cec1a27749f007051dc024ec8120331b8198d20cc6208e30832d67b46a206a6d04d350269980d4ca06a6404d2d0269582347dd8232064b483a5842329c1194205c9482e4840b0da0586509416846094198de08c6e0662f823178138b60cc590662982314bd08a20cb6e065378369b4134d609a670653283298c194be09a5b04d2b83294fce49fe424bef923f6c90fae46a0996b064b482e58c1d2c20995b05ca982e52c172860b92b05c918321bc0b0da0386b04c33816194070c60c85f01c2d82615c070a7c804f01c25edc11c070869302f01c1594409c070460b81f01c098161b3aaac80586c01c307359f013ce805c6c01e3400f190078c00384802c2204f5f0256f9d2370e89380161f0070e008e7c0673a0171b0078d003c6401e3073c920070900584402c0a7355e011ae003d6c01eb402759007ac1cc464064b2016050216c80483c01c180131a01b8c805b6c01db400ed90076c01694401c1c0160d00b0f9d467ee9b3d7419db9cce5cb57e02ebd0335d80bae403d6e01eb680f5b0256dbca369095b2f24d840b6ba04b5906daa812d442568a14a690a53083a9640b4a3c81760b49b0524b80b0fc0387201c3500e1a4070d00586601c32816190070c20585601c2a8160f8070640381502c0a0239f386ce809c6c01e3400f190078c00ea48dc0ba05a5100b0d803860066bc0235c007ad803d6802eb200f580070d00586409e36708d83804c00586c04eb470958013ad1c0560 14 16383 6 63 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f8d3a162f1bbe86256b0516002b825118a2013a2a740471e8230f441e80359e6518a2a07740e801d00206838207000e001030200040008001000008 0xbe787fd9c007b6002a9b01486c00e1800eb4001a92004a404885100e93c0579f80be7a02f9d815e728011b40ac697f91940ac617f51540eb7203ada807b6803ad0815a7e0329e80ca7603a9c804a4e0369280da460129080ea3d02e5d92114603a4f01486d00e1a41486500e1840e83d0160b403829016094038210520540bc6f02b1ac0bc6702b18c07b6201ed0807a6f0229b807a6b01e9a807a6702699807a6301e98807a4f01293807a4b01a92807a4701a91807a4301290807a3d02e1bc0386b02e19c0386302a13c0384b05211c0384301e0f40782f0160b40382b00e0a4078270160940382300e0840fe7e02f9e80be7603f9c80dc7e02b1c806c6d0131a406c6501318406c5504715004b4202a9f80ca7a02a9d80da7202a9b80aa6d02a9b00da6a01a9a406a6802a9980aa6502a9900da6201a98406a600128f40b97601a5180692e0364b00586d00e1a40586500e1840582d00e0a40582500e084128150131780eb6a03ad0804a6a03299811a5e012975f824e01290804a3d02e5981195e012499f01240120b40482a012098058257b4090128150131b1f83540231b809c6a02719808c62056db804b62012d140b96601613403849016114038410135b1f546c0369800ea5003a5b008d6e0275a809d66023589f345e012d740ea6a03a94806a5002e5980e95e016174038590161540385102f1a80bc6601317804b49012d040ea6a03a90807a4002e5980e95e0124d814815012d380ea5a03a8c80995a0265581194e0160740581502f5a80bd66012d6404b51012d15f034403a9a80ea5201e9400996a026598049597bc5240581d01605404b4e03a9680ea3202e1581184e0160580fd6e02f5a80bd6603f58804b5d012d6404b55012d4404b457b4d100ea6a03a94807a50016574059590165540595102e198048360160580fe7e02f9e80be7603f9c815c7e0131c804c6d0131a404c6501318404c557e51500eb7a03ad8807b60012d2815a7e0129e80ca760129c9f726e0129b5f626c0129a804a690129a1f4266012995f226401298804a6101298004a557c495004a3d02e5d804946012499ee1240161b403869016194038610120b40482a00e0a403828012098058257b00900382105205408d6e0331b80cb6e7a8db409b5e026d75e6259778945da2450564e9e913600e1640385101a9f011a447995800da7c0269d1e526c02699011a440275e1e35700275a1e2560784d700b95078017003850 15 32767 6 63 11 2047 22 4194303
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf303c03c3b70c0be16e06b706d81ab2eac0a616980a40a51094024c1930210f5aa95c3531124a412104041010403d10f012c401280010000 0x7d6c8791b00c96c0239f809e7a0279d808e728851b404c695f119404c618811540cb7203ada807b6803ad0a1f26e0329b40fa6c0329a807a6901e9a21d2660329940fa6403298807a6101e98004a4e0329280da460129080ca3d0265d92f14603a4f00792e0324b00586d00e1a40586500e1840e83d0160b4038290160940382105205406a5c01e9621b25401a9421012485c9721225401293006a444b85120f12401f1b12d13402719a1735501ad3404b4901ad1404b414b04d80584d00e1240584500e10407d6c8551b00ca6003a9400e96c0131412b1340275aa1345e01ad7404b5901ad5404b51848d140ca6a03a94807a5003a5792a136016174038590161540385101a4d008d6e02358a1035d598d560f3450329a80ea5201e5660e14901a4e80693600e16403851016074058150239f809e7a0279d808e728691b404c695d519404c618651540cb7a03ad8807b608609b80ea6d8589b00ea6a01e9a407a688509980ea658449900ea6201e98407a600129380da4a03691804a420328f40b97649c5180e9268344900586d00e1a40586500e1840582d00e0a40582500e0841481502a9500382881c09004a4c01a910038288180900be788299c007b6001298004a4c01a9101486c00e1800382881009004a6c01a99004a4c01a911261440524900382880c0900bd6881958007a50814541250340575b80bd6a02f59815d6281cd740ab59810d540ab5180cd140ea6a03a94807a5000e5440b8664900d8058160579f80be7a02f9d815e7282d1b40ac698251940ac618211540eb7a03ad8807b600569f80ca7a0329d80ea7203a9541ca540129380da4a03691804a4203a8f40b97648c5180e9260524901486d00e1a41486500e1840582d03a0a80382900e0a00e8260160960202400e0841481501ed6004a5801293006a44 14 16383 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8985014a0203e877d00fa01f403d457a80f20dbe9acad560ca7154c0a94152029b25340a50649829301260220b408e6960c43939408fa0a1c0830004 0x23f04e04a1080dd6e0375a641562037586405600371780db5e012d763e35c02a9780da520365780a92e0361780d8520120e80483604a0563c5780235c008d6c0375a009d6401b5800c964036db004b600169b012a608e058004b48036d12361488e95ba3956a8dd59a35562012d7404b59012d5404b45890d1005a5d00e96405a550169440a95902a545dc0660120d80582602a07a5367e9499ea4c6769299ca4747e0131c804c6d0131a804c690131a2424660131963d464013156234548ecdf804b7a032dd804b72036db804b6d01adb004b4e012d340aa6902a9840aa390128c5db1760125193a14402a4b9c906d00e1a5b906500e1840483d0120e80383900e0e0048360160d63403400e0c4030150135a006d64012da006b6403259139134032de006b4c012d000c9744e04d13713401a9b13602401b5f004d7001adf004b708c09c22f17c4d44d22e07c00e1c1331348a8de004b4801ad122c2487685d1321348a04d00cb598a0d4404b4e01a95811a4e02a5381194201e4a4079210160b405825012d380a94e046508098560461380582602a0780cc698a918404c5e01ad9804b65046d7804b5d8a4d3804b4202a97811a5202a8e404a310265981195e0124da2713402a4b80483d0120e8048360160d62603404a05404b4e02a538119427641581184e0160980a81e01317804b6a032d9811b5e012d7406b4e012d340aa5e0469480aa390128c5d81660465780a92e0120f40483a0120d8058358900d01281501b5bc11d6b01b59c11d638c91be3146b8b519e2b46301317c04c5e01adbc04b6b894da806b67046d9804b6301ad3c11b4e012d2c04b49012d0e23342012d062026b86498c11a5e01a96c11a5304694a0824b7f490c06a3b0468e404a337e48c5d7166046578069364c44d10e12e04a1bc0386b04a19c0386304217c0385b01a15c0385304a13c0384b04a11c038430120fc1283d00e0ec068370460d40383304a0bc0382304a05407b5801a97007a5803e95006a5001293006a4403ad0006a480129013014403a4f00c92c01f1b00ea6803a9200e92c 15 32767 6 63 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x98022cd8b022c08b02185860214175410f24204f06312cb832c08b002c00a82212478310383c10f002c40a042800a0028004181000010000 0x275a809d6697d1ba5e46203693806a4d90c9080795901e5440585d0161540384900e10410c6c01718006a6c0129825a1609604e25c46e96d1aa5946695d18804c5e00f16805c5601714806a4d01292404a41052524149417801980585e0520780de7e0339e80de799dd9e00ce769d99c80de719c59c27057e9b55ea655769895c804d6e0135b404d6c0371ba6146c036db80db6d036d7806b5d01ad7004b59908d4804b518f4d400da6e0369a40da6203a98660260824965fe25177c5d80d96e9745b10f12e0361b80586d9581b0038690161940d86200e1840386004a1740385904a1540385104a05404b500371b004c60950d913d14400e0e23a0340131c004c580371523c37c026dd006b5c012d600db54012d40038388e40d006b6c0161b00386000e0e2380340169b24e2640371f004c70944df25027093c5f24d07c00e1c0038388dc0d13c14400e0e2360340131c004c5803715008b7c032dd006b5c012d600cb54012d424b2587785d13b14400e0e23503401adb00dd6c92559006b5c92059006b6c9199c004d6c9151b24436c01ad724316c02a4b80483a0120d812815 14 16383 6 63 11 2047 22 4194303
def cc_32_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd017247c9031c2c702f0b93a60d07731dc07701c857201794523148051052c646150454100ec63b00ec03614a0e260880618204860144001 0x4c6c01ad9011b54910d100d9349e8db804b62012d540db46012d163e3440124da7c56c012d8008d7c9ed5d006d6c0275a00dd640235827a35c012d400ea687945d00d964a199fa8567aa059da7f6729f91b804c6d9f51b004c6501318804c6101318004c559e4df804b7a032dd804b72036d9804b6501ad9004b55046d5004b4e012d340aa6902a9840aa390128c5e4176012518049360364d00a92e7281b4038696e8194038610120f4038390160d4038310100540cc6d0131a40cc6502718406b6d012da404b6102e9a40ba610265380b92e04a1b40386904a1940386104a05408e7c9bd9e26b6740239c009c6c0131a26c46402318006b6c904d81e217478c51006b6c012d82752609d01b0038609bd1b404c699cd19408c61036db806b6d01adb004b69918d8804b61900d820a2697fc986721464444b81286d00e1a41286500e184128150335e008d7001b5b00cd6801b59004d60012da006b640569425f15c9701700385001b18009e789bd9c26e46c02e9825b06c00e18006d60012d4007a500161700385001adb004b609a89826706c00e18009d689a95800aa5c01e9425a05c00e1426846801718009c5899d1400b94001b5f004d7801b5d26c5700275a26b56001adf004b709a49c00ba509981f0038709641700385001b1a007a4002f5a008d6003e97007a50960170038500339e008e709911b015a6098c9225e16c95c1b00386003717806c5d915149e11664404b8128150575b80bd6a02f59815d6201ad7404b59012d4404a5903a95407a5102e5980792e04a1740385904a1540385104a05406c54 14 16383 6 63 11 2047 22 4194303
def cc_32_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf503d40e446a7ba60e7499d02740971a5c08d2a3408d023408522140840608282020807b1d4a9482876b15204831200441110014c0500005 0x8d6ea7d5a408d62a795868b35e012d6404b52012d4404b450129669d24901e4a407921016174058550160b4058250239f809e7aad59e6b46780279d808e72acd9c408e700131f404c7a0331d804c75a291b804c6da211b004c6901319404c6201318404c600131540db7e012df6b236e012db6b136c012da804b69012da2ad366012d96a4364012d8804b61012d8004b55a80d5004b4e012d340aa6902a9840aa490129040aa390128c40c97601251804936a704d00a92e0161b403869016194038610120f4038390160d4038310140565146401adb004b60a4d5f009d7401b17004c58a4915006c50a3cdc004b4801ad125447c01adf004b70a609c29707c00e1c008d7c0335d006c5c0131600cc5401b1428e370012d2006b44a54922935780235c008d6ca495a009d640135829146403259006b4401b58004b5ca3d9e28e6700131b004b68a34d928c354a2c4d29a67ea659ea96676a519ca9047e0331e80cc760371c804c6e0131b404c6c036dfa8a3729f8da804b699f4da00db6601ad9406b64012d8406b55046d500db46036d160b2698009840ea49036905e717601a4d80d9344484b81286d00e1a41286500e1840584d00e1240584500e1041281501b1a806c6902719806c6101adb804b6d01ad1804b4501e92406a4101b1bc08c6e01b1ac06c6a01b19c09c6601b18c06c6201adbc06b6e012dac06b67012d8e8836201ad1c06b4601ad162126b86898c06a4b01e92406a4301a90406a3b0128cc1086f00e1ac1086700e18c0684f0161340384b00e124068470161140384300e1040483f00e0ec0683700e0cc1082f00e08c04c6803719008b7c032dd006b6c012da00cb64012d8004b78012dc26435401a9900dc7c0131c00db7c012de006b74012dc27b36c026d9284270a0c5f28207c00e1c004b78012dc26e354a00961e6174 14 16383 6 63 11 2047 22 4194303
def cc_32_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c81284628a36ba6b86c2558012a573ce0721cd0518082f82503c9c113802700423080110001e083c007800dc51b80321428f05000a00140000a0000 0x9d6a0335a409d66afd58404b59012d4404b4589cd1006a66012966be24902a5640a95101e4a4079210160b4058250235b809d6a02759808d62012d7404b59012d5404b51012d162634401697405a5901695405a5102a5640a951026198048360160980a81e0239f809e7a0339e409e780279d808e72b299c6c96700331f804c7d0131d404c720131b404c6901319404c6101315625454032dd804b75b20db804b6db1cdb004b6a012da404b68b14d9804b65b08d9004b62012d8404b60012d56c0354012d3804b4d02a9a40aa6102a8e404a310265d8049460124dabd13402a4b80586d00e1a40586500e1840483d0120e80383900e0e0048360160d6bc03400e0c40901501b59011c6403259008d6e0135a804d6602358811c5601ad7404b5901ad5404b5101ad1407a5901e944099660325580693602e4b80585d00e1640585500e1441281501b1b011b540231b804c6a01319808c62032db804b69032d8804b6101ad5406b4d012d2406b45012d0407a4901e9040996601a4d80b92e016134038490161140384104a05404e7e0139f40cd7eae95f6b957c01b5e80cd7901b5e006d760335d406d740335cab8571add5c008d6e0275a809d660235880cb7e036df40cb6e012da40cb62012d8406b5d012d6406b55012d4406b45046d100ca7903a9c40ba5902e944069760325d00996601a4d80b92e0161f4038790161d403871016174038590161540385104a05408d7ca3d1f004c70012de2ac374a8cd929f13402717804c5d01315404c52026d5804b55012d3804b4d02a92404a410275f28e47c0131c004b78ac0dd2a2364036d529e1340131b006c6e0271a809c6601b18804b4d012d2404b45012d0407a4901e9040584d00e1240584500e104080159f11b004b600379c2ac578ac15c004d6cabd1b004b60a34d7004b5003a982ae16c0161b00386001b1b004b609d558004b50aa0172a60509d158003c5c0129400a95caa054010d60012d400aa5ca989400585c01b5b809d6aab15a409d6601b58a7356101b582ab45ea34d7804b5d012d6404b55012d4804b51012d400aa5e01e966aa25201e94407a50aa457aa705e0161740585c00e16405855a941480385100e140070150231baa346902318aa246101317804b6a032d9a8c34e012d2404b42012d040aa390128c40c966a845780493602a4b80584d01611406015 15 32767 6 63 11 2047 22 4194303
def cc_32_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9a17302de25bc0b5896712a89d500a9054d16455c2d76de0da05909308656aa98551081438250c3f2c7a10ad215802518480890007aa0f000270001 0xcd6e0331bae246db811b00cb6e012da40cb62012d86df3600329b80ca6205692ad62460325b80c86e0321880cd78027592dd4640325900ce74b6d5d00cc6c0325d008e7c0579d00bc6c0565d008d6e02f5a80bd66a54d768035998cd564b3518b0d140ea5d01e96407a5102e5993f13601e4b9cf05d00e165bc05500e1440c015b5cdb00aa600239f2d6674032db00eb4c7a45d008e7eb699f408e7c0339e80ce76b8d9d6de674b711fada47d0331b80cc6d0271b2ca379accdc69436d9fcda662365928d862b355036d3404b49036d1404b410569a415a61b649280ea49b60922d524603a9040c9767a05d13e1360564b9ce06d00e1a5bb06500e1840584d00e1240584500e1040b015022d7c08b5b022d5c08b5301e97c07a5b01e94c07a3f01e8ec07a3701e8cc0885f00e16c0885700e14c1383f00e0ec1383700e0cc0782f00e0ac0782700e08c08c6f0231b808c6d022dbc08b6bb24da408b67022d8c08b61022d3c06b4d022d2c04b49022d1c06b45022d0c04b410229ac08a6302292c08a4a01e926d324802291808a4301e9040fa3b03e8cc0896603e4b80886f00e1ac0886700e18c0884f0161340384b00e124088470161140384300e1041383f00e0ec1383700e0cc0f82f00e08c06c6c0131b809c6a02719804c62012da404b6101ad5406b4d012d2406b45012d0407a4901e90406936016134038490161140384101b5f011c7c032df00db5c924d400d97c0275b404d6902759404d610471b80db6e01adb406b6c012da406b65924d8804b6101ad1407a6901e9840d96e01a4d80586d00e1a40586500e18408d6e0275a809d6602358806b5d012d6406b55012d4406b4503a97407a5903a95407a5102e5980693601e4b80585d00e1640585500e144128150231b808c6201b17811b5e01a9540da4e01a93406a4592090806a3501e564079510161740585500e124038410139f804e7d0235f809d7a0275d808d7201b5b80dd6d01b5b00dd6ab455a6d056803759acf565b3959006d6203758406d60032de804b79032dd804b71032d980cb65036d7806b5d01ad7004b5901ad5647352012d4404b5001ad140da6a03a9a6cd2680369980da6102e9640ba510368e415a310325d80d966b30590069360564b80586d00e1a40586500e1840585d00e1640585500e144128150275f22a464012de2c4374b04d92bf13401317404c55022d5804b55012d3804b4d02296808a5602a4b80483a0120d804c6c8a4d5008c6e01b1a806c660231880cb6e012d8804b4d012d2404b45012d0407a4901e9040996602a4b80584d00e1240584500e1040ce780335e2c45700135b2c646c0325b006c6c0235b806d6a0335a406d6801b59808d62b11586c345e012d7404b59012d5404b5101e96407a510265980c95e02a4b80585d00e1640585500e14409c6a0331a409c66b0518404c5e012d2404b4102a9240aa410265980c95e0124d80a92e02805628354 15 32767 6 63 11 2047 22 4194303
def cc_32_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xe369c213724e429b1db6302bc2d780af01571ea624ae88056f629ca8b4155f24b0393e89b332d24435c1bb034006800c041800186020404000410002 0x331bf0c46d02719ee846503317c09c57c2cdbf0a36d026dac04b69026d9d8c365c24d8c04b61c1cd7c09b5b026d5f06353c14d2f033470269ad1a26902e98f0226102696c0ba5302e92c0ba3b02e8cf0116ec04579d6146bfc1bc0586d00e1ac0386902619c0586500e18c038613e017c0385b02615c0385300e12cac04725c0fc0383b1840dc0383302e0bc03823b6d5b2f74680231800c954be516408c52b6d14406b6d01ad940c95651c4d81592e04c056f467eb699f40cd7abe15e6f55780335d808d72b695c408d700335980cd65027592fd466bf11900db6d012da40db65012d869a35da18d667035594cd463234503a9a40ea6105696415a510325d80c966032591461360564b80586d00e1a40586500e185d405d00e165c505500e144120150235bc08d6e0235b408c56022dbc08b6b022d9c08b63022d7c06b5d022d6c04b59022d5c06b55022d4c04b510229ac08a6302296c07a5902294c07a5103e8ec0fa330225980895603e4b80886f00e1ac0886700e18c0885f0161740385b00e164088570161540385300e1441383f00e0ec1383700e0cc0f82f00e08c09e74be55d2e64740231b00c974bdd59af6466033196e0464012da404b6103259808e7c0339d00ea480325d00ce7ebe19f6f567c0279d80ce750279d00ce720331d80cc75bd11b80cc6d0231b00cb79ad4dc69936da14da66d365948d8631355032d3404b49036d1404b4102e9a40ba6103a9240ca410265d80c9745144d80b92e74c1b40386971019403861016134038490161140384104405409c6702719809c65026dbc09b6b026da409b67026d8eb4361026d3c06b4d026d2c04b49026d1c06b45026d0c04b410269ac09a6302692c07a4902690c07a4102e8ec0ba330261bc0386b02619c0386302613c0584d00e12c0384902611c0584500e10c038412580fc0383b17c0dc0383302e0bc038230271a80cc69b9d18406b5d01ad540ba4902e9054413602e4b81001501b1b80dc6a03719806c6203317809c5a03314806b6e02e9240ba4101a5b80b92e04a1340384904a1140384104a0540cd6e0275a80cd690275a00cd62b95586df560012d7404b59012d5404b51012d140aa5902a9440493602a4b9d205d00e165c105500e1440f0150335b809d6a03358a9835da10d6669355940d463034501e9640ea5501e9454313601e4b9d105d00e165bf05500e1440e0150271680cc59b9114406a6d01a9968324993c9062f23501e5a40796102e5240b9410161b4058650171b803c6a01719805c6203317809c5a03314a9724da08926662459349062e23502e5240b9410161b94202602e0780ce7e0339f40cd7eb715f408d7c0335b809d6a0335a409d6803358ae3561b795800cc7ebc51f00cb7e036df6f037c012de40cb75032dc804b71bbcdc29635da04d6665355930d462d3450329f80ca790329c80ea71bb89c00ba5902e9440c97ebb45f14113602e4b80c87e0161f6ec07c00e1e4058750321c80387100e1c1d005d00e165be05500e1440d01501b17c06c5b01b15c06c5301a96c06a5302692c09a4301a17c0385b01a15c0385302613c0384b02611c0384302e0bc03823026d7c09b5b026d5c09b5301e96c07a5701e94c07a3f01e8ec07a3701e8cc0985f00e16c0985700e14c9503f00e0ec5d03700e0cc0782f00e0ac0782700e08c09d6f0275b809d6d0271b809b6f026db806b6dba8db009b6b012da409b6701ad9409b63026d8804b61012d8009b5f026d6c09b57026d4c09a6e0269ac07a6902698c09a6201e986e926002696c09a5302e8ec0ba330265b80986f0261b80586d0161b00386b00e1a409867016194038630261880386100e1800985f00e16c0985700e14c9403f00e0ec5c03700e0cc0b82f00e08c09c6c0239f2e757cb991f009c6cb94dc2e417c056922d7244b8497815a520569280aa46 15 32767 6 63 11 2047 22 4194303
def cc_32_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6c1db2fda82d888d880d745d311d300ced1c1f4b72bada6a3a8a10a9dcd99918cf37ff475a96c265f3455a651cf48663fa3342e301023b2192a0bf509890026 0x135f004c7a0331d804c6d0131a804c690131a31f4660131940dc6401318404c55022df804b7a026dd804b72022db804b6d022db004b6a012da404b68c78d9804b65036d9004b62012d8404b60012d540aa6902a9840aa490129040aa390128c40c9760325980a92e0161b403869016194038610121346e0450120f4038390160d40383101b1900994c01b19804b4901e92407a4101613403849016114038410235b008d6001ad931715cc680d006b5d012d6406b55012d440ba6d02e9940ba5d01e9640ba5501e9440b96602e5580792e01617403859016154038510471b409c6a02719811c6501b17409c5a02715806c5501b15006a5dc5c96811a5601a9540794901e5040385900e14408d7e0275e809d760235c808d6e01b5b406d6cc715a811d69c6d5a011d6601b59406d6402358811d6102358004c5e032de80cb7601adb71936a012da404b68046d9806b6501ad9004b61012d240ea6903a98411a5e02e96411a5202e947182500468e415a310325d80c96604657b1615c0564b80586d00e1a40586500e1840585d00e1640585500e1441283d0460d408d6f02f59c08c6f02b1ac0bc6702318c0ac5b03b15c07b6201ed6807b4201e96c07a5a01e95c0ea5601e93c04a4e01e92c06a4a01e91c06a4601e90c04a4201e8f40886f00e1ac0b86700e18c0385b03a15c0a84f00e12c1784700e10c0783d01e0bc0582d00e0ac0382901e09c0582500e08c038210235f80dc6d0131a40dc650131840bb7a02eda807b680229f809a7a0269d808a720229b80ba6d0229b00ba6a01e9a407a6803e9980ba6505299008a6201e98407a600129380ba4a04691804a4202e5d80b9660161b403869016194038610160b4038290160940382103f5b415d650231f808c7201b1b404c6901b19404c6102b16811c56012d0808a7e0269e809a760229c808a6e02a9b408a6c02e9a806a6901a9a00aa6602a9940aa6402298806a6101a9800ba5a02a95804a3d02e5d80b9660161b403869016194038610160b403829016094038210275b80fd6d0331740cc55022db804b59012d4404b4a032d18099560135b415c6d05719404b6d022d7804b52012d2815b4602e5580586d00e1a40586500e1840fc5d05715404b5d012d6404b55012d4404b4a056d180ba6a02e96807a58016574059590165540595102e1980b85603f5b415d650231f804c720131b404c6901319404c6101316815c5602ede80bb6a01eda004b4a0229f804a7d0229f004a7a0269d804a75c449d004a720229b804a6d0229b004a6a0129a404a6803e99804a65c4099004a6201298404a6001296815a560128f40b97602e5980586d00e1a40586500e1840482d0120a80382900e0a0048260160970f02400e08408c6fcf119c08c5fbe91773b457cbd15408b6fcb4daf2b367022d8c08b5f648d772535b012d6721357c80d5408b53012d471d34bc54d1c0fa6b02298c0fa5bc5096408a534609471324bc488ef0e233c0459b0115644c4b80886f00e1ac1386700e18c0885f0161740385b00e164138570161540385300e1440384b2b411c9903f00e0ec6d03700e0cc1782f00e08c09c660271580cb6f026dac09b67032d8c0cb5f01ad740cb5b012d640cb5701ad540cb53012d4409a6b02e98c0ba5b01e9640ba5301e9440ba4902e8ec0ba330321bc0386b02619c0386303217c0585d00e16c0385903215c0585500e14c038512600fc0383b1b00dc0383302e0bc038230135f804d7d0135f004d6e0331f409c750331740cc55026de804b79026de009b7601add406b74012dc409b6a026d9809b56026d5409a7902e9c40ba5902e9440ba3902e8c40997e0265b80c94604a1f4038790261d403871016174038590161540385104a0f4118350135bc04d6e0331bc09c6701b17c06c5d01b15c0dc55012dac09b6a01ad9c06b66012d8c06b5701ad5806b55012d2c06b470269ac0ba6301a96c07a5901a94c06a5102e92c06a3b01a8e404a3302e8c40d9460421bc0386b02619c0386301a17c0585d00e16c0385901a15c0585500e14c0385100e12c0d8470120fc1083d00e0ec0683701a0d40383302e0bc038230335f409d750131f404c7a0131e404c780271d804c750271d004c6a02719809b7e012df406b7c022db804b5a032d5804b4e012d3409a7902a9c40aa490129040aa390128c40997e0265b80c956c001f4038790261d403871012134650450120f4038390160d4038310231a808c66032d680cb56012d380ba4902e90407a3901e8c40896e0325580583d00e0e40583500e0c409d7e0235f70857c0135b804d6d0331f409c750231740cc55012de406b75012dc408b6a012da408b66012d8408b56026d5409a7902e9c408a5a02e9640ba5802295808a5102e8e40ba310225f80896e0325180587d00e1e40587500e1c40585d00e1640585500e1440cd7d0275d404c7d0131e404c750131b404c6a02319804c65026df804b7d046df008b6e012db404b5a032d5804b4e012d3409a7902a9c40aa490129040aa390128c40897e0225b80c9560161f4038790161d4038710120f4038390160d4038310131f404c7a0131e404c780271d804c750331d004c710131a809c660131540cb7e012df40db7c012de804b79012de009b76012dd409b74012dc804b71012dc008b6e012da809b66012d8804b5502a9e40aa7102a92404a4102a8e404a310325f80c96e0161f4038790161d403871012134640450120f4038390160d40383101b1b809b6a026d9809b4a012d2407a4901e9040ba3902e8c40c96e016134038490161140384104a0f4118350335f806d7d01b5f009d7a0335e409d780275d806d7501b5d00cd720475c7045700235b809d6a02759808d6201317806b7d026de804b79012de009b7601add406b74012dc409b6a026d9804b490329e40ea710469780ba590469480ba5102e9400ba3902e8c40c97e0325b9d71440161f4038790161d403871016174038590161540385104a0f41183502f5bc09d6702f1bc09c6b02719c0ac6302b16c0ec5701eda807a5b01e96807a5703a95807a4f01293807a4b01a92807a4701a91807a4301290807a3d02e5b80e95602e1bc0386b02619c0386300e16c0e85702a13c0384b18811c0384301e0bc0582d00e0ac0382901e09c0582500e08c03821026dbc09b67022d7c08b57022d3c08b4d022d1c0cb450269bc09a6b02699c09a6302297c08a5b02295c08a5302293c08a4b02291c08a430328ec0ca370265ac0996902658c0b96102256c0895302252c0894302e4ec0b92b02e48c0986f00e1ac0986700e18c0885f00e16c0885700e14c0884f00e12c0884700e10c0383b0320dc1382f00e0ac1382700e08c0b81f00e04c04c780471d005b7c00ede003b7400edc00584400e0e00583400f9f803e7d00f9f003d690331f409c750171b40cc6504adf409b79026dd700371016db404b69046d9404b610269e40ba7102e9a405a610265f80995e0325180387a00e1e4038780161d8038750161d0038710161980386500e1680585600e0e8058360160b803822 16 65535 6 63 11 2047 22 4194303
def cc_32_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb9b8a36d50539ca5874a0694051069f0d3e027a0cf409c89360e642422a7c20d19d847a7e34c8c99012c1a58043205ea0b8117002c0834900788003 0x235b806b4d012d2406b45012d0407a4901e9040896602e4b80584d00e1240584500e10405c6e00f1a805c6601718808a4d0129240da450129040b949022504088560221180b81e0275f808d7dcf95f008c7e0231b811b7d012de409b75012dc408b5d012d640db55012d4409a7902e9c40ba59022944089660225580b92e0261f80587dcf41f0038790161d40987200e1c40387001617403859016154038510231f808c6e02317808c5c046df404b79046dd404b71022d772a359c88d5408b5102e9e40ba7103e96408a51022598089560325500f92e0161f4038790161d4038710221740385904e154038510139f33937801add335364ce51f004c7001add32935400e0e3380340139f32347c01adb3343600569c00c97ccd4db004c78cd11d006b7cccc4d003e7c00e1e00587400f9f013c7c0161b0038600231b808c5ece8dbc06b6dcdcdac04b69cd8d9c06b65cc8d8c04b61022d7c0cb5b032d5c08b530569ac07a6905698c07a6103296c08a530568ec15a330325581592ecc41bc0586d00e1ac03869cc019c0586500e18c0386102217c0385b03215c038532680fc0383b1d00dc038330560bc038230231740cc55012d7404b55012d4404b4a032d1805a5d01696405a5500e9440a959022544088660221580a81e0235b40cd650231f804c7d0131d404c720131b404c6501318404c5a03315808b76012dd408b66012d9411b64012d680cb56012d3804b4d02a9a408a6102a8e404a310225d80896602a4b80586d00e1a40586500e1840483d0120e80383900e0e0048360160d72e03400e0c408c6e0231880cc5a0331580cb5a032d5804b4e01e8e407a310225980b92e0160f4038390160d4038310139f804e7d0275f808d7dcb15f00cc7d0271d408c5d03315408b7e022df408b6e012da408b62012d8406b5d012d6404b51032d280cb460269e40ba7102e96408a510225980895602e4b80587d00e1e40587500e1c40585d00e1640585500e14411c7c0131c006b74ca4d5003838c9c0d006d64ca51900c95c02317727455012d7404b55012d4404b4ac68d1805a5d01696405a5500e9440a959022544088660221580a81e0235b72a5650231f804c720231b804c6d0231b004c6501318804c6101318004c5ac6515808b76022d9804b6501ad9004b5aca0d5804b4e012d340aa690229840aa390128c4089760225980a92e0221b40386904e194038610120f40483a00e0e4038380120d805835c980d0038310135a3234640139e32346c01adf004b700139f404d7e0135f404d7cc911f411c7502317722455022df808b7d022db808b62022d7806b5d01ad7004b59022d4804b51022d431f34a046d180ba7902e9c40fa59022944089660225580f92e0161f4038790161d4038710221740385904a154038510135bc04d6d01b1bc0dc6d01b19c06c6502317c0dc5701adbc06b6e01adb406b5f01ad7804b5b012d4c08b52012d2c0db4a01ad1c06b4601a9ac06a6901a98c07a6103e96c08a5303692c06a3b0128cc0686f0161b40386b00e1a4068670161940386300e1840885f00e16c1085700e14c0384b03611c0483f00e0ec0683700e0cc1082f00e08c04d7c022d7004b50 15 32767 6 63 11 2047 22 4194303
def cc_32_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf713758c37f5bab29c89a5e4c2d639552c9cdbc88be165ce3cf69512ded95e2293383ed59e02ce11e6e0535831a60cc7186203304198200bb0c472d1e4a8aa903c32003c 0xd811bc0ac6b02f19c0ac63d7cda814a6f0229b80ba6b0269a80ba6702699814a630229880aa4f01293814a4b01a92814a4701a9180aa430129080792e0521bc0386b02e19c0386302a13c0384b05211c038430520bc0582d00e0ac0382905209c0582500e08c03821db55bb6b46f02b1ac0bc6702b18f6a36a02e9bf6926e01e9af6726a02e99f6526601e98f6326202a93c04a4e01e92f5724a05291f6224601e90c04a42c4c5bc0b96702a53d5314701e4bd1712d05249f5e1250521bc0386b02e19c0386302a13c0384b05211c0384301e0bc0582d00e0ac0382905209c0582500e08c0382100e06c148170135bc04d6e0135b408c6f02f19c06c5f01b17406c5703715406b5a01a9bc06a6d01a9ac06a6a01a99c09a6601a99406a5b01a96806a4b01a91c04a3d0225bc0b96701a57c0695703651c0692f01a49c0886f00e1ac0b86700e18c0685f00e16c0685700e14c0384b03611c0682f00e0ac0682700e08c0381b04205c06d6f01b5b806d6b01b59c06d6303f58804c5e01ad4806a6f01a9ac06a6a01a99c0aa6601a98c06a450128f41196f02e59c0695f01a55c1194501a4bc0692d01a49c0a9250421bc0386b02e19c0386301a17c0385b01a15c0385301a0bc0582d00e0ac068270160940382300e06c108170275bc09d6701b1bc06c6e0131ac04c6302718804c5b02b16806c5701b15804b4201a99c09a6601a99406a5b01a96806a5703295806a4701a91806a4501a8f40996f02659c0c95701253c0694701a4bc0692d01a49c119250261bc0386b02619c0386300e16c0c85701213c0384b01a11c0384301a0bc0582d00e0ac0382901a09c0582500e08c0382100e06c108170235bc08d670131ac06c6701318c04c5b01b15c06a6f0229b806a6d01a96c06a5a01a95c0da5601a91c06a4601a91406a3dd488f00896f02259c0d95701253c0694701a4bc0692d01a49c119250221bc0386b02219c0386300e16c0d85701213c0384b01a11c0384301a0bc0582d00e0ac0382901a09c0582500e08c0382100e06c1081701ad7c04b5b01ad5c04b5301e97c07a5b01e95c07a5302e57c0b9570124fc0693701e4bc0792702e17c0385b02e15c038530120fc0383b01a0dc0383301e0bc0382b01e09c0382300e06c1081701b1bc04c6b01b19c04c6301a9bc08a6e01a9ac06a6a01a99c09a6601a98c06a6201a95406a4701a91806a4501a8f75823c02e5bc0b96701253c0694701a4bc0692d01a49c1192502e1bc0386b02e19c0386301213c0384b01a11c0384301a0bc0582d00e0ac0382901a09c0582500e08c0382100e06c108170575bc0bd6701b1bf5c46e0131ac06c6701318c0ac6201316c0ac5a01b15f5b456012d080aa6f02a9b806a6bd689a80aa6702a99806a63d6498806a5bd5c9680aa5702a95804a3dc485bc0b9677e855c0494f01a51c0692f4544b40a92702a494fe06f00e1ac0b86700e18c0385b05a15c0484f00e12c0684700e10c0682f0160b40382b00e0a40a8270160940382300e0840381b04a05c04d6f0135b804d6d0231bc0bc6701b17c0fc5d03715c15c5502eda80bb5a0129ac04a6a01299c09a6601298c04a5703e95804a5501292c04a470128f40896f02e59c0695f03e55c159470124bc049270221bc0386b02e19c0386301a17c0385b03e15c0385300e12c158470120bc0382b0120a8048270120980382300e06c1281701b5bc0fd6e02f5ac06d6705758c0fd620131780eb6a0129bc04a6b0129a804a6703299804a6301297c14a5e01297404a3d0565bc0b96704657c069577e45140492f0124b404927d344941486f00e1ac0b86700e18c1085f00e16c0685700e14c0482f0120b40382b0120a80482701209805825d080900382300e06c1281702f5bc09d670131bc0bc6e0131ac04c6701318c04c6201316c04c5a01315c0ec5601ed6c07b57012d3c04b4d012d2c04b4a012d1c04b4601ed1404b430129bc08a6e0129b404a6b01299c04a6501298c04a6201296c04a5a01295c0ea560128fc04a3d0128ec04a3a0128dc07a360128d7522340128cc0b96f02659c0e95701253c0494701e4fc079370124bc0492d01249f4c12502e1bc0386b02619c0386300e16c0e85701213c0384b01211c0384301e0fc0383b01e0dc038330120bc0482d00e0ac0482a01209c048260160974102400e08c0381b07805c08c5f02315c04b5b012d5c04b53012d2c04b4701294c07a4b01e91c04a3b02257c0895703651c0493f0124dc0792f01e49c0885f00e16c0885700e14c0384b03611c0483f00e0ec0483700e0cc0782f00e0ac0782700e08c0381b04205c04d6f0135b804d6d0231bc08c6d02319c0bc6502317c08c5d02315c0bc55012dac04b69012d9c04b63012d8404b57012d5404b4b012d1c08a6a02296b522580225bc0896d02259c0b96502257c0895d02255c0b95505651c0493f0124dc0886f00e1ac0886700e18c0885f0161740385b00e164088570161540385300e1440384b04e11c0483f00e0ec0483700e0cc0381b04e05c04d6d0331b40cc65012db404b69012d9404b61012d280cb46026598099560124d80586d00e1a40586500e1841d0150135bc04d6e0135b409c6f0331b409c6702719409c5f03317409c5702715404b6f026db804b6d012d7c09b5e012d6c04b59012d4c04b52012d4404b4b012d2804b47032d180996fd405b4099670265940995fc44574099570265540c9470124fc049370261bc0586d00e1ac0386902619c0586500e18c0386102617c0385b02615c0385300e12c0c8470120fc0383b0120dc0383300e06c1c01703b5bc08d6e02f5ac09d6a02f59c09d6603b58c08d6202f19804c5e012dbc04b6b012d9c04b63012d240ea6a0565bc0b96703a57c0e95d03a55df21557c45140493f0124dc1486f00e1ac0b86700e18c0e85f0161740385b00e1640e8570161540385300e1440483f00e0ec0483700e0cc0381b05205c04c5e03ada809a6a02699811a5e02e5981195e7c05100492e0160b4058250131680ec560229b808a6203a9680ea5601e8e807a360265980e9560125380793e0124b80582d01609407b6802e9e008a700269900b964022df00bb7401e93009a3c02e5d0049247ccd91ef1640124b00eb6a0229b809a6a02699808a627cc95404a4e02e5980582d00e0a40582500e08407b607cc9600e96c00e8f0038380160d011b5801ed0003a3cd144f00582c00e08015d6f02f59c04c6f0131ac04c6701318c04c5b01316804c57d3515b4c36ad2c9bc08a6e02e9ac09a6a02e99c09a66d2898c08a62d2496f4825ad1c95df225602e599ee1560125380492e3e81bc0386b02e19c0386300e16caf05701213c0384b01211c03843d180bc0582d00e0ac03829d1009c0582500e08c0382101b17c0bc5b01b15c15c53012d380ea5a01657c0595b01655c0595301653c0394b01651c0594305617c0b85704613c068477b40d40581f01605c0bc5f02715c04b5f012d6c04b57012d4c04b4b012d2804b4703ad1807a4b01e91c04a3f0128ec04a370128cc0595f01656c0595701654c0594b01651c0393b0164bc0592b01649c0592302e17c0985703a11c0483f0120dc0782f01e09c0581f01605c15c5f02f15c04b5f012d6c04b57012d4c04b4b012d2804b47d08d1b4125a01657c0595b01655c0595301652c0594700e4ef0f05f02e15dec0470120fc0483701607c058170575bc0bd670131bf5546e0131ac04c6701318c04c6201316c04c5a01315f54456d4cda804b4a0129bf5126e0129ac04a6a01299f4f26601298c04a6201296c04a5a01295f4e2560128f70e16f02e59deb15701253c049470124bc0492d01249f431253e41bc0386b02e19c0386300e16cae05701213c0384b01211c038430120bc0482d00e0ac0482a00e0a40382801209c048260160974002400e08c0382100e06c1b017 17 131071 7 127 11 2047 22 4194303
def cc_32_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a039904919e918090458d8b8a8c89c386cc860384c584c083c48285818476ac69f35db15c8451ac43f7396a364c2a70270d1caa190e0e2c03e9034202050008 0xab5c01ad5004a3c01297006a480129037315c01f1e80eb6a03ad9804b5edf8d696b356012d4807a6a03a9980aa5e01e96b7d25601e94807a4dde09300897e03a5996815601e4f80792e01e4b00583d00e0e40583500e0c40782d00e0a41382500e084038190129516514401e4900382801609007b60dec9b006a6801a9937a26084895004a4c01a9116616483c551641440329680ca5601293804a420225b80c95658c5180793601e4b80582d0160940381984cd920e16401e4b00cb6a0229ba1325501293806a4a01a91804a425885180582d00e0a40582500e08407b6084c9600e96c02ad7006b540128f16115401e4b004a5c01a9200aa40dcc57003a3c00e490038380160d00381800e8f01393c0160b0038200235bc0bd670231bc0ac6b02f19c08c6302b16f79457de0dab7725bdd896b752578449580aa4f01293b7424b01a92b7224701a9180aa430129080896e8345596014601e4b80886f00e1ac0b86700e18c0385b2c815c0a84f00e12c7804700e10f7102f0160b40382b00e0a7700270160940382300e084038190235bc0bd670231bc0ac6b02f19c08c6302b16f85457dfcda807a5bd8c9680ea57e0c9580aa4f01293807a4bd6492b81247e0091807a4301290b7f23d0225bc0b96783055c0a94f57c51c0792f4604b77c127dbc4940886f00e1ac0b86700e18c0385b2c415c0a84f00e12c7704700e10c0782f0160b40382b00e0a4138270160940382300e0840381b07c05c08c6f02b1ac0bc6702318c08c5f02b16c0cc5702314c0bb6a02ed6808a6f02e9b407a6b0269a80ba670269980ba6501e96c09a5a02a93c07a4b02e91c07a430225bc0b96702257c0c95702a53d5e14701e4bc0b9270221bc0386b02e19c0386302217c0385b03215c0385302a13c0384b05211c0384301e0bc0382b02e09c0382300e06c148170469b007a6805299007a600139f804e7d0235f80ac7a0131e40bc760131c40bc6602b1940bb7a02eda807b680229f809a7a0269d808a7201a9b80ba6d01a9b00ba6a01e9a407a680369980ba6505299006a6201e98406a6001293806a4a01a91804a420365b76c16502e4b7601250161b403869016194038610160b4038290160940382102f5b80bc6f0271ac09c6702b18c07b6f022db807b6d01ed9c07b6501ed8c07b6201ed3c04b4e01ed2c07b4701ed0c04b4201e95407a4f01e92c07a4701e90c07a3f01e8f40b96f02659c0a94f57451c0793f01e4f407937d7c4d40792f01e49c0b86f00e1ac0986700e18c0a84f00e12c1484700e10c0783f0160f40383b01e0dc0583500e0cc0782f00e0ac0782700e08c0381b05205c07d6f01f5b807d6d022dbc08b6b022d9c08b63022d7c06b5d022d6c04b59022d5c06b55022d4c04b510229a80896f02259c0895f0225740895702e5540a93f5704dc0886f00e1ac0886700e18c0885f0161740385b00e164088570161540385300e1440a83f00e0ec1383700e0cc0381b04e05c09a6601293806a4a01a91804a420265980a94e01e4b80582d00e0a40582500e08409d6e0271bc09c6b02719c09c6301e99c09a6601e99407a5501e93c04a4e01e92c06a4a01e91c06a4601e90c04a4201e8f40996f02659c0a94f56851c0792f01e4b407927da04940986f00e1ac0986700e18c0a84f00e12c1484700e10c0782f0160b40382b01e0a80382900e0a00782701e098058250160900382300e0840381b05205c07d6d01adb404b6901ad9404b61026598099565604d80586d00e1a40586500e1841481501f5bc07d6e01f5b409c5e026dbc06b6d026dac04b69026d9c06b65026d8c04b61026d7c09b5b026d5c09b530265bf6616d02659c0996502657c0995702a4fd571370261bc0586d00e1ac0386902619c0586500e18c0386102617c0385b02615c0385302a0fc0383b0520dc0383300e06c1481701eda808a6e01293806a4a01a91804a420225b95514601e4b80582d00e0a40582500e084038190231bc08c6b02319c08c6301eda807a6f0229b807a6d01e95407a4f01293807a4b01a92807a4701a91807a4301290807a3d0225bc0896702a53d5414701e4bc0792d01e49f641250221bc0386b02219c0386302a13c0384b04e11c0384301e0bc0582d00e0ac0382901e09c0582500e08c0382100e06c1381701b1bc06c6e01b1ac09c6a01b19c06c6601b18c08c6201adbc04b6b01ad9c04b6301ad3c06b4e01ad341196f02e59c0694f0465340694701a5140493f01a4dc1086f00e1ac0b86700e18c0684f0161340384b00e124068470161140384300e1040483f00e0ec0683700e0cc0381b04205c0382801609007b6801a9b36126805299006a60022db808b62012d3804b4201e8f40793e0160f405835 16 65535 6 63 11 2047 22 4194303
def cc_32_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6e7d01bc1f9beccb3adafcfa9d8a2dc986a88bf8784860678f56ee862726240620160085d0c53284577448343c3414a404433b32e5523ea23421aa30e710039 0x1b9f80be7a01b9d815e720135b80ac7a01b1d804c5903ade80eb7201ada806b6801ad2806b480569f80ca7a0329d80ea7201a8f41196d01a5941195502a5340694503a4f40e92d0464941086d00e1a40686500e1840a84d01a1140e83d00e0c40582d00e0a40582500e08406c6e01b1b406b6d02eda806b6601ad9404b5902ed2804b490569b415a6501e9240aa4501e90411955046534119450464f40693500e1a40386101613403849016114038410420f40683501b5bc06d6e01b5ac0bd6a01b59c06d6601b58f9d56201317806b6f012dac15b6a01ad9c06b66012d8c04b490569bc0ea6b05699c0ea630465bc1196701a57c1195d01a55c069550465140493f0464f40693701a4d40e92f04649c1086f00e1ac1086700e18c0685f0421740385b00e1640685701a1540385300e1440483f0420f40383b01a0dc0683500e0cc0e82f00e0ac1082700e08c0381b04205c07b6a0229b809a6a02699808a6201a9280b96601e4b80582d00e0a40582500e08406c6f0131ac06c6701318c07b6a01ed8806b4a01e9bc08a6e01e9ac07a6a01e99c09a6601e98c07a6201a8f40b96f02e59c0494f01a51c0793d01e4bc0792d01e49f9b12502e1bc0386b02e19c0386301213c0384b01a11c0384301e0f40383101e0bc0582d00e0ac0382901e09c0582500e08c0382100e06c1281702edb80bb6a02ed980bb6201ad2806b4601e9a80ba6602e5980793e01e4b80583d00e0e40583500e0c405b6e02eda805b6602ed8806b4a016d1807a6a02e99803a3e00e8f41293d0164d40386a0161980384a0161180583e00e0f40582e00e0a40382200e0840381a01605806b5f012d6c06b57012d4c0ba5f01e96c0ba5701e94f1815f02e55c0493f01a4dc0792fe6449d0105f00e16c0b85700e14c0483f00e0ec0683700e0cc0782f00e0af9802700e08c0381b04a05c11d6f0235b811d6b0275a811d6702759811d6302358806b6f012dac06b67012d8f9326be1898c11a5b01e96411a5301e94406a3b0128cf1616e01a5580693604a1bc0386b04a19c0386304617c0585d00e16c0385904615c0585500e14c038510120fc0383b01a0dc0383304a0bc0382300e06406d6febd5bbae56beb15a806d67ea559ba8563e9958804c5e01adbc04b6be88da806b67e84d9804b63012d279226be1498f9f25e01a96f57259e7894f9c252e689479725001a8ef5b2390128cf54231c545bf0316704657f9615d01a55d801558885140493f6984f4069375f84d51d12f4001bc0386b33c19c0386304217c0585d00e16c0385901a15c0585500e14c038510120fc9f03d00e0ec068371f40d4038330d80bc0382300e06c1281701f5b004b5803a9800ea3001ed800fa6c01e9a00fa6401e9838e1240239f809e7a0279d808e720135b809c7a0271d804c59032dc80eb6201ed8004b4203ad039426e0329b40fa6c01a9a807a6901a9a006a6603299406a6403298807a6101e98004a4e01a92807a4901a92006a4601290807a410129000ca3de4c5b57c1658805540a94d5ec5140e93d0324b78d1250161b4038690161940386102a1341484503a0f40582d00e0a40582500e08409c6601f1780cb6f026dac09b6702ad8c0cb5f01ad740ab5b012d640cb5701ad540ab53012d440c96f02659c0c95f0325740c95703e5540a93f5e84dc0c86f00e1ac0986700e18c0c85f0161740385b00e1640c8570161540385300e1440a83f00e0ec1483700e0cc0381b05205c0cd6f02759c04c6301318806c5b03716806c5701b15804b6b026da806b6701ad9804b63012d6c06b5701ad3c06b4e01ad3406a42d4890004a3203e5bc0996703655c0694f0465340694701a5140493f01a4dc0f86f00e1ac0986700e18c0385b03615c0684f0161340384b00e124068470161140384300e1040483f00e0ec0683700e0cc0381b04205c0695801ed800fa6c01a9a006a64e3c98006a480129038e16c0335b809a6603e95404a4e01a92806a46012908099660160b403829016094038210335bc09d6703f1bc09c6b02719c0ac6302b16f8d45703e96f8c25a03e95c0fa5602a93c04a4e03e92c06a4a03e91c06a4602a90c04a420265980792e03e1bc0386b02619c0386300e16c1785702a13c0384b05e11c0384303e0bc0582d00e0ac0382903e09c0582500e08c038210335bc09d6703f1bc09c6b02719c0ac6302b16f92457dfcd8b6a35ad4cd0807a5bd9c9680ca57e449580aa4f01293807a4bd689280fa47e4091807a4301290b7f23d03e5bc0996787055c0a94f5e051d1c13d01e4bd1a12d03e49f8b12503e1bc0386b02619c0386300e16cb505702a13c0384b1f011c038430d40f40782f0160b40382b00e0a40f8270160940382300e0840381b08005c07d6c0131700ea6001b5a00585c00e14006d66012d640ca6a03294b7b15de205540585d00e1640585500e1477b26c01e9a011a6401e98008e7e0279e809e760239c804d6e02b1e80bc760131640cb7a03ad8807b60e249b80ea6de1c9b006a6a01e9a406a6801a9980ea6501a9900ea6201e98407a6003a957842540129380aa4d01293006a4a01a9180ea4501a91004a420328f78616d5d45961915502a5357414503a4b7791250161b4038690161940386102a134148450160b403829016094038210235b808d6201317807c5901314807c510131400ab6a02ed980eb4e012d240ab42012d040ca6a03a9480e94d8485140a93d5cc4d40a83d0520d408c6e01f17808b6f02adac0bb67022d8c0eb5f01ad740ab5b012d640eb5701ad540ab53012d47843450329a80896f02e59c0e95f03a5740e9578445540a93f5c84dc0886f00e1ac0b86700e18c0e85f0161740385b00e1640e8570161540385300e1440a83f00e0ec1483700e0cc0381b05205c04a5cdcc49004d7a03b5a80ed660231f808c7202b1a80ec6601f17807c5d01ede807a6a03a99804a5e01297404a5c01293806a4a01e92406a4801290807a4101e90007a3de085756b15501e4b77d125016174038590161540385101e0b40382904e094038210235bc0bd670131ac04c6a01b16c0dc5a01b15c06c5601adbc06b6e012dac04b63022d8804b5b02ad6806b5701ad5806b4f01ad3806b4d0225bc0b96703655c0694f0465340694701a5140493f01a4dc0886f00e1ac0b86700e18c0385b03615c0684f0161340384b00e124068470161140384300e1040483f00e0ec0683700e0cc0381b04205c08d6f02359c08c6f0231ac08c6702318c0ac5b03315c07b5b01ed5c07b4f01ed2c07b4701ed0c07a5b01e96807a5703295807a4f02a93807a4b01e91c07a4301e9080896f02259c0c95702a53d6914701e4fc0793701e4bc0792d01e49f781250221bc0386b02219c0386300e16c0c85702a13c0384b04e11c0384301e0fc0383b01e0dc0383301e0bc0782d00e0ac0782704e0940382300e06c13817 16 65535 6 63 11 2047 22 4194303
def cc_32_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x89026218587e12073179d01e10c726bdba9e6cc3d97b763e41782f58ea5463b4de751cb6412c0fd8e394c4d69d32074abb9248cc8a8f1bed8688e18638539c0e4d41f34062340031 0x3c26780239c011c6c013182ab358f04983c016cefc1b00386000ed300493c00e1200584401605003b4c04e5300583c00e0c008d6ff1559c04c6f0131ac04c6701316c04c57022dbc06b6ef10d6fc335aef8d5ea4356012d3c04b4e02a9ac08a6302a96c04a4b01290c0aa3b01e8e40aa3301e8c40896ea705580494e0124f80886f00e1ac1386700e18c0385b2e415c0484f00e12c0484700e10fbd03f0160f40383b00e0e7bc0370160d40383300e0c40a82f00e08c230150235bfd65670131bc04c6d0131ac04c6a01319fd146601319404c5b01315c04b6ff40db804b6d012d6c04b5a012d5fc8356012d3c04b4e012d340aa6b02298c0aa5b01292c0aa4901290c04a410128ec0aa390128cc04a310225bf06167a6c55c0494f01251c0493f0124f404937eec4d40a92f0221bc0386b04e19c0386300e16cb805701213c0384b01211c038430120fc0483d00e0ec038390120dc0583500e0cc0383102a0bc0382300e06c220170135b404b6d012d1407a6901e984069660265580493602a4b80586d016194128150135bc04d6e0135b404b6f032db804b6d012d7c08b5e012d6c04b53012d4804b4501a9ac0aa6902a98c0aa6102696c0aa530128ec04a330325bfb916d01a59c0c96503257c099570124fc0493702a4bc0c86f0161b40386b01a19c0586500e18c0c85f00e16c0985700e14c0483f00e0ec0483700e0cc0a82f00e08c0381b04a05c04b5b012d5c04b5301297c04a5b01294c04a3f0128ec04a370128cc0895f02255c0493f0124dc0792f01e49c0885f00e16c0885700e14c0483f00e0ec0483700e0cc0782f00e0ac0782700e08c0381b04e05c04d6e012d7404b59012d5404b5101e96407a510225b80895e0124d80585d00e1640585500e144038190135bc04d6e0135b404b6b012da804b69012d9c08b66012d8c04b61012d5c08b56012d5408a6b02298c08a5b02296807a59edc96008a5602294c07a510128ec0aa390128cc04a310225bc0896702257c0895d02255fb61550124fc0493702a4bc0886f00e1ac0886700e18c0885f0161740385b00e164088570161540385300e1440483f00e0ec0483700e0cc0a82f00e08c0381b04e05c04d6d012db404b69012d9404b6101e9a407a61026598099560124d80a92e0161b4038690161940386105a05404d6f0135b804d6d012dbc04b6d012d7c04b5b012d6404b53012d4409a6b01e9a409a6301e98409a5b02694c04a3b0128cc0996fed05b4099670265940995f02655c0493f0124dc0a92f0261bc0586d00e1ac0386902619c0586500e18c0386102617c0385b02615c038530120fc0383b0120dc0383302a0bc0382300e06c168170131bc04c6b01319c04c630131540db6f022db80db6b026da80db67026d980db63022d880aa6b02a98c04a4b01290c0aa3b01e8e40aa3301e8c40494e0124f81686f00e1ac1686700e18c0484f00e12c0484700e10c0d83f0160f40383b00e0e40d8370160d40383300e0c40a82f00e08c04c6f0131ac04c6a01319fb846601318c04c55012dbfb536e012dac04b6a012d9fb3366012d8c04b62012d540aa6b02a98c04a4b02a92404a4301290404a3b02a8e404a330128c71d16fc1459c0494f012534049475fc5140493f0124f404937ec84d40a92f40c1bc0386b34019c0386301213c0484d00e12c048471f8114038430120fc0483d00e0ec038390120dc0583500e0cc0383102a0bc0382300e06c21017012d6c06b57012d4c07a5f01e96c07a5301a8ec06a370128cc0895f02255c0493f01a4dc0792f01e49c0885f00e16c0885700e14c0483f00e0ec0683700e0cc0782f00e0ac0782700e08c0381b04205c06d6f0235b806d6d01b15804b6b022da806b6701ad9804b6301ad5c06b5601ad5408a6b02298c06a5b01a96807a59ec096006a5601a94c06a5101a8ec06a390128cc0fa310225bc0896701a57c0695d01a55c119550124fc0693703e4bc0886f00e1ac0886700e18c0685f0161740385b00e164068570161540385300e1440483f00e0ec0683700e0cc0f82f00e08c0381b04205c06e7e01b9f406e7c01b9d806e7501b9d00ce720135b806c7601b1d406c6e0331b408c6c01adf406b7601add406b74012d6404b4901a9bba026c01a9a406a6202e9840ba6003a9240ca4101a8e40ba310465b4069650465540c94d0465141193d01a4d40387900e1c41086d00e1a40686500e1840584d00e1240584500e1041083d01a0d406c6601ad3404b4901ad1404b4101e92407a410265980994e02e4b80584d00e1240584500e10406c6701b19806c6501adbc06b6d01ad9c06b65012d8c04b4b012d2409a6b02698c09a4b01e92409a4301e90406a3b0128cc0996f02659c0994f02653409947eb45140493f01a4dc0b92f0261bc0386b00e1a40986700e18c0386102613c0584d00e12c0384902611c0584500e10c038410120fc0383b01a0dc0383302e0bc0382300e06c1281701ad7c04b5b012d4c07a5b01e95c07a5301a8ec06a370128cc0995f02655c0493f01a4dc0792f01e49c0985f00e16c0985700e14c0483f00e0ec0683700e0cc0782f00e0ac0782700e08c0381b04205c09c5f02715c09c5301a97c06a5701294c06a4f01292c04a4302e56c0b95302652c0994301a4ac0492304217c0385b04215c0385302613c0384b02611c038430120bc0382b01a09c0382302e07c0381301b5bc06d6e0275b406c6e01adbc06b6e01adb406b5f012d6c04b5301a9b806a6b01a9a406a6301a98807a61eac98009a5b02694c06a3b0128cc0696f01a5b81196dea85b00696701a5940696202657c099570124fc0693702e4bc0686f01a1b80586d0161b00386b00e1a4068670161940386301a1880386100e1800985f00e16c0985700e14c0483f00e0ec0683700e0cc0b82f00e08c0381b04205c06e7e01b9f406e7c0339e806e7601b9d406e740135b806c7e01b1f406c6e0331b409c6c01adf40cb7a01add806b7501add004b59032d2804b49012d2006a6e03e9b006a6901a98815a61e749800ea4903a90406a390568c41196d01a59411955046534119450464f40693500e1e4038710421b40386901a1940386101613403849016114038410420f40683501b1b806b4d012d2406b45012d0407a4901e9040896e0225380493e016134038490161140384104a05406c6f01b1b806c6d01adbc06b6d012dac08b6a01ad9c08b6601ad9404b4b022d2804b490229ac08a6302292c07a4902290c07a4101a8ec0fa390128cc0fa310225bc0896702253c0894d02251fa71450124fc0693703e4bc0886f00e1ac0386902219c0386300e1840884f0161340384b00e124088470161140384300e1040483f00e0ec0683700e0cc0f82f00e08c0381b04a05c06d66012d7806a5e01a96406a5202a94415a5001e92407a41046534119450464d40584d01611404c5e01ad9811b5e02a97811a5201e8e407a310265981195e89c5100493e02a4b80583d0160d406c5f01b15c0cc53012d3805a5f01696c05a5700e94c05a4f00e92c05a4701690c0995b02a54c0a94e01a52c0a9430565080592b01648c0c85f02615c1184f01a11e260350160bc0582702a07c06d6f0235b806d6703358c08d6201317804b6701ad9804b65012d7fa535e012d7409a6b02a98c0aa5e01a96c0aa5305694804a3b02a8e404a330128c40c96f02659c1195f01a55e251450124fc0493d0124dfa413502a4bc0c86f00e1ac0986700e18c1085f00e16c0685700e14c0483f0120f40383b0120e8048370120d805835e8c0d00383302a0bc0382300e06c128170135bc04d6e0135b406c6f01b1b806c5f01b17806c5b01b16406c5302314806c5101adb804b4e01a9ac06a6901a98c0ea6102696c0ba5301a93806a4b01a90c06a4201a5bc1196d01a59c0696503257c0995701a53c069470464d40b92f01a1bc0586d00e1ac068670161940386303217c0385b02615c0385301a13c0384b01a11c0384302e0bc0382300e06c1081701ad9806b6501a9b406a650128e40c93d0464d40386900e1840583d00e0e40583500e0c406d6f01b5b806d6be815a806d6701b59806d6303f58806c5ed6117004b5e01a9bc04a6b02a9a806a6701a99804a630128e41196f04659c0695f0465740695701a554119350124bc0a92d01a49c069250421bc0386b04219c0386301a17c1085d00e16c0385901a15c0685500e14c038510120bc0a82d00e0ac0682701a0940382300e06c10817 18 262143 7 127 11 2047 22 4194303
def cc_32_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x88983dcd1e11ad7335ed9a770139049392405320200ff047f803790952d46686318316848b4005a002889130288c18116a0880044001a100a06000a00000000000000000 0x135ac04d6a02719806c5601adbc04b6b012d8c06b5f01ad7406b450269ac0ba6302e96c07a5902e94c07a5102e92406a3b0128cc0c96f02659c0c95fae45740c9570325540493f01a4dc0b92f0321bc0386b02619c0386303217c0585d00e16c0385903215c0585500e14c038510120fc0383b01a0dc0383302e0bc0382300e06c128170135bc04d6e0135b404c6f01317c04c5e01317406b6f01ad9c08b5f022d5c06b4f01ad3406b47032d1406a6b01a9a406a6302e98408a5b02294c06a4b01a92806a4601a90c0ba3b01a5bc0696702257c0895701a53c069470324dc0b92f01a1bc0386b01a19c0386302217c0385b02215c0385301a13c0384b01a11c0384300e0ec0c83702e0bc0382300e06c1081702b1680ec5601eda809a6a03a9680ea5601a9280e95601e4b80582d00e0a40582500e0840bd6f02759c06c6f02f1b804c6b01318c0ac6201316c0ac5a01b15c0ec5601eda806b4a0129ac04a6a01e96c07a5a01e95c0ea5601a92c06a4a01a8f40b96f02659c0e95701253c0694701e4bc0792d01e49fdc12502e1bc0386b02619c0386300e16c0e85701213c0384b01a11c0384301e0bc0582d00e0ac0382901e09c0582500e08c0382100e06c128170135bc04d6d0471beb946d04719c11c6503317c09c5701adbc06b6d01ad7c04b5b012d4c04b4bee4d2806b47046d180ba6b01e9a40ba6301e98409a5b02e94c0ba4b01a8ec04a3301a5980995601a4d80b92e0461bc0586d00e1ac0386904619c0586500e18c0386104a17c0385b02615c0385300e12c128470120fc0383b01a0dc0383302e0bc0382304a05404d6f0135b804d6d0331bfde46d01b19fa946503317c09c5701adbfdd36ef40db406b5ff74d7804b5b012d6404b53f44d4804b51012d2fb834a01ad1fa134601a9af5a26902e98fdb26102696c0ba5302e92c06a3b0128cc1196ff685b4069676305972b15f02655eb61470124fc0693702e4bc1086f0161b40386b00e1a4068670161940386300e1850505f00e16c0985700e14c0384b05a11c0483f00e0ec0683700e0cc0b82f00e08c0381b04a05c0db7cf1c4d004b5d012d6808b56012d5405a6e00e9a805a6601298808a5e01297404a3e0128f40a9390124c40a9290124840482df1809408d7e0235b804c7d0131e404c750131b404c6a02319804c65026df804b7d036df008b6e012db404b4e012d3409a7902a9c40aa490129040aa390128c7d817d0265d40493df144d40987e0161f7d707c00e1e4058750261c80387100e1c00483d00e0e40583500e0c403858f5415004c5f01316c04c5701314c0cb5f032d5c08b4f022d1c0aa5b02a94c08a4b02290c0aa3bf5057fd315702253c089470324dc0a92f04e17c0385b04e15c0385302213c0384b02211c0384300e0ec0c83702a0bc0382300e06c128170135bc04d6e0135b409c6f01b19c08c5f02315c04b6f026db804b6df48db004b5f01ad7804b5d012d2c04b4a012d1c0cb4601a9ac09a6902698c0aa6102296c08a5302a92c04a3b0128cc0996f01a59c0895f02255c0c9470124fc0493702a4bc0986f00e1ac0686700e18c0885f00e16c0885700e14c0384b03211c0483f00e0ec0483700e0cc0a82f00e08c0381b04a05c04d6f0135b804d6d0231bc08c6701b17c06c5d01b15c0dc55012dac04b6a012da404b6701ad9804b63012d8404b5701ad5804b55012d2c04b470229ac08a6301a96c06a5a01e9675225801a95806a5301a9440aa4b0128ec06a390128cc04a310225bc0896701a57c0695d01a55c1195503651c0493f0124dc0a92f0221bc0386b02219c0386301a17c0585d00e16c0385901a15c0585500e14c0385100e12c0d8470120fc0383b0120dc0383302a0bc0382300e06c10817013172a9164a8451008d6e012d6407a5901e946a915601617403859016154038510339e008e70f351b00db6c012d8015a60aa4573cc06c00e18003d6c01317003868016190058440339e008e7000f5b013c6c016170038500235bc06d6e0231b804c5e012dbc04b6b012da804b67032d9804b5b012d6404b4902a9ac08a6302a96c07a5902a94c07a510128ec0aa390128cc04a310225bc0c967f3c57fce15df2c55ea4155a805140493f0124dc0a92f0221bc0386b03219c03863f2817c0585d00e16c03859f2415c0585500e14c038512e81140483f00e0ec0483700e0cc0a82f00e08c0381b09405c0db7cf1c5f3c607c00e1c2ab464a745900493c022dbaab355012d3807a3901e8c40583d00e0e40583500e0c424015 17 131071 7 127 11 2047 22 4194303
def cc_32_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4066c8b32d6f9484c6c76300f032b6d29a9d9ccb0a306b04a7755a3aa01d500ea807442340c55d8692393920166c4b006528b2940142109e064f0026820cecc44460044 0x1b6da012da406db2804b610174d202e98404cb300995635227c02e4b801c368038150138dc02717804db7810b6d0136d6026da404db3809b650136c6ffcd8404daf809b5b0136ae026d4c04d35809a690134c602e98404d2d809a5301747602e8cc04cb7bfe16d0132ce02659404caf80995735027e05a4dc05c9780386f0130dc00e1b402c3600385f00707e00e0ec01c1b80383300705e00e08c01c0d80381785c8dd0b917a161b7c2b36d0136d6012da404db3ba93658526c6012d85fb9af809b5b0136aef58d4c04d35b672690174c709c98404d2d80ba5301747602e8ce120b7c1616d0132ceba05959e0af80995734e27e6504dc05c97c1106f8040dc0161b60083600386b0070d202619c02c328038637fa0c400e18401c3010a05f0070b602615c01c298a003f00707621c0dc01c1980b82f00704600e06c1400b804b4000f48001613001c20008d6e0116d4022d98025a4807a4900f48202e8e405d18bf114d7f628a01613401c24805845007082fc55f005d2c3f015400b8dc00f1a802e33005c620098bc0131740452d004a590114ac01294404523009a4501129402e52405ca400894601128202e4a405c9080884d7de08a0275f8046bebfa57c009adc0135b40463f008c6e0096f201add4025b8808b6a0096d2022d98025b0808b560136aa0269e405d38808a5a0174b202e9600452b008a5101747202e8c5fc8be8099750112bafb855404c3f00587d7f00f800e1e402c3a8098720070e200e1c002c2e80385900b0aa00e144026b5804d6900d8dc023178035b3806b650096b6032d68035ab80cb560096a601ad1406d35807a6901b4c601e9840652d808a5300d4760368e402519815a3101b2de0365b406cb3ace1650112be03255c0249f80693702b25e0361bc02c3680386b0070d203619c02c328038630070c202217c01c2d80c8570070a60120fc01c1d8068370070660560bc01c1180381b02502e0135bc026b7004d6d0118de02319c0362f806c5d00d8ae037154025b5808b6a0096d201ad9c035b3004b630096c201ad5c035ab006b5500969601ad1c04537808a6b0094c602e92c06d23806a3b00d47201a8dc0251980ba310112de02259c034af80695d00d2ae04655406ca380493f00d26e02e4bc07c9380886f0070d602219c01c3180685f00d0ba00e16c01c2c8068570210aa00e14c01c2880384b01b08e0120fc01c1d80683700706602e0bc01c1580f82700704600e06c0840b808d6f017ace0131ac03633804c630098b601b15c03db5007b6200f6b401ad28025a1004a630094c401e96c03d2d007a5701d4ac01a92c03525006a3d0112de02e59c074ab80494f00d28e01e4f403c9780792d00f24e03e4940443780386b0170ce00e18c01c2d80e85700909e00e12c0342380384300f07a00e0c403c1780582d00705600e0a403c1380582500704600e08401c0d8128170118be02f15c035af804b5b00d6ae012d4c025a5806b470114be01e96c02529807a4b01d48e01a8ec0351b804a330112be02e55d668a380493f00d26e01e4bc07c9380885f0070b602e15c01c2980384b02d08e0120fc01c1d80683700706601e0bc01c1580f82700704600e06c0940b804c6f0098dc0131b40362eb5245c0116de022d9c035a7806b4d00d68e036d1402535808a6a0094d201a99c03533004a630094c201a91c03523006a4500947601a8dc044b780896700d29e01a534034a381194501b26e0124bc0349380886f0070d602219c01c3180684f00d09a00e12c01c2480684702108a00e10c01c2080383b01b06e0120bc01c1580682700704600e06c0840bbf157c7e02f8fbc1f001c38004d6f009adc0231bdf7233811c5f0238ba04715d6722a804b6b00d6ce012d8c035ab806b5500969601ad1c07d35808a630234b601e96408d29807a516d849601a8ec0251980896e00d2bcb305180349b00886f0070d604a19c01c3181185f00b0ba00e16c01c2c81185700b0aa00e14c01c2880384b02508e0120fc01c1d80683700706604a0bc01c11803819009ade0135b8026b6808c6f7ee8ce01b17dd7a2e80dc577ec8aa012dadf59b5004b6900d6cef74d98025b1804b6100d6aef74d59f51aa804b4b00d68e03e9ac0453180fa5b7ea4b4fd0965f992c3f225600d4a6d64945b5925806a3b6b84720128cdaa91880896f60e2ce01a57cc90ae8119577da2aab2c51c0249f80693723c25e0221bc01c358138670070c601a17c02c2e80385b0070b204215c02c2a8038530070a200e12c0b42380483f00707601a0dc01c1981782f00704600e06c0940b804d6f009adc0135b404637808c6700d8be0231740462b80cc550096ce01ad98025b2804b570116ac012d55e91aa004b4b00968e0229ac04531808a5b0114b40229580352980aa4b00947602a8e402519804a310112de02259c034af80895701928e0124fc0249b80a92f0110de00e1ac0443380386300d0be00e16c0442b80385300709603211c0241f80383b0090740120dc0241b00383301505e00e08c01c0d812817009ade0135b8026b6806c6f0198da01b19c03632808c5f0138ae012dbc035b7004b6d0096be01ad78025ad804b590096a6012d48025a8804b4b009694012d1c035a3006a6b00d4d201a98c03d30809a5b0114a602a92c0251d804a3300d2de0465b4034b38069650112be02655c064a380493f00926e02a4bc0343780586d0070d600e1a4034338058650070c600e1840442f80385b0130ae00e14c01c2580c84700907e00e0ec0241b80383301505e00e08c01c0d810817013ace01b59804e33004c5e0096de012d9c025b1804b5b0096b2012d2404d3580aa630154b601e96405529807a510154920128ec0251980c96f0132ce03257c064ae80c9575842aab005140249f80493701525e0321bc01c358098670070c603217c02c2e80385b0070b203215c02c2a8038530070a20120fc01c1d80483700706602a0bc01c1180381b04e02eb0d1915f0b200493c0136ccb0cd54025a7007a3900f4620265980549700583d0070720160d401c18809e787ccce0b0cd60064b6003b4c00709001611001da63e314c00b07800e0c0066b7809d670098de01319c02631804c5b0098b401315dd222b009b6700d6ccfa0d6df39ad3e53575846ac012d3c025a7009a6b0154c602a96c02525804a4301547601e8e405519807a310132ccaf4558024a700493e01525c4201bc01c358098670070c600e16c5e02b80484f00709601211c01c21be403f00b07a00e0ec01c1cbe203700b06a00e0cc01c1880a82f00704603317c04e2b804b5f0096b6012d5c025a9804b4b009694012d1dd19a3005a5f00b4b601695c01d29805a4b00b48e0128fc01d1d804a3700946602656c054a980a94b0092760124cc02c9580592365c0be02615d5e02380483f00906e0160bc02c1380a81f019ade02759c02637beb46e0098da01319c02632804c630098c401316c0262d004c577448ac012d9df51b3004b650096b6012d68025abbe935600969e012d38025a6809a6b0154c602a96c02525804a4300947602a8e402519804a3165a2de02659d5d8ab80494f00928e0124fc0249e8049377c226a02a4bc8383780386b0130ce00e18c01c2d8bb05700909e00e12c0242380384300907e0120f401c1d80483a00707200e0e00241b80483600b06af800d001c1980383101505e00e08c01c0d826017 17 131071 7 127 11 2047 23 8388607
def cc_32_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8691081610041c183810311fe23f036954c829862b0c0600694b128020d141807244e401c8038826920d201a40310e5630ac014c313d811582200011 0x42147c0098e001add2101aa00494c00927800e0e20f81a004e7c00d6d906cd8004cbe1af13c8386d80131e20da3a006b7c83426800f9f2098b200387800b0e800f9f002c360038608446de01adb60f1b5804b6983a6ce01ad960c9b1804b617f26be026d6c04dabbd83530174d601e9a405d31807a610134b602e94c05d1d80ba330132cc026558d709f00b92e8300de0161b401c3580386982e0ce01619401c318038612160be00e16c04c2b80385314207e00e0ec4401b80383301705e00e08c0263c00dc7400b6f800ede001dba003b7000907800e0e002c1a003830007cf104c5d001c340058640070c000f9e2098b6003860007cfc00f9f401f3e003d690138fc0271780b5be809b790136eb054dc402db6804b6901b6ca012d8404d3c80ba710174d20169860a0be80997500b2db04859401c3d0038790070f00161d801c3a8058740070e400e1c401c380058660070ca00e16802c2b00385200b07c00e0e802c1b00383200b05c00e08801c0d005816009adc00f5aa05ab3005d620098b30309a806d33009a560134aa02692804d2300b9590172a202e4a405c9080d85d8200aa012daa039b3004b5a0136ac0169b801d354082660094c40229780251f004a3d0152720124c40549480492100905b03809401db0003e7c8186f8012dc20593e004a780134e800e9c205122004e7c007cf00279d204338003d6c01b4d901c98001eb500da5d0094b20369540252880b9590172a301019804c2b00984635805c02e07801f3c003d6c8080d800f5bc01eb7003d6d007ad800f16c04db7009b4e0134df03c9b404d35809a690134ce02699404d31c0d26100b4bf02496e0312b805a5301349e02692c04d23809a430132d60265a404cb180b9610172b601654c04ca580994301725602e48c04c37c0506d0130ce02619402c2fc0305701309e02611cd581799602701703e00f16c02d2f805a5b00b4ae01694dfc127809a4b01348ef5c90c02cad80595301329602e50c05c9580b92300b0be01615d9e82780984735405e65409c05c0f804c6a0138cc022db8025a7004b4d0154920129040551c804a3100927b0004d401c2680384500707a00e0e401c1a803831 15 32767 6 63 11 2047 23 8388607
def cc_32_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3df7caea94483475eae711813a3f14588649cb060baa150826100d00180010801040008000 0x26b5804d6a00d6de01adb8025b5804b630116c401ad7c035af006b5d0194d602298c0352d806a5900d4a601e9440351d804a330112de03259c034af81195d00d2ae01a5540249f80693702325e0221bc01c3580c8670070c601a17c02c2e80385b0070b201a15c02c2a8038530070a20120fc01c1d8068370070660420bc01c1180381b02102e0231bc0563580bc670118c601ed8803da1007a4f00949c01e92c03525007a4700d48c01e90c02521007a3d0112de02e59c054a799f14700f27a01e4bc03c9680792701f24a0221bc01c3580b8670070c602a13c01c2581484700708601e0f403c1780582d00705600e0a403c1380582500704600e08401c0d8148170116de032dac065b3808b630196be01ad74065ad804b590196ae01ad54065a9804b510194d602298c0652d807a590194a601e9440ad1d815a330112dc0225780443780386b0190ce00e18c0642f80585d0070b600e1640642b8058550070a600e1445181f80383b11c06e00e0cc0ac1780382385c8cd0b9158045b780cb6b0196ce022d8c045afbaf35d0196b6012d64065abc323550116a6012d4406535808a630194b70c496404529b632516da4920568ec0ad1980896f0192ce02257d7d0ae80c9578602aa6d04fccf09b81592f0110de00e1ac064338038630110be01617401c2d8038590190ae01615401c2980385114407e00e0ec4681b80383302b05e00e08c01c0d82a0170136de026dac04db3809b630116be022d6c045ab808b5301169e022d2c045a3808b430134d60269a404d3180ba610114b602294c04525808a4301747602e8cc04cb78099670112be02255c044a780894736627e6744dc05c9780986f0130dc00e1ac04c338038630130c402217c01c2d8088570070a602213c01c2580884700708604e0fc01c1d81383700706602e0bc01c1180381b02702e0139f2118be41007c0210e00139f80273e804e7c009ad20271f804e2f009b7a0096f2026de004dbb006b7500d6e8012dc404db3009b650136b4026d5804d3c80ba710174d202e98405d1c80ba3184c2fa0265d406cb6c2d1650130fc05a1f60783e0038790130ea0261c801c3881087000b0da00e1a402c32803861009ad60135a4035b3806b6600d6ca012d6c04dad006b5700d6ac012d4c03535807a6900d4c601a98404d2d80ba5300d47601a8e40251980ba3100d2de01a5b4034b38119650232be02655c0249f80693701725e01a1bc02c3680386b0070d201a19c02c328038630070c204217c01c2d8098570070a60120fc01c1d80683700706602e0bc01c1180381b02102e01adf20d0be40e07c8000e00275f804eb7004c7d0098f40131e40263c009c760098ea0271d002635009c660136fc012df4035be008b6e00969c012d3404d3c80aa710154920129040551c804a3184a2fa0265d40249ec2a1350130fd0541f60683e0038790130ea0261c801c38bff07000907a00e0e402c1a80383100f6d40269a802527006a4a00d48c012908cc8a300792e00b05a00e0a402c12803821017adc02f1bc04e35809c670158c601eda803da1007a4f00949c01e92c03525007a4700d48c01e90c02521007a3d0172de02659c054a799814700f25e01e4b403c93c281250170de00e1ac04c3380386301509e00e12c0a42380384300f05e0160b401c1580382900f04e01609401c1180382100703605205c0273e004b7800d6e908c5900263c00dc7400d6f90684d004e3f009c5e84c6fa026de404dbac2537101b6da012da406db2804b610134f202e9c405d3480ba610132ec0265d004cb300995636227c02e4b804c3f41407d80a0f800e1e404c3a8098720070e2ff81c002c3680386900b0ca00e1840273e42137800d6e908c5920e1b200493c 15 32767 6 63 11 2047 23 8388607
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_33 (Nat.sub p 1056)) (cc_32_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_32_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_32_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_32_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_32_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_32_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_32_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_32_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_32_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_32_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_32_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_32_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_32_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_32_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_32_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x2183558609661815500317dfec5e85a595feb6f7fadb6151357fad8e141257fa98612b7d84adc5fe96f8465920bb6f83f1f20fb5483e0d20bb6b82ed9e0e36c8351d20d13482ed8e0b86f82e19dfe96d824dc60917d8265b2091657fa1be080558069b6070258069860537c8149f20524480696e03e7080e98201a578061b60206c80615dfe86e7fa1b2001357fcd85ff16d7fa18800c577f6515fc57c7f05f5fc07c7db19df6c557da969f6a597da961f6a567df5f1f797c7de1f1f74677da55400b5f7c11b9f03667c0d59f135b7c4d69f36707c4d5df103f7c6531f10377c04d5f0034002d6ded46d7b4d79ee1257b4985ed16d002d5deb97d7ae1f1ddd677aa151e995f7a655de936c777199ddb6e79257de495d7991b1e606c79255de485f79215dddb5678c5f1e307c77959dde35b778d69dfe7877e981df96c77e1b1de3577780fdde0377764d400b537725b5d946676c961db155764db9da16d764d99d9135002d2dd825872d5b9cb56b75a515cb56a754981d516c72d599cb56374e515cb562746d79d19357460d1cb36a72cd99d056a72c979cb25373b589cb252736495cb25173049dcc02772c941cb15d002d1dc9a6e7265b5c5c57716959c5a4671c981c716c71915dc625a71649400a5b70c9b9c415570c9b1c316d6df15dc23456de959c115d6de91db7a466de8f5beb5a6fa959b79276f49b1bd2606e115db836a6e096db825a6e095db824b6e6571b82476e00bdb80276de49400a536bd5b9b61656bd1bdaf36a6bc9b9b41256bc9a9b316d6bc999b21256bc989af2466c29a1afc6f6beda9af12500292dabc6e6af159aba6a6ae989ac23c6ae96800a3b6811b9a0456680da9a92586809b9a816d680999a0256689159a236a6889bda226368896da225a68895da202f68a4f1a2027680495a0b46682969a00240028cd9ed7c67a1f18746761d15d9836f6711f19c034660dad9836766adb199c746664d1983636601bd9806761d1559703461cdad9657c61cd9d935656531919335664f1559303461cd6d9147d6471b19145561cd5d8735563d1998f36661cd2d8b56a62d5a18d03462cda98b25062e9698b15c61cd1d8725961c92d8723b61e9d187a6461e0918723300257d7fc6d5fedbd7fb6d5fed8d8457c5fed7d7fb535fed2d825705fed1d7fa615fe579803715fe1bc009575f91997e46436d5bcdb56e5f35d17a67d5ed5997b4665e99f17a46e36d5acdb56a5d91f17637c5d8dc1762705d85f17607c36d59d74b6c5d2980db5665c95f17247c5c8dc17217c5ab9d56fc6d5c29796fc6c5bed816ae745bb1916ac7e5b75d16ac7d5aa9296aa485aedb16b6745aa918db5635a6920db5625995a566568599595665645989a16616436cdbd5e6715799c15e36e578db16346c578d9961d615871795e3645831855e35457d5855f2495784d15e03436cdad5bd7d56f5f15bd7156f5c0db3675399e54e6785399c54e36e538db15757055d1b15716c538d9952d6954b17952a5254a5795415054a1795325054a1494e3645431a550c615425794e35453b5a54ed6153a9254e13436cd8d4567e5159e94ba7052e1f14567652a921456725235e148d685231914547e5179e145e70516d9145b545164d14537236cd7d4436236cd753ce7e4f39e9412705045f14107c4f39d9402584f39c93cc6e4f31b13e56c4f55d13d35c4f2df8db35b4ad9e12b6724e89813a06c4e5195391464ad9c12b57e4dd9c13746c4ad5e9335704cd581355604cc9c133c684cf1413307c4ad5d931c6c4c69212b5724ad1b12b2604bd1b92f4624ac5b12bc6e4af1a92d1604af1992c1384af1892b06c36cd5d2a3644699f91a67a49adf126a7049a5f12726449a1f11a6764969611a672491591241644691f921e704871b121b6c4865b11a46647d5891f56047e1391f35c4691911e578468df91ad6e46b5a91c16046b5991b14846b5891a03436cd4d11c6f4471ad1727045c5f11707c44719d1624844718d1346144cd391435144c4d113034446da912034446d08db34543b1b50ec5543a9b90f46c43a998db26b43695106c6d41b15506a6e42ed5506a6c42b1b106a664251790934541a9910735d41cd150714941a490db2634051b50567040519501455406d7502d6040a54101b55406d150102436c96cfec6d3ff9c0fec653fb154db25336c944db23b3d9150fc3543d89b8f626c3eb1b0f62663e7178f62643d8950f7b443de524f61243dad10f602436c8ccf4b6d3d24d8ebc513ae93cf2d603ca9b0eba4b3c15c0f05603c0d70f005c3ae91cee5603b89f0ee0243ae90cec3513b2090ec2323ae8d4db1663ab590e467e3919e8e8b703a29c0e467639e920e46723995e0e64643915f8e4369390d84e417636c17cdbe7236f5f8dbd7a37f580e156037edc0e056037e9c0dbd763791b0de24836f5c8dbb5936ed44dc56036e5d8db05700251cd0d6f3515b8d437e3505f8d826c35ed98d417c3589f0d607c3501f8d407c3525f0d407234359cd0c56349154d2258342db8d0b66342d580093f33e9a49056f32b5b8cac7232b1c0cca5c332490caa7132edc0ca87e32a1f0905673269609046e31e8e4c783631e0d09046b2411a890466316110c4b5d3128e49046330e178c33562411889045a3035a0c0d6030294090456240d68903562f35a8bcd662f3198bca662f29789026b2c15a8bb26c2c1598b04662e6d50b02662c0978b025d2db158b6b5a2dad58b025c2c0954b525c2c08f4b01262c3168b0c562ca540b0b562c29a8b095a2c24e4b012424098caa67e2a8de8aa27e2b6970aa27a2b11c0ac17c2a89d8aaa5c2aa490aa27224096ca5572294de8a527e2949e8a6c6029a5f0a5276296970a527224090c9024128f19090d6f2435aca147c2845c0a107c24359c9fb4827e52090d632775b89e14827758890a52264d7c9935b26c5809b06c264d5c99a382664e099353242910983542425ac9435425a9509416c25691094164252d109414c24258c9235424a9109201424256c9135424254c901560024dc86c6f21b15c86b6a21a9b886a6a21a99886a6221a96886a5621a92886a4621a5b88735f2219c08846c21cd5c8734521a5580092f2165f46a4671a9154841351a8dac8357c1a8d9c6a3551a8d2c80d682029406a3471a89646a23b1fa5b47d2641f69a07d1251a88cc6a1671cd1bc7346d1ea9c0734671e65f0734571e24d07336b1ccd8c771341ccd6c7334b1cc9ac732631ce9f073a741ce490732331a85546e5691b95a07147c1b95946fc6e1be9886e5641badb86e1641a851c6cd651b25906a13f1ad1a06b2691a84dc6a12f00217c61c6d186db461b4b186d1c61a611991546634b1865b4654641915f46457118651c6357d1864fc622711864dc0085718251452d6a17c9205f14514b5885e13514adac5cb541724d452b6314ad745b46d14a9ac5a2541651b45912514a98c52a5115e49452a3314a5bc529671509ac54a541524905426314a5745293f14a4bc0084714659448d6f1425f448d671231584f258122db848b66122d584d5651225bc4c57d12259c49e7a12a9c049e761265d8489571224d40083f11f180471650715bc444721164d4444701131e04417d07159c431350711a84215d102d584135a1024d41c4620711681c35a070d581c26b0f64d43c25c0f29403c12507098c1c2410eb1c0375650e6d58374680e2da03745a0df1a03735a0705bc3157d0c51c8353560c51c033d7c0cedc03145a0c4dc83135a0c69703127107059c304580a39e82ec700ba9c028e760af9e02bb6c0aed902bb540ae4d028c720a31a828c620a3180293500a25d81c15709e5902056f098dc02617c08159c2045a080d682026b08c9302312408098c20b62082d2820a4a082584201660705341cb7a07a9701ca7a0749a81d16a0725701c12f0020dc16457058da81626e058998162560589181615705ede81614705ad68161250020bc0156f0529c80156704f1980146b0471981235a0465100146300516c0136b004d8c0e47a03a5f00e376004d0c0126a0305580c13c0049880125a0049280123202719001d6f0075ac0747c01cdc00727000759c0624800758c05354006dac0336c00cd9003354006d8c01b5b006d4c0115600205c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 fullMask g_32 ep_32 1075 bds_32 (dagTraceF fullMask rootStock 10 f_32) (cur_32 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_33 : treeBlockF 1056 1075 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nj_32_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_18 (fun _ h1 h2 => treeBlockF_at nb_32_19 h1 h2)
theorem nj_32_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_19 (fun _ h1 h2 => treeBlockF_at nb_32_20 h1 h2)
theorem nj_32_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_20 (fun _ h1 h2 => treeBlockF_at nb_32_21 h1 h2)
theorem nj_32_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_21 (fun _ h1 h2 => treeBlockF_at nb_32_22 h1 h2)
theorem nj_32_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_22 (fun _ h1 h2 => treeBlockF_at nb_32_23 h1 h2)
theorem nj_32_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_23 (fun _ h1 h2 => treeBlockF_at nb_32_24 h1 h2)
theorem nj_32_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_24 (fun _ h1 h2 => treeBlockF_at nb_32_25 h1 h2)
theorem nj_32_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_25 (fun _ h1 h2 => treeBlockF_at nb_32_26 h1 h2)
theorem nj_32_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_26 (fun _ h1 h2 => treeBlockF_at nb_32_27 h1 h2)
theorem nj_32_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_27 (fun _ h1 h2 => treeBlockF_at nb_32_28 h1 h2)
theorem nj_32_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_28 (fun _ h1 h2 => treeBlockF_at nb_32_29 h1 h2)
theorem nj_32_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_29 (fun _ h1 h2 => treeBlockF_at nb_32_30 h1 h2)
theorem nj_32_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_30 (fun _ h1 h2 => treeBlockF_at nb_32_31 h1 h2)
theorem nj_32_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_31 (fun _ h1 h2 => treeBlockF_at nb_32_32 h1 h2)
theorem nj_32_33 : ∀ i, 0 ≤ i → i < 1075 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_32 (fun _ h1 h2 => treeBlockF_at nb_32_33 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 1075 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 1075 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := nj_32_33
theorem lb_32 : LowerBin fullMask rootStock g_32 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def wg : List Gate := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [14, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3939019392)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3939019392) = g_32 by decide]
  exact lb_32

end PEqualNP.Outside.L_meta_88281

theorem PEqualNP.Outside.L_meta_88281 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88281.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3939019392) 12 PEqualNP.Outside.L_meta_88281.root_lb PEqualNP.Outside.L_meta_88281.wg 17 rfl PEqualNP.Outside.L_meta_88281.wfits PEqualNP.Outside.L_meta_88281.weval
