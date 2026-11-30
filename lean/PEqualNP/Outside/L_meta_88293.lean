import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88293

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

def m_0 : Nat := 0x808080808080808
def s_0 : List Nat := [0x8000800080008, 0x80800000808, 0x8080808]
def g_0 : Nat := 0x800080808
def ep_0 : Nat := 0x8080000000008000008000000000800080000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x808080808080808 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x808080808080808 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xc0c00000c0c0000
def s_2 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_2 : Nat := 0x40000040c0000
def ep_2 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_2 : ep_2 = edgePack 0xc0c00000c0c0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x22222222
def s_3 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_3 : Nat := 0x20222
def ep_3 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x22222222 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_5 : Nat := 0xaa00aa00000000
def s_5 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_5 : Nat := 0x2002a00000000
def ep_5 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaa00aa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf0f000000000000
def s_6 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_6 : Nat := 0x107000000000000
def ep_6 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_6 : ep_6 = edgePack 0xf0f000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xff000000000000
def s_7 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_7 : Nat := 0x17000000000000
def ep_7 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_7 : ep_7 = edgePack 0xff000000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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
def g_8 : Nat := 0x2002200020222
def ep_8 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x2222222222222222 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_8 : ∀ b ∈ bds_8, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x8888888888888888
def s_9 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_9 : Nat := 0x800080808
def ep_9 : Nat := 0x8080000000008000008000000000800080000000000080008080800000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x8888888888888888 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xa0a0a0a0a0a0a0a
def s_10 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_10 : Nat := 0x2000a000a0a0a
def ep_10 : Nat := 0x80a000000000800000a000002000a000a0000000000000000000000020000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0xa0a0a0a0a0a0a0a g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xc0c0c0c0c0c0c0c
def s_11 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_11 : Nat := 0x4040c040c0c0c
def ep_11 : Nat := 0x408080000000408000008000004000800080000000000000000000000000000000000000004040004000000
theorem epk_11 : ep_11 = edgePack 0xc0c0c0c0c0c0c0c g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 43 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 43 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaa00aa00aa00aa
def s_12 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_12 : Nat := 0x2002a000a002a
def ep_12 : Nat := 0x800000000002800000020000000000000000000020008000a000800020020000000200000000000000000
theorem epk_12 : ep_12 = edgePack 0xaa00aa00aa00aa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_12 : ∀ b ∈ bds_12, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc00
def s_13 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_13 : Nat := 0x40004000c00
def ep_13 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f00
def s_14 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_14 : Nat := 0x100050005000f00
def ep_14 : Nat := 0x4000a000000040000000a000000000000000000000000000000000001000000000000000100050005000000
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc0000cccc0000
def s_15 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_15 : Nat := 0x40000040c0000
def ep_15 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0000
def s_16 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_16 : Nat := 0x1070000050f0000
def ep_16 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff0000
def s_17 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_17 : Nat := 0x170000001f0000
def ep_17 : Nat := 0x800000000000000000000000000000000000000060000000e000000120000001000000014000000100000
theorem epk_17 : ep_17 = edgePack 0xff000000ff0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaa
def s_18 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_18 : Nat := 0xa0a2a
def ep_18 : Nat := 0xa2000000000000a002000000000000a0a0800000000000000200000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaa g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaaaaaaaa00000000
def s_19 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_19 : Nat := 0x2002a00000000
def ep_19 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaaaaaa00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x33333333
def s_20 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_20 : Nat := 0x11131333
def ep_20 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_20 : ep_20 = edgePack 0x33333333 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc00000000
def s_21 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_21 : Nat := 0x4040c00000000
def ep_21 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_21 : ep_21 = edgePack 0xcccccccc00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x107050f00000000
def ep_22 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00000000
def s_23 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_23 : Nat := 0x17003f00000000
def ep_23 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_23 : ep_23 = edgePack 0xff00ff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff000000000000
def s_24 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_24 : Nat := 0x1117000000000000
def ep_24 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_24 : ep_24 = edgePack 0xffff000000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0x2002a000a0a2a
def ep_25 : Nat := 0x80a000000002800000a200002002a000a002000020008000a0a0800020020000000200000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_9, s_9, 5, g_9), (m_8, s_8, 5, g_8), (m_19, s_19, 5, g_19), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5), (m_3, s_3, 4, g_3)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_9
  · exact lb_8
  · exact lb_19
  · exact lb_18
  · exact lb_0
  · exact lb_5
  · exact lb_3
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x937c98244506e8304089fc4fe07f03f05b24d616b03581ac0b705912c81640b01561298d4c0a413da9e80f407622b80c4c06e001 0x1ad403a5a0e9598141384c5212d804a5f1252448448411e100582d120a45825120844828160903b5a0ed59634d749646a51708e5223158505112e34488583d120e45835120c4393c684d06c50309003a5864d646b5160d05624d408f8b2321a574395a0e55971550e551614d544f891321607448191605448110ed503a5a0e959324e48908823d445390142204c4504e1e108582d120a4582512084481912044c2401e100c340160f048300e550481816050481c38d08d24e2c908823d0e5683956285389142204f4304e1e108482912084581d1e068481912060701616054581412044583c100d03a4b0e91c4a3d0e52c89491a504592b1648c384b0e11c582f160ac58271608c501f0c04c3a4b1e9246a411e8c4394b0e51c792f1e48c484d0e12c384712114483d120bc48231207c481b1205c48130ed2c3a4b889261241788cc394b0e51db13f504ccf12f1848c384b0e11c583f080f84833040c8582f1208c581f1206c58171204c001f 13 8191 5 31 11 2047 18 262143
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xea1acc003 0x1e4f1e43e94fc9431d2f1d2b1d271d232c4f444e24433c421c2f1c2b1c271c232c1f241b2c1724133742354f35432c4f344e244334422c1f241b2c1724131e582c2c2420 9 511 5 31 10 1023 16 65535
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x1924320fd29fa4a18cf92cf2390a7fa4d2bacd741aaab5536a9f0533849d090a0a741420a5e7d08f2733403c847538ea11d3d382c148c60f9034182610f8219001f 5 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 35 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 35 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x3333333333333333
def s_26 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_26 : Nat := 0x1113113311131333
def ep_26 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_26 : ep_26 = edgePack 0x3333333333333333 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_20, s_20, 5, g_20), (m_3, s_3, 4, g_3)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_20
  · exact lb_3
theorem sub_26 : ∀ b ∈ bds_26, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xcccccccccccccccc
def s_27 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_27 : Nat := 0x4040c040c0c0c
def ep_27 : Nat := 0x4080800000004080000080000040008000800000004040c040c0c0c00000000000000000004040004000000
theorem epk_27 : ep_27 = edgePack 0xcccccccccccccccc g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_9
  · exact lb_13
theorem sub_27 : ∀ b ∈ bds_27, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 7 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f
def s_28 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_28 : Nat := 0x107050f050f0f0f
def ep_28 : Nat := 0x4080a000000040800000a000006000a000a0000000000000000000001020000000000000104050005000000
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_10
  · exact lb_14
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 7 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff
def s_29 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_29 : Nat := 0x17003f001f003f
def ep_29 : Nat := 0x80000000000280000002000000000000000000006000c000e000c00120030001000300014000000100000
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_17, s_17, 5, g_17), (m_23, s_23, 5, g_23)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_17
  · exact lb_23
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff00
def s_30 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_30 : Nat := 0x1100150015001f00
def ep_30 : Nat := 0x4000a000000040000000a0000000000000000000000040004000e0011001000100010001100150015001000
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff00 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_14
  · exact lb_1
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c511c6b8da50682e321416040b818540a2411106b87a5038ae1a540a240582c241206080546010100c9004492069cf94f74a5b051d4286984f44259811c8086381f180d8805c1026001f 10 1023 4 15 10 1023 17 131071
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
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

def m_31 : Nat := 0xffff0000ffff0000
def s_31 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_31 : Nat := 0x11170000151f0000
def ep_31 : Nat := 0x4080000000000000000000000060000000a000000060000040e000011120000101000001114000015100000
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff0000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_24, s_24, 5, g_24)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_24
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x3cff2fc7f0c1f 4 15 3 7 7 127 10 1023
def f_31 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 1 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 1 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff
def s_32 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_32 : Nat := 0x151f1f3f
def ep_32 : Nat := 0xa2000000000000a002000000000040e0e0c00000000101010300000000015101000
theorem epk_32 : ep_32 = edgePack 0xffffffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_3, s_3, 4, g_3)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_3
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8862088220845f27c1f07c1f06d1b0685a0681a0645725c1705c1704d1304c12144510404e207401 0x3e931b088e03c6818305517298b018540a26930f288813c389818150b098502c24120804030881814109204152047af12f7495b249d4246902f44159a09c8046381f180d8a05c1026001f 10 1023 4 15 10 1023 17 131071
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x63dfc9814bc295e83cd889a0c0293d554aa995062a0a05239c9810bc215b93c7a88e4c0213a454489890b12120423083e106c20b892418282150209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 33 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 33 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 33 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := nj_32_1
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x1117153f00000000
def ep_33 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_22
  · exact lb_23
  · exact lb_24
  · exact lb_5
  · exact lb_4
  · exact lb_6
  · exact lb_7
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c04b14a04a04a044344028e033001 0x6a596a51395d595939555951d05d4859305548516b4a6a4a6a46392d592939255921782d4829782548215a5a3a563a45595a59563945693e6932881d4819881548116b4a5a5a3a563a3d595a5956694a6946393d483138294821781d4819781548114c5e835d33557a597a51395d59593955595139454849483a2036782e4822381a38165250395c4150645a34564b4e6a496a41394d894939458941485a20564839881e4812c347b24b6a3b594b3947a13b3937392f9123484b7047483b1037782f4823881f381b38174813001f 12 4095 5 31 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 14 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 14 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 14 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x1117153f151f1f3f
def ep_34 : Nat := 0x4080a000000042800000a200006002a000a00200006040c040e0e0c11121030101010301114150015101000
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 8, g_25), (m_28, s_28, 8, g_28), (m_27, s_27, 8, g_27), (m_33, s_33, 8, g_33), (m_31, s_31, 7, g_31), (m_30, s_30, 7, g_30), (m_32, s_32, 7, g_32), (m_11, s_11, 7, g_11), (m_29, s_29, 6, g_29), (m_17, s_17, 5, g_17), (m_26, s_26, 6, g_26), (m_20, s_20, 5, g_20), (m_12, s_12, 5, g_12), (m_5, s_5, 4, g_5), (m_23, s_23, 5, g_23), (m_8, s_8, 5, g_8), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_18, s_18, 5, g_18), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19), (m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21), (m_13, s_13, 5, g_13), (m_3, s_3, 4, g_3)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_28
  · exact lb_27
  · exact lb_33
  · exact lb_31
  · exact lb_30
  · exact lb_32
  · exact lb_11
  · exact lb_29
  · exact lb_17
  · exact lb_26
  · exact lb_20
  · exact lb_12
  · exact lb_5
  · exact lb_23
  · exact lb_8
  · exact lb_16
  · exact lb_10
  · exact lb_6
  · exact lb_7
  · exact lb_18
  · exact lb_22
  · exact lb_24
  · exact lb_14
  · exact lb_19
  · exact lb_9
  · exact lb_15
  · exact lb_21
  · exact lb_13
  · exact lb_3
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x84445f53879e6dc0ce67b11872f59efd620b58801539d4cb0919333f2e4f60d3928cc63d2813085b51a8dc678519a0863861801c600017e045f8016a2850150d4d812460028c0001 0x4d6e07cd8807b4a03698810a5501e92807a460128f4099550224b40892500e1280684600e0f40683c01a0b80382d01f59c07c5a042dac2136a042d9c10b6601ed6c07b5a01ed5c07b56012d342026b02699c07a5b01e95c09a3f0228f410a3b0168e409a370228d410a330168c40496b0125a8049670785980495b01255c0494100e4cc039310124bc0492b01249c0492300e1ac0386700e16c0385a00e15c0685600e1340684c00e0fc0683e00e0f40382f00e0ac0382700e08c0381b00e0680381701205803813032da808b66022d340ca6a03299807a5a01e95808a4d0128e80496a032598049390124c40492d0124a4049250124840385a01a1580384100e1000382d00e0a40382500e0840381a0120580bd670331ac07c5b022dac0cb6a022d9c08b66022d6c0ab5a022d5c08b56022d3c08b4e022d0c1c3420169ac0ca6a02299c08a6601696c08a5702293c05a430128fc04a3e0128f40496b0125a8049670325980495b01255c0494f01250c0493f0124f40393b00e4e40393700e4d40393300e4c40492f0124ac0492900e49c049230124840386b00e19c0385b00e1680385701a1580384f01a1380384300e1080383f00e0f40383b00e0e40383700e0d40383300e0c40382f00e0b40382b00e09c0382500e08c0381f00e06c0381a00e05c0481600e04c0bd670f11ac07c5b0ecdac09b6702ed6c09b57026d3c333430129ac04a6a01299c2826601296c04a5701293c04a430128fc04a3b0128dc04a330125ac0496a01259c2316601256c0495a01255c2215601253c1d14e01250c049420124fc0593e0124ec0493a0124dc1b1360124cc0493200e4bc0392e00e4b40386b00e19c0385b00e1680385701a1580384f01a1380384300e1080383f00e0ec0383700e0cc0382b00e0a80382900e09c0482600e08c0382100e05c0481600e05407d6a01f1a807c66026d3405b49026d1405b4101e9a806a6601a93806a4d01a93011a4a01a92411a4801a91806a4501a91012a4201a90412a400168f80ca3a01a8d805a3204a5340494904a5140494100e4b80392d01a1380384d01a1300384900e1140384200e1040384000e0e8068360120b80382d0120780381900e048038110171d405c6a02f1980dc5e01714805b75016da80bb66036d7805b5203e9a806a6601a97813a5201693805a4d01693005a4a01691806a4501a91005a420168f805a3d0168f005a3a01a8e40ca380168d806a3501a8d005a320168c405a300165340d9450164f4049390364d40493100e4b80392d01a1780385200e1340384a0161180384501a1100383d00e0e80383900e0e00583600e0d40683400e0c40482e00e0b40481e00e0640381200e04406a7c04a9e006a7404a9c006a640125e0061740145900387801a1d006864016da813b660589a8062660128e41296a01a5980795a01a558069410164f8069390164c8059310164b80392900e4880392100e4800386a01a1980383a0160d80682e00e0a40382200e0840481e00e07405c7a04f1d805c5d016de817376016da807b66016d7412a7a01a9d807a6a01a99806a5104e94005a4e01692806a4904a92005a4601690805a4101690005a3e0168f405a3c0168e806a3904a8e005a3601a8d406a340168c805a310168c01297a0105d8049490125040593d0164e8049390124e00593604a4d4151340124c40392e00e4b40387a01a1d80384a0161180383d00e0e80383900e0e00583600e0d40683400e0c40482e00e0b40481e00e0640381200e04407c5b02ed6c0bb57036d3c12b4304a99404a5b02e95c12a4f01290c12a3f0128ec0da370128cc0696502e56c0a95a02e55c0a95604a53c1294e04a50c1294204a4fc0593e0364ec0893a0364dc0893604a4cc0593200e4ac0392a00e1940385b00e15c0384f01a1380384300e1080383f00e0ec0383a00e0dc0683600e0cc0382f00e0ac0382300e07c0381d01f1ac0fb6b03ed9c07b4f01ed0c04a6b03e9a80fa6703e9980aa5501e93c04a4304a8fc04a3b04a8dc04a3302a5ac0a96a02a59c0f96601a5540794f01e5380794301e5080a93f0164f80a93b0224e80a9370224d80a9330164c80392b00e4a80386b00e1a80386701a1980385500e13c0684e00e10c0384200e0fc0383b00e0e80383701a0d80383300e0bc0482e00e0ac0382300e0880381f00e07412d6e01f1b407c650229b405a6902299405a6104e9540d96d01a1b80386d00e0a80682602b16c0ac5703e96c0fa5702a93c0aa4b02a91c0aa4301256c0f95a03e55c0f95602a53c0a94e04a4bc0492b04a49c0492300e16c0385a00e15c0685600e13c0684e00e0bc0382b00e0a80382701a0980382300e07c0481e00e06c0381300e04807d6704edac13b6701ed6c07b5704ed0404a6b04a9a812a6700c99804a5b01e95c12a4d04a8fc04a3b04a8dc04a3304a5ac1296a04a59c1116601e5740795b01e5680795701e558129550405500694d04a4fc0593e04a4ec0893a04a4dc0893604a4cc0593200e4ac0392a00e1ac0386a00e19c0686600e16c0385700e1340684c00e0fc0383b00e0e80383701a0d80383300e0bc0482e00e0ac0382300e0880381f0120780381d02f59c0cc6b01f16c05b6b022d9c05b5b022d5c08b4f022d3805b4304ad0804a6b0269a809a6703299804a5b02695c09a4f01290c05a3f0268f403a3b0228dc08a350128cc0896b0225a8089670325980895b0225680895702a5580894f04a538089430225080693701a4d8069350124bc0492e00e4ac0392a00e49c0392600e48c0392200e1ac0386a00e19c0686600e16c0385700e13c0684e00e10c0384200e0fc0383d00e0ec0383700e0d40383300e0bc0382b00e09c0382300e07c0381d00e06c0381900e05c0381500e04c0381101f16c0bb5b026d5c09b4f04ad0c06a5b03e96806a5701a95806a4f01a93806a4304a90806a3f01a8ec09a3a01a8dc06a3601a8cc0496501256c0495701253c049430124fc0493b0124dc049330124bc0692e0124b40385b00e15c0384f01a1380384300e1080383f00e0ec0383a00e0dc0683600e0cc0382f0120b80382d00e07c0481e00e06c0381900e04c0381200e04404e7e02f5f40bd7504b1e412c71026df405b79026dd405b71026d9403a7a00e9e403a7801a9a412a6803e96806a5601a93812a420168f809a3a01a8d805a320125a4049680125680b95604a5380494204e4f80493a0364d80493200e4b80392d01a1f80387d01a1f00387900e1c80387100e1c00684e00e1080383a01a0d80482e00e0b40481e00e0740481c00e0640381200e04403810042d900393801a4d00383801a0d00683c00e0c009a6400e4a00692400e1c00382801a0900db7404ed9004a640364a00387000e0a00682400e58013b6401c9f006274014990139400324e01292801a4900382801a09004d6e04e95413a310465b80396201e5340794a01e5181294503e5100693d0224a80892601a1b80386200e0f40683c00e0a8068260120780381d0135b80bc6f02f19c0b36b028d8c07b4b0369bc0926b03699c0826304e9540ba4b02e91c0da3f0108cc0396b00e5a40695901a52c0f94a01a51c0694601a4fc0693e01a4cc0313201a4bc0692b0324a80692701a4980692300e1bc0686e00e1ac0386900e18c0386200e1840384b00e11c0383f01a0f80383300e0c80382f00e0ac0382a00e09c0682600e08c0381f0120780381d02f59c1946b01f16c1836b04ed9c0bb5b02ed5c13b4f050d0c06a6b04c9a806a6701a99806a5b04896806a5701a95806a4f01a93806a4303c90806a3f0168f806a3b0388e806a3701a8d806a330168c80496b0345a80c1670085980495b02e55c1294f01250c1393f0124ec139370124cc0392f00e4b80392d00e1ac0386a00e19c0686600e16c0385700e13c0684e00e10c0384200e0fc0383b00e0e80383701a0d80383300e0bc0482e00e0b40381f0120780381b00e0640381300e04803811e0115f6035b01ed2f5b25bd0c95f3b24bcd091f2d23fc348cf0115b95455e4d14b8f051de113f72c4cdb012f6444ad3d12745048c0385b40415c0384b39c11cdc03f26c0f8038332240c87b02f00e0ac3e02700e08c1a01f00e06c0101700e04c0003f 18 262143 7 127 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7c8d603c0aba3baa3019e0a9e009e009493948089176e366e006d026c026a836609660065816580650162064834478147014681428827b60e33039500070000 0x2f59fb23587c5b0d6d7d4da835b386b660d6b7ccd6835ab86b560d69e1ad3835a1e73420b4d7909a84533e22660b4b62295c452785a430747e0e8f81d1e8996ba82ce2656c5cabcd14f132861a4fdf89e8693b092721a4dc349a8693309262164bc4495889270b2460e1ac1c35038670d0cc0e16c1c2d038570d0ac0e13c342703843070840e0fc2c1f0383d0705e160b81c1583829070460e0881c108381f070360e0681c0b868160702642dd0a5ae04b4c0fad41f1a83e3309b4d0b69226d142da084a4d094921291425208496a0f2ccf453824a6a114c092941252424a4119460928a4651024a10494109280164f8249d0c936092640e4b81c968386a0d0cc0e1341c2483845070820e0a81c148482607042120581c0a85c750b8d4271984e2f05c520b6ea16da85db30db5e0b6a412934252284a3d09472128d425188496a1f2cc8057824a90594e0929a1653024a5059460928a3251024a10593e0927a164f0249d0493909270164d8249a8c93409264124c424980392e0725a0e1a834330685e070a40e1341c228383d070720e0d41c188382a07052120981c10848160702a0e5a0253c2c274564c8e85f024bc27174092e098590343e038700b6d426d99c1352c26609472125a928b30495a0f2ac164f824993712e0925a0e168342b0382907042120581c0a85b6a136ccd49a9393307a5a0f4ac128e824b52a16609272124c42496839290724a0e4841c2d068560705a0e0a41c128382107034120582e3d09c760b8ba16de9c9bb05b6a0f6cc16d74253d292760949212904251e84a3a09472128e02d1b04a356c468128c424bd24176092d41e5982ca70494a0b28c125082c9f0493d0b278124e8249c849380b26c124d5a09a0493209262124c01c970392d070d41a1981c1e838390706a0e0c41c15038290904c0e084240b03815216c8c84d0f8a60d93c134c8365f06c9209b74136c8129906cbe0c93409250324901c1406824070c0269504db22d27c584e8ac99024942a12409adc2f1bc5e33b136b606c61ed2c4d37af26b134ceb898c4d2a8ba4b1348e268fd49198496f1b2dc125b424a58494a0928e3e518249f9e13e09266124c824978492b092541249c649304923070d60e1a41c3383863070c20e12c1c25038470d08c0e0fc341f03833070640e0bc1c1583827070460e05c240b038150d0d8135804d2a09b64294f8169e1393a05a704c4c8124a1289204d6e178de2b1b45e338ac65296d684da4a5b194b610f696269bc453694a6b0b4d22699c453294a630b4c2269545d2589a471347e908cc1cb583969092b21252c24a38493f09266124bc249584927092460e19c1c3283855070960e1281c23868460707e1a0f81c19838320705e0e0ac1c1383823070360e0681c0b84816070262b5ac7eb50ad6715acc131783db587b5b0f6b21ed4c3da88fa6b134ce2697c452e8aa5b0b4b22695c452a8aa530b4a21e8fc3d198496b092d41259c7cb30395b072b212524249f849330925e124ac249384923070d60e19c1c2b838550708a0e0fc341f03833070640e0bc1c1583827070460e06c1c0b838130f8b442d943dad07b562969a228f42d1c88a350b4620e4f41c9c84935072620e168342b0383d070720e0d41c188381a0902c22d302da00ca4c0b490329102d200685c 16 65535 7 127 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc287c201b0a3b001b000ae83ac84ab82aa82a38e824381817e867a8878057781748655be5501510846954680399a39803980398039802f942f802f802711004e 0x136c81a9f02494038780d0e816090340a0683c116ca2a968552b5d24eb0484168f81d1d03a3607464265685cab4f14e13284224e8449b0692a092520e168342b0684e07084160f81c190382d070540e0a43413038250b0480e0841c0e8381a0d02c0e054340a06a44158d81ad80343604a64154a80e8d02c1204d600d0282695034985b470136c9689f2313c59274b04e15c9904ca004928ac2480e1e0343a0684c0d028139f85ebe8bd75a48f3811c435bf06b7d0d6f97cde835bcc83780d6ec1add435ba5e3720d6e370dc07dad06b560d69d54d08453e85a79114ea169c4453289a640747c0e8f424b48995a172ad385384ca10993d0d274124e4249c069360d26a1a4d024988892a1124c0e1f41c3d03879070f01a1d81c3a86874070e20e168342b0684e07084160f81c1e8582e070520e0881c108381d070341a0581c0a868140b0481ad3299a406b448c6801a1301c200ca4c214903291231204112c092401a1301c2006b4c8e681084f03426038400d079049e2793806a3c0d46826590341e5247a258ec1f1a83e3304c5da26f41add83db506b660d69c1ad3435a610b4a0d69242d2035a306b450d6884ad0835a0c3340a04f4269d8452685a491148a169041d1f03a3d132f5385d824a88693e1327b004f0249c869350d264124c424980592e0b2440e1e8343b0386a0d0cc1a1381c268684c070920e1141c210384107080160f81c1e8582e070520e0881c108381a0d02c1a4f04d2611a48134891890024a44c1440d0980e10055ad09b561369d1cd082d3285a3d0b46a265685cab4214e132841a4d8349a8592a0b24c1a1381c210383d0706a0e0741c0a88b65134ca2a968552b4924e8c484168f81d1d03a3607464265685cab4114e13284224e8449b0c9261324a1a1381c210382d070520e0941c108381d0702b1cda84db34626a8a4cc1e9683d2b09a4d0b47c0e8e81d1b03a3209283104984c928386a0d0cc0e0b41c1483825070421ed683dab04b4d844d426998451e88a35822d4265984ca68693d0925c0e4881c35068660707a0e0d45eb3cb46b0f8b616dae51b508b67136cc16d6c45ab88b4f0b686269ae413509a67134cc2696c552d09a57134ac2693c4d2709a4386484128fc251f03a3b074740e8dc1d1b03a3307464125ac4cb38495b132b42655c5cab0994f8029c1250c4ca10393f09276224e8449b88936092661a49c349306925070d60e1a81c3386866070b60e15c1c278684e070860e1081c1f8383b0706e0e0cc1c178382d070560e0a41c1383825070460e0841c0f8381d070360e05c1c0a83813 16 65535 7 127 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6184fe663398f8c27c403dc0dee00f20a6cd8afcd56b269b354c42a62011c2a8c83464023201092081073e841f400e726553d2a4092a505e6e2318031d0180003120003 0x8047a12c7607c6a07c6604c5d05b7a13b7605b4d05b4905b4505b4105a7a13a7605a6a07a6612a4e05a4d0da4c05a4a05a4905a4810a4605a450da4405a4205a4105a4003a3e03a3d1297a7f176049510593e059320592d0492912925049210384d0384903845038410383a038390583603831058260382505b6a0db660da6a0da6607a5a07a560da4d05a3e04a3a04a3605a320d96a0d9661294d0593e059320592d03841038400383a058360382d0382903825038210bd670dc6b07c5b0db6b0db6a0db670db660bb5b0ab5a0bb570ab560db4f0db4e0db437d34205a6b05a6a05a670da6605a5b05a5705a4f05a4304a3f04a3d03a3b03a3903a3703a3503a3303a310496b0d96a0d9670d9660495b0b9571294f049430593f0593e0593d0592f0592e0492b0392704923059220386b038670385b038570384f0684e03843038420383f0383d0383b03839038370383503833038310382f0382b0382a0382705826038230381f0381d0381b0381703815038130bd678746b07c5b05b6b05b6a05b678636605b5b05b5705b4f05b4305a6b05a6a05a678526605a5b05a5a05a578425605a4f8324e05a4305a4203a3f03a3e03a3d1396b811670b95b0b9577e14f139430593f0593b05937059330592f0592d0592b04929059277c12505923049210386b038670385b038570384f0684e03843038420383b0383a03839038370583603833038310382705826038250381f0381b03817038137a2740ca5c06a4c06b4c11b4806b447834008a4c05a404c13c049300684c0384007d6a07c6a07c6607b6a06b6606b4e06b4d06b4c11b4a06b4911b4806b4606b4506b447934206b417034008a4d05a4908a4505a4103a3e03a3d5214d0494977145049414b13d0493906935049310386a068660684e0384d0684c03849038450384203841038400583e0383d0582e0382903822038210381a0681607c5b08b6505b5b08b5708b4f05b4306a650ba5b0aa5a0ba570aa560ca4f0ca4e0ca437024203a3b03a3a0995b0b9575114f099430593f0893b08937059330c92f4812d0992b049290c9270c9250992304921038650385b0385a03857068560384f0684e03843038420383f0383b038330382f0382d0381f0381b0381a0381706816038130fb6a09b660fa6a0fa6607a4e07a4208a3a0996a0f9660794e079420a92e0992d0386a068660684e038420682e0382d07c6b05b6b0fb6a08b670fb6608b5507b4f05b430aa6b0aa6a0aa670fa6606a5507a4f07a4e07a4307a4203a3b03a3a0996b0f9670794f079430593f0893b08937059330a92f0a92d0992b049290a9277412509923049210386b0386a0386706866038550384f0684e03843038420383f0383b038330382f0382d0381f0381b03817038136e3740ca5c0685c0582c0382007c5a6e26507a5a07a560ca4d05a3e03a3a03a3603a324612d0492971125049210385a068560382d0382903825038210381a068166e2680687c0684c6e56e07c6d07c6507b4a08a6d6d16d049695916504961571550686e0386d0384a068460381a0681609a5c04a3c09938441340685c0582c0382006b5008b4804a3c099504412c099200685c0683c6636a09b666926a5926607a5a07a5606a4106a4008a3a09a390996a56166049414412e0992d0386a068660682e0382d07d6707c5a05b6b6536a08b676336605b5b07b5708b4d7226b7026a6f2676c26607a5b07a5a07a5707a5606a4d03a3b03a3a0996b551670795b07957099410593f0893b08937059336b12f4312d0992b049296a1276812509923049210386b0386a03867068660385b0385a03857068560384d0684c0383f0583e0383b03833038320382f0582e0382d0381f0381b0381a03817068160381306a4007c5a05b6505b4d07a5a07a5606a4d05a3a099414712d661250385a068560384d0684c0583e038320582e0382d0381a0681607c5b06b5b0fb5a06b5706b5606b4f06b4e06b436534205a6505a5b05a5705a4f05a4305a3f06a3e05a3d0995b0b9575014f099430693f4a13d0693b0693706935069330592f0592b05927059230385b0385a03857068560384f0684e03843038420383f0583e0383d0382f0582e0382b038290382303822038210381f0381b0381a03817068160381305d6e08c6e07c6208b6207b4a08a6e03a6207a4a07a4606a3d09955099310992d099250686e038620384a068460383d0683c0582e0382d0381a0681605d6e08c6f08c6e08c6708c6208b6b08b6307b4b03a6b03a6906a5906a4b0fa4a06a4706a4606a3f06a3e06a33632320896f0896b0896708963099550994b099470993f099330692f0992d0692b0692706925069230386f0686e0386b038690386303862038610384b0384a03847068460383f0683e03833038320382f0582e0382d0381f0381b0381a0381706816038135b35006b4c6134806b445834005a4808a44038480684406a7409a640c924 17 131071 7 127 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d48a2918830e9ff1a79ac5db177268dadb8654c59285642118c095cacd56394e6e520b2404fcf59738e90d59c2def0a99c29a1892291e0d05e3410ed42935094200540008180004 0x7c5f07c5712a5f06a5b12a5706a5306a4b07a4703a3d0595b05957059530594b059470592f0592b05927059230485b04857048530484b048470482f0482b04827048230481f0481d0481b0481a04817058160481507c5712b5b12b5707b4b07b470595b059570594b059470593f0593b05937059330485b048570484b048470483f0483b04837048330481f0481b0481707d6706b6b12b6706b5b07b5703b4d05a6b05a6705a5b05a5705a3f05a3b05a3705a330496b049670495b049570493f0493b04937049330492f0492d0492b0492a0492705926049250486d0486b0486a048679f066048659e0640485b0485a04857078560483f0683e0483d0683c0483b0483a0483712836048359d03404833048320482f0582e0482d0481f0481e0481d07c5706a5bdb25706a4b07a4703a3dd915bd41570794b079470692fd212bd012706923ce05bc00570784b078470682fbc02bb502706823b101fac01ba00179c01305b6505b5b05b5a05b5707b5605a6505a5b05a5a05a5707a560795b079570593f0593d0593b059370d935059330592f0592d0592b04929059270d92505923049210385d0385b03857038550384d0383f0383d0383b0383703835038330382f0382d0382b03829038270382503823038210381f0381b03817038130a94f0994b13947099430592f0892b08927059230384f0384d0384b0384703845038430383d0382f0382b03827038230381f0381b038170381307b4b07b4705a4b07a470794b079471393f0993b13937099330592f0892b0892705923038550384d0384b03847038450383f0383d0383b0383703835038330382f0382d0382b0382703825038230381f0381b038170381305d6e07c6f0dc6e07c6d9946c07c6707c6507c620db629836005a5905a4b07a4a07a4707a460996f1396d0896b04969089670d9650996304961139550794b079470592f1392d0892b089270d925059230386f0386d0386b0386903867038650386303861038550384d0384b03847038450383d0382f0382d0382b0382703825038230381f0381b038170381307b5b07b5704a6504a5b04a5a04a5707a5604a3f04a3b04a3a04a370da3604a33049650495b0495a04957079560493f0593e0493b0493a049370d93604933049320385d0385b03857038550384d0383f0383b03837038330382f0382d0382b0382703825038230381f0381d0381b03819038170381503813038110db7c05b7008a7409a640c92405a680da6413a540d82405b780db7413b6408a7c04a640d93404928038289402404d6e07c6f07c6d07c6707c650da6f0da6d9526b05a690da670da659326305a6113a5507a4b07a47049590494b0794a07947079461392f0492b0d92a0d9270d926049230386f0386d0386b0386903867038650386303861038550384d0384b03847038450383d0382f0382b03827038230381f0381d0381b03817038150381307d6705b6b05b6a05b6713b6605b5b05b5705a6b05a6a05a6713a6605a5b05a5a05a5707a5604a3f04a3e04a3d0496b139670495b079570493b0593a049390593705936049330493105927059260d9250386b038670385d0385b03857038550384d0383f0383d0383b0383703835038330382f0382d0382b03829038270382503823038210381f0381b038170381307d6705b6b08b6705b5b07b5704a6b04a6a04a670da6604a5b04a5704a3f05a3e04a3d04a3704a3504a3304a320496b0496a049670d9660495b0495a0495707956049370d936049350492f0492e0492d0386b038670385d0385b03857038550384d0383f0383b03837038330382f0382d0382b0382703825038230381f0381d0381b038190381703815038130381107c5705b5b0db5a08b570db5605b4b07b470da5b0da5707a4b07a4704a3b0495b0d95a0d9570d9560494b079470593f0593e0493b049390493305932049310592f0385b038570384d0384b03847038450383f0383d0383b0383703835038330382f0382d0382b0382703825038230381f0381d0381b03817038150381307d670cb6b0db6a08b670db6607b5b07b5a07b5707b560db418f34005a6b0da6a08a670da6605a5b07a5704a3f04a3e04a3d0496b0d96a0d9670d9660495b079570593f0593e0593d0592f0592e0492b049290492305922049210386b038670385d0385b03857038550384d0383f0383d0383b03839038370383503833038310382f0382d0382b0382703825038230381f0381d0381b03817038150381304d6e07c6d07c6507c5505a6905a5905a550496904959049550492d0492a05926049250386d03869038650386103859038550384d038450383d07c5f07c5705a5b05a5705a5305a4b05a470495b04957049530494b049470492f0492d0492b0492a0492705926049250385f0385b03857038530384d0384b03847038450383d0382f0382b03827038230381f0381b038170381307c5705a5b05a5705a4b05a470495b049570494b049470492f0492d0492b0492a0492705926049251285b128570784b078470582f0382b03827038230481f0381b038170381307d6705b6b05b6705b5b05b5704a6b04a6704a5b04a5704a3f04a3d04a3b04a3a04a3705a3604a350496d0496b0496a049678d166049658c1640495b0495a04957079560493f0593e0493d0492f0492e0492d0386b038670385d0385b03857038550384d0383f0383b03837038330382f0382b03827038230381f0381d0381b0381a03819038180381704816038158b014038130381107c579a25b9725707a4b07a479615b921570794b079479112f9012b8e1278a1230385b038570384d0384b03847038450383d0382f0382b03827038230381f0381b038170381308b4c05b400da4c05a480da4405a4007d6a07c6a07c6605b4d05b4905b4505b4105a6a07a660da4e05a4d0da4c05a4a05a4905a480da4605a450da4405a4205a4105a4003a3e03a3d8014d0494988145049410592d049290d925049210384d0384903845038410383a038390583603831058260382505d6e0bc6f0dc6e08c670dc6208b6b0db6307b4b05a6f0da6e05a6d05a4b05a4a05a470da4605a3f0da3e05a3305a320996f0896b0896709963139550994b0b9471393f099330592f0592d0592b059270d925059230386b038690386703863038610384b038470383f0683e03833038320382705826038250381f0381b038170381305d6e0bc6f0ac6d0bc670ac650db6b0db690db6314b6107b4b03a6b03a6905a5905a4b05a4705a3f05a330d96f1396d0d96b049690d9670d9650d96304961139550b94b0b9471393f139330592f0592b05927059230386703865038550384b038470383f0683e03833038320382b0382a0382705826038230381f0381b03817038130ad6b0dd6a0ad670ad6605c5e07b6b07b5b07b5907b5307b5105a6b05a6a05a670da6603a5b03a5905a4905a3f05a330d96b0d9670a95f1395d0a95b049590a9570a9550a953049510793f079330592f0592b05927059230386b038670385703855038450383f0683e03833038320382b0382a0382705826038230381f0381b038170381307d670db6b0db6a0db670db6607b5b07b5a07b5707b5605b4d05a6b05a6a05a670da6605a5b05a5705a4103a3303a310d96b0d9670795b079570d93f0d93d0d93b049390d937139350d933049310592f0592b05927059230386b038670385b038570384d0684c0383f0683e0383d0382b0382a0382705826038230381f0381b038170381305b4808b440da4c05a480da4405a400684c0384004e7e0bd7d0bd75804798247105b7d05b7905b7505b7105b6513b640da7e05a7d0da7c05a7a05a7905a780da7605a750da7405a7205a7105a7005a6513a6405a5a0da560da4e05a4203a3e03a3d049690b95a0b9567f14e139420593a059360592d0592a0492904928059260d9250d924049210687e0387d0687c03879038750387203871038700684e038420383a03839058360383105826038250381d038150da4c05a480da4405a40038480684413a64139640d93c0d934 18 262143 7 127 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x92d68c997eb87a1277c977817741744c6e9760795c5058ce57464a354a00468e430e3e9231752e4c2d442815248e20121c8e1c801a881a41170d131005770015 0x4d6e07c6d07c6506a6506a5506a4a07a4603a3d0896d0596908965059610995504869048590484a078460682e0482d0682c048250482206b5a07b5603b4d0ca6a08a6607a5a07a5606a3e06a3a06a3605a320c96a089660693a069360492e0492d0483d048350482d048290482504821048190481107d6706b6b06b6706b5b06b5a06b5707b5603b4dbf26b09a6707a5b07a5706a3f06a3b06a3706a330496b049670495b0495a04957079560493f0693e0493d0693c049370493504933049320492f0492b04927049230486b0486a04867be0660485b0485a04857078560483706836048350482f0582e0482b0482a04827bd02604823048220481f0481e0481d06b6503b4d12a6507a5a07a5604a3a0693d129350892d059290892505921128650785a078560683e068320682d0ca5c05a5006a3c0c95c059580c954059500693c1293409a3406b680bd7c12c7c08c7808c74b947006a7809a740894c059400692cb807c0487006b6a0cb6603b4d08a6a0ca6607a5a07a5605a3e04a3a06a3606a320c96a089660693a0693608926089250682d0482906825048210981d0881507d6712c6bbb46a12c6712c6607c5b07c5a07c5707c5606a6b06a6a06a6712a6606a5b06a5704a4f04a4e04a4d03a3dba16bb71670795b079571294fb614d1294b05949129471294512943059410692f0692d0692b0692712925069230486b128670485b0785a07857078560684f0684e0684d0682f0682e0482b048290482306822048211281f0481b128170481305d6e09c6e07c6203a3d0996e0596d059590594a079460692e05922048690486109855058160881505d6e07c6d07c6512a6d06a6909a6506a6103a3d049690595908865098550581a0581609a7c05a7009a6408974099640c81407d6706b6b12b6706b5b07b5703b4d05a6b05a6a05a67b426605a5b05a5705a3f05a3b05a3705a330596b0596a05967b31660595b0595a05957079560593f0693e0593b0593a059371293605933059320492f0492e0492d0486bb20670485b078570683f0483b12837048330482b0582a04829058270582604823048210581705816ad01504d6e03a3d059690596108955b006e0486d048590484a078460682e048220c8160481504d6e07c6d07c650ca6d06a6912a6506a6103a3d089650895504869048590481d0481503b4d0ca6a08a6607a5a07a5606a3e12a3a08a3606a320596a089660486a0c8660582e0482d0581e048120481107d6706b6b12b6706b5b07b5703b4d05a6b08a6705a5b07a5706a3f05a3b08a3705a330496b0496a04967af1660495b049570493f0493b04937049330492f0592e0492d049270492504923049220486b0486a04867ae0660485b0485a04857078560483f0683e0483b0483a0483712836048330483204827ad026048250481f0481e0481d03b4d08a65089650795a079560693e1293a0c936069320492aa50650581d03a3a03a3903a3608a3108d6e08c6e07c6d0bc6c07c6507c6208b62aa36008a6e12a6d12a6c06a6908a6508a6206a6106a6003a3d0896e0896d0886e0986d03b4d07a5a07a5606a3e06a32059650c92e0592d0582e0582d0581e04819058120481105d6e08c6e07c6203a3d04969089590794a079460692e069220886e04869088620486109855a20540581e0581d03b4d07a5a07a5606a3e06a320492e0492d048650982e0482d0581e04819048120481105a78a52680897c05970099640486804818048100485405c5e04c5905c5204c5108b5e07b520392d04859058490783a078360681e0681204d6e03a3d059690c9590794a079460692e069220c86e05869a30620586108855a20540481e0481d07d6706b6b12b6706b5b07b5703b4d0ca6bab26a08a67a926607a5b07a5a07a5707a5606a3f06a3e12a3b12a3a08a3712a3606a3306a320596ba816a08967a71660595b079570693f0593b08937059330492f0492e0492d0486ba606aa4067a10660485b078570683f0483b12837048330582f0582e0582d0581f0581e0481b0481904813058120481104d6e07c6d07c6507c5512a6d06a6912a6506a6106a5912a5503a3d0596905959059550486904859048550481d0481a0581604815 16 65535 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaaa0ccf0e2780fc2f7ac6b78bdac20cb9563c4302394e669e9142999f048bf72590d20d78fa18711838011ac28d2086900300918000c0005e042a89150086e7407600007 0x6c7a12c7606c6a07c6603c5d05b7a13b7605b4d05b4905b4505b4105a7a13a7605a6a07a6606a4e05a4d06a4c05a4a05a4905a4806a4605a4509a4405a4205a4105a4004a3e04a3d0694d0494912945049410593a049390593604931059260d9250387a068760386a0686603851038500583e0383a05836038320582e0382d0582c0382a03829038280582603825068240382203821038200481e0381a068160381206c7a0dc7606c6a07c6603c5d0db7a0db7607b6a07b6606b4e06b4d06b4c06b4a0db4912b4806b4608b4508b4406b4206b4106b400da7a0da7606a4d05a4908a4505a4104a3e04a3d0d97a0d9760694d0494912945049410593e0593d0592e0492905922049210387a068760386a0686603851038500683e0383d0683c0383a03839038380683603835068340383203831038300582e0382a06826038220481e0381a068160381207d6706b6b06b6a06b67e636606b5b06b5a06b5707b5603b4de526be426707a5b07a5706a3f06a3d06a3b05a3906a37e323506a3305a311296be21670795b079570693f0693d0693b0493906937df1350693304931de12f1292bdd127129230386b0386a03867068660385b0385a038570685603841038400382f0682e0382b0382a038270682603823038220381f0681e0381b0381a0381706816038130381206d6e07c6f07c6d07c6707c6506a5906a4b06a4a06a4707a4603a3d1296f1496d1296b05969129671296512963059610794b079470692f0692d0692b0692712925069231286f1286d1286b04869128671286512863048610784b078470682f0682d0682b0682712825068231281f1281b128171281303b4d05a650795a079560693e1293a0c936069320492a0582e058220581e0581d06b5b07b5703b4d05a6505a5b05a5a05a5707a5605a3f06a3e05a3b05a3705a3305a32059650595b0595a05957079560593f0693e0593b0593a059371293605933059320785b078570683fbf03bba037068330582f0582d0582b05827a8025058230581f0581d0581b0481905817da015058130481105d6e1da6d06a6908a6506a6103a3d059590692e069220986d088690886509861098550981d088150aa4f06a4b0ba4706a4303a3d0692f0592b08927059230a84f0984b0b847098430682f0982b0b827068230581f0881b088170581306d7c1dc7c07c7006a7808a7403a3c059580692c07c6d07c6512a6d06a6909a6506a6103a3d0496908866088650982ab80260881a0881605d6e07c6fd846e07c6dd746c07c6707c6507c62d626f12a6d06a6b06a6908a6712a6506a6306a6106a4b07a4703a3d059590594b0794a07947079460692f0692e0592b0892705923069220986fd506d0886b0486908867a90650986304861c10550784b078470682f0982bb7027068230581fb401d0881b08817a70150581305d6e07c6d07c6506a6506a5503a3d05969059590692e0592d05925059221286d0486912865048611285507d6706b6b06b6706b5b06b5703b4d05a6b05a6705a5b05a5705a3f06a3e05a3d05a3705a3505a3305a320596b0596a05967d31660595b0595a05957079560593706936059350592f0592e0592d1286b128670785b078570683f0683b06837068330582f0582b05827058230581f0581d0581b048190581712815058130481106b6506b5a07b5603b4d08a6507a5a07a5605a3a089650693e069320692d0683d128351282d048290c8250482107d670cc6bd146a08c6712c6607c5b07c5a07c5707c5606a6b06a6a06a6712a6606a5b06a5a06a5707a5605a4f05a4e05a4d03a3d0596b089670595b079570694f0694e0694d0692f0692e0592b059290592306922059210986b128670785b078570984f1284d0884b04849088471284509843048410682f0682d0682b0682712825068230581f0881b088170581303b4d07a5a07a5606a3e12a3a08a3606a320492e0492d048650482d048190481106b5b07b5703b4d07a5b07a5706a3f12a3b09a3706a33049650495b0495a04957079560493f0693e0493b0493704933049320492f0492b0492a04927a612604923048650485b0485a04857078560483f0683e0483b0483a048371283604833048320482f0582e0482b0482a04827cf026048230482205d7c04d68cb17808974099640c81407c5d07c5508a5d06a5912a5506a5103a3d0895608955048590981d08815c5154cb27c05a7008974099640c8140896cc616005e7ca557c1dc7cc937012a7c06a700896cc4160c807cc6360c516c05a78c4274c22640897c049640693c12934a3024048180692c05d6e04d6905d6204d6104d6009c6e07c6203a3d0995e05959c2152059510794a079460692e069220986e0486909862048610784a078460682e068220981d0881a0881609815a201404d6e07c6f07c6d07c6707c6512a6f12a6d06a6b06a6912a6712a6506a6306a6106a4b07a4703a3dcd16fcc16dca16b05969c7167a9165c316305961c11550794b079470692f1292b1292706923048590484b0784a07847078460682f0682e0482b128270482306822b201f0481baf01aa4017a1016048130694c0583c0c8340582c048280c82404820 17 131071 7 127 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xff9e792d79073c487e1c1696f3362b9689cb4064e1aed757386ab5d4e6ea397519078c40c4c2e250311038840c0085c37ac43b569722f0cd08e4c3815220824c38120038 0xbcfc06d7e036be81b5f011af406d79046bc01b5d80daea06d7406eb901b5c437ae00dc7e0563e00f1780f6f207b71035ac81ed440b4d208a5d0352d0169640b4b006a560352a81a9500b4a207a3e03d1904e5f4092f20d975024b884e594272ba04959034aa8125442725a0d92501c3e80e1e8070f2038780343b00e1d40d0e80387101c2481a0f8070640382d01c1501a0980704a068240340f00e048118d608c6a046338331980f6d607b4b03da481ed0c0f68205a6b0453381a91c0d48c06a4503d1f81e8f80b46607a3204cb582659c1129e0894d044a58125241128e09945044a18125040f27e0793302c978224ac1124e0592301c3580e1a8070ce0686601c2580e1240707e0683e01c1980e0c80705e0382d01c1380e094070460381f01c0d80e05c0702603d6e0363481f184136da05b69035b2816d84094ea04a6d025350129a4094d006a660253281a990094c207a4e025210128e81b46c04975034b70125b4372d80496a024b48125a00d2cc04965034b2012588092c20496003ca70125080b27c0493a06c9b0124c8070b20684e01c2100e0e80d06c0482e01c168120b00704a038220240f00e074090380381901c0a80e048070220381007ebe01b1d1ec8c803c5407ca201a1f0070e006c7c024a40139f80dafc06d7d036be3ed5e80daf21bd78036bb01b5d40dae8fa572036b886f5c01f8fc0ac7c01e2f01ede40f6e206b5903da88369f40b4f20da7502d3884e994134ba05a590352a816944092d2f515d034ad012564092b006956034aa81a550092a20793e03c990364a81b24c0687e01c3e81a1f0070f20387501c3900e1c4070e0038490341f00e0c807054068260240f00e0740d0380381501c0906f5b80f6d207b61045368169a4114ca05a61034b2bd85540f27c0793201c3680e1a4070ca038610341f00e0c8070540682601c0e80e0540b6b008b540652e016960194a805a500341a00e0a00d0480ad7c0363a3d91900d2880687c01c3806f1ac378d41bc677c23301edac0f69607b4903da181ed05ee4d613a6709d278229343749605a4909d238229143748605a4103d1f81e8cc092d6f5167034a381a5180d28a0793f03c9f0124cc0f2641392f0249584e49c092460386b01c3500e19c0d0cc0384b01c2500e1240707e0683e01c1980e0c80705e0382b01c1500e09c0d04c0382301c0f8120780703a0381701c0a80e04c0702409a5c02d2c0269500b4a003828034123cd9e80dcec03d6e0363481f1840b6f413b7602db6816da40b6ca05b6102d3d04e9d80d4dc05a6d04d360169a80b4d205a68035330169940d4c805a6202d308169800f49c05a420251f0128f4272da04969034b28125840f29c0794202c9d0124e40b26c0493102c93036494070f40687601c2c81a138070840383a02c1b00e0b4070540382901c140160980704a0682401c10812078070240de7a0373b00f5b80d8d207c61045b6816da40d6ca05b6103da701ed08094f40da76025368129a4094ca04a6102d1f0128f40946a04a32024bd0365d80d2dc0496d0dcb60125a8092d204968034b30125940d2c804962024b08125800f29c0494206c9b0124d40925c0492d01c3d01a1d8070b20684e01c2100e0e80d06c0482e01c110120780703a0481c01c0c80e054070240381101c080379e80dcec03d6e0363481f1841b6f40db76035b7022db4116d806b6a035b481ada00d6cc06b65035b201ad881b6c21bb6003da701ed081b4f40da76045368169a40d4ca05a610251f0128f41b2f40d97609cb68125a40d2ca0496102c9f0164f40b25c0492902c91012484070f40687601c2c81a138070840683e01c1e81a0f0070720383501c1900e0c4070600382a0341301207807024ee1740dcae0125601f2a80495001c0c01a050098d806d7c0debc01b5d037ae0ee568036b202b1f0070f00687401c3401a190078a805a48024a401a190078b006d6e762b501b599d6ac4ea46e01e2f01ad640f6a205a5d02d2c8169540b4a207a3e02d19012574092b204955024a881e4f8092640492d024950164980924a0386a0343300e1240d07c0383201c150160980903c0381277b3d01b9d807adc06c6903e30816db40b6d205b6502db081ed380b68404a6d02534812994094c207a4e025210128f40947405a360251a8125f4092f4ed176024baba45d00d2dc0496d0dcb60125a8092d204968034b30125940d2c804962024b08125800f29c0494202c9f0124f40925c0492d01c3d01a1d8070b20684e01c2100e0e80b06c0482e01c1100e074070340381901c0c0120580702a0681401c0881b5ae00ad406d67036b300f1780f6d606b5b035ac81ad4c0f6a2ff26b7f13381a97dfa4ba06a5b02d2c81a95c0d4aa06a5302d2881e8fc0f466fc16b7c8b381a57de82ba0695b024ac81a55c0d2aa06953024a881e4fc0f266f212f78895bc049dd02460386b01c3500e19c0d0cc0384901c1f81a0f8070660383201c1780e0ac07054038270341300e08c0703e0681e01c0d80e05c0702603812036b701f1bc0f8da07c6703e328369bc114da12a6b02d3483699c114ca12a6302d3081e92c0f48e1296f094b684a5ac092d212967094b284a58c092c20794b03ca384a4bc1b2560d9270949180e154070960384a01c2381a1180705e0382b01c1500e09c0d04c0382301c0f80e06c07034038170340b00e04c0d8d407c6601e2e816dd40b6d407b66035a7016d340d69805b4902da2816d080b68205b4002d3a8169a80f4cc06a4e02d2681a9300b49405a4902d2401a9180b48a0ca4402d210169040b4800694d024a4b80514092820593d06c9a8164b4092520d9250249080e1a80d0cc0385101c280160f80707a0583c01c1d0160d80706a0683401c190160b80705a0582c01c1500e0a4070500582601c1281a090070440382101c1001a078070340681601c090179f81bafc07d7d05ebe01f5d40fae40db7e035be84adf00d6f406b79035bc022dd80d6ea08b74035b901adc40d6e006b5a03dab00ed340b4d207a5a03d2b01a8f80d47a06a3c02d1c8228d40d46405a3102d1804e5f4092f20d975024b884e5940d27a0493909c9a8124c42725a0d9250343f00e1f40d0f80387a01c3c80e1e00d0ec038750343a00e1c8070e20387001c2d01a158070820384002c1700e0b40d0580382a0341300e0940d048038220340f00e0680d02c0381203eb38231ac198d408c670463301f16c0f8b407c5703e2b0169ac114ce05a5b03d2b81a93c0d49c06a4d04cb582659c0f2b607957044a78265341129604949044a3822514112860494102c978224ac1124e0592301c3580e1a8070ce0686601c2d80e168070ae0685601c2180e108070820382f02c1700e0b40704e0382501c1180e0880703e0381b01c0d00e05c0d02c038130273f01f5f40faea12b7e035be84adf00d6f406b79035bc04add80d6ea12b74035b901adc40d6e006b5a03dab00ed341b4fa05a7906d3a8169c4274ca06a3d02d1c8268d40b4620496903cad01e5580d27c0693d0349e0124e42526a06932024988124c01b2540d9260343f00e1f40d0f80387a01c3c80e1e00d0ec038750343a00e1c8070e20387001c2d01a15807082038400341700e0a80d04c038220240f00e0740d0380381a0340b00e0540d02803812095b281ed680f6ac08a3d02d1c8228d40b4621296503cad01e5580d27a0383d01c1c80e0d4070620382a0341300e0740702a08b5c02da80329700b4b00ca5402d2801a0d0070500682403eb384b1adc28d412c670963301f16c0f8b407c5703e2b3809ac274ce07a5b03d2b84a93c1149a12a4b02d2484a91c1148a12a4302d208125ac252ce0495b03cad01e55c0f2ac0694f034a701a5342525e0492b0949381248c070d60386a01c3381a198070b60385701c2180e108070820382f01c1580e0a80704e0682601c1180e07c0903c0381d01c0b80e0540702603812 17 131071 7 127 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x90a022ea8858c5fdb17f601f51176cd1d38f7186db4a363d2d86125beb5688e542c148114b6d522964782504343ee44e135324c0bf93294d4a402218f070ab14300333b072b40039 0x3d6e01eb6c791b40d8ca06b69095b08169b40b4d205a6502d3084a8f80b4640696e024b68365b0092d204965024b1012584092c01293e024990124b409254059260249281a1b8070da0685e01c2c80e148070a20384a0342301a0f8070640382a02c1300e0680902d2845f9322bc94d6e466a607b4b02d2d81695c0b4a605a4b02d238168fe4447c05a3302d1901256c092ae04953024a581251c0927f2113e024998124c80925e0492d024958124a80924e059260249281248e3e0be0385b8e82b80e14c07096e90470941fa780f8070668c03202c1780e0ac0b04e038230240f80e06c0902e03813056b583f5a815ace0ad660262f01edac0f6b607b5903da981ed440b4d605a6702d2d8169640b49205a3f02d198125ac092ce0495b024ac8125240927e04933024978124ac0924e0386b05c3382a17c0d0ba0385b01c2c82a15c0d0aa0385301c2881e0fc0f07c0383303c190160bc070560582701c1181207c070360481701c0981f168216ca07b5a03dab468d340b47a05a3902d1a8168c40927a049390249a8124c40d07a038390341a80e0c40face07c5a085b5c64da8216ce10b6603dad81ed680f6ae07b56025a68169ac0b4ce05a5b02d2b8169040b46605a31024b581259c092b604957024a08124cc092620492f0249581249c070d61286701c2d81e15c2107e1083e0341e81a0f007076038390841b81a0d4070661083201c1880e0c00b05e0382b02c1380e08c0903e0381b0240b80e04c0f8b407b5a03dab0168f40b47205a3502d188124f409272049350249881a0f40d072068350341881f15c0b4b605a5702d2581691c092b604957024a581251c0925e0492b0249384a16c250ae0784d03c2581e11c2508a0683d02c1780e0ac0b04e058230240f80e06c0902e0481305e2bc5cd6c0f69605a5b02d2b81692c0b48e05a3f02d1981256c092ae0494b024a38124fc092660492f0249581249c092460685b0342b81a12c0d08e0683f0341f01a0ce2c0640582f01c1581609c0b0460481f01c0d81205c090273c5679ca3581f16c0b6d605b6702dad816d5c0b69f3834e02da1816d08094d604a670252d81295c0949f3724e025218129080947e04a3d0251d8128e80946e05a360251a8125b4092d60496a024b3ca4598092cb1c164024ad812568092af1b156024a7c6053809286049420249f8164f80927a0492f024970124b4070d70206701c2dba015c2509e9c04e01c21a281080b07e0383b02c1b80e0cc0905e0382b0241380e08c0903e0481d01c0d81206807032038180240b8120580d02b1501401c0980e0440f6b207b510452e816964114aa05a51054af02a5740f27c0793206c950364980d0bc0385d0341f00e0c807054068260362b01ed6c0f6b207b5303da882a97c114ba0aa5b02d2c82a95c114aa0aa5302d2882a9240f47e07a33054af82a574152b604959054abc4c554152a60495103c9f81e4cc1b25e0d92b06c9383648c0708a0383f0341f00e0cc070640382f01c1580e0a80704e0682601c1180e07c070360381701c0981ed680f6ac08a3d02d1c8228d40b4620d93e06c9e8364a81b24c0683e01c1e80e0a80d04c07b5b03dad01ed5c0f6ac06b4d03d2d81e95c1b4820da3f0451e8368ec0b4720da370451a8368cc0b4620795b03cab8364fc1b27a0d93b0249c8364de2226a0d933024988364bc1b2560d92706c9180e16c070b4038570342b00e1340d0980382f01c1580e0a80704e0682601c1180e07c070360381a01c0b81a0580702607b5a03dab022d341149a06a3d04c9e8124e41326a0493101c2d01a1580707a0383901c1a80e0c407034068160462f823174118ae0ac55045adc3cd64116a608b5103da581a95c0d4ac06a5502d2582291c1147e05a33044af822574112b604959044ab826554112a60495104ca582651c1327e0993302c978224ac1124e0592301c2d80e164070960384a01c2381a1180707e0683e01c1980e0c80705e0382d01c1380e094070460381f01c0d80e0680702e0681601c098175b807ad203d6201eb080f5800f8ba06c55035a90169640b4a20d95d034aa81a1b8070d20386201c3080e1280d08c0382a02c1300e0680d02c0da7c0353c01a9d01b4e004978034ba00e0a00d0480681401f3f01f5f40daea06c7206e38016df40b6f205b7502db8816d340d4fc05a7d06d3e0169e80b4f205a780353b0169d40d4e805a7202d388169c00b4cb0d26402d2d01e9580b49a0d97d024bc81a5d4092e20d93902c988164b4092530c1250249080e1a4070b40685601c1d0160d80705a0382a01c1480e0a00b04c038250341200e084070340681603dad01ed581b69a08a3d02d1c8228d40b4621294d0349e8364b81b2440383d01c1c80e0d4070620382a0341302f17c158ba0bc570562a836d6e146b20db5306da881ed2c1b4be08a5d06d2d8169641b4ae08a5506d29816944174960ba4706d1f8368cc0d2ae06956034aa81252c1728e1293f024998364bc1b25c0492b06c9381248c1b2440385b01c2c80e12c0708e0383f0341f00e0cc070640382f01c1580e0a80704e0682601c1180e07c0703a0381701c0a80e04c07cfc07d7d036ba81adf8216fa0db7c035bd01ade40d6f006b76035ba81add00d6e412b7106db801ed680f6ac04b4d04d3e8169e40d4ea05a710651e8168e41946a05a31094be8125e40d2ea04971024a0c144b8252440386901c2d01a1580d07c0383d0341e00e0e40706a0383201c1880e0c0070540682601c0d01a05809adc03d6901eb100f58407ac009a5d0352a812564092a20686e01c3480e188070c20384a0342300e0a80d04c0381a0240b00f9f80fafa06d7504dbe816de40d6ea05b710253e8129e4094ea04a710252684e8f8094640697e024be8365f0092f404979024bc01a5d8092ea06974024b90125c4092e004965838b2012574092b407956024aa82e5500929a0593e0249d0324d8092640386901c2d01a158070740683601c150120980703a0381a01c0c80e0600902c038150340a00e0441b6f80db7001f3f0375f40daea06c7906e38816df40b6f205b7502db881a9f80b4fa09a7c02d3d0169e40b4f006a7602d3a81a9d00b4e405a7102d38016968174ac13a4e02d210128f80947a0697e06cbe8365f0092f206975034b90125c4092e10514e09ca10164e80927205936024988164981924a0386901c2d01a1580d09c0384201c1d0160d80705a0382a01c1480e0a00b04c038250341200e0840703406816026b700f5a807ad203d6601eb100f58407ac00dc5d0362a81ad641b6a205a5d02d2c8169540b4a20da3e02d1901a578092ba0d95c024ac812554092a404951024a804a4f8092640492d024950164980924a0686e01c3480e188070c20384a0342301a0f8070640382a02c1300e0680902c03e7e06ebe81b5d40d8f20dc7102dbe816de40b6ea05b7106da7016d080d4fc04a7d06d3e0129e4094ea04a72025388129c02549c04a420251e8128e80b46c04a35034bf0125f41b2f80497a024bc8125e00d2ec04975034ba0125c8092e204970024b2c0c590092b40b956094a70125080b27c0493d024970124b4070d20385a0342b01a138070840383a02c1b00e0a80904c0381d01c0d00e064070300481601c0a81a0500702203d6e03637c491b40d8ce06c65035b581ada40d6c71036103da581a9be1c4da06a6b02d3481a99c0d4ca06a6302d3082e92c1748e0da3f8591981a5be122da0696b024b481a59c0d2ca06963024b082e52c1728f0813f83099c104bc1b2560d9278109180e164070960384a01c2381a1180707e0683e01c1980e0c80705e0382b01c1500e09c0d04c0382301c0f80e06c07034038170340b00e04c0d8ca07b6903da581ed240f68607b4106d278229341f49605a4906d238229141f48605a4103d1f81e8cc1f29e1b94d07ca58125241f28e0f94507ca18125040f27e07933798978364ac1b24eef12301c3280e0fc0d07c0383301c1900e0bc070560382a01c1381a098070460381f01c0d80e05c0702603d6e0363481f1840b6ea05b6d02db5016da40b6d006b6602db281ad900b6c207b4e02da10169d40d4dc05a6d065360169a80b4d205a68035330169940d4c805a6202d308169800f49c05a427b8b68125a40d2ca0496102c9e8364d40b25a0492906c92812484070b20684e01c2100e0f4070740583601c1a81a0d00705a0382a01c1480e0a00b04c038250341200e0840d03c03812 18 262143 7 127 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c5645b11f968fc807d81b8ebd9564b1b25801abc095e00a21a508127e0d36129b00484aa243d031e7e073d8316efc9d344e8020cd0dc546e002f100f11034881a00001a 0x14647a0863b01f1a80f8cc04c5da29bd026dd80f6d407b6604da8d10d400b68405b4102da05089e8134ec10a4a02d248169201348c08a45045220169040947c04a3d024bd4fc5d8092a20593e0249e8164f00b25c0492902491012484092400684d01c2481a114070820683d01c1c81a0d4070638f567c5a3581f16c196d78a36a045b3dfcd9afc6b77d35a045abdf0d581169f7b34ebd1a1dbcd080b4d76d26a04533dac9980b4b608a570452781690c0947e04a3e0251e8125aed22d560167a68b301256e8e2af3e14f024a18164fc0b27c0593d02c978164b8092560492902491816488092420386b06c3380e16de00aedd04f5002700e10d1c0840d83f0341e80e0ec07072088370341a80e0cc070620582f01c1582209c070460481f01c0d84e05c0702607c7903e38816df40b6f205b7502db881ed380b68404a7d0253c8129d4094e207a4e025210128f40947405a360251a8665f8092fa1997c024bd0125e4092f00a976024ba82a5d0092e404971024b8012596662c80794e024a10164f80927a0492e0249681a1f4070f20687501c3881e1380f0840481d0240d00e06407030048160340a82e0500702210b749d9ae012d300fad407c6a03e33016d340b69205b4502da08129340949204a45025208128f40947405a360251a8125d65c2e80496a03cb34e85380929b1914c024a50125240929011946024a28465100928404941024a00164f80927a0492e0249681a134070920684501c20812074090340381901c0c0120580d02b1701401c0881f59c116d609b6703dad81ed5c0b69a04a6b0253381296c094ae04a3f0451f0128f40946e04a35025198128c8092da0496b024b501259e5a2cc04965910b201256c092ae0493704c9b0124d40925e0492e0249680e1ac1b0ce0385b03c2b8220fc070760983701c198120bc070560482701c1181207c070360481a0240b8120580702607d67085b5842d9c0f6b607b57025a68169ac0b4ce05a5b02d2b8168fc2147c05a3d02d1b8168d40b46605a32024b68125ac092d404967960b3012596422c80495b024ab8124dc2126c04935024978164b80925a0386b0943380e16c0f0ae1083f01c1d8420dc070660582f01c1581609c070460481f01c0d8120680902e0481601c098135a0158e9344640d6be02b1b009ad33445e03db481ed840b4da05a6902d328169840f47c05a32024b68125a4092ca0496103c9f0124c80925a0492a02c930124940d0da038690343280e1840f07c078328d238042d92348f12f468025b401ed680f6ad1a34d02d1c8124e40d07a038390341a80e0c65e8c407c5a025b101ed680f6ac05a3d02d1c8168d40b4620493d0249c8124d4092620492d024950164980924a0683d01c1c81a0d40706204d6e03e2a826994114b209a5502d1e8125a4092b204955044970124b40924a0492201c2c83615409adc07c5508532842964214aa04a3d02cb48165640b2aa1092e02c968164940b244038590942a80f9f009ad803d6401c3c01a1d0070b00685401f3e04b5f01b2f8049700343600e18009add3646f05636cd519c158cb33455991b5c64da6626c730361971ac81ed2c0b4d605a6902d2c8169540b49605a4702d1fcb48f80b46605a32024b58125a4092b204955024a581251c0927f2c13e024998124c80925e0492d024958124a80924e0592602492cac1bc0d0da0386b01c34ca819c0d0ca0386301c3080e166060aa0384b7682384a0fd3e07c03833468190160bc070560582701c1181207c070360481701c09c9d19a4e8ac07b5903da881ed240b4b205a5102d2481e8f80b46404959024a88125140f27c04932024968124a80b24c049250342e80e1640d0aa038517502281e0f80f0652746e93a2f01eda40f6c205a6d02d348169940b4c207a3e02d190125b4092d204965024b081e4f8092640492d024950164980924a0686d01c3481a194070c20783e03c194911880f8b407b5a03dab490d340b47a05a3902d1a8168c40927a049390249a8124c40925a0492a02c930124940d07a038390341a80e0c6488d407b5a03dab490d340b47205a310249c8124c40925a0492a02c930124940d07a038390341a80e0c40f8be07c5704d2f82296c134ae07a4b03d238168f4092b604957024a981252c0928e0492f044970124b40924e0492502491812488250be0385b0942b80e14c07096078470441780e0ac1304e038230240f80e06c0902e0381303e2f81f15c214be10a5b0852b81e92c0f48e04a3d02cad81655c0b2a60594b02ca38164bc2125c0592d02c938164940b246059220942f80e16c250ae0385301c2581e11c2105e0382b0841380e08c0b03e0381b02c0b80e04c07adc03d6d0362ec81154256b206b5102d2c8169442547c05a32024ac8125442527c04932024968124a80b24c0492501c3500e1a40d0cc038610342b00e1540d07c03832 17 131071 7 127 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x998d2c1e521c9c289a9120620143c18606f94df00bd04778aed09d80b614536471d4d63198531086104b630bec140e22182480402050c0a001010008 0x1ad7c0453e0169c0112f805970a98aa042d900b47008a34ac8b85485900b27008934ad9205605c2a22c957260a812a0135bab66c407b4a065370169a6ac4c405a610452ad3c9501147a1196e08cb101e5280f28c0893d0249500e0c41b0600681d0340a812592ae480049640252a55cd80094a80d830026b7564da6b06c205a690652c8328faac4640896e02cb6816554092a80c92e02c968361b41b0caa303e06c190160680b02c0a938046b6017580112d805960026b00169b0114c80592804492013582a026004c5002e2f0131640b8a404c51045af01ed48114a55024203d1d022578112a41194e08ca101e4e80f26c0892d01c108360800d03a0681502e2f817178098b604c5904629817148098a208b5f045af022d5c116a55434fa99a382296c114a75224ba892181e8ec092b60495902ca5816524112760f93a0449b8224d81125e0892e04491d3c488110be0385b0442b80e14c1b09e0384b06c2380e10c070760d83706c17a880b8070460d8220440f81a07407036088170340a80e04c09add5f46faf233d74daeb86c607b4b02d358169a4194b20ca4b07d2502291c1948c08a3f0651f0328ceb44640896f064b70165ac0b2d205963aa8b1016584112ab4e15402ca582251c1127e05933024978124b80925a0d86f01c3583619c070c60384b06c238360fd4207c0383306c190320bc0d05a0382b0441381a094070460581f01c0d82205c0702608b7c02dbc022dd00b6e008a7c02d380329b00b4d00aa640cd305245d00b6d00ab5806536016980192b81ad68a493402a920132c80895c02ca806b9ea98cec04d6e03e3481f186966f409b7602db5016da40b6d009b59055ac01ed380f6854a27a04d3b0269b8114da08a6c02d3486a9880b4c205a600251f0128f4092f548176024ac8164f80927a0592e02494812488092420686d01c3481a194070c20784e03c2101a0f4070720683501c18822d300b69008b4402da00169201148804920065260429201948805a40a08ba0164b00f8b407c56a19b5026d982169409b46045a28125aa802cc0593e0249c8124c8092620493001c2480e1041968804930a19a8016d000b4900ca4402c9e0124800b4c009a54085b20169e2824d14024002cb80265900b27008934 15 32767 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b258df580b572f768e8680363d1638162846280628062415e8f5d455c054dba49513cb3371629772511187317c2170313cd138112c30f8d0f800e0600b60002 0xcc7a0463b023194118c807c5e03e29032de8116ec08b65025a7012d34194f40ca760453281e9780f4a404a3a04cbd0325d8132ca0594e02ca68164f80927205932024988164b40f0bc0785205c2680e1241108a038410341680e0a40d04a0382103e35816dac1f6d408b6707db3022d540f69e05b430553582a9a8154ce0fa660452a81e93c0f49c07a4303d210128ec094740496b07cb503e59c1f2cc0a95503ca781250c0b27e0493b024998164bc0b25a0386b05c3381e13c0f09c0384303c210160fc070760883701c1982a0bc0d05a0382b01c1482a09c0d04a0382301c1081207c070360b81701c098235ac19ad408d67046b30231780f6d607b5b03dac81ed4c0f6a205a6b0653502299c114cc08a5f0452f0229740f47e05a33024b58265a8132ce0c966044af822578132ba0793f024998164bc092560492301c3582e19c110be0685d01c2d80e164110ae0685501c2980e1440f07e0783e01c1981e0c80b05e0382b0441380e08c0903e0381b04c0b80e04c0face08b6b045b5022d9c196cc07b5b03dad01ed5c0f6ac08b4d02d358329a8114ce08a6602d2d81e95c1146e08a360451a8125ac132d409967064b301256c0f2ae089370449b0264d40b25e0592e024958124a409246059220249080e1ac190ce0385b03c2b8220fc0d07a0383b01c1c8220dc0d06a0383301c188160bc070560882701c1181207c070360981701c0981f5a8198f408c7603e3501f198118ba08c5c065bd022dd8116ba04b4e025a6812d30194f40ca7603d3501e998114ba04a3a04cbd0325d8132ba0594e02ca68165300b27c0493902c990124c40b25a0385106c28036134070920884501c2081a0b4070520682501c10dd4dd0194b80d85003e2d5d49940f4b407a56065268168f80947404a3602d190164b409252059250249081a0b4070520682501c10836da2ea4d17707c01c3803610007ad97556e03e3681f1940f69408a6dba0b6dcc1b80d0da0686c01c3481a1941b0c40386101c300361541b4b803a3c01c2800e0e00d06803b5001d1e00e1400d0580382003eb381f1680b6d76e36a045b3db0d980b6b607b57045a6de49aef04d576267b913301e96c0f4b407a5703d2b0229340947604a3a024b5da85aac62cf5a166024ad81e55e8829a0593f02c9f0124ec092720493302c990124c40b25e0592d01c3583619c070b60785701c20a3c1000b07e0383b0441b80e0cee205e0682d01c1580e0a6e004e0682501c1180e0840903e0381b0940b80e04c0f8b405b6502da681e9680f4ac08a4d02d1d50c5340b27c0493902c990124c40b25a0384106c2001a0b40d04a07c5b065ad83ed68116ae0cb56045a7832d38196876e34202d3281696c0b4ae05a4f02d218168fc1947c05a3d024add2855e8429e0494302c9f8164f80b27a0592f02c970124ac092520492302c91012484070b60d85706c27aa0138070860d8420641f81a0f407076088370341a80e0cc0b05e0382b02c1380e08c0903e0381b06c0b80e04c0badc08c6e03e31022d880f69408a6e0453101e9280f48c08a3d044b70125a4112c40496104caad3c5501327a0592d01c188360c00d05a0682502eb70231bc118dc08c6704631022dac116c607b4b025358129a4114b208a4b07d2502291c1148c08a3f0451f0228ced84640896f044b70125ac092d204963044b1012584132ab4e154024a582651c1327e0493302c978164b80b25a0886f01c3582219c070c60384b06c238360fd4e07c0383306c190220bc0d05a0382b0441381a094070460481f01c0d82605c0702607c5a045a681e9680f4ac08a4d0251d0125940929a0593e0249c8124c8092620492d01c208361000d05a0682503e2d826d6c1f6b408b5704dab022d3c1369c09b43b51a101696c114ae08a4f02d218128fc0947c04a3d024b281256c092ae0494f024a18124fc1327c0493d024978164b8092560492902491812488092420385b06c2b83613d4c09c0384306c210260fc0d07a0383b0441b81a0d4070660582f01c1582209c070460481f01c0d81205c070261cb68055ac594d402f6900492004db7022db6c46c404a3a024ad52455a8229c049420249d2941381b0840481d06c0a8124c0158d80686c01c305951c0116f805b7004db20469f00b4f16427408d380125a28029804938024980361000b6f1623680453e012990092d0049280273f5a15f698aeb46479b3a38816de80b6f205b7804db4d98da01f6b409b5604da758cd08134fc08a7d0453e0169e6c24e405a7102d38022994134c804a3e0251e8125a4092d00495aa40ab4fc538092840593e0249e8164b809254049290249401248809242049200343e80e1e40d0ea03871520270361080d07a038390341a80e0c40903a0381906c0a80e0441549154164 16 65535 6 63 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4c0d824a8c6b4189939ac36ce0b21058082c03fa39ca66da165c2225911250e7daa3ec01f00cf20c64a926188f27c7704309618400c2006100308017028b4083b3e003b 0xcf9300135b8098aa0ab4d055a2e889a7424c3a0249cb120822594112aa0c92ecf09100e1a4070c20684d03422ac00b81b04404d6ed5237ea119f4c6d7a536303da58169ac0b4d208a6702d31816984114aa05a4b045238228fc1947c05a33d19190125bf3a2dc0496d024ac81252c092940494707ca30124ff2a27c049330249901249c1924c0492506c3780e1ac1b0ce0386301c2583611c1b07eaf03e01c198360c80b05e0382b0441380e08c0903e0481d01c0d81205c0d02a03813026b7032d880b4ca05a5502d1e8125a4092b20492d024928135b8198de0ac6d0663382b194196d798369065b1832d840f69608a67045328229540b49608a470451f8328f80b4679b232024b58125a4092b20494b024a38124fc092660492f0249681249c0924a049230643781a1b4070d6038690643381a194070c60386101c2583611c1b07eae03e01c198360c80b05e0382b0441380e08c0903e0381b0240b80e04c15ad60fd6a056b382b598098bc07b6b03dad81ed640f6a607b5102d3582299c114ae08a550452281e8fc0b4660496b024b501259c1f2cc0495b024ac8125240927e049330249781249c092460386b05c3382a17c0d0ba0385b01c2c82a15c0d0aa0385301c2881e0fc0f07c0383303c190160bc070560882701c1181207c070360481701c09842d940f6b407b56065a68228f40b47208a3502d188124f409272049350249881a0f4070720683501c188135bb2e6c5962620852a81e9280f48c04a3d02cb4816584112aa0893d0449681a0b40d04a07d67085b5e60da8216ce10b6603dad81ed680f6ae07b56025a68169ac114ce05a5b03d2b8229341147e08a3d024b58125a8092cf95166024ad81255c0928204933024988124bc0b25c0492702491812488070d60d86701c2d81e15c2107e0683d01c1d80e0e42106e0683501c1980e0c40b05e0382b0441380e08c0903e0381b0240b80e04c0f8b405b6a045b3016d34194d40ca6603d2d01e9581149a0496a064b30125340b27c04932024988124b4070820d8400341680e0a40d04a03821066b38331ac0f8b608b6b065b5022d9c116cc08b5b055ad022d5c116ac08b4f045a7022d0f2668405a6b02d3501699c114cc05a5b02d2b81693c0b48604a3f0251f0128f4092d60496a024b3832598092b604957024a781250c0927e0593e0249e8124bc0b25c0492b0249481248c092440492101c3583219c070b60d85706c27ab4138070860d8420441f81a0f407076038390441b81a0d4070660383102c1780e0ac0b04e038230240f80e06c0902e03813d7ab3eb51ac0f8b605b6b045b3816d6c116ae08b4fd61a7016d0f5668404a6b0253501299f384cc04a5b0252b81293c0948604a3f02d1f0128f40946e04a35025198128c8092d60496a024b3e68598092b60495a024abe645580929f9414e024a18125080926f921360249a8124bc0925c0492d01c3583619c070b6f105709427ab0138070869004202c1f80e0ec1106e038330241780e0ac0904e038230240f81207407036038190240b81a0540702603811045be016de0116e805b7002d3c0229d00924007c7903e38832df8116fa08b7c055bd032de4156f00ab76045ba822dd0336e40cb710cdb801ed380f68408a7d02d3c8229d40b4e204a3e0251ee405f4092f34c175024b88164f80b27a0592e02494816488092420687d01c3c81a1d4070e20784e03c2101a0f4070720683501c18e389d0194b808a4c045a6016d201168805b40045260169000fad407c6a03e3301eda80f6cc0cb4e045a6822d30236940cb4908da4032d181168a08b44c69a1032d06f068008a4d02d248229140b48204a3e0251ed18534092938c145024a08164f80b27a0592e02494816488092420684d01c2481a114070820683d01c1c81a0d40706207c5b045b2816d6c116ae08b4f02da1822994194b60aa5a0652b82a9581949e0ca4e06521de09080947604a3ab30b281256e962af4514f024a18164fc092760493302c978164b4070b60d85706c27aac138070860d84202c1f80e0ec1106e038330641781a0b407056038290641381a09407046038210240f80e06c1b02e03813055a582ad0c1149e08a4702d218228fc0b4660994f04ca381250c1327e0493302c978124ac092460a84f01c2582a11c070860b83f05c1f00e0cc1b0640582f01c1582209c070460481f01c0d82605c070260da4c01d1e01f1680f6b407b56045a68229340b48208a3d04ca68125041327a0d84d5502600e1041b0818803e0341e81a0f0070720683506c1900e0c407061855680452e610573060b80385001d1f00e8f70c6978234702d2582291c1147e08a3702d1981252c1328e0993f04c9b8124cc0b25e0492b0249180e12c1b08e0d83fc081f00e0ec1b06e0383306c190160bc070560882701c1181207c070360981701c098235b8118de08c6e05636e251b0118ce08c6504631022db8116d608b69045b1822d8b0e6c38036003da58229bc114dc08a6d02d2582291c1147e05a33044b78225b8132da0494b04ca38264fc092660592f0249581248c110de0886e0343681a1b0070d6038690443381a194070c60886201c3080e180070960d84706c1faa40f8070660d83202c1780e0ac1104e038230240f80e06c1302e03813 17 131071 7 127 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b81bfac5f70cf98470d837a19b70cc23361002fe157416b6084f57a1cbcca884f2c26c18e4a4435e0b2d0501028001204090003c1816100a02008900400000400000000 0x5a5004d226d857009cfdbf57dde2baee51e77c8e209b7e02dbe826df00b6ea05b7202db8816dc00b6ca09b6404d3b0169d4114e805a6504d32016968134ac09a4e02d210128f80947a04969024ad6ec55b7029c049420249d0124e40b26c0493102c93012494192480687d01c3c81a1d4070e2b204e09c210160b4070520682501c108120742702a08b7c02db80229f00b4f008a7402d38026990132c80895404ca206b9eb78cec04d6e03e3481f1840b6f409b7604db7016db4136d805b6502db1016d840b6c005a7a04d3b0269980b4ca08a6402d2a8269500f49c05a420251f0128f4092f5bb176024ac81e538092840493a0249c8164d809262059260249281a1b4070d20686501c3081e1380f0840582d01c1481a094070420381901c08816d201168808a4c02d240229100b481b647002d38026990132c80994c0449e6e51e8218ec07c6a03e330131740b6f409b7602da6816d280b69205b4804da3016d141368805a7a04d3b0169a80f4cc05a5d04d2e0269380b49a08a4c0251f0128f4092f5b8176024b501e598092a2049500249d0124e40b26c04932024988124c00b24c049250342680e1240d08a0384102c1680e0a40d04a038210240e80e0642502a03811db1ae0168e0134680593804c9a0175b8138dc07c62085368269940947a0996e02cb68165640b27a0592d02eb70429b4134ca04a3d024b48165640b25a0592503eb3ed4dac216ce07b5b03dab812d340b4d605a6a02d33ed09980b4b605a5702d1f8168f40b47605a3a02d1b8428d80b46a0596b02cb501659f662cc0595b02cab8165340b27e0593d024978124b80925a0386b8283380e16c0f0ae1283f01c1d8420dc070660582f01c1581609c070460581f01c0d81605c0702607d6702db5816da80b6ce09b6602dad816d5c0b4d605a6a02d338269980b4b605a570251f8128f80947a0496b024b3812574092b604957024aa812534092760493a0249b8164d8092660492702c93012494070d61386701c2d81e15c0b07e0383b02c1b80e0cc0b05e0382b02c1380e08c0903e0381b0240b80e04f92acfc546b03e2d816dac0b6d405b67e21b3016d6c0b6ae05b4f02da18169ac0b4d405a67e113301696c0b4b405a57e092b01693f8049c05a4302d210128fc0947c04a3d024b5ef459c092b7ba157db8a7ec853809287b11420249d8164e8092720593702c9b0124cc092620592702c93648494070d70406701c2dbc815dbc09eb104e01c21a441080b07e0383b02c1b80e0cc0b05e0582d01c1580e0a40b04e0682501c1180e0840903e0381b09c0b80e04c0f8f207c71045be816de4116ea05b7103da701ed08094fa04a790253a8129c40b47c04a3d0251a8128c8332fc0497d0ccbe0125e8092f204978054bb0125d4152e804972024b88125c00f29c049420649b0124d40925c0492d0343e80e1e40d0ea0387103c2701e1080903a038190340a80e044216e80cb5c025a601f5a80f8d407c66045a6816d241168a05b41025268129240948a04a4102d1f0128f40946a04a32024b501e59b5c29c0494dcc0a6012528092920494808ca30125142328804942024a08125001926c04935024970124b40d09a038490342280e1040903a038190340a80e0440face08b6b045b381ed6c0f6ae05b4d025358129a8094ce0ca660252d81295c0947e04a3d0251d8128e80946e08a360251a8125ac092d404967064b301256c092ae0494d0249f8124f40925e0492e0249680e1ac190ce0385b03c2b8220fc070760883701c198120bc070560482701c1181207c070360481701c0981f59c0b6d605b6702dad816d5c0b69a04a6b0253501299f464cc04a5b0252b8128fc0947a04a370251a8128cc092d60496a024b3e6c598092b6049570249b8164d80926a0492f024970124b4070d60d86701c2d81e15c0b07e0383b02c1b80e0cc0905e0382b0241380e08c0903e0381b0240b80e04c152b80a9440d6be6a45f0216c9a217cd389a690903422f99714ccb09e67c5b009adda436202d2a8168f73c2dc0496d024ac8164980924b9f130 17 131071 7 127 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa284a1c39f4a9e449e409d83926d914490838e888d458c4481ea7cd47c817b8474db6d5e5f7850fa4f46446c4440434441c637a929f7274a1a350d7300b30002 0xb6e009a64e80aa77c490134a80b84406412016de0136e809b640253273c55019268049280649200e0a3ba0480696c01cb002e5100d02812d7ced0be02e51009adc07c6f03e338269bfbc4d605a6904d33f7098c0b4c209a5503d2581e91c092de1196e024b6812534092960494a024a381e5180928bce1440249e8124bc092560492a0249383249809247db06f01c35f6419c070c60384b03c2384e0bc070560982701c1181207c0903a0381b0240b81a0540702609b7c02db80229d0134c805a6804d320269500b6f009b7404db20229f0094c80492801c1475809007cf804d6c01c3c01a1d00d0a803e7c096be01a1b0070c004d6e03e3781f1b40f8ce07c6504d378229b7ae4d605a6904d33822997aa4c605a6104d2a81e92c0f48e04959024a581251c0925e0492b0249381248fa80de0686d01c3580e1a7a60ce0686501c3180e1860e0aa0384b03c2384e0bc070560982701c1181207c070360481701c09816d940b6b409b5602d3283e9780b4b40aa5602d290124f40926a0492d02494812494092420583d04c1a8160b4070520682501c10826550134a80495401c0c02e050098bc0ab5f03dab81ed4c0f6a20fb4904caff4056c132afcf15304ca28264fc152760993707c9982e17c070b60b85701c2982e0fc070760a83701c1982e07c070360981701c0983f16c158afd125b04d2b82693c1549609a470d52181256c092b404957e70ab0124bc09256049270249180e16c170ae0b84f01c2582a11c070860b82f01c1582609c070460481f01c0d81205c0702607d67045b5832da8116ce08b6603dad81ed680f6ae07b5602d358329a8114ce08a6602d2d81e95c0947e04a3e0251e8125ac092d404967064b301256c092ae0493f02c9f0124f40925e0592e024958124a409246049220249080e1ac190ce0385b03c2b8220fc0d07a0383b01c1c8220dc0d06a0383301c188160bc1b05a0382b04413822094070460481f01c0d81205c0702607d67f01b5826d9c0f6b607b57025358129a8094cfd82660252d81295c0949a04a3fd891f0128ec0946e04a33025190125ac092d404967e90b3012574092b60495a024ab81e558092abcd154024a68124fc0b27c0493b0249d0124df9826c049330249900e1ae0c0ce0385b03c2b84e0fc070760983701c198120bc070560482701c1181207c0903a0381b01c0c81205c0d02a0381301c08816de0116e808a7c02d3c0229d00b4e007c7903e38816df40b6f205b7502db88669f80b4fa09a7c02d3d0169e40b4f00aa7602d3a8269d00b4e405a7102d3801e9380b48404a3e0251ef285f4092f3bc175024b881e5380f2840593a0249c8164d809262059260649281a1f4070f20687501c3881e1380f0840582d01c1481a0940704217b7407db2720d700b69808b4c02da00229300b49008a4402d2001f5a80f8d407c6602da6816d240b68a05b4102d3501e99b8e49c05a4d04d260169280b49205a4808d230169141348805a4202d208169000947c04a3ddc8a68125278c28a0494102c9d0124e40b26c0493102c930324940d09a038490342280e1040b05a038290341280e0840badc09c6f04e3702319c138c408b6b04db181ed2c0b4de09a6e02d368169640b49605a4a02d238269180b47e09a3e02d198168c8092d604969044b381258c092c209955024a582651c1327fb413e024998264c80b24e05926044928261bc070d60886701c3180e12c2708e1383f5a01f00e0cc270640582f02c1680e0ac0b04e0682501c1181207c070360981701c0981ed680f6ac09b4d02d1c8125041326a0683d01c1c81a0d40706205d6e04e3782b1b4138ce09c6504db5826da4136c7c336103da58129ac094d205a5902d2581691c0b47e05a3304cb3822594132aa0494b04ca38264ff6627c0493304c990124ac0b2540592702c9301248c130de0686d01c3580e1a4130ce0686501c3180e184070961384709c1facc0f8070661383202c1780e0ac0b04e038230240f80e06c1302e0381304eb583f5a813ace09d6602e2f01edac0f6b607b5903da981ed440b4d605a6a02d33826998094b604a5902d248168fc0b4660496b04cb382655c112aa0994503c9f8124cc09256059270249180e1ac170ce0985f0342e80e16c070b2098570342a80e14c070a20783f03c1f00e0cc0f0640582f01c1581609c070460481f01c0d82605c0702607d6704db5826da8136ce17b6603dad81ed680f6ae07b5602da68169ac0b4d405a6704d3301696c0b4ae05a41025198128c4092d609967024ad81e55c1329a0993f0449e8124ac092520592702491812484070d61386701c2d81e15c1307e0683d01c1d80e0e41306e0683501c1980e0c40b05e0382b02c1380e08c0903e0381b04c0b80e04c134c805a58 16 65535 6 63 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xed17a44e903a01e3178c0e207880e203688d907640d8075c1ce27341cd03301ae7ab80a6228c3a3028819c1a6c19b026036fa4e3700e0000 0x135b810b557f05a5f41617bc55405d7c0135a0099640224b0059607f11c005a70026591fb14c0324f1f31600179f14157c7e51f1f83707dc9c1f21607d81f003870012591f33607b8551f44700169e1f22747b49900ca3c0125901093400e061f1014013581ee0140175b804d6901758804d6101358009c6e01f189ef3520269b810a6d02699409a6201e92807a460128f40995e016565ed1520165440794a01e5180992e0224b40892c022495e912201a0b40682504e07409815042d9017a747ac9914024c0165c0099640424e0089340135800993c0224b0059500169c1e92647a05d1e71640265300893c01a0b012d7c790dc00da700135b807c6f01f19dfe36204295407a4b01e92807a4701e91804a3d7f45bdfa16b0165a5f51677c058c059617b05540794b01e51dea12f0324b41092b04249c0c92579848de506f00e1ade306700e18c0384b01e11c1282f01a0b40382b04209c0682500e08c7f01f00e06c4e01700e04c07d678e8dae2336a042d9e2236601ed6c07b5a01ed5c07b56012d361e26b85099c07a5b01e95e0f23f5ec8f410a3b0168e410a378388d6032330168c40496b8085a9ff1677885980495b01e55c049416dc4bdb212e0124ad3e12701248d3712200e1ad0806700e16c0785704a0fc0683d00e0ec038390420dc0683500e0cc038311f80bc0382b13409c0382301207c0381b04a05c038130171d405c6a01f19805b75016da807b6601297405a4e01293405a4c01291404a420168f804a3d0168f004a390128d404a320128c404a300125b40496a01e598049657445900495d0165380494d0165300494a01651804945032510049420164f80493d0164f00493a0124e4049380164d8049350324d0049320124c404930016134098450160f40383901a0d4038310120740381901a05403811 14 16383 6 63 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe6b7a0af405e80b4256802c825900ac9751222fd448589010e12103372c5468a70542326874c8295112a025014a009401088166b18522e085228029 0x7c6a01f19804c5d016dd405b6a01ed9a1034e016d340cb4c016d2405b45016d0805b41016d0005a750169a807a6688493805a4d03293005a4a01692405a4804291805a4503291005a4201690405a400125440593e0164f40593c5084d4059320164b80592d0164b00492987c494059220124840492001a1340384901a114038410160f4500350160b40382901a0940382100e0e00683402ad7a1d35a870d580ab52012d3408a3d0168e408a350168c40995a86c558049410164b80592201a0f40383901a0d40383101317009b5c022d321913401ed6807b56026d3405a39012506171360264d40683d00e0e40683500e0c409b6a0229a804a3d0125a40892d0224940382900e08405e7e0275f807d7d8695f007d7501f5c809b7e042df410b7c022de809b79022de008b76026dd408b74026dca18371858dc007b5a01ed5804b4d0169a407a5a01e95809a3e0228f408a3c0168e408a3582c8c805a310168c00997e0265f61517c0125e4099750265c8049710125c0099657b0590049410164b80992d6d04b0099250164880687d00e1e40687500e1c40683d00e0e40683500e0c41382d02609612474016d2005a380228d010920016de21236805e5d1eb16450cd7005b4c0169200ca4405e4d00492084d1e810c7601f1a807c6601317409b7a844dd807b6a01ed9809b5d510d7005b4e016d3405b4c8409e809a7604292805a4904292009a4602291408a4401690409a360268d40997a7a85d8049510264d80993505e4d00592e0124a4059220124841092004a134038490421140384101a0f40383901a0d40383101f59c08c6b0331a808c6702319807c5b01f16807c5701f15805a6b02299c05a5b01e95c08a4f02293808a4d0125ac0996a02659c0c96601256c0795701250c059420125040592f0164b80992d02249c0892501248c0592200e1ac0c86700e16c0785702213c0684d00e12c0384902211c0684500e10c038410160bc0382b02209c0382301207c0381b02605c038130229120d45c016d2009b448289d008a4c82049010b7c026dd009a4c0228f0049707a4592071240168e008b78828da1e817479c59010960820da810b6601ed6807b56012d3405a6a81c99805a3a0168e410a368185a9e81668145040492904a0f4108358311e810c7601f1a807c6601317405b7a82cdd805b4d016d2805b49016d2010b46016d1410b440169ea092760169a807a6601697409a5c02693805a4d02293005a3e0168f41097a7985d8049510124e4059320124c405930016498109258104901284d00e1241084500e1040582d00e0a40682500e08407b5b01ed6807b5701ed5804b4d01e96c07a570268fc09a3d0428ec09a370268d410a330125940495b01255c049370424d8049350124bc0592e0124ac0492701248c0492200e16c078570420fc0683d00e0ec1083701a0d40383304a0bc0382b02609c0382301207c0381b01205c038130431900496804319405a49016905b612e01248804e7e01f5f407d758051ca00470042d9410b6401ed6807b56012d3409a7d0169e409a750169c409a650268f405a390268d405a310125a40496801256807956012504049406e04b80492a4fc4980492201a1f40387901a1d40387101a0f40383901a0d4038310120740381904a05403811 15 32767 6 63 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x84b6e0a553ba983434081150201fc23f807f00ec49d803b007408e801b8635866a04d401a4134806900c43988031005c18b218bab0350030c0600003 0x135a404d610271b809c690271880fc6106b18009b6e03ed7804b4e01e92407a4102657a3f1520225340a94a026518089450225100792e01e4880684d01a1140782e01e0880b81d02605404d6e03f1640fb6e012d3807a6b01e98c07a4b01e92407a4301e9064416f90c5ae4116790058e3e15503e53c0c94d02a52c0a9470325140f94301e4bc0792302e1bc0386b02e19c0386302e13c0684d00e12c0a84701a1140384301e0bc0782e00e08c0782202e07c0381b02e05c0381303f5ae4c56a02b59e4b56601317807b6b01ed6c07b5901ed4c07b519249ae4826706a97e4725d02a96c05a5902a95d7c25506a94c05a5101e8fc07a330125ae4616a91459e3d1660125240793f0124cdba12f0124ad4712701248c0386b02e19c0b85f01a1740385b00e1640a85701a1540385300e1440783f01e0f80383301e0c80b82f00e0ac0b82700e08c0481f00e06c0b81700e04c10d740431d0119440431d410c7401f1a807c6601317410b7501eda807b668ecd760035c84c93410a490429160c2410268f405a390268d405a31012544119360424d4119346d44b81092204a134038490421140384101a0f40383901a0d403831043196332498b49041194604651632248022912123748e0d923735c016d32312480229123613400e0e2350348c8d322c2348cd1723134c016d0008a4400e0a230024016d3008a3c8ac8c008a448b08f22d45c016d222b3448289d22a25c0229322912404add22735c00ed322613400e1200684400ed300683c00e0c010b6501ed6c07b5a01ed5c07b568e4d3407a5b01e95e3423f0228f62f23b0168e62e2370228d6282330168c40495b01e55c119370464d8119356e44bc0492b51849c0492300e16c078578940fc0683d00e0ec038398900dc0683500e0cc038312000bc0382b14809c0382301207c0381b04a05c038130435b807c6f01f1b407c6701f19410a6f0229b410a6b0169a410a6702299410a6301698407a4b01e91c1095501252c079470424bc0492b04249c049230421bc0686d00e1ac0386904219c0686500e18c0386100e12c0784704a0bc0382b04a09c0382301207c0381b04205c03813880d7005b4c05e4d2202500169000592c 15 32767 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc703c48ab8b0b6c7b5c4b503b2c9b146a5af963e8a308a00898287c77d6a722d63f956374b6b402d3f8233b026b419750f29046b03c203030300018600450001 0xda740160b003820016de009b7401a9f003a7800e9d003a700129900d93400e0a00682400f9f803e7d00f9f004d7e02f1f40bc7501b1b40fc65988de66137197cda406b610369f65e2790369d65d27101a9b405a6902699405a6104e954039690125640b94a02e519e513e76c4c80d92a0364980387a00e1e40387801a1d80387501a1d00387101a1980386500e1280684601a0f80383201a0b80382200e0680681600e0540681489d1e003b787905300d93c01a1f00387001a1322747000edc00383801a0d012b7c01a0f003830026df005b7000e9f003a7801a9d003a700365f00382801a0900da7c0129900d97c0364d00382801a09003e7e00f9f403e7c01b5f812d7c0135b80fc7d01b1d40bc6d02f19406b7996cdc65a369964d8409a7d0169e406a750169c40da6d9609a40da6595c98413a5501a5f80d97d0365f00495902e5280b94678c4f9d91320364a80d92601a1f80387d01a1b80386d01a1b00386900e1880386100e1800683e00e0c80382a01a0980381d0135bb0046fbfd1b6fe46792d196fd36b88cda6fb363bb0d8407b4bb949bee326db609ac05a69b1099d7f265ab098c05a61a8c9569424ba4491e8d23f98c8cc0495901252e5014a91451e3d1467fc4fde213e0124cdd81326f44bc0492b6704a960127534498049239701bc0686d00e1ac0386995819c0686500e18c0386100e12cf90473880fcc003e00e0cc920322040bc0382b15009c0382301207c2801d00e06c0c017008054038130171d407c5e01714805b7501ed7805b5201299404a4d01291404a3d0128e404a350128c40496501e578049520165380494d0165300494a01651804945032510049420164f80493d0164f00493a0124e4049380164d8049350324d0049320124c40493001e17807852016134098450160f40383901a0d4038310120740381901a0540381102699253124026d9004a640324d0049280324900382802e09004d6e01edac07b630269be5226b02699e5126302695407a3f01e8cc0496f0665b80496d0125140493f01e4f8049330124c80492f0124ac0492a01249c0c92601248c0b86f00e1ac0b86700e18c0783f01e0f80383301e0c80b82f00e0ac0982700e08c0481f0120740381b01205c0681500e04c04d6e01edac07b6901ed8c07b6101ed6409a6f0229b40fa6b0169a409a670229940fa6301698409a5501e8fc07a330125640493f0124cc0492f0124ac0492701248c0b86f01a1b40386b00e1a40b86701a1940386300e1840b85501e0fc0783e00e0cc0783202e0bc0382b02609c0382301207c0381b01205c0381301f1ac08b6b032da808b67022d9807b4f01ed3807b4301ed0805a6b0329a808a6702299807a4f01e93805a4301e90804a3f0128f804a3d0125ac0496a01259c0c96601253c049430124fc0493d0124bc0492b0124a4049230124840386b02e19c0784f01e1380384301e1080883f01a0f40383b00e0e40883701a0d40383300e0c40582f02e0b40382b02209c0882500e08c0481f00e06c0481700e04c07c6b950dac09b6701ed3c07b430129ac04a6a01299e5026601295404a4f01290c04a3f0128ec04a370128cc0496b0125a80496793c5980495501253c0794e01250c049420124fc0593e0124ec0493a0124de4e1360124cc0493200e1ac0b86701e13c0784e00e10c0784202e0fc0383b0260dc038330120bc0382b01209c0382301207c0481d00e06c0381901205c0681500e04c0381102b19407b6901ed2c07b4901ed0c07b4103e93c08a4d03e92c05a4903e91c08a4503e90c05a4101e8fc07a3306a5940793f0124cc1a92f0124ac1a92701248c0b84f01a1340384b00e1240b84701a1140384300e1040783f01e0f80383301e0c80b82f00e0ac0b82700e08c0481f00e06c0b81700e04c0ad6e02b1b807b6b01eda407b6301ed840aa6f0229b40aa6b0169a40aa670229940aa6301698407a3f01e8cc0a96f02a5b81996d01e4fc049336f04bc0492b53049c0492302a1bc0686d00e1ac0386902a19c0686500e18c0386101e0fc0783e00e0cc0783202e0bc0382b02e09c0382301207c0381b02e05c038130169a00aa580135b807c6901f18405b75016db405b6a016da405b6802ad9805b65032d9005b6101ed3805b420169d40fa6e0169b40ca6c0169a805a690169a00aa660169940aa6401698805a6101698007a4e016908049590164f54a1350164b4049299284940492101a1b40386901a1940386101e138078420160f40b8350160b40382901a094038210179f809d7e02b5f40ad7c0235e809d790235e008d760275d408d740275c80fd7106b5c009c7e02b1f004c5e01ede407b7101ed6407b510169a408a5d02a96805a5901696009a5602295408a5401694407a3e01e8c80997d0125e4099750125c4099658f8590049490264b40992501a1f40387901a1d40387101a1740385901a1540385101e0f80783202e0b4098250231ac08c6a02319c0cc6601edac07b4b01ed2407b4301ed0405a6b02299c08a4702291808a4501e8fc07a3e0168cc07a320125ac0996a02659c0c96601252c0494901e4fc049330164bc0992d02249c0892501248c0386b02e19c0884f01a1340384b00e1240884701a1140384300e1040783f01e0f80383301e0c80582f00e0ac0882700e08c0481f00e06c0981700e04c04c5e01ed6c07b5901ed4c07b5102697c09a5d02a96c09a570269540fa5301e8fc07a330125940495f03e5780495d0124fc049330124bc0492b01249c0492302e17c0685d00e16c0a85701a1540385301e0fc0783e00e0cc0783202e0bc0382b02609c0382301207c0381b01205c038130139f80fd6906b5a00fc7e02b1f004c5e01ede407b7101ed6407b510269f405a790269d405a7102699409a5d01696409a55016944049690125a0049490125200793e0124c9bb12e0124a9481260124880687d00e1e40687500e1c40685d00e1640685500e1440783e01e0c80481d00e0640b81500e04404d680265900996402a5500a9445255f00ac7c02adf24227002e1f0038708fc9900496406a5700381802e0500b814 16 65535 6 63 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2af80bb0eec0b616d41b502d40b112c40ad12558950250194025009305e997a01e807125c016f05bc0603d7c14b5043b0d0c2440900009 0x179f26b57c03f1f009b70a00d827926c0169827f17c01a1f0038709ecd800b86c9d41827b46c01f18008a6c9dc1b00d86002298003d6c02edb007b609dc9827546c01f1800db6001a1b27d56e9f11b807c6d02b1b007c6501f18a7a362022d827926e0169b67816e5d05b40794a01e51a7606e01a1b40686c00e1a4068659d01880386100e1802c01d01805405c5c9bc05005d6e0135a405d6201358404d6001f17407c559c8d4a7125e01696405a5201694405a509c05b8049699b85880496101e528079460164a80592601a174068550ac074050159b11c009b7c016dc009b640169e26b2680125a0049380124c26725401316005c5e01316405c5201314409b5e01ed4a67242026578049590265481095101e4e80793601a074068150124e004d6e01f1b407c659a4d8a6826e0169a405a6201698405a55998950059699945640794a01e5180492a0124a40686d01a1940681d01a05404e7e01f5f407d75a311ca89470a1cdf805b7da18df005b79016dd405b72016dc405b70016d9684364016d368227e0169f68127c0169e805a790169e27e2760169d6732740169c805a710169c005a659b499005a5a01e95805a4d0125a40795a01e5580593a0124e5a31380164d8049310164b40592a0124a40492801649a6a1259904900492101a1f40387901a1d4038710160b40382901a094038210a40740401504add00683c00e0c26047800ede00383801a0d26047000edc010b6400e4e01193400e1e00687401a13006814 14 16383 6 63 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00f6002bc1521698313002562c80b90010d4dafb350368869fc9342a545478c58dc9e493c027803f407c08dc7180e2e0820f0400068601300008000 0x5e7ca655f009c7c03f1b00f97c01a1f0038700371b00686ca755b80fc6e0231b007b6901ed8405a6d03e5b80f96d01e4f8079320761b80686d01a1b00386901a1969c06200e1840386001e0f80783202e0740b8150175b804d6901758804d610135800fc5e01ed6407b5101696405a5103e5b80496903e5880496101e4f8079320164a80592601a1740685501e0f80783202e0740b81502b5f009b640169e2992680125a005c5e0171480fb4e0265780995201e4b80792201e0b80782201a074068150135b80fc6e01eda407b610169a405a61016956972540165a69615901e4f8079320124a80686d01a1940783e01e0c80681d01a05404e7e03f5f80ad7c01f1e407c71016df405b79016dd405b71016d96a2364016d56a027e0169f69f27c0169e805a790169e29e2760169d69b2740169c805a710169c005a65a6899005a5501e93805a420125a40794e01e5080593a0164d80592d0164a8049290124a005926a60496951240124840687d00e1e40687500e1c40784e01e1080582d00e0a40682500e0840b81d02e05408c740271900c9440231f009a6401252004e7e0275f808d7d0235f29357a0275e41cd780275d808d750235d2925720275c41cd7001717807b7901edc407b5901ed4408a7d0169e408a750169c408a6502699005a490125a40995d02256804959012560089560265540c9540125440793e01e4c80892a0224980687d00e1e40687500e1c40685d00e1640685500e1440783e01e0c80981d02e05408d7c0269900495800e160068540239f009d7c0269b017a600325f009b7805edd008a7c0129900c93c0124a004e7e01f5f407d75a40df809b7d05edf009b7a022de408b78a3cdd809b7505edd009b72022dc408b7001ed6807b56016d3409a7e0229f408a7c0169e408a75a389c805a710169c008a6502699005a410125a40795a01e5580893e0264f40c93c0124e4099350224c8049310124c00892a0124a40c9280224980492101a1f40387901a1d40387101a0f40383901a0d4038310260740d815a20df005b70a14d9005a78a009d272264026911a41389a449005b4d016d2a8b346016d1405a6501693405a4aa2891805a45022910049390124c40592d0164a8059269b049408a340175f004d68a20dc005a789e49d2712649a049008b5202295805a550168f4049590164b409925013582671240175b804d6901758804d6101358009c6e01f18a853520269b805a6da0c97805a5201692807a460168f40996e0125a4099620125840794a01e5180592d0164a805926026496661240160b406825026074138150175f004d68a0c99007c5d01f15405a550125640794a01e5180685d00e1640685500e1442d01d01c05417b6c 15 32767 6 63 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80aa781a780a780a486a284a280a2809d8a9d809b848f198f008b878b808a828a017d9961b85e865b0757875486538253804d8c409a1557089908800703000e 0x16d4005b48026d1004a74ac897008a4c7d05715813400e0a2af0240229b005e7c5895f2bd370af09f008a6caec5f1f314c026500c604c03610005a55ae04f8099320164aab703e0360c80582a0160980981d036056b505e036148c502e03608809d6e0271b809c62026db809b69026d8ab9361ad8d8009a6e0169b6b426c0169540996e0265b5f213e0264c80592a0261b8098623100f80d8320160a8058260260740d815ac91c008b70a9c9901193c0124c00683c00e0c005a380268d2a62540135b80bc6d02f196b0369abcd8405a6d0169a405a65016956a525401a5b40396901a5940696101a4faae1320121640b84a02e119f103e7740c80582a0160980681a01a05804e7eb0d5f6c1575afd1e6be471016df405b7a016de405b78ae8dd805b75accdd005b65a90d928e34e016d0809a7e0169f408a7c01699404a640169680fa56ac493805a420168f805a3d0125a65115a900559f014e7705080593d0164e8059365844d5551340164a8049290124a25d07d00e1e65707500e1c4c304e24c1080582d0160a80382900e0a00582601a096ad02400e0842e01d02005404e7002297005a5003e9200f94455049008e7c0179c004d600229f005a700665f1531240139c005b7c022dd005a380228d01193454849004e70a1490008a3c0168c1ef14c5444901192c01a0b005c5e026d7809b5201a4baa61220261780983a02e0d9ee02e0260880681a01a05805d6e0271b809c620269b805a6d02297805a5d0169280fa46a9c8f805a320265b80994a8fc519ed13e0264c80592a3080f8138320160b40582a01609806825a940900981d04e05405d6f0175b804d6b0135a408d6702758c05d6201358404d600271bc09c6e02319c09c62aad17eaa457022dac09b63aa4d6ea835301ed2c08a5f02697805a5b01696408a5701694ea425201694405a4ba8892808a4702691808a3f0268f805a33a108c80996f0265b80496b0125a40896701258c099620125840494b026528099478f85180993f7b04f8049330264c80592f0264b40492b0224a80892702249809925538490049230261bc0386b02219c0386304e17c0385b04e15c0385300e12c1384704e0fcc103e00e0cc138320160bc1382d00e0ac088270260940382301207c0981d00e06c0981704e054038130175b805d6203f17809a6e0169b6a125e01694805a4501e8f805a320265b80996201e4f8079320164b40592a01649809925a5c4900783e01e0c80582d01a0940981d02e05405d7c0135a2a126401ed6407b510169540495901e4f80793201a1740385901a1540385101e0f80783202e0740b815 16 65535 7 127 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b87140e1e2c14a8280ff19a372e585a0aad1d42628404f849e05381201c40007820f001c8639007200c0918003000495c25b82c7058007100e00007 0x16d000683c00e0c005a50b78911fc15c0175f008a74026992bc25403249005a6502695805a55ad0952da23e0168c805926026494cb03e0360ca2a478022de2da27c0169c1fb14c0324f004e7eb855f6e0575b7d1e6dd471b70df805b7db6cdf005b75016dc805b71016dc005b650269d805a750229d005a6502699005a5a03e95ad924e01690805a3e0168f40496994856a431567e8539de1420164e8059360164980c9250324925e07d00e1e65807500e1c4ca04e2541080582d00e0a40682500e0842f01d02405404d6e0171a40fc6502b186ce369b30d8408a6d0169a405a610229540495902a538099427e44f8099320224a80b86d00e1a40b86500e1841d83e0360c80981d02e0541cd7c02b1f2d337002e1f0038700179e00ac6cb48d8008a7c0169c00b86c00e18237478a291c005b780229f2b92707e0530099407dc4f0c904c0361000683c00e0c008a6c016982b81600225b2b71600135bad346db4919405b699e8d968a3610269b808a6d0229b005a69af498805a61ad898008a550125640994a90851ad113e0264c80892a0361b40386903619403861b400f80d8320260740d815b395f237470016dc005a380228d2ca17cb1c1f003870b315f28a47005edf2c917cb181f00387002719804c5e02adb409b650269a5f7261b28966c92510265780895daec5480894501a1b40686500e164038513200b80d8220175b803d6a01b59806d620131780bb5d02ed540da6901a986c7259b189440895d016564059510225140686e01a188048490260e80b8367d80b80982202206805e7e0179f405e7c0275f96657c0135b809c7e03f1f6d747c0271d409c72b591b6d5465026df809b79026dcad4371b3cdc2cd369b2cd8409a7e0269f409a6e0229b408a6c0169a6ba262016986b32600229540997e0265f6c817c0125640994a904519f513e0264c80892a0261f80687db141f00387901a1d40987200e1c4038700361b4038690361940386131c0f80d8320260740d815016da009b640129d008a6c02a9500382802e092c227c0129900382802e09009b4c016d0004a74b009115913400e0a2b0024 15 32767 6 63 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x944f039602137a36d08d905a82b5006a00cc2198032826500ca019012fc95d88b80d1f4a2c44502870d042a0803e0c4bc47c682f3050208080820004 0xfd7e06b5f004d6e03f1f80fc6e02b1b007b7901edc407b6901ed8409a7d0169e409a750169c6ea26db809a6d5265b04986aa25503e5f81997d0665f00495901e4f8079326a04a95e12601a1f40387901a1d40387102e1b40386902e1940386101e0f80783202e0740b8150139f807d7d01f5d6fc4728e51c010b65042d9007b5a01ed5afc34dba49f6df279b349d6bf271aa499409a3d0168e409a350168c40496901e568079560464d8119350464d1a612a57449a6207d00e1e65a07500e1c40683d00e0e40683500e0c43101d02c05410c6404651004e7e01f5f407d75bf11ea3947801ed6807b56bf0d36e827db749e6cb275af89c6a8265a3090409a3d0168e409a350168c40496901e56807956804535fe14c6944a95c1269841f4038799641d40387101a0f40383901a0d4038310c00740a015b9cd7005b4cbe492008a44bd08d005b50be4d3005b4001694008a44a2914005b4ca2c94008a3cbcc8c2f714cbd813003840bd08f2f10240168e2f1234016d22f33440129d2f2264ac897008a4c0124a003828bc00926035c00ed300384801a11003b4c01a0f00383001ed6c07b5a01ed5c07b568e4d3407a5b01e95e89241be88fc08a3dbe08ec05a39bd48dc08a35bbc8cc05a3101256c07957800535be12f0124ad6712701248c0385b01e15eee03f01a0f40383b00e0e6ed03701a0d40383300e0c48202f00e0ac6002700e08c0481f00e06c1281700e04c05d6802b19005a580229501cd7c05ed9008a3c0168c2e7468016da2882400168e008a34b9d1c005b70042d9009a640124e0119340139f805d7e0175f405d7c0135a404d68bad1f6ea4750271740fc55ba4de6e8371b98d6409b51b709e805a79b6c9e009a760229d408a740169c408a6502699009a5602695409a3ea1c8c8049690125640994a910519fd13e0264c80992d022498099250324900d87d00e1e40d87500e1c40685d00e1640685500e144cd03e0360c80981d03605407b5a01ed5808b4d02293408a3d0264f4049390264d40493101a0f40383901a0d40383102317c08c5d02315c0ac55022d6ee4359022d4c08b5101ed2c08a5702295808a5501692c08a470228fc08a3e0168ce8623201256c0495901252c099470264fc049330164bc0992d02249c0892501248c0885f01a1740385b00e1640885701a1540385300e1440384b03611c0d83f3300f8038330360c80582f00e0ac0882700e08c0481f00e06c0981700e04c05c5cb8899005a58026df005b700229d00aa54016d2009b448a897008a4c 15 32767 6 63 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf03ad08abc5abc0aa859feb99d8988594519440944094409287910691008f86813a73776f506b8f5f325f005ad156d049b53eeb34e830d02472153d0b67002d 0x4968c7c5926f1540129e3202749b89917417c0165900593c00e0631e01400f9f005d6c00e1e00687401a15003e7cc6d5f00cb7001a1b0038600175b807c6f01f1b407c6701f19407c5501696405a4b01691f2a16fca45b72616b0125a7221679cc5971d1630125866d15501e52c079470164bc0592b01649c05923c701bc0686d00e1ac03869c6819c0686500e18c038614341540384b01e11c0582f00e0ac0582700e08c3901f00e06c1701700e04c05d6e0271b807c620269b804a6902698810a6104298007a4a01e9180996e0125a409962012584099559985500794a01e5180592e0164b40682d01a0940981d04e0567d37401292005a409945d00592c9f499407a5a01e95805a3e0128e804a360168ca6b16501e568079560164b40682d00e0a40682500e0843801d0580571557c0271c009b7c9f49a31417cc4c1f00387000e8f00592c00e4800383801a0d006814026d4009b4800e8f31013c01a0b00382001f59c05b6b016da805b67c60d9805b5b016d5f1726bc589ab122679cc99807a5b01e96807a5701e95804a3b0128e804a390125af0816a9a859e6416601256c0795a01e55c079560164fc0593e0124ec049390124cc059320124c40592f0164b80592d00e1ad0c06700e16c078570160fc0383b0160dc03833c440bc0682d00e0ac03829c3c09c0682500e08c0382101207c3601d00e06c128170540540381301f59c05b6b016da805b67cacd9805b5b016d5c05b4d0169ac05a6a01699f1926601696c05a5a01695c07a560169370616b98c59c0795b01e55c0593f0164edab1390164dc059330164c40592f0164b40592b0124a405927c38494059230124840386b42c19c0385b01e15c0583f00e0ec0583700e0cc0582f0160b40382b00e0a40582701a0940382300e0843301f00e06c1401700e04c07a4e01e90804a3a0125940794e0125080593e0124c80f92e0124b40784e01e1080682d01a0940481d01a05407a4e01e90804a3a0125940794e0125080492d01e1380784201a0b40382901a094038210120740b81501719405b6501ed7805b520129d407a5e01294804a4a01691804a3d0128e804a390128e005a360128d70c2340128c4049750125940a96401e578049520165380494a016518049420164f80493d0164f00493a0124e4049380164d804935c2c4d0049320124c40493001e178078520160f40383901a0d4038310120b40b8250120740381901a0540381101e96807a560128e804a390125940495a01e5580593e0124e4049320124c70912e0124b40682d01a0940481d01a05407a5a01e95804a3a0128e404965012568079560124e4049310124b40682d00e0a40682500e0840481d04a05405c5d016da807b66016d7404a750129a807a6601292804a4901292005a4601290404a3d0128e804a390128e005a360128d7082340128c4049750125a8079660165380494a0125240494801651804942012504049400164f80493d0164f00493a0124e4049380164d804935c1c4d0049320124c4049300160f40383901a0d4038310120b4128250120740381901a0540381101317807b5b01ed6407b5301ed4409a5f0229740aa5b01696409a570229540aa530169440aa4901e8fc07a330125240493f0124cc0492f0124ac0492701248c0a85f01a1740385b00e1640a85701a1540385300e1440783f01e0f80383301e0c80b82f00e0ac0982700e08c0481f00e06c0481700e04c07b5b01ed6807b5701ed5804b4d01e96c07a570268fc08a3d0428ec05a390268dc08a350428cc05a3101256c049570125040492f0124ac0492701248c0385b01e15c1083f01a0f40383b00e0e41083701a0d40383300e0c41282f00e0ac0982700e08c0481f00e06c0481700e04c07c5a022d3407a5a01e95808a4d0128e8049390124c40492d0124a4049250124840682d00e0a40682500e08407c5b022d6c0ab5a022d5c08b56022d3c08b4e022d0f0334201696c08a5702293c05a430128fc04a3e0128f40496501256c0495701253c049430124fc0493d0124bc0492b0124a4049230124840385b03615c0d84f33c138038430361080883f01a0f40383b00e0e40883701a0d40383300e0c40582f00e0ac0882700e08c0481f00e06c0481700e04c07c5bc28d6c09b57026d3f0634301299404a5b01296804a5791895804a4f80893804a4301290804a3f0128ec04a3a0128dd692360128cc0496501256c0495a01255f0515601253f0414e01250c049420124fc0593e0124ec0493a0124df021360124cc0493200e16cfc05704a13cce04e00e10c9604204e0fc0383b0260dc038330120bc0482d00e0ac048270340940382301207c0481d00e06c0381901205c0681500e04c038110139f80fc7602b1d00fc5601ede407b7101ed6407b5101ed26eb27db849e6d6275b0c9c6ab26502697405a5902695405a5103e9240496903e5140f94401e4f8079326a84a95f12602e1f40387902e1d40387101a1740385901a1540385103e1140783e01e0c80b81d02e0540ac5601ed6c07b5901ed4c07b5101ed240aa5f0229740aa5b0169640aa570229540aa530169440aa4901e8fc07a3302a5140793f0124cdbf12f0124ad6812701248c0a85f01a1740385b00e1640a85701a1540385300e1440a84501e0fc0783e00e0cc0783202e0bc0382b02e09c0382301207c0381b02e05c03813 16 65535 6 63 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb93ca45bc39ae77a3ab9c1e90ae86697c296ef561375b574fee45e83ba930eb23f4163712cd07ec06850449040103c102c402c002c002c00089008000020000 0x29d26501e93807a420168f804a3a0128d805a32a645940794e01e5080592d01e1380784201a0b40382901a0940382102e0740b8150275f29d26803e5f00b87c00e1c007c6b016dac05b6a016d9f40366016d3c05b43cfc9af3e26acf499e9b26601e93c07a4e01e90c07a420128ec04a3a0125af0c16aa6059e9516601e53c0794e01250c079420164fc0593e0124ec049330164c80592f0164b80592d00e1ac0b86701e13c0784e00e10c078420160fc0383b0160dc0383302e0bc0682d00e0ac0382902e09c0682500e08c0382101207c0b81d00e06c0b81702e0540381301f1ac05b6b016da805b67d08d9805b55016d3c05b430169ac05a6a01699f4126601695405a4f01e93805a4301690b0a16ba5059c0794f01e50c0593f0164ec059370164cc0592f0164b40592b0124a405927cf0494059230124840386b02e19c0784f01e1380384301e1080583f00e0ec0583700e0cc0582f0160b40382b00e0a40582701a0940382300e0840b81f00e06c0b81700e04c08c6501eda407b4b01ed2407b4301ed0408a6501e8fc05a3303253c1c94d02652c0494903251c0c94502650c0494101e4fc079330164bc0892b02249c0592302e13c0684d00e12c0384902e11c0684500e10c0384101e0fc0783e00e0cc078320160bc0382b02209c0382302607c0381b02e05c0381301ed2c07b4301e8fc05a3302653c0994b02651c0994301e4fc079330164bc0892b02249c0592302a13c0384b02a11c0384301e0fc0783e00e0cc078320160bc0382b02209c0382302607c0381b02605c038130235b808c6ece51b007b6b01eda407b6301ed8408a6f0229b808a6d01e8fc05a330225bc0996d0225ac0496902259c0896502258c0496101e4fc079330164bc0892b02249c059230221bc0686d00e1ac0386902219c0686500e18c0386101e0fc0783e00e0cc078320160bc0382b02209c0382302607c0381b02605c0381301717807b5b01ed6407b5301ed4405a6501697c0ca5e01697405a3f0168cc0995f0725740895b02255c0c95502654c0793f01e4cc0592f0164ac0592701648c0b85f01a1740385b02215c0685500e14c0783f01e0f80383301e0c80582f00e0ac0582700e08c0981f00e06c0b81700e04c05d6e02316408b6e016d3807a6b01e98c07a4b01e92407a4301e9040896f0225ac0896702258c0995502253c0994d02252c089470225140894301e4bc079230221bc0386b02219c0386302213c0684d00e12c0884701a1140384301e0bc0782e00e08c0782202607c0381b02605c038130275ac1cd6a02759c09d6601edac07b5b01ed6407b5301ed4405a6b0729a808a6702699804a5b01296407a3f0168cc0496b02659c089570225580895501e4fc0793e0124cc079320124ac0892a02249c0892601248c0386b02e19c0985f01a1740385b00e1640985701a1540385300e1440783f01e0f80383301e0c80582f00e0ac0882700e08c0481f00e06c0981700e04c0cd6bce95a808d67ce159805c5e01edac07b5b01ed6407b5301ed4405a6bcdc9a808a67cd899805a4901e8fc05a330265ae9116702657f3515d02256c0495902255d7c15502654c0495101e4fc079330164bc0892b02249c0592300e1ac0b86702e17c0685d00e16c0385902215c0685500e14c0385101e0fc0783e00e0cc078320160bc0382b02209c0382302607c0381b02e05c0381301e93c05a4b02291c0994f02652c0994702650c0592f0224ac0892701648c0a84f00e12c0a84700e10c0582f00e0ac0882700e08c0981f00e06c0981700e04c08b6501ed7407b5b01ed6807b5701ed5808b55cccd5008b4d01696c07a570228dc08a360228d40795b01e55c0893f0224f40893b0124e4089370264d4089330124c40592f0224ac0892701648c0385b01e15c0883f01a0f40383b00e0e40883701a0d40383300e0c40582f00e0ac0882700e08c0981f00e06c0981700e04c08d6e01f1bc07c6d01f19c07c6502295405a4b01e91c0c96f0325b40996b0125a40c96705e594099630125840794b01e51c0592f0224ac0892701648c0c86f01a1b40386b00e1a40c86701a1940386300e1840384b01e11c0582f00e0ac0882700e08c0981f00e06c0d81700e04c07b5b01ed6807b5701ed5805b4d01699405a5b01695c05a370328d805a3501e56c079570224fc0c93d0264ec0993705e4d4089330164bc0592b0124a40592701648c0492100e16c078570220fc0683d00e0ec0c83701a0d4038330160bc0382b01609c0382302607c0381b03605c038130175b807c6f0231b807c6701f18808b6202295407a4b01e92807a4701e91805a3d0225bc0896b0125a40896702258c049610265540794b01e51c0892f0224b40892b02249c0992502248c0886f00e1ac0886700e18c0384b01e11c0882f01a0b40382b02209c0682500e08c0981f00e06c0981700e04c07d67026dac09b6a026d9c17b6601ed6c07b5a01ed5c07b560169ac17a6a02299c09a6601696c07a570128cc04a320128c40496b02659c0495b01e55c0893f0224f80893d0124ac0892a0124a408927022498049230124840386b03619c0385b01e15c0983f01a0f40383b00e0e40983701a0d40383300e0c40582f00e0ac0882700e08c0481f00e06c0981700e04c07d67022daf3236a032d9f3136601ed6c07b5a01ed5c07b56016d3405a6bcc09a808a67cbc99805a5b01e95c05a410265ae8d16701e56c079570224fd7b13d0264ec049390264df2e1350224cc049310164bc0892b6b04a40892701648d3812100e1ac0d86700e16c078570220fc0683d00e0ec038390360dc0683500e0cc038310160bc0382b02209c0382302607c0381b04e05c038130175b808a6e0169b40aa4e01690805a3d0225a4099610265540592d0264940582d01a09405d6e01f1bf2c46e01f19c07c620169bc11a6e0169b405a4b01692805a4701e91805a3d0265bc0896b0125a40896702658c04961a105540794b01e51c0592f0164b40592b01649f1812501648c0d86f00e1ac0886700e18c0384b01e11c0582f0160b40382b01609c0682500e08c0981f00e06c1381700e04c04e7c0175b3281789e05d27015401f1b407c650169a6781665905940686d00e1a40686500e187211640169432827c0129c164174c9c59004e7cc955f32447c032dc00ca7c9e05b320160c8c1f003870c845b31f014 16 65535 6 63 11 2047 22 4194303
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc65461242d7654d3d9c54cdc0e33770e967b97bdc01e218f002718d350797566ba8059c727ca5390a9c014bc4a5a09182a898543829c6acae6a36c110d502cb403260003 0x7b5b01ed6807b5701ed5805b4d01696c05a570169040795b01e55c0c93f0324f40c93b0124e40c93705e4d40c9330124c40592f0164ac0592701648c0385b01e15c0c83f01a0f40383b00e0e40c83701a0d40383300e0c40582f00e0ac0582700e08c0d81f00e06c0d81700e04c07c5a01e96807a5603293405a3e0128e804a360168ca2014d0164f8059320164b40682d00e0a40682500e08407c5b016d9405b5b016d5c05b4f016d0c0ca5b02a9680ca5702a9580ca4f0329380ca43d7490804a3b0128e80495b92855e1f14f01250c0593f0164f80493b0124cc059320164bc0592e0164b40385b03615c0d84f368138038430361080583f00e0ec0583700e0cc0c82f01a0b40382b00e0a40c82701a0940382300e0840481f00e06c0d81700e04c07c5b016d9405b5b016d6805b57cdcd5805b4fcc0d3805b43016d0805a6501696c05a5a01695f5f25601693f5e24e01690c05a4295056e4915787853de01430164fc0593d0164ec059375b44d4059330164bc0592d0164ac0492901649f5c12501648c0492100e16cff05739413cd904e00e10c9a0420160fc0583d00e0ec058371900d4038330160bc0582d00e0ac0382901609c0682500e08c038210ec07c0381b06005c038130179f808c760231d008c5601ede407b7101ed6407b5101ed2405a6902291408a4401e8f807a320265f4089790225d4099710265940995d01256409955012544099490265140992d0224940b87d00e1e40887500e1c40685d00e1640685500e144038490361140783e01e0c80b82d0220974f47005ed9008a340175b808b6b022da408b63d38d875934b03ed0c05a590228fc08a3e0168cf2c2320225bc0996d0225ac0896902259c0896502258c099610265540994f02652c0994702650c0993f0264cc0592f0264b40892b02249c0892501648c0886f02e1b40386b00e1a4088670221940386300e1840d84f00e12c0d84700e10c0d83f3600f8038330360c80582f0360b40382b02209c0882500e08c0981f00e06c0981700e04c09c5e02317007b5901ed4408a5d02a5780995d0125240793e01e4c80b85e01a1740685c00e1640685504e1480385100e1400783e01e0c80981d02e05408c5601ed6c07b5901ed4c07b5101ed2408a4501e8fc05a3302a57c0a95d02656c0495902a55f5715502654c049510265240a94501e4fc079330164bc0892b02249c0592302a17c0685d00e16c0385902a15c0685500e14c0385100e1240a84501e0fc0783e00e0cc078320160bc0382b02209c0382302607c0381b02e05c0381302b1480ab4d01e8f408a358744f404939d544d40493101a0f40383901a0d40383101a0f00383001317804c5d874d675335102297408a5502a5780995d02a538049490265080494186c4f80993202e1780685d02e1700385901a1541385200e1440385002e0f8138320260740b815d50d2c0ab430228fc05a3302a53c0994bd4851c099438684fc099330164bc0892b02249c0592302a13c0384b02e11c0384302e0fcd703e00e0cc990320160bc0382b02209c0382302607c0381b02e05c038130175b808c6ece51b007b6b01eda407b6301ed8405a5901e8fc07a3e0168cc07a320225bc0996d0225ac0896902259c0896502258c099610265540793f01e4cc0592f0264b40892b02249c0892501648c0886f0361b40386b00e1a4088670221940386300e1840783f01e0f80383301e0c80582f0360b40382b02209c0882500e08c0981f00e06c0981700e04f4f45a022d3408a4d0265040993d0124e4099350124c4038410361000683d00e0e40683500e0c405e7e0235f807d7dd395f007d7501f5c807d700231e808c7801ed6807b56022d3405a6901e96807a5602293408a4c0265f4089790225d409971026594099410264f4049390264d4049310264b4089250361f4038790221d40387100e1040d84001a0f40383901a0d4038310360b408825026d7004b4c0265221714404e1400db4c02314004b4c0229300995085c4f00993004e1434b04c00e10009b4000e8f007b5a01ed5809b41022d0009a3e0228f40795a01e5580494185c4f80993dd240f80683d01a0f00383901a0d41383200e0c40383002607413815036d7003b4c00e1400384801a11003c5000ed300385001a0f00383001ed6c07b5a01ed5c07b56022d3405a5b01e95c08a4d01e56c079570265074c13f8584f40993b0124e74a137d204d4099330124c40592f0224ac0892701648c0385b01e15c038412601034703f01a0f40383b00e0e74603701a0d40383300e0c40582f00e0ac0882700e08c0981f00e06c1381700e04c09c6f02b1b409c6702719409b6b026da409b63858d8407b4b0129ac04a6901692c08a470228fc05a3302259c089660225940494b02651c0993f8544f8049330264c80492b0224a808927022498049230261bc0686d00e1ac0386902619c0686500e18c0386100e12c1384704e0fcd503e00e0cc138320160bc0382b02209c0382301207c0381b00e0640981700e04c038110175bb5a46fd611bb5646dd451b008c67ce119750462022daf32369d34d8f4536101ed2c05a5901692f4224a02291f362460228ff2f23e0168cf2b2320265bf4416d0225ac0496902259d7f16502658c04961a8c5540994b92051e1413f0264cc0592f7104b40892b02249d6b12501648c0d86f01a1b40386b00e1a40886701a1940386300e1840384b3f811ce403f3500f80383325c0c80582f2180b40382b02209c6202500e08c0981f00e06c1381700e04c05d6e01edac07b630169bc19a6e0169b405a450168fc07a3e0168cc05a320265bc0896b02259c09963a885540793f01e4cc0592f0164b40592b01649f4012501648c0b86f00e1ac0886700e18c0783f01e0f80383301e0c80582f0160b40382b01609c0682500e08c0981f00e06c0b81700e04c05d6e01edac07b6901ed8c07b6101ed6405a590168fc05a3303e5bc0f96d03e5ac0496903e59e9b16503e58c04961a685540793f01e4cc0592f0164ac0592701648c0b86f01a1b40386b00e1a40b86701a1940386300e1840b85501e0fc0783e00e0cc078320160bc0382b01609c0382302e07c0381b02e05c038130175b809a6e02698807a3e01e8c80996e02658809955a5c5500793e01e4c80592e0164b40783e01e0c80682d01a0940981d02e0569d374a585d00592c 17 131071 7 127 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb93f11b9346829ca978f1ad52d984af8f5f02ac4d541a985492a492bee97d02f125d243a407384d741a42b18c4f509c092452288420c59ac557802a 0x1ed6807b560469280ca46022914099490265040384900e10405b4c012d2010b44026d023614c02650007d6a01f1a807c66032dd417b7401edb407b6a01ed980cb65dfcd900cb5ddf8d7005b4e016d3405b4c04692805a490469200ca4602291408a440169040ca360328d77414d026524119450265040c93d0124e77d1350124c40d84d00e1240d84500e1040683d00e0e40683500e0c407b5b01ed6807b5701ed5805a5b01e95c08a3f0228f808a3d01e56c079570224fc0993d0224ec049390224dc089350224cc049310164bc0892b02249c0592300e16c078570220fc0683d00e0ec038390220dc0683500e0cc038310160bc0382b02209c0382302607c0381b02605c0381301f16807b5a01ed5805a3a0168e405a380468db7213d0464d76503d0460d408a4c01292010a440329022914cdb850007d6a01f1a807c66016d3405b4a016d2405b48046d1805b45046d1005a75de89d005a6a01e99805a5d0329700ca4e01693408a4c0168f805a3ddc4534119490465176d1410164b404929de449404921d9013403849046114038410160b40382901a094038210431d0119580465501194401ed6807b56046927732410465281194604651775364016d3004b48042d1008b4001692008a440124e23613402291004b6c0168e37345c016d200cb44dc89d008a4c0129200ca44016900049288a449007d6a01f1a807c66042dd410b7401eda807b66ddcd777635c012d3804b4d012d337424d04692411a45dc49040ca3d0168e40ca350168c41194a0125241194804651811945046510049410464d811935d8c134038490461140384101a0f40383901a0d40383101ed6c07b5a01ed5c07b5601e96c07a570468fc08a3d0468ec05a390468dc08a350468cc05a3101256c079570464fc1193ed9c4f5c612f0124ad8c12701248c0385b01e15c1183f01a0f40383b00e0e41183701a0d40383300e0c48802f00e0ac7702700e08c0481f00e06c1281700e04f6b1540128e36e234da85900594c0325100593c0124e00c9340124c007c5a0268f409a350124e8049390464d81283d0460d404928dac49007d6902b1680ab5a01ed5807b520268f411a390268d76a2310124f4049390124d40b83d00e0e40b83500e0c407c5a01f1580493a0124e41193601ed6807b560228f405a390228d405a310464d80493501a0f40383901a0d40383101f5a807c6a01f19809b4d046d2409b45db4d0404a4d01292804a4901292011a4601291411a440125d76c1740125b40496a01e59804965da45900495dda05701194e0125376714c0164f80493a0324d8049320124b80492d04a13403849046114038410120740381901a0540381100edb005a3803717005b48032d136527401a93003a4800e91003a4000e0a006824012d3003b4800ed1003b400125222614400e0e006834012d3003b4800ed1003b408984f01293001f5a807c6a01f19806b7504add006b6a01ed9806b5d036d7003b4e00ed3403b4c03693411a490369176424101a8f405a390328d405a31d8c534119490465141294101a4f404939d884d40493100e1a80686600e1280384900e1200684600e1140684400e1040683600e0d40382a01a0980381a01a05807c5a01ed6c07b5a01ed5c07b5601e96c07a57df08ff3223d0468ec05a390468df7b235de08cc05a3101e56c07957dc04fe2313d0464ec049390464df6f135d984cc049317144bdad12b62c49d3912300e16c07857d840fc0683d00e0ec038390460dc0683500e0cc0383121c0bc0382b1d809c038230f007c0381b06405c0381301717807b5b01ed6407b5301ed4405a490168fc05a3302a57c1c95d02a56c0495902a55c0a95502a54c0495101e4fc079330164bc0592b01649c0592302a17c0685d00e16c0385902a15c0685500e14c0385101e0fc0783e00e0cc078320160bc0382b01609c0382302e07c0381b02e05c03813 15 32767 6 63 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb6c0b4860010 0x1edac07b6901ed8c07b6102299c08a6602299407a3f01e8f805a3301e8c80896f0225b40896b0125a408967026594089630125840793f01e4cc0592f0224ac0892701648c0886f01a1b40386b00e1a40886701a1940386300e1840783f01e0f80383301e0c80582f00e0ac0882700e08c0981f00e06c0981700e04c07b6b01eda407b6301ed8419a6f0229b419a6b0169a419a6702299419a6301698407a3f01e8cc0a96702a5980a96501e4fc0793e0124cc079327284bc0492b64049c0492302e1bc0686d00e1ac0386902e19c0686500e18c0386101e0fc0783e00e0cc0783202e0bc0382b02e09c0382301207c0381b02e05c0381301edac07b6901ed8c07b610669bf8226d02a9ac05a6902a99f3826506698c05a6101e8fc07a330665bf8116d02a5ac0496902a59e4b16506658c0496101e4fc079337244bdaf12b63c49d3c12302e1bc0686d00e1ac0386902a19c0686500e18c0386101e0fc0783e00e0cc0783202e0bc0382b02e09c0382302e07c0381b02e05c0381301f5a40ac5a016d6807b5601ed4805a390228d405a31dd44f4099390464d40993102e0f40383902e0d403831 13 8191 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_28 (Nat.sub p 896)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x7029b7812da00c57df5b26fad737d26bb0a3fd851aef29d37924bb0a33dc5aeee2d73756c9b8a4ddca2e6e49d371483b093fd849aedc8d367683b3974dac926d48c7672c9b395cd9ca66c24cf654e9b1241d88a6ec44d76107e00b5bd712b6b893b5d485ae1250052de891bf59697a246ed5caae891b75526ba934bd4da8ea451f448d9a2462d3e2d69d5f3446c7a313fd2c2668c4df4907da3135d181fe8c0df446c3a216d0052be78d9b3c4cd9eb66cf535e7a9ab3d4cf9e12500525e6b5ab398d99ad66cd53566a99b352ba00a47ccdaa65cdab2e6cd9726acb93365c4d40147f9646ec39b36345bf1a2db93a7cc9cb26345af23af991c7cc8c3e63459f212d98f274c7cb263c0531a2c78d06fc6ebe63419f0e4cd87b66c3d35e1e9ab13af98997cc4c3e61e99f0f05f8813cc3c13e1c4940146785a34c2c9a604d6f0925d83a34c1c9a604d0f022ad8114ec0da16044d8012b72b46f95a36cad19e566d77e34d959b1dda8fef969976a3bbd8a65ec132ed46f7a23cbc1a25e0992f146978024bb519dda0feed06f2b361b9a3edcd1d6e66f373371b9e385ccd66564df7235995936dc4992d9afb6cd75b663cdbc912d98e36cb7eb65be5b49f2d949d2b26bb163e58b1b6c58cb62b71b4236da1196d027d6803eb15b859d5f2c56d36657cb15b0d92966c94a36297cb192cd8c946c50f92b267ab6bed849f2adaeb60244ab63cd5b1c6bb6e15da7caecbe55addab46c35b93eadc1f568d82b50bd5a26cab5ba5651c2ad49d57369ab9b0d5c4caad0492b263a922fd4915ea46b752353a951f54c48aa5049522529592ad2ad92a14c94aa7ea553e52a9da9cadd4e062a553a52a992994d14a925a592a52c566952492b24ba4abd5255ca5648f4737ea39bb51c9ca5647f32472a29a351491a648e144370991bf4c8df2856a532364a0d324c89fa644f93fb609fcbe4c89da74add3a46e9ee364e8d8a744dd3a16e9dd304e81ba758d93a0629913a4dcd4a6e4bd3716e9bc0a4dc58a644c935c709ad344c8496656c532a6e99d214ca952652b33212495919cbade65d6e330470975b4cba9e65d4e32b06f95db8caeda6576c32ba6995d30cac19c012af2736b94c924a29ae514c727266938b349c4d8012971ed6a8f6b34944963d4d71ea678f52ec7a5aa3d2cf1f16f8f8b5c849c23e2cf1f1638fca947c5563d2cc009478edaebc4dae2469b1ab648d5ae46a4d2350691223f8c22e464d3230699180248911dc488de298b91623c8a5a24529722924912233899ae44c4d22407f12037789b53c4d9a1f49d1025087c92bc49ae1b6b50db5686cab42b5f2192690ab7185c9b42adc2152f8f12678423d424da2106ed0827a7891fbc48d60d8b90247a811bb414da2044ed02b6a8153340a5aa052830212478919bc45aa008e500470788b3bc6d89e32defdc707eca63c65adf68f8fb3707d9383ec1f1e32cef8c707cdb03e29d1f1028f19637b5a93dc051ed2a4f19557ad323c64bde74c8f397479cb23c648de30def237078c33bc45980127ee636b77c923b29addd048eca6376437bb45f1d90cee626674d35bac091d34c6e986f74c33b98599ce4b6e795b73ca9b9c559cc2a8e613600499b945f5b1acee435c7192738c515b18d6d8b6670db0b62999b14acd8a4e6fabeb7d1c5b12cedde766ecbb36255db88f4dc1766c4a7b6cd71b36d6d9a666ccb3362539b12840092f64ab3b5c539928d6c934e649a133b1bda92f8cec6769c9a33adad9d6c6d23626751933c9a59e4c2cf24967d3033c4899d2dcc926666d19324599922accab6a659b132c989952ccc914e64da13244d801256c817d4fab3b1c9d18c684c61454fa35a7cda9808d8c403e601b0b02d2d83ad0c195c60c2e302d1d8107cc03604f9b327cd6d3e6b49f3564f9a727cd0d704d6b826a5dc3e2e099d73adcb996d5cc372e09997005eb80274f9a12dcd093e4d4b62324f9332d4d093e2d4b0d7d58638ac2da1648e0b2274585a12c4da1614e49f16753a37a9d19d4e6d6a736356db129c8c9566d2ab36155db02ac8c94e2c4a7b4f53da3a9e92d4f486a824253c9129c5513e2cca4676521bd2909e9494d0a41764f8aba7f1e93f6f49fb5050da827e9e9404d0a02404fcbb27c53c0124e8ad674edae274539158d68ab4e455272551bd2a8ce9a45e4aa2aa54dad2a6c6953614be31254d652a47c9513e4a837a5419d152cc8ec5f49e2f23b15d1d6b69234d475a9a3a8f91d27c904554742fa3d1b51d0ae8a964454ab234d35196d48a94e459ada2c0c9150280092344caaa051b51126a8136143daca049b50c4c88612540919a14d65022da8113f41cb22044cd0529c8112f40cb220448c010ae7456a3a1359d099ce84ba7416b3eabd1f55c8e82ce7ac663d5359ed190f52ce7415d3cf3d1d04bce8256741273a73d1dd5a0e92ec7556a3aab11d51b8e92e874123004239bad98dd4d66ea673751a9ba59ce08d47026b3749a9ba4bcdd24e0083f2712b9b40549c2b66ac6e356361aa9bcd50da4e15734cb31384acd18d44e12733c1313816cc12de6096d32d3e1825acc86e06407c304b398ad80c52d862274304b1984548c12aa4e0572f53597a198bd04c4e02b2da3516c5acb88e05c07c2d8b396c5349c04e592662c8b316419c9c03e5806e2b4b315a198ad04c4e01b28535154d80a14cc5096a284b31421a8a54d05086728831144150a10cc4e0172743313a1909d0684e0130041f11496c988d84c3602292b91456c934d64a02424d3191455c8a25e4512b23da011449c8b2cc4596422c0a11448c01064441451f2358f8d987c4cc3e2561f1271051c47c2ce3fc7a1fcbb0f853c7d6843e125004178f49d0776843c3401dca287f1ac3f6d43a1250fdad0d09ac7124a3426a1a1338db5b86d2da342661a0978d049c694d4341250fda10cc494656841fa6a18d1907e998616902ac71155bd0aadc85d49c2ab7015a380ac9f0564e82b270159320ac490556841f96714da409d1e84e6f42727a13d3809c5d83f29e2614410235880da84949c2026a111b50889a8444cc22126101210829a8412d42014e0fc9e80209c3d29c0dc6b06db58745f0346ec1ba6a0dc970688d0354d41a13406da18644d0296d614b630a53585298c2a4f8152740a932054490294660da660953a04a990252481223306cb30365581e6d40f26b07db103c5981b29c0e34206c9b00207c028d60136b055bb02c9a8152680134300935004968102cc08154009210048e8022d40116700db5806d8c034d601a630153e00a9d0054c801a3300c990045980102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 899 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 899 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 899 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 899 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 899 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_28
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3940606144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3940606144)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3940606144) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88293

theorem PEqualNP.Outside.L_meta_88293 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3940606144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3940606144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88293.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3940606144) 12 PEqualNP.Outside.L_meta_88293.root_lb PEqualNP.Outside.L_meta_88293.wg 17 rfl PEqualNP.Outside.L_meta_88293.wfits PEqualNP.Outside.L_meta_88293.weval
