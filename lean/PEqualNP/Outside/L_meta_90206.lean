import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90206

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

def m_1 : Nat := 0xa0a0a0a
def s_1 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_1 : Nat := 0x2020a
def ep_1 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a0a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xc0c0c0c
def s_2 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_2 : Nat := 0x4040c
def ep_2 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_2 : ep_2 = edgePack 0xc0c0c0c g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x30303030
def s_3 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_3 : Nat := 0x101030
def ep_3 : Nat := 0x10200000000000100020000000000000000000000000000000000000000000101000
theorem epk_3 : ep_3 = edgePack 0x30303030 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x30303030 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x55005500
def s_4 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_4 : Nat := 0x1001500
def ep_4 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
theorem epk_4 : ep_4 = edgePack 0x55005500 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x55005500 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x33003300
def s_5 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_5 : Nat := 0x1001300
def ep_5 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
theorem epk_5 : ep_5 = edgePack 0x33003300 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x33003300 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf000f00
def s_6 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_6 : Nat := 0x1000700
def ep_6 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_6 : ep_6 = edgePack 0xf000f00 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x33330000
def s_7 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_7 : Nat := 0x1130000
def ep_7 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_7 : ep_7 = edgePack 0x33330000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f0000
def s_8 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_8 : Nat := 0x1070000
def ep_8 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_8 : ep_8 = edgePack 0xf0f0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff00
def s_9 : List Nat := [0x5500, 0x3300, 0xf00]
def g_9 : Nat := 0x1700
def ep_9 : Nat := 0x60000000000000012000000000000001400
theorem epk_9 : ep_9 = edgePack 0xff00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xc0c0c0c0c0c0c0c
def s_10 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_10 : Nat := 0x404040004040c
def ep_10 : Nat := 0x800000400000004080004000000040008000000000000000000000000000000000004040400040400
theorem epk_10 : ep_10 = edgePack 0xc0c0c0c0c0c0c0c g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f00
def s_11 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_11 : Nat := 0x100050001000700
def ep_11 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xff000000ff00
def s_12 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_12 : Nat := 0x150000001700
def ep_12 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_12 : ep_12 = edgePack 0xff000000ff00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x55555555
def s_13 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_13 : Nat := 0x1551555
def ep_13 : Nat := 0x14000000000000540040000000000100040000000000010010000000000000000000
theorem epk_13 : ep_13 = edgePack 0x55555555 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaaaaaaaa
def s_14 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_14 : Nat := 0x202aa
def ep_14 : Nat := 0x2a800000000000200a8000000000002020000000000000202000000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaaaaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x33333333
def s_15 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_15 : Nat := 0x1131333
def ep_15 : Nat := 0x12200000000000120020000000000102020000000000000000000000000001101000
theorem epk_15 : ep_15 = edgePack 0x33333333 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_3
  · exact lb_5
  · exact lb_7
theorem sub_15 : ∀ b ∈ bds_15, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_15_1 (Nat.sub p 32)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 43 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 43 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 43 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc
def s_16 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_16 : Nat := 0x4404cc
def ep_16 : Nat := 0x48800000000004400c8000000000000040000000000000000000000000000440400
theorem epk_16 : ep_16 = edgePack 0xcccccccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f
def s_17 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_17 : Nat := 0x107070f
def ep_17 : Nat := 0x6080000000000060008000000000000000000000000010202000000000001040400
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_6
  · exact lb_8
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_18 : Nat := 0xf0f0f0f0
def s_18 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_18 : Nat := 0x5010f0
def ep_18 : Nat := 0x10a000000000005000e0000000000000000000000000000010000000000000501000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f0 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00
def s_19 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_19 : Nat := 0x1001700
def ep_19 : Nat := 0x16000000000000000000000000000100060000000000010012000000000001001400
theorem epk_19 : ep_19 = edgePack 0xff00ff00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_6
  · exact lb_9
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_19_1 (Nat.sub p 32)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 43 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 43 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff
def s_20 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_20 : Nat := 0x17ff
def ep_20 : Nat := 0xe8000000000000060000000000000012000000000000001400
theorem epk_20 : ep_20 = edgePack 0xffff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_20 : ∀ b ∈ bds_20, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff0000
def s_21 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_21 : Nat := 0x1570000
def ep_21 : Nat := 0x560000000000000102000000000000010200000000000001540000
theorem epk_21 : ep_21 = edgePack 0xffff0000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_8
theorem sub_21 : ∀ b ∈ bds_21, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0f0f0f0f
def s_22 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_22 : Nat := 0x10705070107070f
def ep_22 : Nat := 0x20800000400000006080006000200060008000000000000000001020002010202000104050401040400
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0f0f0f0f g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_10
  · exact lb_11
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 7 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00ff00ff00
def s_23 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_23 : Nat := 0x100150001001700
def ep_23 : Nat := 0x20000001400000016000000000000000000010004000100060001001000010012000100150001001400
theorem epk_23 : ep_23 = edgePack 0xff00ff00ff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_11
  · exact lb_12
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 7 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffffffff
def s_24 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_24 : Nat := 0x15717ff
def ep_24 : Nat := 0x16a800000000005600e8000000000102060000000000010212000000000001541400
theorem epk_24 : ep_24 = edgePack 0xffffffff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 7, g_15), (m_17, s_17, 7, g_17), (m_19, s_19, 7, g_19), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_13, s_13, 5, g_13), (m_20, s_20, 5, g_20), (m_18, s_18, 5, g_18), (m_21, s_21, 5, g_21), (m_9, s_9, 4, g_9), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_19
  · exact lb_14
  · exact lb_16
  · exact lb_13
  · exact lb_20
  · exact lb_18
  · exact lb_21
  · exact lb_9
  · exact lb_0
  · exact lb_1
  · exact lb_4
  · exact lb_7
  · exact lb_2
  · exact lb_3
  · exact lb_8
  · exact lb_5
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x86bf0d021a04340840b07060c0c18083010019cecb9c07302e505ca039016e10d03168e269a4a0c94011a39dd6388c7100d4395161abe14840298001 0xedb805b6600ed8806b5e036d4806b4e042d0806a3e01a5b80696d0165980696501a5900896201a5780895201a5380894201a4a40892801a19806865036178088520421380884201a0f80883d07c0f00681e0220741d23801a8d01c1340160e01b03405c0f01603c01695806a4e05c90806a3e0588c80682e01716c0cc53016d6c0cb53068d0c06a5f00e97805a5703294c03a5201a93c1924301a8fc182330224b80585701a1580685503213c058430320fc058330320bc1502e0320b40394000e1001015004c9b005a6404897005a5402a5401112801a4900f024016d2c06b4301692c06a4302a8cc0384f01a1380384d00e0fc0383300e0bc0382301717c06c5e03317405b5b01ad4c05b4b032d0c05a5b01a94c05a4b03290c0e23301a57c0395e01a53c0394e01652c0694901a50c0394201a5040d14001a4fc0693301a4bc0692301a1780681e00edb805b6a016d9806b5e036d4806b4e042d0806a3e01a5b40896a01a5980696501a5900692901a1b80686d036178088520421380884201a0f80883d0320f00681e0220740c81c0241b0058640160b003828046090048200249a003a6000e97011a5801695003a5001615010c5101adb80a36a01ad980ab6201ad380fb4201a8f80896a01a5980695d01a4a40806e0221a80c8660221880685d0421380884201a0f80883d0460f00506c0161900582c00e0a0128240160800526800e98003a5c04a96005a5400e9400585403714806b6e018da806b6602ed8806b5e036d4806a3e0225a80696601a534069290101b80886a032198088620361780885201a1340683e0220f41283c03716c0dc53042d6c10b53036d0c06a5f01a96c06a5701a94c06a4f01a90c06a3f01a8cc0695f01a56c0895a01a55c0695601a54c0694f01a50c0693f01a4cc0885f02216c0885702214c0884f02210c0883f0220ccb645b29914ca335b24cd4c7334301a97c7225e1ac96c5c25a01a95c5225612494c4825201a93c4724e0e090c3724201a8fc3623e0848cc202320084b80685f07816c1405a01a15c0c05602c14c0684f01c10c0683f00c0cc02019fb4d2fcf343f2492fab243d588cf4a14fc2451ef913fba04bec204fa7812e530477d810dde03f5cc0cd5a02f37c08cb901b00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb905a92d416a0b1258066ad05869cb48188ec215c2ad0954aa814e327013429434a023111808c042220850408203c293583b000e 0x3e268074c016950342a3c14c7627822490440c07a408aac50d14435b74136a0d6ccfcd8835ae84b5c0d69cacd08351f3d16e192d432599d0b10695d7229c88508c835068660d0ba1a0a426290eb5b1d6a612d0424af8395e092b61256824ab85956092a60e54824a68493f0f27c124cc24990685f1b0b61a15c6c298484d0d07e360cc7e2d8fc530d4be0e978352d85a5a0d4ae16958352983a520d49e12938352184a420d47a1a498342f8685b0d0ae1a14c3427868430d04e1a0983412b13685e6c01ad3035a2352440d2881a11169202c3500d6981ad119922068440b2881a1118a3007a4c542d8165901c94069445e8c01e9301cb60c9640b2501a19169a22c4500f49812571513403a600b4a81a15140ae2713c112482206025282416c192c88c4f0449208818688c4c914835b73036a0d6ccb8d8835af2b3520d69a1ad30351f2916e192d43259930b12515e442a41a534c035068660d09a1a0a47e2d8fc530f6a41ed083caf8395e0f2b6165683cab859560f2a60e5483ca78494e0f28612508349e8685f210b61a15c84298684f1f0861a0f41d2f04a4e094841e8f83d190685d0b0ac1a154342a0684e110841a0f8441906819 13 8191 5 31 11 2047 19 524287
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x87010135c4fb4cf621ec40188030435f06be01761ac0b47c28c0d180218641868300fa31ec23c84578869186d90d80141c2608385060407140c08006 0x322b0634600b6d184d83011a0495c0f298124f02c9c5f13409261780e0341a05c5b0b8b21714f422885b5b0b6b216d4f29a8dd3430b2ae165582caa8594f0929c1650c24a10593f0f27c164cc2c990585f0d0ba1615c2c2a858530d09e2810c341f860330b0360e06425a584b47096861692c2d2184a3b094661613c2c25858430907e120dc24198682f0d04616d2c2da185a4b0b48e1690c3d1f87a330b09e1612c2c218683f0d0661a0bc341386823b08b812d403d2804b500f4a01254025a807a50aa0b8131803db05926c094d01699025305725c0b4a958492a014068240b8be171782e2e85b5e0b6b612d642da985b52096a36cd402da585b430b4bc1696c2d2c85a530b4a41e946d12805a4b0b4874c8cc2caf0585f0b0bc1a1742c278584b0b0861a0fc34198682f0d0461ad7035aa0593c806c00ed7035aa502540b2781a15035a606b440b278bcd401da606b449a488164f0342204a50094801e9002d18515699eac3391a6623083b6e0d6da0edb065b506b660d6ca1ad9035af3f3520d69cb8d08351f0696e0d2db2c579d0a94a14e4c2841a4f8649e8593c0d0da321a83433068650d0c81a0a4640d06819190300f16c562c83c53078a20ed6c5dac83b53076a22ad0c1caf8395e072ba0e53c24a703943072840e4fc3c9f03933072640e17c1c2e8385b070b40e15c1c2b068551a0a81a13c54218683f170660e06c1c0d05819096be0ed7825ad84b5a096ae16d5825a983b520969a3a96c752984a3b0f472128cc2518849360d0be1a16c342b868530906e120d8341a8682f0d04708da201b004b5c0d6a91895034aa068545a480b0d4025a606b44884881a1102caa0685484ac012971f0b605964072501a55202b004a5c072d832590249406864 15 32767 6 63 11 2047 19 524287
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01f000c002fc1ae46ac3a51a9409d227019619b2a4f7538148191c14118f05371461f18006000f243c00f00189050410104000430100001 0x495007940049300492c0492079028750247c0546015a56156441410494033131079300492e089290492208921049201c05a0f0567d02e088297b0220882104940079300492004a5007a4004a3c04a3079134068345e25a542560892e0585a058567702e0882d088190482008a3c04950079400492c0492075024905628d4628b36e0cb6a0cb66883620aa6e5d26a532660aa624325104a503224107a4004a3e06a3d04a3c8723a86239812387f23606a3506a3404a322223104a307e1367a1340d92e1a06a0e066108510d8410683d7803a0883976038740360683506834088310d81903c5f03c5e03c5d03b5b03b5303b4b04b4903b4303b4103a5b03a5303a4b07a4903a4303a410aa33039460385b0385a0385703856038530384703846068450683f068330682f068230392c4236006b5c06b54712540393c068540392c3135006b4c06b446f2440393c0684404a5003a400d944088480684407a4003a301093408838068340cd69705610cc696e46106b6e06b6d06b6c05b6606b6505b640cb6206b5e4135206b4e3034206a3e06966069656d15e0c9526c14e0c9420693e0c93d0393c0686d058660686506864068290681905c5d643516a349613410595169146059450684d06845634526735e6135205b4d0594166136059350683d06835059380593862234581340683405a58 14 16383 6 63 11 2047 20 1048575
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa812808a0028008d4e2c2851a1407d21f0176192eb4b011c43d28f403910bca2e048cb2300785132c48110084000e083800c080c90300003 0x5b680eb5005b402723c0ca4c0396007940039300392c0392099028950240cb5a8e3420395e6f159039524d15103950351310392e089290392208921039200c85a0c8569c02e088299b02208821039500392003a6007a4003a3c03a3099134068340db4203a5e03a520892e058569702e0882d088190382008a3c03960079400392c03920950240cc6a8d452a235e883520cb4d03a6e05a6a6e2696526805a6603a624c26103a600ea5e0ea523424107a4003a3e06a3d03a3ca123aa02399f2389e23606a3506a3403a322623103a309d1369a1341092e0c86a0c8660683d9803a088399603894036068350683408831108190ca540395003940851280cb646426803a609225803a5007a408423804a3091154108580ca540395003930831280cb646326803a6004a508f24803a408223804a308e1440d8480395c03a6c5726403a5c8c25806a5403a5004a4007a3012064088580685462158039500494007930039206126803a6004a5007a4003a3c8a23806a3403a30891340883806834069340493c089288524405958832340595884452823520395e0595a05956039521d05a1105604819803680ab602323c 14 16383 6 63 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xad41445a52dc4d67c36d785a03b3c156c4a52146128424e0a9811204240048007d4cf611d463a806d20d8099861dd6341c6608462049007080a10005 0x3c5b03c5303b5b03b530ab430395f0395d0395b0395a039570395608955bf1540894f089430893f089330385f0385e0385d0384f0484e03843038420383f0783e0383303832038250381f0881e0381d04b5f03b5e04b5b04b5a04b5705b5604b5303b5204b4d0ea5b0ea5304a3b07a3904a3304a310985f0885b0985708853048410982f088230eb5b0eb5304b410895f0895b08957089530494d0893f089330485f0385e0485b0485a048570585604853038520484d0483f0783e0483304832048250481f0881e0481d0fc5b0fc5307a5f03a5e07a5b05a5a07a5705a5607a5303a5207a4f04a4e07a4304a4207a3d0985f0885b09857088530984f08843078310dc5b0dc5307b420895f0895b08957089530894f089430793d0785f0385e0785b0585a078570585607853038520784f0484e07843048420783d078250781f0881e0781ddd45bd9453d735bd3353cb3430995f0895bca15a09957c6156089530994f089430993f08933021250985fc505e0885bc405a09857c005608853be0520984fbd04e08843bc0420983fbb03e08833ba0320202505a680aa6007a4006a3c0ea3806a3407a300493c0cd620cc5db83490cb4103a6e05a6a0ca6905a6805a6603a62512610aa6004a4e06a4d04a4c0aa4ab72490aa480aa4606a4506a4404a420ca4104a400fa3e0fa320d92e0586a058660684d0884906845088410d8196a26803a6004a5007a4c06a3c0ba3806a3407a3004950069440393c0892892341059560793e079320381905c6804c503b34c0fa400cb5c0396004950039400393c03930ac038a80340cc5a912410395e71159039525015103950461410393e089390393208931039300c85a0c856af03e08839ae03208831039500393003a6004a5003a4c03a40ac1440684410b4103a5e03a520892e05856aa02e0882d088190383008b4c03960049500393c03930a80340cd6a0cc5d90351b53498834103a6e05a6a702696826805a6603a624f26103a604525104a5003a4e06a4d03a4cb424ab3249b2248b124606a4506a4403a423a24103a400fa3e0fa32b0146ad1440d92e0c86a0c8660684dab04a08849a9048a70460684506844088410d81905a680aa6004a5004a4c0fa4806a4404a400593c0cc62a535e0cb520cb4d03a6e05a6a0ca6905a6805a6603a624e2610ba600ea5e0ea5205a3e06a3d05a3c0ba3aa42390ba380ba3606a3506a3405a320ca3105a301092e0586a058660683d088390683508831108196726803a6004a5c04a4c0aa4806a4404a4007a3005940069340393c089288f342059560494e0494203819 15 32767 6 63 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6896f7ad42d9c3b303438e7e2485e8e0b190e300bd63780aeb15c44b8416d0ed515a80ab2848b69101200a24736b84f7864e8c80190028281ad800d 0x783c0883809834078300cd620cc5dde3490cb410596a059660694d0894906945089410d9250386e0586a05866038620484e0984d0484c0a84a08849088480a84609845098440484208841048400f83e0d8320d8250784c0783c08838098340783008b4c0383c0383008b4c0cd6a0cc5dd2351dc349ce3410c96a0c9660694d0d94a0894908948db1460694509944089410d9250386e0586a05866038620384e0984d0384c0d84a0884908848da04609845098440384208841038400f83e0d8320d8250484c0884809844048400cc62d835e0cb520cb4d0596a059660693d089390693508931109250386e0586a05866038620e85e0e8520583e0983d0583c0b83a08839088380b8360983509834058320883105830108250485c0484c08848098440484008a3c0382c0382008a3c0cc6ad1452d635ece3520cb4d0c96a0c9660693d1093a0893908938d5136069350993408931109250386e0586a05866038620e85e0e8520383e0983d0383c1083a0883908838d40360983509834038320883103830108250cb64089580885803850078400cb6408948048500884803840c816408958069540386cc20640385c0885809854038500382ccf23408938069340383c08838098340383008a3c04850078400482c0482008a3cd2562d1462d036e0cb6a0cb66ce3620d96ac716608951089410693d0d93a0893908938cd1360693509934089310d9250a86e0d86ac10660a862088510485008841078400483e0983d0483c0d83a0883908838cc03609835098340483208831048300d82505c5b0cc5305b5b0cb530db430895f0395e0895d059570895508953039520894f089430893f08933089250585709856088550884f058430883f05833088250881f0381d03840c926c05a64c825c05a540a850088280982405c5f08c5e08c5d05b5b09b5305b4b0cb4305a5b09a5305a4b0ca43c72330985f0985e0985d0984f0384e0584b08849088430384208841bf0400983f088330982f088230681503c5f03c5e03c5d03b5b03b5303b4b04b4903b4303b4103a5b03a5303a4b07a4903a4303a410aa330385b0385a08859038570385603853038510384703846058450983f088330982f0882305c5b05c5305b5b05b530db430595f0895d0595705955059530894f089430893f089330585705856058550584f0484e05843048420583f0783e0583305832058250581f0881e0581d04c6007b60c326c04a6805a6404a60c225c05a54088280982405c5f05c5e05c5d05b5b04b5905b5304b5105b4b05b4305a5b05a5905a5307a5105a4b05a43c12330585f0385d0584f0584b0584905843088410983f088330982f0882305b4b09b4305a4b09a430aa330384f0984e0384d0383f038330382f0382303815 15 32767 6 63 11 2047 20 1048575
def cc_24_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x960e4848926240870a1037441cc16f11b8169159c2670180760018005e097805621541520d44151014404d113404d013014c00e532064020 0x4b407d92001a8c1f44800395001c980220c1f26a005a6801d3001294007498ff2487f12200e901fa288039400441800e941f6488fa1447ca2900e978074a4eb24d03d1d01e8d9cc2ac0793603c970221040d07a0783a03c1b01a0d41306808819044283d49a0074c005a547b8aa3bc551ea6d805b647293200e4f00f25005a58781283cd1800f6c003a6c02d2c3b8941e42d80986c782283bc570076d8ee364721323b45700f2980593c03c920220601b288eb35002528036510096b8e725c01ca80221401304808c5c741293988c8072bc0795901ca901e544072a00394e728a480e509c8282e305e0442cb88148110a20885004c268261141305b0045b7e229be0d09ec4be03a5e7a12d816969e24ae05a567612980e949d449e04a4e74921812909c22ac0792e04c2f82216c130ae0885304c2782210c1307a08819ac22dd4d14e9a6854a25f9c92bcd493e662be0895b990ab82254c1b29e089438609e8224ac0624f2f05f9582f01e16e540b5260579282b01e14e420a40d84f8e82701e10e1a0850c03d03c15ae80aa0404ee0026 14 16383 6 63 11 2047 21 2097151
def cc_24_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xda23098bb1ee03b802b4ba5227489c065c58d2a3408d0234089121837b2d6e03a84dc33700cc42b20ac02908905230478509542010020000 0x98d00db6c025b4016d90096c007a608f836022180098b404b5f01daf012d6c096b404b5702dab012d4c076a404b4d900afc7855c0929a0493f0249e8124dc1b26a0d85f0442d83615c110a6048410440d83605c070d80586401c2e012160190a8038508b0121541500b089110140263001ed82362d8089608d0360121a00b0c80486001c2e0161522a0480394f01ca380e13c070960384701c2182206c1102e0594f02ca381613c0b0960584702c2182206c1102e04948025a801e940072a11105c0442800e9780b4b405a5601d2945857a2a2ac0492e044148220641102a04b5003d28444170110a00494c03c9e0220622629f1214b880a3c3c50c1109e0884b0442382210c110360881704409c7097e324ae0895f044ad82255c112a60892b0449381217c070bc0485d8c02e01216c090b40485702c2b0121562e0a80485301c290121340907a0482d024158120a80904f1402602412c380900903e0881e0240e83716c1b8a606b5f035ad81ad5c0d6a606b4f06da701ad0c0d68409a5f04d2b82693c0d47e06a37034af81a56c0d2ae06953034a781a50c0d2560692703c2f81e16c0f0ae0785303c2781e10c0f0560782a03c1382609a0e0d80586401c1403b1800d6c00696c8503601ed800f4c00896003c3401e1820c0b90405404c1e00e540110a10726801d300169520c2c8f715403ca800e9b00b4b00ba50790b64105500f8a40bb6e859b5424d98176c40db5e06da94209980f47c0794d04494c141b80f0d50306603c310361780f0a40784d04c2601e0a40f0500493002d3400e980094b804a4c0552402a9100948101144 14 16383 6 63 11 2047 21 2097151
def cc_24_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc85b903682ed00d80985af0a05f87b6254d7e845c9db83c10119f82b81c7000d8219c52c1e4ab69309201a286373851748478dcb13a005880028000 0x1ad800b0c803c59025ac812d467a464058558503600e17276098038240763483b186926c407b60a39a102e9b8174bd4516e034b6d085b0112d206965a00b1022584112c00995d04caa8264f67e0dd3e06d9e0360161a80f0d20586802c334241940b0c93a06203c3081e180070bd3105d9682e0161680b0ad2705502c2a00e14a3c09d1904204c1ec20095c20493806c02c340161900f0c00a85c02c2a012130178bc04c520251b022524092820493d0249d0124d80d26a099340542f01e1480909a0484a0242301e114230880483d076b502f1b81d8d53746605e314d8d40132ba0694d044a481a514112820993d054370321a8190cc0a86206c2e8121700909c0d84d024260361280f0920784807423036114230880484203c208121001307a05c5a025a4812d041b4640995d04caa8265341328a068590342881a0b411adc06d6d06e2c81b1441b68409a6d04d3281a974134aa0896a034b481a5980d2c206956034aa81a4f40b0d40586601c3101a158110ab3405406c270221080d07a0882a04c1301b5b811ada06c6906e30836d08134da06a6504d2e8269540d2dc0696d034af01a564112a406951044a801a538112840693d0449501a4980d0dc0886d05c3600e1780b0b40385206c270221080d07a0882a04c1301ed80112c00786803c300161520c04807b60034b60225800b0c8f702403eb701f5b41b8b20bc5103da102e9b6624ca0ba5d9812a8225a4112c20695503c9e81e1a80f0d20786805c3300e1880f0c20386005c2b01e1540b0a80d84e03c2101e0f40f055050269722f00f174154640395e01ca7022164110a20584501e2c812d64096a20aa3201caf00e5380b0ba0885902c2a822144078be03c5e01e2e80ed6c076a603b4b025a480ed0c076820aa3201caf80e574072af2d15501ca780e5340728f2c1450549f80e16c110b20385701c2980e1440708e058450541f8220cc110360401702e2d81714c0b4be05a570652781657c0b2ae05953044a782250c112560892702c2b8161580b0aa0584f0242701610c090840583d02c158160a80b04e0c82602c0f8220780b03a0385c7901200e1b00f0b00785003db00225800b0d00786001c2e4100900fadc07d6d06e348371840f6852926d84932ca09764e4aa0696d044ac8225440f27a0b86e03c3680e1b0170bc0585a03c2c8161600f0a40785103c280361380f0840783d03c1540c0980b8be05c5e02e2e816d6c096b205b53025a8816d2c0b6860595f064ae81655c0b2aa0594f064a681651c0b28a0c93f02c2f80e1740b09e0584b02c2481610c110820d83f0441982206c1902e03b4f01da580ed0c0729e039470249f8124dc0709e0384b01c238120fc09076048330440d82205c0f68403a5e02527012908072bc03956054a700e4b811052088190440a80ed2c0768607a3201ca780e51c072860a93f0549980e13c07096038470441f8220cc11036088170440980f16c078a607b4201d2f80e95c1549e0395f01cad80e55c1129e089430449582249c070be0385e01c2e80e13c0909c0384d9202600e114070860384201c1e80e0b4070560382a01c13c8c0980704b2202401c0f8220780703a04c5801dae012d60196a803b50 15 32767 6 63 11 2047 21 2097151
def cc_24_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e893c066c348168040fa19b6fb6c06912d105943ab5d5506aa0144424513ea85798a4294411746271c4a106ca0c8413182408480049208040430002 0x4b4c04da402ad100968003a3001da6026d202168803b4003d24574512bc8b75c45304daf80ed78136b605b5a04dab816d58136a603b5204da7812d381368604b420349f01a17c130b60685704c2981a13c1308606815b8a2ddbd14c214bf6d25e0352ddb0968214af6b25603529da89481f49f6924e03521da090a1847b6615fb10abd8053ebe27a0692f1b09682649eb624a0685f0842d81a15c210a60684f08421c300c413036068170242e0321300f0900a84403c2040409017ac40bc5d0752e83a936b248a0694d044a481a514112820d93d01c370161a80b0cc0386206c2e8121700909c0d84d0242602a1280f0920784805423036114150880484203c208121001b07a0d82a80013548d400f6800694c044a055c1300f090fe04403c203f4092a24800bc5a02dad540902aa27afe13501c1e8360b417ad40bc5da79a802e936ac48a0694d044a481a514112820d93d01c370161a80b0cc0386201c2702e134070980b84a03c2481e1201708c0d845aa02200e1080f0820384006c1e8360a9f804c089407d8223e80900949a04a450251e8128d6a227afb13502415012098096ba04b5502526d4891411292049410249d0124d8070bc03852024268121280908c07845a802201e0a9f204c06a4f0352581a91c0d4860994f04ca38264f40d25e0692703c2781e12c0f08e078430341781a0b80f05a0781b03c0d01e05c1302d4f45203daf812d6c0f6ae04b53a612fd1c95e6c49a04a3f03d1b83657c112b60d957044a98225040927e0693d03c9d81e4e80f26e079360349ad384d0112560d92703c2f82a1780f0b60785703c2981e1480f09a0483f0341e81e0ac0f054078277c013013140132680386c01c2e00e140070b80ec5905e28d30d08174cc0ba5604cb68265940d2ba08959034aa8225441327a0386e05c3680e1b00b0d40586694032832190070c40385e05c2e80e170170b40785903c2c02e15a960aa0c85401c2901e144070a12004e8e0210260f68c2d94116002c340161900b0a8058347401201a531ce04804c60a41b6012d82882d80896004c9a4f41b00f0c00a85c730120161100b04808d6ca31300161a00b0c8058447180a01a9700d4a5442320342b50c1540b094058468f81f46c0c80d05a05834a09b001a5b00b0d00586402c2a3880900fad80395c 15 32767 6 63 11 2047 21 2097151
def cc_24_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xee87dc07b807700ec09d803b0075c1eb81c44f56ce2e0c389697ac24509f9b971c6e00e391c64b6b16128ea404393c7104d4399c322c4401444f0022 0xbfa2801e9001d26807b4cbd92e00e540110a0098240462e5f0d4af44620395e024ac80e548092a20395001ca75e45240728578141bb82f022166ec0a408851044280261341308a0983dca1ade40d4f186838a25f01d2f62096c0b4b58525702d2b60094c074a57e23f03d1f5f48cc0f465751560249702617c110b609857044298261341307e088330440cf70d6fae6a7d1341e712fef495f7247fb715f044aded855c112a7a414d0849f8224cc1125607127d982febc178090b7ae05ad502bea4158090a7a5052d202683a0ff4007c04833868190120ad7805596027ba0130329300d4900aa440352002f588178ba03a6e02d35016998074c404a4e075268129301549406a490352402a9181f48a0aa440252101a904094800da3d074ae83a536e428a0f93d07c96d784940d09a08849034228221041b06207b480852601a9202148806a40ae89201a130110800bd6a05e2e82ed280f69003a6e02d35016998074c403a4e05d2680e9301749406a490352402e9181f48a10a4401d2101a904074800da3d05ca6dc05141f27a0f92dae09281a1341109206845044208360c4078bc04b49025a080e5780729c0385d0342a81a1340b0920684502c2080f17c078bc03c5d01dad80ed4c0769604b4901da180ed04072be0395701ca780e5340728f6e1450549f80e17c070ba0385b01c2b81a15407096058490341f82a0cc130360681702e2d81714c0b4ae05a5602d2a81693c0949c05a43025210168f40b2be0595704ca781e4f40b25e0592d02c938264940b0be0585b02c2981a13c0d0860582702c1301a0940d0360681702e2f8171780b8ba05b5b025ac816d4c096a205b4b02da181657c192ba0595702caa81653c0b28e0c93f0649681614c070a20584f0342681611c0b08a058430341f8420cc130360681701e2d80f14c074be03a5e01d2e80e93c0949c03a4301d2100e8f4072be0395704ca780e4bc0725a0392704c9280e16c070ae038530342781a10c0704e038260341281a06c0d02e04b5f01daf012d6c096b404b5702dab012d4c076a404b4db38afd9055c0927e0493d0249b83e4d41f25a0685f06c2d81a15c1b0a60484d06c1082606c0d02e04a5f01d2f01296c094b404a5702d2b01294c074a404a4d0251e82657c132ae0494d03c9e8124bc0925a0492704c9281a17c0d0b606857034298121040d062048270241301a0940d0360681701dae012d60196a803b500762c82f144074dc05a6a02d3300e988074bc09a5d01d2e0269680d4b206a5805d2b026954194a803a520352880e942ce49c09a4204d1e82e598172ac0686d0343281a174110b206855044288260c40d8d804c6007db6012da00b6c804b60034360361800b4d005a640343603b1a41d8c36526e04d368429b00b4d406a6902d34016998134ca05a6404d3101a9840d4c003a5e02d2d016958074a56424e04d210268f4172dc0b95e04c3701a1b40d0d80886903432d8c188110c2108600342e81a1541306207b60085360169a00b4c806a60076b502f1b81d8d56146605e3102a9b8134d40ca6604d3101a944094a004a4e04d268129301349406a490352403a9181348a10a440252101a9040948009a3d0342e81a1341109206845044208260c41f8b60fc5303daf81ad6c0f6b407b57065ab01ad4c0f69e0fb4e035a181ed080f4be07a5b03d2b81e94c0f49e07a4303d1d81e8e80f26c0685f04c2d81a15c130a60684f04c2181e0ac0f054088290341381e0980f04607821 15 32767 6 63 11 2047 21 2097151
def cc_24_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60ee4de8de0da2d05ce1c459b59818888808237a46896806425e33f03c1344321285242240167160160122120028001 0x131801f6c00696ccf036013180094c00896002434012183340b99805404c2600e540110a19b26801d30016953342c98b154024a800e9b00b4b00aa50c30b6660550098a20ab6ecf9b5674d98156c40eb4e075a16709980947c0495d04494e641b8090d59706602431012174130b80e84e024210120a4090500492002d3400e9800f49805a3c05d1c02e8d00b46195134c79a00129000b4618e34001ca800e480110418d45002d3400e9800f48003a3cc991c6488d0074619113401ca00220c0074a18f244c70a2635148074bc03a52bf9268128e80946d7a1560249b0124b8110820483d0241d0120d80d06a098340440c822143124d003a6002d2a62c553062a98936c02db25e4990072780492802d2c610940098c18736001d36016963044a18616c04c36610d43062b803b6cc11b25e0990092b98114c02c9e012490110300e944 12 4095 5 31 11 2047 21 2097151
def cc_24_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa09c9af6e96dc0d80f917f0c5dadba5c1451a802c91c92011c222453d1e6cb6d709a81b386593895750c79ecb35a0498851088c511801b2006c0003 0xcf03600e1737e07803824e6a310131801f6d20fb61e59a082a9b8154bdc916e034b6f185b0112d206965e20b1022584112c00995d04caa826537860ddc206de00360161a8090d20486802c336741940b0c9be06202430812180070bdb505dd882e0161680b0adab05502c2a00e1481309ba103e8c819670096ea0480ac5e03e290128d811292079410249e8124e80926c0693504c9a02e178090a40484d0242501e1180908a128440241eeec1b0090d0058640243002e1700b0a80783c07e356f1140156dc0fb6add1b302ad88132ba0994d0349e8224e40d26a0893105c370321a8190cc0b86204c2e83a1340f0980783e0741e81e0f01d074048390241c03e0d81d06a1283403c190120c40906004c5a03d2481e904214620995d04caa8265341328a068590342881a0f411adc06d6d07dac81ad442168209a6d04d3281a974134aa0896a034b481a5980d2c206956034aa81a5340b0d40586601c3101a158110abb8054034268420f8110640882a04c1301b5b811ada06b6907db0842d04134da06a6504d2e8269540d2dc0696d034af01a564112a406951044a801a5340d27c089320449501a4980d0dc0886d0543600e1780b0b403852034268420f8110640882a04c13013180112c004868024300161533404804c60034b60225800b0c98b024026b70135b41d6b20ab51025a082a9b76a4ca0aa5dda12a8225a4112c206955024a68121a8090d2048680543300e188090c2038600542b0121540b0a80484d0741f0120c80905599026d922f00f174174620395e01ca7022164110a20584501e2c81e9640f4a20ba3101caf00e5380b0ba0885902c2a822144078be03c5e01e2e80e96c074a603a4b03d2480e90c074820ba3101caf80e574072afb115501ca780e5340728fb014505c9780e16c110b20385701c2980e1440708e0584505c1782208c110360801702dad816d4c0b4be05a570651f81657c0b2ae059530449f8224cc11256089270242b816158090aa0484d0241f81e0f80906604832024158120a80904e0c8260240f8220780903a0385cc301200e1b0090b00485002630022580090d00486001c2e66009009adc04d6d075b483ad8409683ad26dce932eb0977564aa0696d044ac8225440929a0a86e0243680e1b0150bc0485a0242c812160090a404851024280121341d07c048320241565c098098be04c5e0262e81696c0b4b205a5303d2881692c0b4860595f064ae81655c0b2aa0594f064a681651c0b28a0c92f02c2f80e1740b09e0584b02c2481610c110821082f0441182206c1902e03a4f01d2580e90c0729e0394703c9781e49c0709e0384b01c2381e0bc0f056078230440d82205c0968203a5e03d1f01e8c8072bc0395605c9f00e4b811052088190440a80e92c0748604a3101ca780e51c072860b92f05c9180e13c07096038470441782208c11036088170440980ed6c076a604b4101d2f80e95c1747e0395f01cad80e55c1127e089330449582249c070be0385e01c2e80e1340707e0783e01c1eea00f00706a0383301c1900e0b4070560382a01c13e9c0980704ba602401c0f8220780703a04c5f0262d81315c098a60eb5b075a9812d2c1b69204b43025a082697c134ae04a4f025238268fc0d2be0695b034ab81a54c0d27e069330349581a49c090be0485b0242b81214c0907e04833024158120a80904e0982603dac00e9700f4b00ca5401d280131800f6d00ea6c02d340169900f4c1a206c0443001ed680f4be03a5e03d2d8169680f4ae05a5603d2980e9480947ba315fd08ab81e4f40f25e0792d03c9383a494210be0885b0842b82214c0f0620881b0840be6c1b00b0c803828 15 32767 6 63 11 2047 21 2097151
def cc_24_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x83c10119c4fb8806c92d805a23ad1d5886b101524261142285e98b2296011ac62e1c581088a10041a18320864008120f0412301c2028405000028000 0x36d7fe86bc04b5bf99ad036d5fe46ac04b53f89a9690d37de4b7ed25306d1dfb08e40946768231f50aff9855fca29a0493f2389e8264dfc226bdf12f0342f83616c0d0ae0d853d202081a0bc1b0460981b0340b81e130190780483805c1a0120c32a0480ac62055a683e9341f47bdd235074ae81a4f411272069350449880e1b80b0d40586601c3103a1741d09a0784c02c1f03a0f40b0780b83a0241c8120e01706c0e83505c1a0160c809062048300741565009bac8a004b500349e0224c3b607804838c901a0120c322049d5340055ad750d00094b5d912dc909283a1340705a0ac6ae9a2802ad341547bda235074ae81a4f411272069350449880e1b80b0d40586601c3103a1740707c0a83d01c1e02a0e809072048380541b03a0d7b0068038320241880e0c01d05590026044a063c1131c04804a4d025228128f40946bd513dc789a8120a80904c04b5d025aa81e937ac48a0894903ca08124e80926c0385e01c29012134090940784602422f50110090558d0260352781a92c0d48e06a4304ca782651c1327a0692f0349381213c0909604847024218120bc0d05c0482d0240d8120680902e09816e9a29012d7c096b604b57025a9f4097f964afbc24d0251f8128dc212be0895b084ab82254c112820493f0249e8124ec09274049370249b01a4d7a42680892b0849381217c170bc0485b0242b81214c090a40484d0241f8120f4090560482a02413e300980f8a00993401c3600e170070a00385c07dac82ad47a06820aa660552b0265b4132ca0695d044ac81a554112a20994d01c3702a1b4070d80586a02c336b0194190c80386201c2f02a174070b80a85a0242c812160150adcf0550642a00e148090a20385004c26e8c0fa38065ca16ce28b00121a00b0c80585402c225f00900d2997b02403e30730db0096c1c816c044b00264d3820d80486005c2e5e80900b08805834046b6728d800b0d00586402c225dc0500d4b806b52e411881a15b8e0aa0584a02c2301a0f74405d1b02202c227151800d2d80586802c32016152ec04804d6c01cae0131800b0c803c5903d2c81e9478246205855 15 32767 6 63 11 2047 21 2097151
def cc_24_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x910090c190c08d8d85a07b2a76146e2063e9610b5a5b535c4c5c459b44843d1e3b08335f2d582c4424de248122c7220319a2112210040fc10e4608d60785001e 0x2e09005b4b026d0c05a4b02690e0023302653c0994e7fc4fdfe1337f44bdfc1230261380381e02b16c03c5302ed6c03b53824d0c03a5f00e97a0824f01293a0724301290a0623f01e8fa0523301e8c80395e00e4b80385f0261740885b03216809857032158098557ec1500984f02210c0983f0220cc0882b0160a40881901716c03c53016d6c03b53036d0c03a5f01695c0ca4f0328fc0395f00e5780695d01655c0595500e54c0395201a53c0894301a4fc089330224ac0892a01a49c0c92601615c058560161540584f012138058430121080583f01e0f8058330160c80582b0160a8058270320980381f00e0780381d016d2c05b4301692c05a4302a8cc0594f01651c0993f0264bc0384f0161380384d00e0fc0383300e0bc0382300e06c0381a00e05c0981600f16c03c5300ed6c03b5302ad0c03a5f00e95c0aa4f02e8fc0395700e558059557e05500594f01650c0593f0164cc0592b01649c0385f00e1780385d00e13c0384300e0fc0383300e0ac0382a00e09c0c82600e05c0581602b16c03c5302ed6c03b53934d0c03a5f93095e4824f9088fc0395f8445740895b7dc56a401578f855a3c15584c5500d94f02250c1093f0224cc0892b02c49c0385f84817a1105d02a13e1004e00e10da504202e0fe0f03e00e0cd2103200e0acbe02a83409dfa02602207df901e7dc07403c5e01e92407a4100e5780394e00e1740685501a1340584901a1140584100f17c03c5e00f17403a5b00e94c03a4b01e92403a4300e9040395f00e55c0394f00e534039477d45140b92f00e17c0385d00e16c0385701a1540384b0161240682f02e08c0981b01a05c04b57016d5804b55012d3405a5b01694c04a3b01e8e404a330128c40595f01655c0494d0124fc0493d0124dc099350264bc0585f01616c058530120dc0483601a0d40682f01a08c0681b01a05c04c5f01317804c5d01696c05a5901694c07a5101692c05a4301657c0c95d01655c0595501653c059470324f40c92f01614c0385101613c0684d01611c0584501610c0682f03608c0981b01a05c03b5f00ed7803b5d00ed3403a5b00e94c03a3b01e8e403a3300e8c40395f00e55c0393f00e4f4039370264d40992f00e16c0385700e14c0383700e0d80683501a0bc0682301a06c068170129300ca4802e91004a4000f1b805c6a01719803c6203b1740ab620129380ba4d0129300da4a01692405a480369180ba4502e91004a4201690404a4002a8f40e95d03a535e414503e4f40f92d7c04940e85101a0b40882901a0940882101297004a4c0369200da44012901e314401a0b00882000f1b805c6a01719803c6203b1740ab6a02a97404a5c0129380aa4d0129300aa4a00e92403a480369180aa4503691004a4200e90403a4002a8f40e95d03a535e214502a4b5ee12503a1440682d0220a40682502208407a5f00e97807a5b01696807a5701695807a5300e94804a3d7ac57de815703a5340792f01e4b40792703a4940685f03616c0685703614c0d84101a0f40981b01a05c03a5c01e9600ca5400e94003b6e016da805b6600ed8803b5e026d7403b5c026d6804b59012d600ab56026d540cb5400ed4804b5100ed4009b4d03e9640aa517ac8e409a3102a5980a95601a1b40686501a1740885901a1540885102610404c6c01ed800ea6c0169a005a6401e9800686c03618005b68016d900686c7a4db809b6d036db005b6a012da404b68016d9809b65016d9009b62012d8404b6000ed7805b5a016d5803b52026d340fa6903e985e82390268c40a96e02a5780986e01a1b40686c0221a40686579c188088610361800685d01a1540984101317c04c5b01316804c5703315804c53012d7c04b5b012d5c04b53012d2c04b4a03a96c0ea5301292c0ea4901290c04a410128ec04a330125180685f02616c0685702614c0483b0120e8088390120dc048360120cc0483101a0bc0982302697005a5802e95005a5000e50009a5c00e9600da5400e94004a4c78c49009c5f00f17809c5b01716809c5701715809c5300f149e425b78894c09a4b01e92409a4301e9040494e01a17c0985b01a15c0985301a0bc0982301a05404c60036db004b68016d9004b6002f1b809c6a03319809c620271740fb6a012d0807b4002a9b80fa6a7809980aa6201293809a4d01293009a4a01e92407a480269180fa4503691004a4201e90404a400261440683d01a0b40882901a09408821 16 65535 6 63 11 2047 22 4194303
def cc_24_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x830106020c04180830106020813c147800f001bc9329450548080c8e121c1c9e1f683c086c30b880f201818282038605080a00140020204000218001 0x8685321914400ed3c03b4e00ed3405a4b01690e1e23b8748cc0594b01650e1c13b86c4ce1812301613c058470260fc0983d0260dc098350260bc0981f02ad2c0ab4302e92c0ba4302a8ce1614f85451c0a93f02e4bc038470161180384500e0fc0383300e0bc0382300e06c03817016d2e3a34301692e382438a88cc0994f01651e2613f8804be1f04f85c13a1404d02a0fc0383302e0bc0382300e06cbf01a83805dfb01600f17c03c5e00f17403b5b00ed4c03b4b012d2403b4300ed0403a5b00e94c03a4b01e92403a4300e9040aa3300e57c0395d00e55c0995500e53c0394d00e51c099450264fc0992f00e16c0385a01a1640385700e1580385300e1440384700e1180584501a0fc0683301a0bc0682301a06c0681700f16c03c5300ed6c03b5302ad0c03a5f00e95c09a4f0268fc0395700e558069557e05500694f01a50c0693f01a4cc0692b01a49c0385700e1580384f00e10c0383f00e0cc0382b00e0a8038270260980381f01a0780381d00f14803b5300ed4803b4d02a96c03a530128ec07a390128cc04a3100e57c0a9570125340493f0124f40493702a4d40e92f00e17c0885b02a15c048410120cc048310360bc0882302206c0d81702b16c03c5300ed4803a5300e94807a4f01293807a4301290803a3d00e57c0b95703e53c0793d01e4bc0792d01e49c0b92500e17c0885b02e15c0d84f02210c0783101e08c0582102206c108170269780aa4e02a9080ba3e02e8c80995e00e4b80985e00e1740a84e00e1080b83e00e0c80381900e06003b6e02ad780ab5202ed380bb4200e9b803a3e00e5b40396a00e59808965838590059390224a40386e00e1b40986c02a1780385202e1380384200e0a4038280220780381d0320720405400e942020540160800494001e4c00392080415004a5001e90004a3c8308e20b2340128c20a13480019004a5002a511ff064012d71fe06401e9000b9347f419007b4c7f0192031408104a2021248040900a834 15 32767 6 63 11 2047 22 4194303
def cc_24_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc9e9d5809e0007335cc06635902620980260017435c055c55605580560158056013883660d803504d402540940240490024008821240012 0x3c5f01717803c5d016d6c05b5300ed2c05b4900ed0c03b4101696c05a5300e92c05a4900e90c03a4102a8cc0595f01655c0394f00e534039470165140a93f02e4bc0385f0161780385d8fc1700384f00e1380384d00e0fc0383300e0bc0382300e06c0381a00e05c0c816036d2c0db4304292c10a430368cc0994f02651c0993f0264bc0384f00e12c0384a01611c0584601610c0683f01a0cc0682f01a08c0681b01a05c05c5b01b14c05b5b01ad4c0db4301a97c05a5702693c09a3f00e57c0395e00e5740694f01a538069430225080693f01a4f8069330224c80692b0224a80692701a4980685f01a1780885d8f41700884f00e10c0883f00e0cc0382b0220a8088270260980581f0160780581d01716805b4d8dc9063b2398cc8c40993d0264d40585e02a1740a84d02a0f40981a02605805b5a8d8d0a3924e8cc90805a3d0264b4099250161780b85d02e0f40b82d026068098160169522f0240169522e024868130038408d0490038288b4092030240169623225000e0a2020248040500392c8bcd0a2e24286853a2d1428a40f62502d8b0076020158dd14a363528d497805a5a01695a332528a05362413d8844b6311258601780a85d00e1040383102a0b40a82a00e0a4038288c00980a8258ac0900382102a06a000168a409005c5a026d7805b5a016d5809b528a0906272398848c40995e0261780a85d02a1340a83d00e0e40a83500e0c62502400e0a222024016d6a2434202697805a5a01695809a5288c93a212420265780985e02e1740b83d02e0b40382902e09403821016d640ab5102ad240ab410169640ba5102e9240ba41026574059550265340994502a0f80383202e0b80382200e06809816 14 16383 6 63 11 2047 22 4194303
def cc_24_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf993ec1fd80788af005e003be0f50bd6518b86d50cf6d9e81332a6214c018daaf0adacd3541678cc91947328814e0c96192a0a405354c3eb02b48015 0x1318012b6c01ed8004a6801699005a549685b22405001a09004c6003edb004b68016d9004b609645b2230509709b004a6801699004a6000e97005a549605b2210500220a0068240165500681401651005a5a02692a5a2320165680595601652a5913e9604c80682d01a074068150275b80cd6d0271a40ec61016da807b68016d6a5e3420269b812a6d04a9b005a6a01e9a405a6801699809a6501699009a6201e98407a6000e97805a5a01695803a5297493a5b2420265ba5716c0261b80986d0261780985902e148098518801400683d01a0b40882901a0940882100f17c05c5e00f17403b5f00ed3c03b4e00ed35f834c01696c05a5300e92c03a4300e8ec03a3301656c0595300e52c0394300e4ec0393302a48c0585f01615c0384f00e134038470161140383f00e0f4038370260d40982f02607c05c5b01714c05b5b016d4c0db4301697c05a5702693c09a3f01657c0595e01a5740694f01a50c0693f01a4cc0692b0224a80692701a4980585f01613c058430160fc058330160ac0582a01609c0982601607c0681e016075f801c01717e5445e7e517405b5b7ccd669c353a68d4405b4ba64d0c05a5b5b096696253a5094405a4ba4c90e7623302657e7115d01655c5215503253e6d14d01651e6514597c4fe5612f01a17e5505e8481740684f9541380584b950126400438f810a3c04184c1000683f6d80cc0682f4c808c0981b3180680681703005805b6800ed823116401a4f0089309480f00383882c0d00383082809003a3c8c01922c05400f14803b5200e97804a5a01295803a5292c5364713d93c4b60b12502a1740a85a02a1580d8558ac150088410220c40482d0160a40482501608403d6200f18803b6e016da805b6600ed8a4a25d9189364323d9448d40a96d02a5a80a9660365962a1640225440894101a4f40893901a4d40893102a1b80a86d00e1440485000e104078400120f80a83d0120f00a83a00e0e4038389400d80a8359380d00483200e0c40383002a0aa090260360780a81d0171a40ac61016da40bb6100e9b803a5e01a5b4059690165940395d00e56803956016554059540161b80386d0261b00385e00e1740985c02a1380384202e0f8038320160780381d8a41522816400e1600385001e1000483c92c0d22716401e1300783c00e0e00e83400e0c00ad6a00f1b805c6a01719803c62928d464934990cd040996d02a5a80a966026596261640265740694d022524069450225040986e0261b40a85d0121700484e02a1340484c02a1280384900e1201184602a114118440121080384100e1000f83e02a0c80c81e02a076250548905900485000e120038400120f24703488c5900485c0121300384803e11003840888152211640120f0038389100d00383002f1aa4645200edb805b6a016d9803b62914d7a433520265b40b96a02e598099658805900994d01a4f40893901a4d4089310261b80986d03a1780b85202e1340784c01e0f80b83d01e0f00b83a00e0e40383804a0d80b83504a0d00783200e0c4038300320780b81d01717803c5d00f16803c5901715803c5500f14803c51012d6404b51016d2403b4101e96407a5101692403a410265740995500e5340594500e1780385d00e1680385900e1580385500e1480385100e1380384d00e1280584900e118058450161100384200e1040384001a0f80883201a0b808822022068068160175b803d6d0171a40ac6101716403c51016da40bb61016d6403b510269b405a6500e97405a5500e5b80396d00e5780395d00e5700395a0165640595801a5380894201a4f8089320224a8069260161b80386d9041b00385e00e1740a84e00e1080b83e00e0c80382a0260980581e00e07403b4f00ed2c03b4a00ed1c05b4600ed0c0aa4b02a90c03a3b00e8cc0b94b02e50c0393b00e4cc0a92303213c0c84700e0fc0383702a0bc0b81f 15 32767 6 63 11 2047 22 4194303
def cc_24_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x93091e223a0c701869f09120c1bf49636ec6018c031805c9a9c7538026c14a0e7870ee09dc03b807604ea09b48309845707848d47198433005058028 0x1314004b4001e9000385001318007b600129a004a609fc9727e25402a1400682400ed300394002317808c5d9cc574541559bc536681459f01780885d00e1380884900e1080884100e1000881a9ec05804b5001e9400395000e50004c5002a5400494001318007b600129800aa500125a0049609e4572781540224b00dd6e0375b6924620131800bc52a40d8807b6002ad4a8f26ea389b68c26c0169a804a690129a005a66a2899405a64a1c98804a6101298003a5ea189768325c01696805a56a0895405a5400e94a7216d14c5966e15d99c5566414d9784f65b12da004940a86e02a1b40a85e0361640a8520361462a0500421040d83101a0b67d02a0220a67a0289dc0980682501a0900882131c0680e01601314007b509d49b005a649d097004a5802695004a509885325a13c9604b27302801a09005c5b01716805b5b032d4c09b4b012d2409b43012d0405a5b03294c09a4b01e92409a4301e90672233016558059469804fa5712e01a17c0585b02614c0684f00e1340683f0260cc0682f02608c0681500e1027026c01699003a5c0329500a8509bc0a00682402717c09c5e03317405b5b026d4c0ab4b00ed0c05a5b02694c0ba4b00e90e6e2330165180385f00e1780385d00e13c0384e02612c0884900e10c03842022104bf04001a0fc0983301a0bc098230221026a1400221426c26c0169926b25c016952691240361826802801a09005b4b016d0c05a4b01690c0da3301613c0584e0221340883f0220cc0882f02208c05c5b01716405b5b016d4c05b4b016d0c05a5b01694c05a4b01690e672330165780594e01617c0585e01616c0585901614c058520221466605001613c0584e0261340683f0260cc0682f02608c11c6c01318007b600129a005a640169526216c8a01400682401ed800ea6c0169a005a6401e9826116c89c1400595401a05005b5a026d2805a5a01695805a4a9884c6611299604840683d01a0b4068250275b80cd6d0171a804c6801716809b6e046db411b6c016da804b69012da005b66026d9405b64026d8804b61012d8003b5e016d6805b5600ed4809a6903e9866424198c8e65b2310265ba6016c0261b80986d0261780985902a148098518981400684d01a0f40883901a0d408831 15 32767 6 63 11 2047 22 4194303
def cc_24_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x95d5290a18ec1087438c8818a1b0c2533a9e2104e18a02e0c5a08a83138626824d007e70fc01e843d007808d4716902c04560870f09920d180260001 0x5c5bb0114c05b5baf8d4eb634303297c05a57ac893eac23faac57eaa15eaa457405957950554089537dc5480d94f02250c1093f0224cc0892b3284a81e12705049805857a9c15a5405503613ea604e01610dae0420420fea503e0160cd2a0320160acc402a03209ea102602207e9f01e7dc07407b608ec14005d6e0175b405c6a0131a005c5a016d6805b4d0169a698261a489069d239a1c8c40996d0165940995d0165540993d0264d40586e01a1b40585e0161640585201a1463a05001a1340383d0260680681601316805b5a01290407a3901e8c40493e0121340683d01316804b5b012d6804b4d01696c0aa5301290404a3b01e8e404a330128c40a95f01655c0493f0124f404937a6c4d40e92f01a17c0585b02a14c0484d0120fc0383d01a0bc0d82302606c068170175b803d6d00f16805b6e00edb40db6c00ed3405a6902e98405a5900e9440ba4102e8e403a310325b40596500e5740595500e4f40c93500e1b80386d00e1780585900e1480385100e1400383d0220e4038310320680c816a44d4007b4801297004c608e414005d6e0175b405c69a6118405b6a016da005b5aa40d0805a5aa5c93a872420168f40996d0165940995d0165540992d0264940586e01a1b40585e0161640585201a1463805001a0f40382d02606806816016d6807b4201696804a4e0129080792e01a0f40682d01716c0bc53016d6807b4201696c05a5a01e93c04a4e01e90c04a420168f40b95f01655c0f94f01e4bc0792d01e49e9512501a17c0585b02e14c0684f03e10c0683d01a0bc0382d02606c068170175b803d6d0171a40ac6101716403c5100ed680ab420169b803a6d0429b00aa4e00e90803a3d0325b40596500e5740595500e4b40c92500e1b80386d00e1780585900e1480385100e1400382d0220a4038210320680c816a44d8004a6801699005a548dc1400682401695006824a4518005a6801699005a548d8140068240131b005c5800f1423505000e1300884001695003c5e01716805c5600f14a7015d9ac5567414da345140384d01212403845012104c901a04c05a8926ca2c5b234040a249b003a5c016952881248cc1400882800e09004c6001ed8004a6801298005a5402a1427f0289e4090038280221028545e00f1767515d15c5540394da105140385e00e1740384e0221240384200e104038403200681201601358004c5001ed4003a6c01296004a500361827e0289e009005a549a8550049248c8140038240400527426c0169a005a64a0498003a5c016950561649a4552310500220a00682403c05003840 15 32767 6 63 11 2047 22 4194303
def cc_24_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x80db80817d8c7c45794c79017900749268b06880670665c55ca55c805b0659c559c057c84ea544693c2133e1310b25ed1e9d175d170116c114890d5d0a4c0029 0xf1a80ac5202ad7803b5200ed3403a3d0328d40396e00e5b40596500e5880393d01a4d4039310324a80c92600e1980586502a1780585200e0d805835afc0d00582a0320980381e00e07403828016da003b600224e0069340704900485c01e132bd03c0160e2a40340160c2a30240228f00485c01e1300482c01208003a5e00e9480994d0264f40992d01a4940685601a1540682e0360b40981a02605805a3c00e97805a5a01695803a52ad4536b113dae04b6a41250361740d855022104088310120b403829012094038210360681b01602f5880ac6200edb805b6a016d9803b62ad0976b024dab48f6bc23502a5b80d96d0365940a9620225440894101a4f40d93a0224e408938aec4d806935ae84d0089310364a81a126aa01980d8650361740485c0361340784c0120f80d83d0120f00d83a0160e405838ae40d80d835adc0d0048320160c4048300360aaa202602a0780a81d0264d00485c0461500784c0120f2b50340121700783c0160e00e8340160c005d6a00f1b805c6a01719803c62ad0d46b3349ab4d040a96e0265b40996502a5880995d01a5340894901a51408941026198098650321740485c0121380c84d0121300c84a016124058480461180c845046110048420161040484003e0f80c83202a0780a81d0264d00485c01e130128440120f2b10340121300584803e1100484001e0f00893801a4d00485c01e1300483c0160e2ae0340120c005c6aac114803b6e016da805b6600ed8aaf35eab4d480b96e0265b40996502e5880994d01a4f40893901a4d4089310261980986503a1780c8520321340784c01e0f80c83d01e0f00c83a0160e40583804a0d80c83504a0d0078320160c40583002e0780b81d00f5b803d6d0171a403c6102b16403c51016da403b6102ed6403b5100e9b405a6500e97409a5500e598059650165900396200e5840396000e5580595501a5380894201a4f8089320224a80692600e1980586500e158058559041500a84e0161080b83e0160c80582a0260980381e00e07403c5f00f17803c5d00ed6c03b5300ed2c03b4300e96c03a5300e92c03a4302a8cc0395f00e55c0394f00e534039470325140a93f02e4bc0385700e1580585500e11c038460161163f0440160fc058330160bc0582301606c0581701b16c03c5301ad6c03b53036d0c03a5f01a95c09a4f0268fc059570165580595501a53c0694301a4fc0693301a4ac0692701a15c068560221563d05402213c058430220fc058330160ac0882a02209c0982600e07c0381e00e07404c6001ed828926c0129a005a6401298003a5c0169500a8500220a00682401717c05c5e01717405b5b012d6405b53012d4405b4b00ed0c05a5b01696405a5301e94405a4b00e90ea823301657c0995d01655c0595500e53c0994d01651c059450264fc0992f00e17c0385e00e1740384f00e1380584b0161240384300e108068417e01000683f01a0cc0682f01a08c0681b0260680681701a05804c5a012d6c04b5a012d3405a5b02a94c04a410128ec07a390128cc04a3102a57c059570125340493f0124f4049370364d40e92f02a17c0585702214c048410120cc038310360bc0882302206c0d81701716c0bc53016d6807b4201696c05a5a01e93c04a4e01e90c04a420168f40b95f01655c0f94f01e4f40792f01e4b4079270424940b85f01615c0885303613c0884301e0c40782300e0840881b04205c05a5801248004a5c01e93004a3c0328e2a42340128c2a31340220e00983401716c0cc53016d6c0cb53a88d0c05a570169580ca4f0129380ca430129080ca3f01e8f80ca3301e8c8059560164b80985f026174058570261540885302613c088430260fc088330220ac0382902206403a5e01293804a4201e8f807a3200e5780392e00e1740385601a1540985402206403c5b00f14c03b5b00ed4c0ab4300e97c03a5702a93c0ba3f00e57c0395d00e56c0395a00e55c0395601a555f815401a53c0894301a4fc089330224ac0692700e17c0385e00e1740384f0121380384300e1080383f01e0f80383300e0c80382b00e0a803827a800980381f0160780381d 16 65535 6 63 11 2047 22 4194303
def cc_24_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xace13e6e607445f858d0b02140c280848309021204240820aeb65d40ba417012c3758602f465c0a93952602346440a880100416e518d4262c16d800b 0xad6e02b5b403c6202b16804c5800ed880ab5a01ed6003a6e02a9b403a6c0169a805a66b94996e426400e98803a5e02a97403a5c02a96804a590129600aa56b8c956e125400e94804a5100e9400a96db485940a95db38556cb14db1c4f6c412db7c4940a86a0361a40a86602a1840a856aa0154108410360c40682d0220a40682502208403c5b00f16803b5b00ed4c03b4b00ed0c03a5b00e94c03a4b00e90c0aa3300e5580394600e15c038560261540384b00e1280884900e11c0384600e10c0384101a0fc0983301a0bc0982301716403c51016d6403b5100e9780494e0125080793e01e4c80385a00e15805855016150058190171b803c6db711b003c5e00f17405b6902ad8405b5900ed440ab4900ed0405a6902e98405a5900e9440ba4900e9040396e00e5780395c0161a4058650221840385a016164038560161540585400e1440384601611405c59b6514405b59b5cd4403a5e016156d956cb5d5b2d526c01699003a5cb50952d312402717eda45e02717405b5bb60d4c09b4b00ed0c05a5bb5894c09a4b00e90ed223300e5780585b0221640585702614c0885101611c058460161140683f0260cc0682f02608c0585c00e54004c6801eda009a6c0129a2d026401298003a5c032952cf12400f16c03c59026d6c04b59026d4c04b5102ad2c03b4302696c07a5902694c07a5102e92c03a43b388cc0395e00e538068570161540984b032128068470261180384301a0fc0983301a0bc0982301a05404c5804715007b5803299004a58b3095004c5800e97007a5803a95003a5002b5b809d6d02b1a809c5a01316003b6e016da805b6600ed8803b5e026d7403b5c026d6804b59012d6009b56046d5411b5400ed4804b5100ed400fa59026946cb241b288e6c423102a1a809869026198098610261580985501a1340683d0220e4068350220c404c5801ed6012b5403299004a58b2095003b5c012d600fb5400ed4007a5801316007b5800e9b005a6400e97004a58b1495003a5002f5b809d6d03b16409c5102eda809b5a01ed62c734200e9b805a6a01699803a6200e97809a5d00e97009a5a01e96407a5802695812a5504a95003a5201e94403a50b1893ac424202e1a809869026198098610261580985501a0f40682d0220a40682502208403c5fa7d17a1145d02ad6c03b5302ad2ee734900ed0df134102e96c03a5302e92ee624900e90d6a241b788cc0395fb74576db157b445540394f1c853409947b34516c913fb0c4beab05baa816aa905901a15e5505600e14e1105101a11e55046a9c1140683f6dc0cc0682f4cc08c0981b01a05c03c5a02e90407a3901e8c40c93d0324d40385e00e1480383d0320680c81600f5a803c5d02ed440bb4900ed0403a4d0329140396e00e5b40596500e5880394d01a514039410324a80c92600e1980586500e11805845b041100b83e0160c80582a0320980381e00e07403b5a02ad0804a4e0129080c92d0324940385e00e1480382d0320680c816 15 32767 6 63 11 2047 22 4194303
def cc_24_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a59890589008747819779df725e6a9f62225d9255a04f59491943573c9b375531972b592a052a00284722971adf139d0c5d0b05080c07c107c003520301000c 0x42d6c10b53042d040895f02256c0895702254c0894d0224fc0893302217c0385e02216c0585a02215c0585602214c038520220fc0783e0220cc0783201207c0481e01207407b4002e93005a4801a91005a40012972fc24c00e92006a4400e9000d82801a09006b5f00ed7806b5b016d6806b57016d5806b5300ed4afd25bbec94c06a3b01a8e406a3301e8c40685f01a16c0685701a14c0483f0120f80483d01a0bc06823c2116811b5fc1cd7804b5bc18d6811b57c14d5804b53c10d4b0325bc0894f0024103a8eeff2390128ceee231b2417eb205b97c15e480537941340483f11c0f41183bbf80e411837be80d4048332f00c56002f4d408c0bd6202f17405b6a012d0807b4000e9b805a6a01699803a620129380ca4d0129300aa4a01e92407a4802a9180fa4502a91004a4201e90404a40026134108490261140c84103e0f40f82d0360a6ec0250360840bd6a02f1740bb6abd4d400bb4a01ed2003a6e0169a805a6600e98803a4e02e93403a4c02e92807a4901e9200ba4603e91412a4400e90807a4100e9000984d0421240984502e1040f83d03e0b40d829ba80940d82101716c0bc5301ed7c03b5e01ed7405b5701ed5407b5300ed4807b4f01ed0c07a4f03e93805a4301e90807a3f00e8f40792602e17c0585b01615c0b85303e13c0f84301e0fc0783b01e0dc078330160bc0782d01e0ac078270260940582300ed7803b52012d3404b4a012d1807b4504ad1004a5d01296805a560129540ca5401292804926042124048410360e407831bd514807b5f02ad7807b5b01ed5c07b5301ed4807b4d01e97c04a5b01e96807a5703295804a5301e49ac705fac016e5e05791814dbc04101e0fc0783b0360e40783701e0cc078310120bc0782d01e0ac078270260940482300f17c03c5e00f17403b5b00ed4c03b4b012d2403b4300ed0403a5a02a8c80385f00e16c0385700e14c0384f00e1340384b0221240384701a1140384300e1040a83f02a0cc05c5b01714c05a5701695805a5501693c04a4e01690c04a420168f40592601617c0585b01615c0585303e13c0f8430160bc0582d0160ac0882901609c0682501608c0582101717c05c5e01717405b5b012d6405b53012d4405b4b016d0c0585f01a1740585b01616405857016154058530221440584f01612c0584701610de003f6e80cc03c5b00f14c03b5a01ed0803a5f00e97803a5d00e93c04a4e00e90c03a4200e8f40392600e17c0385b00e15c0385302a13c0a84300e0bc0382d00e0ac0882900e09c0682500e08c03821012d7c03b5e012d6c04b5a012d5c05b56012d4c03b52012d36c605fabc16e5d05791414c0483f0120f40483b0220e40483701a0d4048330120c404a5f00e97804a5b01296804a5701695804a5300e94804a4d0128f404926b1017ead05b96c15e430530120bc0482d0120ac0882901209c0682501208c0482103716c0dc53036d080895f02256c0895702254c0894f02250c0893d02217c0385e02216c0585a02215c0585602214c0385202213c0484e02210c0484201e07c0781e01e07404a500129300aa4801a91004a4001ed2003a4cbac92006a4400e9001084801a112ec45bba914c06a5f00e97806a5b01696806a5701695806a5300e94806a4f01293806a430129080685f01a16c0685701a14c0684f01a10c0682f01a0b80682dbe116ef7453bd8d6af434204a97ef325e01e96ef225a04a95ef125601e94ef025203e93eef24e01e90eee242b0c17eac05b95815e4205377c13db904357c0f40782f0d80b41282bbb40a412827ba4094078232e808403c5200ed4c03b5200ed340aa5b00e94c04a410128ec07a390128cc04a3100e57c0a9570125340493f0124f40493702a4d40e92f02a16c0685700e14c0484d0120fc0483d01a0bc0d82302606c0681702b16c03c5300ed4807b4200e94c03a5201e93c04a4e01e90c04a4200e8f40395f02e55c0f94f01e4f40792f01e4b40792702e4940b85b01a15c0385301a13c0f84301a0f40682f0160b40981b01a05c04c5801ed6003a6c01296004a500171780ac5d0325740595502a5340c9450324f40c92d016164088510161180584500e9b004c5d00f16404c5500f14403b4200e90ae215db405540a94db50516cc13db204b40585d012164058550121440a84a02a11803a5c01316007b5800e9b005a6400e972e0258b4095003a50b4c592cf15401a0b008820 16 65535 6 63 11 2047 22 4194303
def cc_24_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf38be217c407745ec0bb97f7206cc6d981ad1b580eb00d6019f3700fde86ba0d720ae0153a295c70a85d1133d95b329f5d08d999e23be35482b00015 0x131a004b687281031f03801a0d004c60012d8003b5c016d500a93401eda007a685180c31c02801a09007b6001e98003a5c0169500b9240175b809d6d0235b003c59016da71e361c74d6409b510169a71b261c6896409a510165b80594e0161a8058690161a00586601619405864026184058560161540584a016118058450161100983e7240c80982e51408806b6c00eda011b6400ed831803801a0d006a6c00e9a012a6400e9831602801a0900585c0131a007b6801a9b004a68c5099004a60c4c97005a54c48491c80405100c00682c46c08006c5b00f16406b5b012d6406b53012d4405b4bc5cd0c06a5b01e96406a5301a94405a4bc5490f1123301615c058560161540584b016128058470161180684301a0fc0683e01a0cdc603201a0bc0682e01a08d42022016591c5150022520099440121700484c016591411400224e00993401e1300683c01318004b6001ed8006a600171a70f461016da70e3610169b805a5e0265b40596a0165a405968016598059650165900995d016568059560165540595479c539c414258c4f9401320161b80986d01a1b00385e0261740985cc34139be042c300f93a0320160780581d01716c0dc53016d6c10b53036d0c0895f0225740595b01656805957016558089559985500894f036538089430225080893f0424f8089330224c80885f00e1780885d02213c0484e02210c048420220fc0783e0220cc0783201607c0581e01607405b5bc18d6747353d18d4405b4bd10d0c05a5bbc896740253cfc94405a4bcf490f21233c8057b2014ec6417f1005d01616cc405901615c52055c2c14f0a051b6c13ed104d01612c058479941164c0437980fdbd0335880bd3902301317c03c5e01317404c5701315404c5300f14804b4f00ed3405a5b02a94c04a4b01290c04a3b03a8e404a330128c40493602a17c0585b01615c0a85301213c0484b01211c048430120fc0483d0120ec048370260d40483303a0bc0e82300f17c03c5e00f17403b5a00e96c03a5300e92c07a4900e90c03a4102e8c40385f00e16c0385700e14c0384f00e1340384b0221240384701a1140384300e1040b82f02e08c04b57016d5804b55012d3405a5b01694c04a3b01e8e404a330128c40493601617c0585b01615c058530120fc0483d0120ec088390120dc068350120cc0483103a0bc0e82301317c04c5e01317405a5b01696405a5301e94405a4b01690c0585f01a1740585b01616405857016154058530221440584f01612c0584701610d6102f4dc08c03c5a00ed7c03b5e00ed7403b4d00e96c03a5301290403a3b01e8e403a3300e8c40393600e17c0385b00e15c0385300e0fc0383d00e0ec0883900e0dc0683500e0cc0383102e0bc0b8230175a803c6e0171a805c6600f1880ab6201694404a500129380ba4d0129300ca4a01692405a4803a9180ba4502e91004a4201690404a4002a8f40e85d03a13410849bf41140e8410260b40d8290260940c82102b5a803c6e0171a805c6600f1880ab6ac04d400aa5d01297004a4e02a93404a4c02a92803a4900e9200ea4602a91411a4401290803a4100e9000aa3d03a1740e84d042126fb04503a1040982d0360a40982502a08403c5e00f14804b4d012d2804b4601ed1411b4401297404a5a01695804a5503295004a3a012498108490121040d83901e0c404c5f02f17804c5b01315c04c5301314b01352012d2804a5f01296c04a5a01295c0ca5601294c04926b2c17eb405b99015e4a05301213c0484b0421240484701210c048414d80c40482f0120b40482b01209c0982501208c07a5f00e97807a5b01696807a5701695807a5300e94804a3db2817eb305b98c15e4905301e0bc0682d01e0ac0882901e09c0682501e08c07821 15 32767 6 63 11 2047 22 4194303
def cc_24_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd1e9d6a2168419c16682990640990023438d0234088160868201e887419c437005a476805a0067059c067019815545501492c7ea007c000 0xc585b00896004a1b0058680161900886001615005c6902b18403b5a02ad0805a6e00e9b412a6c02a93803a4200e8f40396e00e57b1506d0161a4058650421840385d0161540382dcf80a40982500e0873b3600129a005a640169532a124ca44933b4600169a005a64016953281240131b00394c01695003c5eb541766c05501a1340884901a114088417300c548021cd09b33606c0361833426c00e97003924ccc0a00982401318007b600129a004a600169532d124cc117803c5d00e5780394ec4c1745705500e1340684501314007b5000e9b004a580129432c124012d4007a5000e5400494001318007b60012980049680125832d15ccb055329250ca4d4326014ca8d4804b50ca094807a5000e5780495900e5480495100e5400394ec9c52403942c945071205d158156d304d9a41140485801318007b600225a0541649a05532306c0161a0058640221800385c0161533c4620131800bc52ce8d8807b6002ad4b3926ece09b73726c0169a804a690129a005a66cd499405a64cc898804a6101298003a5ecc49772f25c01696805a56cb895405a5400e9480a96e02a57b2b126c904931106d0361a453065036186d205d99c155cb04151c0c40982dc880a40982546408405a5b01694c03a4b00e90c03a3b00e8cc0595b01654c0394b00e50c0393b00e4cc0a92301617c0585b01615c0585300e13c0384d00e12c038470161140384300e0fc0383b00e0dc0383302a0bc0a82302e07c0b813 14 16383 6 63 11 2047 22 4194303
def cc_24_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xec81ce2f826ef44de81b4272125be1a6c5375a42b47058d831225d54331e6600cc0184529db434285050221ad629b04c1c6cb0cc319022e1030b0018 0x35e26800e98003a5c03696005a5400e94279064036160068540121000783001314007b5000e9b005a680169900aa600169600aa5001a1b00d8609e01500484001e0c004a5001e90008a38d684d008a380125700794cd684b00485001e1000683c0360c07501401358807c6202adbb5f36aa28d980ab62d749b804a6ad7099804a620368f804a3d0228f00495d01e5375b13d1fc4d40492dd64496bb06a9dc198048510121400784101e1000483e0120f40482e0120b40482c0360a404822012084048203340687401601a97c03a5e01a96c05a5a01a95c05a5601a94c03a5202657c099570265340993d01a4bc0992d01a49c0692501a17c0685bae81680685701a1580685301a105d204001a0c54e0300120bc0482e0120b40681b0260680681701a05ba8452e94d4ba225fe8097804a5be7c96b9c257e6495804a53e4094b5015fc8455f0014dbd04f40492fbb84b78a127db4496de05fad816e7605793414dd10415340c40482f5a00b76202bd800a758027d5c09404823434084cb01b1cc05c03c5200ed340aa5b00e94c04a3b01e8e404a330128c40385f02a16c0a85700e14c0483f0120f40483b0220e40483701a0d4048330120c40e82f03a08c0ac5b00f14c03b5201e93c04a4e01e90c04a4200e8f40385f02e16c0b85700e14c0f84f03e10c0782f01a0b40782b0220a40782701a0940782301e08404c5001ed4003a6c01296004a5000e9b26f1640225634d15400e1b00586400e170088580321500385000f18803c5201314003b6200ed4807b5000e9b80aa6d00e9b005a6a01699b5326503299003a6200e9780aa5d00e9700aa5a01296404a5802a95b5225503295003a5201294403a5002a5980a95602a1b66e06502a1740d859d301540a8517401054c0310260b7510290260951c02102b16c03c5302ed6c03b53036d0c0395f00e5780895d02255c0895500e54c0395202253c089430224fc0893302215c058560221540884f012138088430121080883f01e0f80883301e0c80381f00e0780381d01314007b5000e9b00ca64d3897004a5801a95004a50d340a00682401b16c05c5a02ad6c03b5301ad2c04b4901ad0c04b4102e96c03a5301a92c06a4901a90c07a41d308cc0385f00e1780685b00e14c0385200e13c0384e00e1340683f01a0cc0682f01a08c0ab5b00ed4c0ab4bd54d2403b43c10d040ba5b00e94c0ba4bd5092403a43bc090750233c8055b2014600e17edd05d03216c0c8579b41540385300e13c7204d03212f4f04903211f4b04500e10cbe0417a80fdce0335980bd4a02301ed831f16c0225800586401615005c6a0131a005c5a016d3405a69d0c9873c241d248e7322310165b80595ec781b4058690161970f061b60174058557341040983dd200e4098356f80c404c5a012d3405a5b02a94c04a410128ec07a390128cc04a3102a17c0585b01615c0a8530121040483f0120f40483b0220e40483701a0d4048330120c40e82f03a08f1816c0225801186c0161a0058640221800585400f16805b6e00edb411b6c00ed3405a6902e9840ba4102e8e403a3100e5b80395ec5c1b4058690161940d86100e1740585500e0f7450390260d403831cecd4007b4801297004c60c705b008960016190058540171a743461016da805b68016d6b3a342d0893b322420168f40596e01657b1b06d0161a405865c38186d605d016155490310260b7410290260953a02101716c0bc53016d6807b4201e93c04a4e01e90c04a420168f40b85f01616c0585702e14c0f84f03e10c0783101e0bc0682d01e0ac0882901e09c0682501e08c07821 15 32767 6 63 11 2047 22 4194303
def cc_24_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe02f41ba0ec49ac16ac1a7129c0a50a7c69e067809b0e6c09a065c38e25dd77701b896e018cb63017855e0158854094042c908c9086c008 0x80c50003a5cdf49532605400edb37f36401297007a4c0168f3251640124937e028df009008a3c0124b37903801a0d07d014dcc0937913c0224c006834d900900683cdd00c377368dd8d8008a3cd684f00682cdc808203024dd094370054dcc0b2031400220a3700241f005008938dc84d07b124dc41b36f0640121700784c01a0f004824e2097c03a5ee1896c05a5ae0895c05a56dec94c03a52c905580492eb7c17ebc05ba0015e51053de80bc0682dde00ac08829dd409c06825db808c088211e80567f1640225636c15400e1b36606400e17005858a241500385001314007b50da85b0089609f85500a86c0161a00586400e1800a85c0161536813c0224c07912401a0d36402401318007b60a249b004a6801699003a60d9897005a540125000793001294007a4001a8d36413401358807c62dacdb804b6ada4d9804b6201297407a4d0128f7672350365aa7d1660125440495001e504079400124f80493d0124f00d9350124c8049310124c00d92a1e04980a86e0361ab6506602a188048360360d4068340360ab630260120780481d00e97805a5a01695803a520224b80885a9ec158048290220675125fc8895c0895f02256c0895a02255e7a15602254c0892b0224a8089271d84980885f00e1780885b016168088570161580885300e1480882b0220a808827d840980481f0120780481dd78db005b6401297007a4c00e8f005a380368d004a30 14 16383 6 63 11 2047 22 4194303
def cc_24_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x86090421c1233145c2897851a52340468089110c19ecb39906b209701185230041147048cc50c3616082420441060a0c001800282020c04000608003 0x1318007b6000e9b3851240131a007b6800e9b004a6802a99004a60da80a0068240135b804d6d01314804c5001ed4807b5002a9b804a6d00e9b00aa5e01296804a5901296004a5201294404a50e785b735165d4c5772e1550125340793d0124b78c125e741b40d869a281940d861b9417682055012104078310120b769029d7009404821012d3c05b4e012d340594f01651c0393f0124f4049370324d40c92d01613c0584b01611c0584300e0fc0483b0120dc0383303206c0c81701693c05a4e01e9340594f01651c0c93d00e4bc0792d01e49c0c92501613c0584b01611c0584300e0bc0782b01e09c0382303206c0c81701317c04c5e01317405b42e6cd0005a42e689000595f032574059570165540594f032534059470165140c93d0324b40585f01a1740585b01616405857016154058530221440584fb901340584b01611c0584501610c0c81b03205c03a5e00e5780395600e4b80682d0220a406825022084cf0192240546225800e94004a4001e8c00385c0121300783c00e53c0394700e50c0384f00e12c0384700e10f9701fe5806f95017e5004c0394f00e51c0384f00e12c0384700e10c0881b02205c0394f00e52c0394700e50c0384f00e11c0681f01a05c03a5f00e97803a5d00e93403a3d00e57c0395700e4bc0392d00e4a80392700e49b98125e4c4900385f00e16c0385700e14c0382f00e0b40382b00e0a808829e480a00382700e09806825e440900382300e084ce01b22005f8e36c016d9004a5c01e93003a3ce389a003a600169532d164e2455004c5001ed4003a6c0169600aa50e145b32c1540125300793c012d7007b4c0128e36802801a09004d6201f1880ab6ee3cdab3536602ad8b8d26e0129ab8c26601298b2b1660125700794c0124f80492e0124b00485101e1078b03d0360e47f0350360c40482dd9c0a7590250120847e015012d0007a40e1c9a003a6001695389154e049538736c016d9003a3cc9c5900492c0169638025000e9b005a58dfc9438516ce101b38306080c0938125ce001437d024 15 32767 6 63 11 2047 22 4194303
def cc_24_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xd88fb1036206bc2d781a7231cce380c48b8807062d9dcae953f7a7a14f409c0b1c71feeb7e06f02ce4151329c14ba07198da2194820c838243ad801d 0x32da3bf35001ed0008a3cebc4f00682ceec083bd240ef00b008938eec4d09b12400e1b3ba05c01e1300683c00e0900ac5b00f14c0cb5ae98d0bc424f01293bc32430129080395e00e4b80385f03216c0c85700e14dee04f76810fc202f01a0b7c002b0220a7be02701a097b90230220849a015edc4f00893026449006834ed4090039500169a003a6001e90006a34ed44d003c6a01f1480ab5e00ed4803b4d00e8f7b623500e5b80396200e4f80393d00e4f01093500e4c80393100e4c01092a2604980386602a1780a85200e0d81083501a0d01082aed00980381e00e0740db4200e97805a5a01695803a5201293804a420224b8038290220640ac5b00f14c0db4200e97f3e25703693c0395f00e5780895700e54c0395202253c089430224ac0892a02249c9612602215c0585602213c0484e02210c048420220ac0882a02209fb202600e07c0381e00e07408a38ebc4d008a38ebc4b00683c0420c09501400f1a807c5200eda80ab5e02ad480aa5e00e94803a4d0428f803a3d0228f3b013d2784d40392deb84940386e00e1880383e00e0f40382e00e0b40382c0420a40382200e084038203540689401602b16c03c5301a96c05a5a01a93c04a4e01a90c04a4200e57c0995702653c0692f0264b40692701a4940385f00e1780685b00e14c0385201a13c0684300e0bc0382e00e0b40681b0260680681701a0580ac5b00f14fc735ae94d080aa4ff2093803a43e4090bc723d00e57f3d157c0853c0392fbc04b7c5127ee04940385faf816e9305700e14ded04f75c10c0382f5a80b7b302bec40a7ad027eb009403823484084d301b24c05c0b93400ed4baa34a01297404a5a01695804a5503295004a4d0129140395e00e53804926022124088415480c49101500ed4804b4a00e97c04a5d01296c04a5a01295c05a560129579b25401292c04a4a00e57c0b95700e53c0494d01251fa9145bd44f40492f01249c0385f02e16c0b85700e14c0384f01212c1084901211c038430121054f0310120bc0482b01209c0482334806c9001702a51003c52e9cd3407a5d01696805a5601e9540ca5401e8f407a3500e5780393e01e499d60410220e40883123805403c5201ed3403a5f01e97404a5b01696807a5701695807a55e6895004a3b0168e80395f02a55f0114d00e4fc0793d01e4dfa61350124bc0792700e17c0a85b02a15c0385374c1040383f01e0ec0d83901e0dc0383301e0c40482f01e0ac0782701208cd101b23405c04c5001ed4005a54e2449004c5001ed428925c01296005a540129436c02801a09004d6e0135b403c6201318003b6201ed8004a6a0129a404a6802a99803a6201298403a6002a95804a550169500a96dcc45940a95de905540494d01e4f40492de344940a86da181940a85d036167a305502a1440484101e0c40482ddac0a75d02501208403c5e00e5780394e00e1768405501a1340884901a1140884100f17c03c5e00f1740395f00e57403957cbc5540394f00e53403947e845140385f00e1740385b00e15e8305500e14c0384f00e1340384b0221240384701a1140384300e104d001b22c05c04c52016d4804a5701695804a5501293404a3d01657c059570125340793d0124bc0492d01249c0c92501617c0585b01615c058530120bc0482d0120ac0882901209c0682501208c0482103206c0c817 15 32767 6 63 11 2047 22 4194303
def cc_24_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xe081b92340ce800cd8b9a072a2de5cb795517a9e153c0a50b2e7222ebc606cb0c359705a75b40b8618092c0a21128610541a18301038a06040420002 0x8948f7c510ae12400e1b00485c01a133de03c00e0900cc5a02e96c03a53ea4907e823b01e8e7e723301e8c40395e00e4f80385f03216c0c85700e14fe603f01a0f7e403b0220e7e203701a0d7dd0330220c57002f55808cad015f6c530089402b049006844f64090039500169a003a6001294006a44f6451003d6a00f17404b5102ed2403b4100e937da24500e5b80396200e5380394d00e5300d94500e5080394100e5000d92a2ac4980386600e1180d84501a1100b83e02e0c80d82af600980381e00e07410b4100e97805a5a01695803a5201e8f807a320224b8038290220640bb5b00ed4c10b4100e97f452570428fc0395f00e5780895700e54c039520224fc089330224ac0892a02249ca912602215c058560220fc0783e0220cc078320220ac0882a02209fd602600e07c0381e00e07408b48f4c51008b48f4c4f00684c036100a801400f5a803c6a00ed740db4e00ed3408b4c0129440ba4902e9040ba3900e8c7d414d2c45140393df484d40386e00e1880384e00e1340383e00e0f40383c0360e40383200e0c40383036c068a701601ad6c05b5a02e96c03a5301a8ec06a3901a8cc07a3100e57c0995701a4fc0993d01a4dc069350264bc0385f00e1780685b00e14c0385200e0fc0383e00e0f40682f01a08c0681b0260680681701a05bec45afb0d340ba5b00e94fa824102e8efeb23900e8cf9023100e57f4415700e4ff0413dfa44dfdc135bdc4bc0385fb0016e9905700e14c0383f7c40f7d703bf540e7d1037f400d4038336940c56f02f54c08cd901b29805c04c5a012d340aa5202a57c059570124fc0493d0124dc0f93503e4b40a85f01616c0585702a14c0483f0120f40483b0220e40483701a0d4048330120c4d801b29405c05c5b02f14c0ba4f0129380ba43012908059560164b80b85f01616c0585702e14df004f77410c0b82f01a0b40b82b0220a40b82701a0940b82302208403a5e01696805a5600e94804a4e0129080892e016168058560160a40881901716c0bc5302e97c05a5703693c0895f01656c0595a01655c0595602253c089430224ac0892702217c0385e02213c0484e02210c048420220ac0882a02209fcc02601607c0581e01607405c5b02f14c06a5300e94806a4f01293806a430129080995f01655c0994f0264f40692f0264b40692701a4940585b016168058570161580685301a13c068430160bc0582e0160b40681b01a05c05c5b02f14fc735202e93fce24e01690f9f242f1c8f40b95f01655f0314fbd84f40592fbc84b40b927f344940b85f01616c0585702e14def04f77010c0582f5b00b40b82bf2c0a40b827f28094058234a8084d701b28c05c03c5200ed340395f02a55c0494d0124fc0493d0124dc0a93500e17c0a85b02a15c038530121340483f0120f40483b0220e40483701a0d4048330120c4d601b28805c03c5b00f14c05b4f02ad3805b43016d0803a4f00e90c0395f00e55c0a94f0164fc0593700e4bc0392d00e49c0c92500e17c0385b00e15c0385302a13c0a8430160fc0583b0160dc0583300e0bc0382b00e09c0382303206c0c81700e8e3b702801a09003c6a01f1480ab5e02ad480aa5e00e94803a4d0329300396e00e4f80392e00e4b3c603d0420e49e0350420c40382ded80a7ae02500e0849d015e9cd4004a5002a51004b5c0228f00392cf040e006834270053bc024f044f00893001a0d3b502401a0f3bd030 15 32767 6 63 11 2047 22 4194303
def cc_24_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xe263316c12e99b8a71aa04984c582e0c655160c54110143c10b10242021c0800200002 0x2b14805b5a0128f40a95f01655c0e94d01e4bc0792d01e49c0e92502a17c0585b01615c0a85301e0bc0682d01e0ac0882901e09c0682501e08c0782137806cb801701696c0aa5302a8ec07a3902a8cc07a310165580493e02a17c0585b01615c0a85302a0fc0683d02a0ec0883902a0dc0683502a0cc088315c80bd5902300e97805a5a01695803a5201e8f807a320224b80585a0161580482902206405b5b02ad4c0aa5f01695c10a3f02257c0595b016568059570165580893f0224cc0892b02249c0885f00e1780883f01e0f80883301e0c80882b0220a808827fc00980481f0120780481d01ad4c03b5201696c0aa5301a8ec06a3901a8cc07a3102657c059570265340693f0264f40693701a4d40992f01616c0585a01615c0585601a14c0483f0120f80483d01a0bc0682301a06c06817fb114bec34d01696c0aa5302a8eff22390128cf9f23102a57c05957c205340493fc184f40a937fc44d6f812f02a17c0585b01615c0a8530120fdf303d02a0efef03902a0dfee0350120cdae0315c40bd5802337406cb601700e96c03a5301292c0aa4901290c04a4100e8ec03a3300e57c0395701253c0494700e4fc0393d00e4dc0c93502e4bc0385f00e16c0385700e14c0484f01212c0484701210c0383f00e0ec0383700e0cc0b82f02e08c0c81b03205c03b5200e8f40395f02e55c0793d01e4bc0792d01e49c0b92500e17c0b85b02e15c0385301e0f40782f01a0b40782b0220a40782701a0940782301e084dc01b2d405c03b48f6c0e00683400f5a803b5d032d7004a5102e9240ba4102e8e403a3100e5b80394e00e4f80393cfa81340d8492c41140d84100e0f7da039f480d4038312c0057aa35001ed000b92401ed2008b4c00e4f3e504801a110af014f800d3e514c02250006844f640900683cf840c00cc6801314008b4cf8c903d314c01a0f3df030f848c3e003c 14 16383 6 63 11 2047 22 4194303
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_31 (Nat.sub p 992)) (cc_24_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_24_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_24_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_24_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_24_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_24_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_24_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_24_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_24_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_24_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_24_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_24_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_24_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_24_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_24_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_24_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_24_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_24_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_24_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_24_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_24_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_24_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_24_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_24_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_24_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x7dc8e7ee26bf8026fb81cfdc0d401697e834df411cfd4137d026feea3bf7519fba0ffe5299ee83bf8d207ba0dfe0461f003cf78a27bc0f3dd067e8135f6ca67b0917d9289ec026f401dfac09bd0073e914df4c9e7a44d7d006fe8035005a1f9493bca24be6026f2814f9409401497d624eeb11ef8c0f7ac24fdca4fee521f720bfc1279dc82befda877209fbc481de02cee89a774173b9047d6125edc9e7688d7b5269da026eb015f6409bac053d713debc9675c497ac04fd602500521f54d2ba928babc52e9da6f4c4d7576a5d1955e8c2aeae97fa128baba5ed5d2d73a5b79d0dbaba57e69a0734903574adc8925e500ff2806f9402fca013e44927220a391049aba52e2db571c9a38b4ddc5a66e2c1eeae49f892a9b725fe1db66dc96f832d9c186ce0c306dc95f804b9c0050df1b26f80a37d4a9be024db929edc0bf79279b702bdd9b46ecd836e04fb9a50dcc166de4d36f0d9b8024dbc326dc08f5724bb6154d8db76d45b3636cdb413cd8d1aecc973630cdb2134d8c136ae0af6104dab829d65b56bc9a3594ddaca66d649eeb44b35924bab827d5c128028cf4b693a5a49d4532ea295751053a5a33d2c24e9a9734d051a6233d2c2280253f48473a4039c29a9e14d474507385343d0630e8293b4105385253c2928e7c0a70a48791462cee30644d8b224dd9126dc893666c1b3224cb99a6cccc1464498b224bb9845ec892e6449572c2b996154c889364ad4b296a192a52c94a4e4c0532528391124c8c366440a70a4678514ec7c1c634d871a6b38e028c6930e349670a0bf8c038c45a1e2c0a31148789264c492e624493114678505dc3230e18d870c09d8603ec2829e141440128f7d45abe9af5f4d6afa6ad7d352be92ddf494f016a57d241be91cdf40e6fb4b77e24cbed29df40d40127f74c5bba629dd2d6af58a574b42ba52f5d296ae94ad74a52ba5275d290ae90537545bbad245d514ee904a0092fb0da4d86926df4cb6fa64b7d2adc4576df4a970258b7c92d868cec32bb6e46cb0cabda517ad9ad969353b5eb65a494ed34d969a54b4c925a48cec32ab67a64b3c9259c8cec328b66254b2920d948e6c327f64254b11a158893ac54a962242b0c9780213ec10894fc53afc1a53ed4ebd0795ba35adc9b56e4d2b706d5c12dadc1a53ed0eb506959b51acda4d3e93eb106956c52ab5af55c0d2ad6a54fa3fa7cafd3e57a9f2bb54233a7c2b53e13a9f07d51a34a8c9a544d0e9f04d50026a7c0f00212e9d4732a353a6c9aca8d46546874bc61a5d274a894e9524b2a25195121cef18a918c13bb629dd374ee9b68d28b3ba6ca2cb64ee996884d9441249dd314ee976848bd421459dd2e4ee956814c13b9259f92e4fc952770553d85e9ec0b4ee0a2782b93c1549dc134a88ce734d939a5c9cc144e48ce542bb37a6c9bc144dc8ce5429b3426c9a12e4d4502682493402899919ccc1425428b302419811ccc24c6612533016c9509fcaed0a5749d2e26c95d214b08ca5827d2c13295cb64a84be5409d2a04900423ca40f24e46b2703693c96c9c0d1f7686fba5792c1a492d4649692fba4f91c1a48714a436bd2203490da93ee8fe410d8fb9578fc2e3ee55a3d0b8fb9558ed1cc28d0e3949d0a2438ae29456d4a2b4bd1a1248ad294649422b24b158268b1a145890a2c2851601d8ac124288ce2904913a4189d1cc284fe2504910b4288527444092214850a12f85027c308ee184670c13b86099c32532192890c1238502742a53e1528f0a04d7dcaa3ee179f70bafb84e7dc1f41c591f704f052388291a4144d1fb686fda4f7ed21bf68fdfb4670092880ca040249201048fe2337f09fbf84cdfc25efe1237ec2a3ee099f703cfc1547dc0e80210df528aefb5e77dad3bed59df6a4f812577d2dbdc495df4a6efa397ad1cbbe57de76dcf3a3979c313be55ddf29af125b78c923c494ddf26af026677c978020fddd46aba35b76c1e3b08d5d925aec0345d1a9ba8915d527aea04474a293a44d174682e7b4173c2aae897dbe8c4e636c6f9a0b94d81be2dce3a3171c2ab7c5b1c58c0df1626f83737c1b5c1462df06c6fc1e37c189744aedd4506ec36374d997447edc0545d0afae855db44cada2555d02fb65179b02aad81455d02f2e8169ab4dad5a5d6ad2aae815d740acd303c6981334c091740a4ba04d684afb441b1a12aeba03e65db533c1b1976cccba6666934334591970dccc15465c332e809d95268bab5b6451c3228d191268bab536392231c5118d8a4bab4162caa2ea97d896d8baa5b619b030c5b1754aec1b5060cae302d9181298baa535fe282ea8fd75466bb3525ed2e2ec8c576292bb1415d82f2ec149752acba02600419ae45155b8b6b814556e29adc5155b4bcada5a56d2b2b69495b49cada4259d272b657d634dcb1a4e58c312b655d618ccad94f56c9eab916d5d288ae45356c928020bd5948a7045b55c262a89155527aaa04438229aa09155127aa804453a2929c4d0e0684a5b4252c2a9c097d3a6c4a436c4e9a128c9813a2dca1a3250c2aa745b1416c09d1624e8372741b53d4649d06c4ec26274188e04ae9c06c4da3326cd40e049e9a054380af9c055d304ca982553802fa5d1792c2aa961453802f1c0169274da93a5d49d2a9c015ce00ac9104c48813244090e00a48f15f47c3623c55ce009c8725f468b62341b10e4ae8705c4382a22a579152ac8702643ca7a1e52d110b88794743ca1a1c090e00847003d40db52141b1036cc81a664193420c591030dc8215440c331c009d0128870c5b3f5241fa910fd28870c533e9221f4510f98a470b423dcaa1c297cf56d870a5b3ca301e45b0e14ae77c503bcae1dad90ed2b870a533ada81c293ce14867125239d2e1c48c8e2292711413882f1c4148e12ac70026004119bcd24ba8b66d349368a31b4118ba8a66c35e2e9ad9a8d78d426c6a0362e9a9999588cc8c46636e33d1a198d88cc26c660362e9a1974568c84d86425c31d19974558ba0bc5d05a30936184970c14665d0562fcaa174148ba09c5d0422e81f1740c8010365bb492dd2480516ca769253a4a29d2494e920a748c539462b81f15c0c8a72885614429c251540b8a70905403429c2300514ca46bc52239009ad928d78944744a2392511c1288d89426c4d82e26c111284d0992684a03a25c171280e0950484a036009a9922960912a83a5622392411c510748c4462581d1b71128e0892683a3621d11d0e88e4854884145220d1a104d4874470403681d11b0e84d87b05c3e0541ec110e84d0792683a03a1dc170e80e0750483a036009a1804978714a8365611bd220d91846c2bc3614e0092d8d2d246928c2ec51199af0cc4d85d6a22f56017a300c48d05e6c02f2341789a0bc0e05d6860125a14da80a6940544d82c45c1512e0a8490550b82a02814d198049584aad22825412ab08951a44d48825461128af094538024a6012520092708c95039ac4222440e628885580396d4205600e5b107c9a0392dc1d94c0ec9e0725883929c01243009210048f835488114620cd22045148318c01136a0be30044d882d68816450089a90549a0222dc1395c09c9e044588222bc1196c08c9e044548024660123207c1e00416c1b4700d93406c1a02ad0c154860aa330592102c8c81505c0105a03d3601e9700f2500815003c1201a8cc0d2800105600829810da8094d00406e00821808da8054d00206e008198040640102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 1011 bds_24 (dagTraceF m_24 s_24 9 f_24) (cur_24 0) s_24 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 224 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_7 : treeBlockF 224 256 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_8 : treeBlockF 256 288 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_9 : treeBlockF 288 320 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_10 : treeBlockF 320 352 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_11 : treeBlockF 352 384 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_12 : treeBlockF 384 416 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_13 : treeBlockF 416 448 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_14 : treeBlockF 448 480 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_15 : treeBlockF 480 512 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_16 : treeBlockF 512 544 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_17 : treeBlockF 544 576 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_18 : treeBlockF 576 608 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_19 : treeBlockF 608 640 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_20 : treeBlockF 640 672 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_21 : treeBlockF 672 704 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_22 : treeBlockF 704 736 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_23 : treeBlockF 736 768 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_24 : treeBlockF 768 800 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_25 : treeBlockF 800 832 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_26 : treeBlockF 832 864 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_27 : treeBlockF 864 896 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_28 : treeBlockF 896 928 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_29 : treeBlockF 928 960 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_30 : treeBlockF 960 992 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nj_24_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_6 (fun _ h1 h2 => treeBlockF_at nb_24_7 h1 h2)
theorem nj_24_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_7 (fun _ h1 h2 => treeBlockF_at nb_24_8 h1 h2)
theorem nj_24_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_8 (fun _ h1 h2 => treeBlockF_at nb_24_9 h1 h2)
theorem nj_24_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_9 (fun _ h1 h2 => treeBlockF_at nb_24_10 h1 h2)
theorem nj_24_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_10 (fun _ h1 h2 => treeBlockF_at nb_24_11 h1 h2)
theorem nj_24_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_11 (fun _ h1 h2 => treeBlockF_at nb_24_12 h1 h2)
theorem nj_24_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_12 (fun _ h1 h2 => treeBlockF_at nb_24_13 h1 h2)
theorem nj_24_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_13 (fun _ h1 h2 => treeBlockF_at nb_24_14 h1 h2)
theorem nj_24_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_14 (fun _ h1 h2 => treeBlockF_at nb_24_15 h1 h2)
theorem nj_24_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_15 (fun _ h1 h2 => treeBlockF_at nb_24_16 h1 h2)
theorem nj_24_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_16 (fun _ h1 h2 => treeBlockF_at nb_24_17 h1 h2)
theorem nj_24_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_17 (fun _ h1 h2 => treeBlockF_at nb_24_18 h1 h2)
theorem nj_24_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_18 (fun _ h1 h2 => treeBlockF_at nb_24_19 h1 h2)
theorem nj_24_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_19 (fun _ h1 h2 => treeBlockF_at nb_24_20 h1 h2)
theorem nj_24_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_20 (fun _ h1 h2 => treeBlockF_at nb_24_21 h1 h2)
theorem nj_24_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_21 (fun _ h1 h2 => treeBlockF_at nb_24_22 h1 h2)
theorem nj_24_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_22 (fun _ h1 h2 => treeBlockF_at nb_24_23 h1 h2)
theorem nj_24_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_23 (fun _ h1 h2 => treeBlockF_at nb_24_24 h1 h2)
theorem nj_24_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_24 (fun _ h1 h2 => treeBlockF_at nb_24_25 h1 h2)
theorem nj_24_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_25 (fun _ h1 h2 => treeBlockF_at nb_24_26 h1 h2)
theorem nj_24_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_26 (fun _ h1 h2 => treeBlockF_at nb_24_27 h1 h2)
theorem nj_24_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_27 (fun _ h1 h2 => treeBlockF_at nb_24_28 h1 h2)
theorem nj_24_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_28 (fun _ h1 h2 => treeBlockF_at nb_24_29 h1 h2)
theorem nj_24_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_29 (fun _ h1 h2 => treeBlockF_at nb_24_30 h1 h2)
theorem nj_24_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := block_join nj_24_30 (fun _ h1 h2 => treeBlockF_at nb_24_31 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1011 (dagTraceF m_24 s_24 9 f_24) cur_24) i = true := nj_24_31
theorem lb_24 : LowerBin m_24 s_24 g_24 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def g_25 : Nat := 0x1171517015717ff
def ep_25 : Nat := 0x4002e800001400000016a800160002005600e8010604060102060001121012010212000114151401541400
theorem epk_25 : ep_25 = edgePack fullMask g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 10, g_24), (m_22, s_22, 8, g_22), (m_23, s_23, 8, g_23)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_24
  · exact lb_22
  · exact lb_23
theorem sub_25 : ∀ b ∈ bds_25, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 fullMask g_25 ep_25 0 bds_25 (dagTraceF fullMask rootStock 9 f_25) (cur_25 0) rootStock 9 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_25 ep_25 bds_25 0 (dagTraceF fullMask rootStock 9 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin fullMask rootStock g_25 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def wg : List Gate := [⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [15, 8]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4276677352 * 2 ^ 32 + 4272482304) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276677352 * 2 ^ 32 + 4272482304)) (11 - 1) := by
  rw [show canon fullMask (4276677352 * 2 ^ 32 + 4272482304) = g_25 by decide]
  exact lb_25

end PEqualNP.Outside.L_meta_90206

theorem PEqualNP.Outside.L_meta_90206 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4272482304) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677352 * 2 ^ 32 + 4272482304) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_90206.table2_from_lowerBin (4276677352 * 2 ^ 32 + 4272482304) 11 PEqualNP.Outside.L_meta_90206.root_lb PEqualNP.Outside.L_meta_90206.wg 16 rfl PEqualNP.Outside.L_meta_90206.wfits PEqualNP.Outside.L_meta_90206.weval
